// Copyright 2026 PolitePixels Limited
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// This project stands against fascism, authoritarianism, and all forms of
// oppression. We built this to empower people, not to enable those who would
// strip others of their rights and dignity.

//rocq:predicate slabOrdered(s: Seq(Int), index: Int) = s[index-4] + 256*s[index-3] + 65536*s[index-2] + 16777216*s[index-1] <= s[index] + 256*s[index+1] + 65536*s[index+2] + 16777216*s[index+3]
//rocq:predicate slabEndsWithin(s: Seq(Int), index: Int, size: Int) = s[index] + 256*s[index+1] + 65536*s[index+2] + 16777216*s[index+3] <= size
//rocq:predicate slabEntryFits(s: Seq(Int), n: Int, r: Int) = r == 0 || (0 < r && r <= n && 4*(n+1) <= len(s) && slabOrdered(s, 4*r) && slabEndsWithin(s, 4*r, len(s)-4*(n+1)))
//rocq:predicate slabOrdered16(s: Seq(Int), index: Int) = s[index-2] + 256*s[index-1] <= s[index] + 256*s[index+1]
//rocq:predicate slabEndsWithin16(s: Seq(Int), index: Int, size: Int) = s[index] + 256*s[index+1] <= size
//rocq:predicate slabEntryFits16(s: Seq(Int), n: Int, r: Int) = r == 0 || (0 < r && r <= n && 2*(n+1) <= len(s) && slabOrdered16(s, 2*r) && slabEndsWithin16(s, 2*r, len(s)-2*(n+1)))
package wire

import (
	"bytes"
	"encoding/binary"
	"slices"
)

const (
	// utf8ContinuationMask selects the prefix bits of a UTF-8 continuation byte.
	utf8ContinuationMask byte = 0xC0

	// utf8ContinuationTag matches the leading bits of a UTF-8 continuation byte.
	utf8ContinuationTag byte = 0x80

	// slabEntrySize gives the byte width of a 32-bit slab offset.
	slabEntrySize uint64 = 4

	// slabEntrySize16 gives the byte width of a 16-bit slab offset.
	slabEntrySize16 uint64 = 2

	// maxOffsets16Bytes limits slab data to the range of a 16-bit offset.
	maxOffsets16Bytes uint64 = 0xFFFF

	// uint16OffsetShift separates the two halves of a packed 16-bit offset pair.
	uint16OffsetShift = 16

	// low16Mask selects the lower offset in a packed 16-bit pair.
	low16Mask uint32 = 0xFFFF

	// blobOffsetsPerBlock counts the offsets checked together in the portable loop.
	blobOffsetsPerBlock = 4

	// blobOffsetBlockSize counts the bytes in one group of offsets.
	blobOffsetBlockSize = blobOffsetsPerBlock * slabEntrySize

	// minVectorBlobEntries keeps short 32-bit offset tables in the portable verifier.
	minVectorBlobEntries = 64

	// minVectorBlobEntries16 sets the minimum count for 16-bit vector checks.
	minVectorBlobEntries16 = 32

	// uint32Shift separates the two halves of a packed offset pair.
	uint32Shift = 32

	// low32Mask selects the lower offset in a packed pair.
	low32Mask uint64 = 0xFFFFFFFF

	// stringSlabKeyBytes counts the bytes in an ordering key.
	stringSlabKeyBytes = 8

	// minPackedSlabEntries sets the minimum entry count for packed ordering keys.
	minPackedSlabEntries = 32
)

const (
	// packedEntryOK reports a valid string slab entry.
	packedEntryOK uint8 = iota

	// packedEntryBounds reports an empty, decreasing or out-of-range offset.
	packedEntryBounds

	// packedEntryLimit reports an entry exceeding the configured byte limit.
	packedEntryLimit

	// packedEntryUTF8 reports an entry starting on a UTF-8 continuation byte.
	packedEntryUTF8
)

var (
	// stringSlabPrefixMasks keeps the first n bytes of a big-endian key at index n.
	stringSlabPrefixMasks = [stringSlabKeyBytes + 1]uint64{
		0x0000000000000000,
		0xFF00000000000000,
		0xFFFF000000000000,
		0xFFFFFF0000000000,
		0xFFFFFFFF00000000,
		0xFFFFFFFFFF000000,
		0xFFFFFFFFFFFF0000,
		0xFFFFFFFFFFFFFF00,
		0xFFFFFFFFFFFFFFFF,
	}
)

// DetachedStrings owns a copy of a string slab independently of the frame.
//
//rocq:invariant self.count == 0 || len(self.offsets) > 0 claim=P-SLAB-DETACH
type DetachedStrings struct {
	// data pins rawData as a string in the default build.
	data string

	// offsets borrows the copied offset table slice.
	offsets []byte

	// rawData borrows the copied UTF-8 payload bytes.
	rawData []byte

	// count counts the strings in the copied section.
	count uint32

	// offsets16 reports whether offsets stores two-byte entries.
	offsets16 bool
}

// newDetachedStrings takes ownership of a slab with checked offsets.
//
// Takes owned ([]byte) which holds the private slab copy.
// Takes count (uint32) which gives the number of strings.
// Takes offsets16 (bool) which selects 16-bit offsets when true.
//
// Returns DetachedStrings which owns the slab or is empty if the offset table is
// truncated.
func newDetachedStrings(owned []byte, count uint32, offsets16 bool) DetachedStrings {
	entrySize := slabEntrySize
	if offsets16 {
		entrySize = slabEntrySize16
	}
	offsetsEnd := (uint64(count) + 1) * entrySize
	if uint64(len(owned)) < offsetsEnd {
		return DetachedStrings{}
	}
	rawData := owned[offsetsEnd:]
	var pinned string
	if !SafeBuild {
		pinned = BytesToStringPinned(rawData)
	}
	return DetachedStrings{
		offsets:   owned[:offsetsEnd],
		rawData:   rawData,
		data:      pinned,
		count:     count,
		offsets16: offsets16,
	}
}

// Count reports the size of the detached string table.
//
// Returns uint32 which counts the non-empty strings.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SLAB-DETACH
//rocq:ensures result == self.count claim=P-SLAB-DETACH
func (d DetachedStrings) Count() uint32 {
	return d.count
}

// Bytes borrows a string from the detached slab.
//
// The bytes must not be modified. In the default build they back the strings that Pinned
// returns, so a write would change strings that Go treats as immutable, such as map keys.
// Use String for a private copy.
//
// Takes reference (uint32) which identifies a one-based string entry.
//
// Returns []byte which aliases the entry or is nil for zero or an out-of-range reference.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows result from=self claim=P-SLAB-DETACH
func (d DetachedStrings) Bytes(reference uint32) []byte {
	if reference-1 >= d.count {
		return nil
	}
	if d.offsets16 {
		pair := binary.LittleEndian.Uint32(d.offsets[uint64(reference-1)*slabEntrySize16:])
		end := pair >> uint16OffsetShift
		return d.rawData[pair&low16Mask : end : end]
	}
	pair := binary.LittleEndian.Uint64(d.offsets[uint64(reference-1)*slabEntrySize:])
	end := pair >> uint32Shift
	return d.rawData[pair&low32Mask : end : end]
}

// String copies a string from the detached slab.
//
// Takes reference (uint32) which identifies a one-based string entry.
//
// Returns string which contains the entry or is empty for zero or an out-of-range
// reference.
func (d DetachedStrings) String(reference uint32) string {
	return string(d.Bytes(reference))
}

// Pinned reads a string from the detached slab.
//
// In the default build the string keeps the slab alive and shares storage with Bytes.
// Never modify those bytes. Safe builds copy the string.
//
// Takes reference (uint32) which identifies a one-based string entry.
//
// Returns string which contains the entry or is empty for zero or an out-of-range
// reference.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:borrows result from=self claim=P-SLAB-DETACH
func (d DetachedStrings) Pinned(reference uint32) string {
	if SafeBuild {
		return string(d.Bytes(reference))
	}
	if reference-1 >= d.count {
		return ""
	}
	if d.offsets16 {
		pair := binary.LittleEndian.Uint32(d.offsets[uint64(reference-1)*slabEntrySize16:])
		return d.data[pair&low16Mask : pair>>uint16OffsetShift]
	}
	pair := binary.LittleEndian.Uint64(d.offsets[uint64(reference-1)*slabEntrySize:])
	return d.data[pair&low32Mask : pair>>uint32Shift]
}

// packedSlabState stores the preceding string's bounds and prefix key.
type packedSlabState struct {
	// start marks the first byte of the preceding entry.
	start uint64

	// end marks the byte after the preceding entry.
	end uint64

	// key holds the preceding entry's zero-padded eight-byte prefix.
	key uint64
}

// VerifyStringSlab checks offsets, string lengths, UTF-8 and strict byte order.
//
// Offsets must start at zero, increase strictly and cover all data. Verification checks
// the table size and leading offset before checking the entire payload for invalid UTF-8.
// A 16-bit slab cannot exceed 65,535 payload bytes.
//
// Each entry is checked in wire order for bounds, length, a split rune and sort order.
// SkipUTF8Check disables both UTF-8 checks. Nil limits or zero MaxStringBytes allow any
// string length the format can represent.
//
// Takes section ([]byte) which contains the offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
// Takes flags (uint8) which selects 16-bit offsets when SectionFlagOffsets16 is set.
// Takes limits (*VerifyLimits) which supplies the length limit and UTF-8 policy.
//
// Returns error which is ErrBoundsViolation for invalid ranges, ErrNonCanonical for a
// nonzero initial offset or trailing data, ErrLimitExceeded for an oversized string,
// ErrInvalidUTF8 for malformed text or a split rune, or ErrUnsorted for duplicate or
// out-of-order strings.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-LENGTHS
//rocq:borrows section claim=P-SLAB-STRING
func VerifyStringSlab(section []byte, count uint32, flags uint8, limits *VerifyLimits) error {
	skipUTF8 := false
	maxEntryBytes := uint64(DefaultMaxStringBytes)
	if limits != nil {
		skipUTF8 = limits.SkipUTF8Check
		maxEntryBytes = entryLimit(limits.MaxStringBytes, DefaultMaxStringBytes)
	}
	if flags&SectionFlagOffsets16 != 0 {
		return verifyStringSlabSection16(section, count, skipUTF8, maxEntryBytes)
	}
	return verifyStringSlabSection(section, count, skipUTF8, maxEntryBytes)
}

// VerifyStringSlabLimits applies [VerifyStringSlab] to a slab with 32-bit offsets.
//
// Takes section ([]byte) which contains the offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
// Takes limits (*VerifyLimits) which supplies the length limit and UTF-8 policy, or nil
// for defaults.
//
// Returns error which reports invalid offsets, ErrLimitExceeded, ErrInvalidUTF8 or
// ErrUnsorted.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-LENGTHS
//rocq:borrows section claim=P-SLAB-STRING
//rocq:ensures len(section) < (count + 1) * slabEntrySize ==> result != nil claim=P-SLAB-STRING
func VerifyStringSlabLimits(section []byte, count uint32, limits *VerifyLimits) error {
	return VerifyStringSlab(section, count, 0, limits)
}

// VerifyBlobSlab checks a blob slab using the offset width selected by flags.
//
// Offsets must start at zero, increase strictly and cover all data. A 16-bit slab cannot
// exceed 65,535 payload bytes. Entries are checked in wire order. An invalid offset takes
// precedence over a size violation in the same entry. Nil limits or zero MaxBlobBytes
// allow any blob length the format can represent.
//
// Takes section ([]byte) which contains the offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
// Takes flags (uint8) which selects 16-bit offsets when SectionFlagOffsets16 is set.
// Takes limits (*VerifyLimits) which sets the maximum blob length.
//
// Returns error which is ErrBoundsViolation for invalid ranges, ErrLimitExceeded for an
// oversized blob or ErrNonCanonical for a nonzero initial offset or trailing data.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
//rocq:no-narrowing claim=P-WIRE-LENGTHS
//rocq:borrows section claim=P-SLAB-BLOB
func VerifyBlobSlab(section []byte, count uint32, flags uint8, limits *VerifyLimits) error {
	maxEntryBytes := uint64(DefaultMaxBlobBytes)
	if limits != nil {
		maxEntryBytes = entryLimit(limits.MaxBlobBytes, DefaultMaxBlobBytes)
	}
	if flags&SectionFlagOffsets16 != 0 {
		return verifyBlobSlabSection16(section, count, maxEntryBytes)
	}
	const tableSize = 2 * slabEntrySize
	if count == 1 && len(section) > int(tableSize) {
		size := uint64(len(section)) - tableSize
		head := (*[tableSize]byte)(section[:tableSize])
		if size <= maxEntryBytes && binary.LittleEndian.Uint32(head[:slabEntrySize]) == 0 &&
			uint64(binary.LittleEndian.Uint32(head[slabEntrySize:])) == size {
			return nil
		}
	}
	if count >= blobOffsetsPerBlock {
		return verifyBlobSlabBlocks(section, count, maxEntryBytes)
	}
	return verifyBlobSlabSection(section, count, maxEntryBytes)
}

// VerifyBlobSlabLimits applies [VerifyBlobSlab] to a slab with 32-bit offsets.
//
// Takes section ([]byte) which contains the offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
// Takes limits (*VerifyLimits) which sets the maximum blob length, or nil for defaults.
//
// Returns error which reports ErrBoundsViolation, ErrLimitExceeded or ErrNonCanonical.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-LENGTHS
//rocq:borrows section claim=P-SLAB-BLOB
//rocq:ensures len(section) < (count + 1) * slabEntrySize ==> result != nil claim=P-SLAB-BLOB
func VerifyBlobSlabLimits(section []byte, count uint32, limits *VerifyLimits) error {
	return VerifyBlobSlab(section, count, 0, limits)
}

// StringBytesAt checks the selected 32-bit offsets before borrowing string bytes.
//
// The result aliases section and has no spare capacity. Treat the bytes as read-only.
// Equal offsets yield an empty slice even though verification rejects empty entries.
//
// Takes section ([]byte) which contains the offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
// Takes reference (uint32) which selects a one-based string entry or zero for no entry.
//
// Returns []byte which contains the selected entry or is nil for zero or a failed lookup.
// Returns bool which is true for zero or a reference with in-bounds ordered offsets.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-LOOKUP
//rocq:borrows result.0 from=section claim=P-SLAB-LOOKUP
//rocq:nopanic claim=P-SLAB-LOOKUP
//rocq:ensures cap(result.0) == len(result.0) claim=P-SLAB-LOOKUP
//rocq:ensures reference == 0 ==> len(result.0) == 0 && result.1 claim=P-SLAB-LOOKUP
//rocq:ensures reference > count ==> len(result.0) == 0 && !result.1 claim=P-SLAB-LOOKUP
//rocq:proof rocq/proofs/wire/StringBytesAt.v#StringBytesAt_contract
//rocq:theorem rocq/proofs/wire/SlabLookup.v#stringBytesAt_eq_unchecked
func StringBytesAt(section []byte, count, reference uint32) ([]byte, bool) {
	offsetsEnd := (uint64(count) + 1) * slabEntrySize
	if reference-1 >= count || uint64(len(section)) < offsetsEnd {
		return nil, reference == 0
	}
	pair := binary.LittleEndian.Uint64(section[uint64(reference-1)*slabEntrySize:])
	start, end := offsetsEnd+pair&low32Mask, offsetsEnd+pair>>uint32Shift
	if end >= start && end <= uint64(len(section)) {
		return section[start:end:end], true
	}
	return nil, false
}

// StringBytesAt16 checks the selected 16-bit offsets before borrowing string bytes.
//
// The result aliases section without spare capacity. Treat the bytes as read-only. Equal
// offsets yield an empty slice even though verification rejects empty entries.
//
// Takes section ([]byte) which contains the 16-bit offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
// Takes reference (uint32) which selects a one-based string entry or zero for no entry.
//
// Returns []byte which contains the selected entry or is nil for zero or a failed lookup.
// Returns bool which is true for zero or a reference with in-bounds ordered offsets.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-LOOKUP
//rocq:borrows result.0 from=section claim=P-SLAB-LOOKUP
//rocq:nopanic claim=P-SLAB-LOOKUP
//rocq:ensures cap(result.0) == len(result.0) claim=P-SLAB-LOOKUP
//rocq:ensures reference == 0 ==> len(result.0) == 0 && result.1 claim=P-SLAB-LOOKUP
//rocq:ensures reference > count ==> len(result.0) == 0 && !result.1 claim=P-SLAB-LOOKUP
//rocq:proof rocq/proofs/wire/StringBytesAt16.v#StringBytesAt16_contract
func StringBytesAt16(section []byte, count, reference uint32) ([]byte, bool) {
	offsetsEnd := (uint64(count) + 1) * slabEntrySize16
	if reference-1 >= count || uint64(len(section)) < offsetsEnd {
		return nil, reference == 0
	}
	pair := uint64(binary.LittleEndian.Uint32(section[uint64(reference-1)*slabEntrySize16:]))
	start, end := offsetsEnd+pair&maxOffsets16Bytes, offsetsEnd+pair>>uint16OffsetShift
	if end >= start && end <= uint64(len(section)) {
		return section[start:end:end], true
	}
	return nil, false
}

// StringBytesAtFlags borrows string bytes after checking the selected offsets.
//
// The result aliases section without spare capacity. Treat the bytes as read-only. Equal
// offsets yield an empty slice even though verification rejects empty entries.
//
// Takes section ([]byte) which contains the offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
// Takes reference (uint32) which selects a one-based string entry or zero for no entry.
// Takes flags (uint8) which selects 16-bit offsets when SectionFlagOffsets16 is set.
//
// Returns []byte which contains the selected entry or is nil for zero or a failed lookup.
// Returns bool which is true for zero or a reference with in-bounds ordered offsets.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-LOOKUP
//rocq:borrows result.0 from=section claim=P-SLAB-LOOKUP
//rocq:nopanic claim=P-SLAB-LOOKUP
//rocq:ensures cap(result.0) == len(result.0) claim=P-SLAB-LOOKUP
//rocq:ensures reference == 0 ==> len(result.0) == 0 && result.1 claim=P-SLAB-LOOKUP
//rocq:ensures reference > count ==> len(result.0) == 0 && !result.1 claim=P-SLAB-LOOKUP
//rocq:proof rocq/proofs/wire/StringBytesAtFlags.v#StringBytesAtFlags_contract
func StringBytesAtFlags(section []byte, count, reference uint32, flags uint8) ([]byte, bool) {
	if flags&SectionFlagOffsets16 != 0 {
		return StringBytesAt16(section, count, reference)
	}
	return StringBytesAt(section, count, reference)
}

// BlobBytesAt16 checks the selected 16-bit offsets before borrowing blob bytes.
//
// The result aliases section without spare capacity. Treat the bytes as read-only. Equal
// offsets yield an empty slice even though verification rejects empty entries.
//
// Takes section ([]byte) which contains the 16-bit offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
// Takes reference (uint32) which selects a one-based blob entry or zero for no entry.
//
// Returns []byte which contains the selected entry or is nil for zero or a failed lookup.
// Returns bool which is true for zero or a reference with in-bounds ordered offsets.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-LOOKUP
//rocq:borrows result.0 from=section claim=P-SLAB-LOOKUP
//rocq:nopanic claim=P-SLAB-LOOKUP
//rocq:ensures cap(result.0) == len(result.0) claim=P-SLAB-LOOKUP
//rocq:ensures reference == 0 ==> len(result.0) == 0 && result.1 claim=P-SLAB-LOOKUP
//rocq:ensures reference > count ==> len(result.0) == 0 && !result.1 claim=P-SLAB-LOOKUP
//rocq:proof rocq/proofs/wire/BlobBytesAt16.v#BlobBytesAt16_contract
func BlobBytesAt16(section []byte, count, reference uint32) ([]byte, bool) {
	offsetsEnd := (uint64(count) + 1) * slabEntrySize16
	if reference-1 >= count || uint64(len(section)) < offsetsEnd {
		return nil, reference == 0
	}
	pair := uint64(binary.LittleEndian.Uint32(section[uint64(reference-1)*slabEntrySize16:]))
	start, end := offsetsEnd+pair&maxOffsets16Bytes, offsetsEnd+pair>>uint16OffsetShift
	if end < start || end > uint64(len(section)) {
		return nil, false
	}
	return section[start:end:end], true
}

// BlobBytesAtFlags borrows blob bytes after checking the selected offsets.
//
// The result aliases section without spare capacity. Treat the bytes as read-only. Equal
// offsets yield an empty slice even though verification rejects empty entries.
//
// Takes section ([]byte) which contains the offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
// Takes reference (uint32) which selects a one-based blob entry or zero for no entry.
// Takes flags (uint8) which selects 16-bit offsets when SectionFlagOffsets16 is set.
//
// Returns []byte which contains the selected entry or is nil for zero or a failed lookup.
// Returns bool which is true for zero or a reference with in-bounds ordered offsets.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-LOOKUP
//rocq:borrows result.0 from=section claim=P-SLAB-LOOKUP
//rocq:nopanic claim=P-SLAB-LOOKUP
//rocq:ensures cap(result.0) == len(result.0) claim=P-SLAB-LOOKUP
//rocq:ensures reference == 0 ==> len(result.0) == 0 && result.1 claim=P-SLAB-LOOKUP
//rocq:ensures reference > count ==> len(result.0) == 0 && !result.1 claim=P-SLAB-LOOKUP
//rocq:proof rocq/proofs/wire/BlobBytesAtFlags.v#BlobBytesAtFlags_contract
func BlobBytesAtFlags(section []byte, count, reference uint32, flags uint8) ([]byte, bool) {
	if flags&SectionFlagOffsets16 != 0 {
		return StringBytesAt16(section, count, reference)
	}
	return StringBytesAt(section, count, reference)
}

// BlobBytesAt checks the selected 32-bit offsets before borrowing blob bytes.
//
// The result aliases section and has no spare capacity. Treat the bytes as read-only.
// Equal offsets yield an empty slice even though verification rejects empty entries.
//
// Takes section ([]byte) which contains the offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
// Takes reference (uint32) which selects a one-based blob entry or zero for no entry.
//
// Returns []byte which contains the selected entry or is nil for zero or a failed lookup.
// Returns bool which is true for zero or a reference with in-bounds ordered offsets.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-LOOKUP
//rocq:borrows result.0 from=section claim=P-SLAB-LOOKUP
//rocq:nopanic claim=P-SLAB-LOOKUP
//rocq:ensures cap(result.0) == len(result.0) claim=P-SLAB-LOOKUP
//rocq:ensures reference == 0 ==> len(result.0) == 0 && result.1 claim=P-SLAB-LOOKUP
//rocq:ensures reference > count ==> len(result.0) == 0 && !result.1 claim=P-SLAB-LOOKUP
//rocq:proof rocq/proofs/wire/BlobBytesAt.v#BlobBytesAt_contract
func BlobBytesAt(section []byte, count, reference uint32) ([]byte, bool) {
	offsetsEnd := (uint64(count) + 1) * slabEntrySize
	if reference-1 >= count || uint64(len(section)) < offsetsEnd {
		return nil, reference == 0
	}
	pair := binary.LittleEndian.Uint64(section[uint64(reference-1)*slabEntrySize:])
	start, end := offsetsEnd+pair&low32Mask, offsetsEnd+pair>>uint32Shift
	if end < start || end > uint64(len(section)) {
		return nil, false
	}
	return section[start:end:end], true
}

// CloneStringSlab copies a string table with 32-bit offsets.
//
// The offsets must start at zero, increase strictly and end at the end of the data. Use
// VerifyStringSlabLimits to check the UTF-8 and ordering of the entries.
//
// Takes section ([]byte) which holds the offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
//
// Returns DetachedStrings which owns the copy or is empty for zero count or invalid
// offsets.
//
//rocq:nopanic claim=P-SLAB-DETACH
func CloneStringSlab(section []byte, count uint32) DetachedStrings {
	return CloneStringSlabWithFlags(section, count, 0)
}

// CloneStringSlabWithFlags checks the offsets before copying a string table.
//
// Use VerifyStringSlab to check UTF-8 and string order.
//
// Takes section ([]byte) which holds the offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
// Takes flags (uint8) which selects 16-bit offsets when SectionFlagOffsets16 is set.
//
// Returns DetachedStrings which owns the copy or is empty for zero count or invalid
// offsets.
//
//rocq:nopanic claim=P-SLAB-DETACH
//rocq:ensures count == 0 ==> result.count == 0 claim=P-SLAB-DETACH
func CloneStringSlabWithFlags(section []byte, count uint32, flags uint8) DetachedStrings {
	if count == 0 {
		return DetachedStrings{}
	}
	offsets16 := flags&SectionFlagOffsets16 != 0
	if offsets16 {
		if verifyBlobSlabSection16(section, count, uint64(DefaultMaxStringBytes)) != nil {
			return DetachedStrings{}
		}
	} else if verifyBlobSlabBlocks(section, count, uint64(DefaultMaxStringBytes)) != nil {
		return DetachedStrings{}
	}
	return newDetachedStrings(slices.Clone(section), count, offsets16)
}

// CloneVerifiedStringSlabWithFlags copies a string table using the offset width selected
// by flags.
//
// Both builds recheck the offsets. Use VerifyStringSlab to check UTF-8 and string order.
//
// Takes section ([]byte) which holds the offsets and entry data of a verified slab.
// Takes count (uint32) which gives the declared entry count.
// Takes flags (uint8) which selects 16-bit offsets when SectionFlagOffsets16 is set.
//
// Returns DetachedStrings which owns the copy or is empty for zero count or invalid
// offsets.
//
//rocq:nopanic claim=P-SLAB-DETACH
//rocq:ensures count == 0 ==> result.count == 0 claim=P-SLAB-DETACH
func CloneVerifiedStringSlabWithFlags(section []byte, count uint32, flags uint8) DetachedStrings {
	return CloneStringSlabWithFlags(section, count, flags)
}

// entryLimit resolves a configured per-entry byte limit.
//
// Takes configured (uint32) which holds the caller's limit or zero for the default.
// Takes fallback (uint32) which supplies the default limit.
//
// Returns uint64 which gives the effective limit widened for offset arithmetic.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-LENGTHS
//rocq:ensures configured == 0 ==> result == fallback claim=P-WIRE-LENGTHS
//rocq:ensures configured != 0 ==> result == configured claim=P-WIRE-LENGTHS
func entryLimit(configured, fallback uint32) uint64 {
	if configured == 0 {
		return uint64(fallback)
	}
	return uint64(configured)
}

// verifyStringSlabSection checks a string slab with an explicit per-entry byte limit.
//
// Takes section ([]byte) which contains the offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
// Takes skipUTF8 (bool) which disables UTF-8 and rune boundary checks.
// Takes maxEntryBytes (uint64) which limits the byte length of each entry.
//
// Returns error which reports malformed offsets, an oversized entry, invalid UTF-8,
// duplicate strings or incorrect order.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-STRING
//rocq:borrows section claim=P-SLAB-STRING
//rocq:ensures len(section) < (count + 1) * slabEntrySize ==> result != nil claim=P-SLAB-STRING
func verifyStringSlabSection(section []byte, count uint32, skipUTF8 bool, maxEntryBytes uint64) error {
	offsets, data, err := splitSlab(section, count)
	if err != nil {
		return err
	}
	skipSplitCheck := skipUTF8
	if !skipUTF8 {
		valid, allASCII := validateUTF8(data)
		if !valid {
			return ErrInvalidUTF8
		}
		skipSplitCheck = allASCII
	}
	if count >= minPackedSlabEntries {
		return verifyPackedStringSlabEntries(offsets, data, skipSplitCheck, maxEntryBytes)
	}
	return verifyStringSlabEntries(offsets, data, skipSplitCheck, maxEntryBytes)
}

// verifyBlobSlabSection checks a blob slab with an explicit per-entry byte limit.
//
// Takes section ([]byte) which contains the offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
// Takes maxEntryBytes (uint64) which limits the byte length of each entry.
//
// Returns error which reports invalid offsets, an oversized entry or unclaimed bytes.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-BLOB
//rocq:borrows section claim=P-SLAB-BLOB
//rocq:ensures len(section) < (count + 1) * slabEntrySize ==> result != nil claim=P-SLAB-BLOB
func verifyBlobSlabSection(section []byte, count uint32, maxEntryBytes uint64) error {
	offsets, data, err := splitSlab(section, count)
	if err != nil {
		return err
	}
	return verifyBlobSlabEntries(offsets, data, maxEntryBytes)
}

// stringBytesUnchecked borrows string bytes without validating the reference.
//
// Keep section unchanged whilst using the bytes.
//
// A malformed slab or a reference above count can cause a bounds panic.
//
// Takes section ([]byte) which holds a slab that passed VerifyStringSlabLimits.
// Takes count (uint32) which gives the declared entry count.
// Takes reference (uint32) which selects a one-based string entry or zero for no entry.
//
// Returns []byte which aliases the entry without spare capacity or is nil for zero.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-LOOKUP
//rocq:borrows result from=section claim=P-SLAB-LOOKUP
//rocq:requires slabEntryFits(section, count, reference) claim=P-SLAB-LOOKUP
//rocq:nopanic claim=P-SLAB-LOOKUP
//rocq:ensures cap(result) == len(result) claim=P-SLAB-LOOKUP
//rocq:ensures reference == 0 ==> len(result) == 0 claim=P-SLAB-LOOKUP
//rocq:proof rocq/proofs/wire/stringBytesUnchecked.v#stringBytesUnchecked_contract
func stringBytesUnchecked(section []byte, count, reference uint32) []byte {
	if reference == 0 {
		return nil
	}
	offsetsEnd := (uint64(count) + 1) * slabEntrySize
	pair := binary.LittleEndian.Uint64(section[uint64(reference-1)*slabEntrySize:])
	end := offsetsEnd + (pair >> uint32Shift)
	return section[offsetsEnd+(pair&low32Mask) : end : end]
}

// verifyBlobSlabEntries checks strictly increasing offsets and exact coverage of data.
//
// Bounds errors take precedence over ErrLimitExceeded for the same entry.
//
// Takes offsets ([]byte) which contains the little-endian end offset of each entry.
// Takes data ([]byte) which contains the concatenated entry bytes.
// Takes maxEntryBytes (uint64) which limits the byte length of each entry.
//
// Returns error which reports a reversed, empty, out-of-range or oversized entry or
// trailing bytes.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-BLOB
//rocq:borrows offsets claim=P-SLAB-BLOB
//rocq:borrows data claim=P-SLAB-BLOB
//rocq:terminates claim=P-SLAB-BLOB
//rocq:cost meter(blob_slab_entry) <= len(offsets) / 4 + 1 claim=P-SLAB-BLOB
//rocq:ensures len(offsets) < slabEntrySize && len(data) != 0 ==> result != nil claim=P-SLAB-BLOB
//rocq:ensures len(offsets) < slabEntrySize && len(data) == 0 ==> result == nil claim=P-SLAB-BLOB
func verifyBlobSlabEntries(offsets []byte, data []byte, maxEntryBytes uint64) error {
	return verifyBlobSlabTail(offsets, uint64(len(data)), maxEntryBytes, 0)
}

// verifyBlobSlabBlocks verifies groups of offsets and reports failures in entry order.
//
// Takes section ([]byte) which holds the offset table and payload.
// Takes count (uint32) which counts the blob offsets.
// Takes maxEntryBytes (uint64) which limits each blob's length.
//
// Returns error which reports the first offset, size or coverage violation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-BLOB
//rocq:borrows section claim=P-SLAB-BLOB
//rocq:terminates claim=P-SLAB-BLOB
//rocq:cost meter(blob_slab_block) <= count / 4 claim=P-SLAB-BLOB
//rocq:cost meter(blob_slab_entry) <= uint64(count) + 1 claim=P-SLAB-BLOB
func verifyBlobSlabBlocks(section []byte, count uint32, maxEntryBytes uint64) error {
	offsets, data, err := splitSlab(section, count)
	if err != nil {
		return err
	}
	var previousOffset uint32
	dataLength := uint64(len(data))
	if count >= minVectorBlobEntries && dataLength <= low32Mask {
		table := section[:min(uint64(len(section)), (uint64(count)+1)*slabEntrySize)]
		if validBlobOffsets(table, uint32(dataLength), uint32(min(maxEntryBytes, low32Mask))) {
			return nil
		}
	}
	//rocq:decreases len(offsets)
	for len(offsets) >= int(blobOffsetBlockSize) {
		//rocq:meter name=blob_slab_block
		a := binary.LittleEndian.Uint32(offsets[:slabEntrySize])
		b := binary.LittleEndian.Uint32(offsets[slabEntrySize : 2*slabEntrySize])
		c := binary.LittleEndian.Uint32(offsets[2*slabEntrySize:])
		d := binary.LittleEndian.Uint32(offsets[blobOffsetBlockSize-slabEntrySize:])
		if a <= previousOffset || b <= a || c <= b || d <= c || uint64(d) > dataLength ||
			uint64(max(a-previousOffset, b-a, c-b, d-c)) > maxEntryBytes {
			break
		}
		previousOffset = d
		offsets = offsets[blobOffsetBlockSize:]
	}
	return verifyBlobSlabTail(offsets, dataLength, maxEntryBytes, previousOffset)
}

// verifyBlobSlabTail checks each remaining entry in order.
//
// Takes offsets ([]byte) which contains the remaining little-endian end offsets.
// Takes dataLength (uint64) which gives the total payload length.
// Takes maxEntryBytes (uint64) which limits each blob's length.
// Takes previousOffset (uint32) which gives the end of the verified prefix.
//
// Returns error which reports the first offset, size or coverage violation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-BLOB
//rocq:borrows offsets claim=P-SLAB-BLOB
//rocq:terminates claim=P-SLAB-BLOB
//rocq:cost meter(blob_slab_entry) <= len(offsets) / 4 + 1 claim=P-SLAB-BLOB
func verifyBlobSlabTail(offsets []byte, dataLength, maxEntryBytes uint64, previousOffset uint32) error {
	//rocq:decreases len(offsets)
	for len(offsets) >= int(slabEntrySize) {
		//rocq:meter name=blob_slab_entry
		high := binary.LittleEndian.Uint32(offsets[:slabEntrySize])
		offsets = offsets[slabEntrySize:]
		if high <= previousOffset || uint64(high) > dataLength {
			return ErrBoundsViolation
		}
		if uint64(high-previousOffset) > maxEntryBytes {
			return ErrLimitExceeded
		}
		previousOffset = high
	}
	if uint64(previousOffset) != dataLength {
		return ErrNonCanonical
	}
	return nil
}

// verifyStringSlabEntries checks entry bounds, lengths, rune boundaries and order.
//
// Bounds errors take precedence over ErrLimitExceeded for the same entry.
//
// Takes offsets ([]byte) which contains the little-endian end offset of each entry.
// Takes data ([]byte) which contains the concatenated entry bytes.
// Takes skipUTF8 (bool) which permits entry boundaries within a rune.
// Takes maxEntryBytes (uint64) which limits the byte length of each entry.
//
// Returns error which reports a malformed or oversized entry, a split rune, incorrect
// order or trailing data.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-STRING
//rocq:borrows offsets claim=P-SLAB-STRING
//rocq:borrows data claim=P-SLAB-STRING
//rocq:terminates claim=P-SLAB-STRING
//rocq:cost meter(string_slab_entry) <= len(offsets) / 4 + 1 claim=P-SLAB-STRING
//rocq:ensures len(offsets) < slabEntrySize && len(data) != 0 ==> result != nil claim=P-SLAB-STRING
//rocq:ensures len(offsets) < slabEntrySize && len(data) == 0 ==> result == nil claim=P-SLAB-STRING
//rocq:generator params=offsets,data generateStringEntries
func verifyStringSlabEntries(
	offsets []byte,
	data []byte,
	skipUTF8 bool,
	maxEntryBytes uint64,
) error {
	dataLength := uint64(len(data))
	if len(offsets) < int(slabEntrySize) {
		return checkSlabDataCovered(0, dataLength)
	}
	//rocq:meter name=string_slab_entry
	high := uint64(binary.LittleEndian.Uint32(offsets[:slabEntrySize]))
	offsets = offsets[slabEntrySize:]
	if high == 0 || high > dataLength {
		return ErrBoundsViolation
	}
	if high > maxEntryBytes {
		return ErrLimitExceeded
	}
	previous := data[:high]
	previousFirstByte := previous[0]
	previousOffset := high
	//rocq:decreases len(offsets)
	for len(offsets) >= int(slabEntrySize) {
		//rocq:meter name=string_slab_entry
		high = uint64(binary.LittleEndian.Uint32(offsets[:slabEntrySize]))
		offsets = offsets[slabEntrySize:]
		if high <= previousOffset || high > dataLength {
			return ErrBoundsViolation
		}
		if high-previousOffset > maxEntryBytes {
			return ErrLimitExceeded
		}
		current := data[previousOffset:high]
		currentFirstByte := current[0]
		if splitsRune(currentFirstByte, skipUTF8) {
			return ErrInvalidUTF8
		}
		if !stringsStrictlyAscending(previous, current, previousFirstByte, currentFirstByte) {
			return ErrUnsorted
		}
		previous = current
		previousFirstByte = currentFirstByte
		previousOffset = high
	}
	return checkSlabDataCovered(previousOffset, dataLength)
}

// verifyPackedStringSlabEntries checks entries using their first eight bytes for order.
//
// When prefix keys match, the shorter entry sorts first if either has fewer than eight
// bytes. Otherwise the suffixes decide the order. Errors follow the same order as in
// verifyStringSlabEntries.
//
// Takes offsets ([]byte) which holds the entry end offsets.
// Takes data ([]byte) which holds the string bytes.
// Takes skipSplitCheck (bool) which disables the rune boundary check.
// Takes maxEntryBytes (uint64) which limits each entry length.
//
// Returns error which reports a malformed or oversized entry, a split rune, incorrect
// order or trailing data.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-STRING
//rocq:borrows offsets claim=P-SLAB-STRING
//rocq:borrows data claim=P-SLAB-STRING
//rocq:terminates claim=P-SLAB-STRING
//rocq:cost meter(string_slab_entry) <= len(offsets) / 4 + 1 claim=P-SLAB-STRING
func verifyPackedStringSlabEntries(
	offsets, data []byte,
	skipSplitCheck bool,
	maxEntryBytes uint64,
) error {
	return verifyPackedStringSlab32(offsets, data, skipSplitCheck, maxEntryBytes)
}

// verifyPackedStringSlab32 checks 32-bit string slab entries with packed prefix keys.
//
// Takes offsets ([]byte) which holds each little-endian 32-bit end offset.
// Takes data ([]byte) which holds the slab's string bytes.
// Takes skipSplitCheck (bool) which disables the rune boundary check.
// Takes maxEntryBytes (uint64) which limits each entry length.
//
// Returns error which reports a malformed or oversized entry, a split rune, incorrect
// order or trailing data.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-STRING
//rocq:borrows offsets claim=P-SLAB-STRING
//rocq:borrows data claim=P-SLAB-STRING
func verifyPackedStringSlab32(
	offsets, data []byte,
	skipSplitCheck bool,
	maxEntryBytes uint64,
) error {
	dataLength := uint64(len(data))
	if len(offsets) < int(slabEntrySize) {
		return checkSlabDataCovered(0, dataLength)
	}
	state, err := initPackedSlabFirst(uint64(binary.LittleEndian.Uint32(offsets)), data, dataLength, maxEntryBytes)
	if err != nil {
		return err
	}
	remaining := offsets[slabEntrySize:]
	if dataLength < stringSlabKeyBytes {
		return verifyPackedStringSlabTail(remaining, data, false, skipSplitCheck, maxEntryBytes, state)
	}
	return verifyPackedStringSlab32Loop(remaining, data, skipSplitCheck, maxEntryBytes, state)
}

// verifyPackedStringSlab16 checks 16-bit string slab entries with packed prefix keys.
//
// Takes offsets ([]byte) which holds each little-endian 16-bit end offset.
// Takes data ([]byte) which holds the slab's string bytes.
// Takes skipSplitCheck (bool) which disables the rune boundary check.
// Takes maxEntryBytes (uint64) which limits each entry length.
// Takes offsetsChecked (bool) which reports whether SIMD already verified all offsets.
//
// Returns error which reports a malformed or oversized entry, a split rune, incorrect
// order or trailing data.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-STRING
//rocq:borrows offsets claim=P-SLAB-STRING
//rocq:borrows data claim=P-SLAB-STRING
//rocq:generator params=offsets,data,maxEntryBytes,offsetsChecked generatePackedOffsets16
func verifyPackedStringSlab16(
	offsets, data []byte,
	skipSplitCheck bool,
	maxEntryBytes uint64,
	offsetsChecked bool,
) error {
	dataLength := uint64(len(data))
	if len(offsets) < int(slabEntrySize16) {
		return checkSlabDataCovered(0, dataLength)
	}
	state, err := initPackedSlabFirst(uint64(binary.LittleEndian.Uint16(offsets)), data, dataLength, maxEntryBytes)
	if err != nil {
		return err
	}
	remaining := offsets[slabEntrySize16:]
	if dataLength < stringSlabKeyBytes {
		return verifyPackedStringSlabTail(remaining, data, true, skipSplitCheck, maxEntryBytes, state)
	}
	if offsetsChecked && skipSplitCheck {
		return verifyPackedStringSlab16CheckedASCII(remaining, data, state)
	}
	return verifyPackedStringSlab16Loop(remaining, data, skipSplitCheck, maxEntryBytes, state)
}

// verifyPackedStringSlab32Loop checks 32-bit string entries with separate ASCII and UTF-8
// loops.
//
// Takes remaining ([]byte) which holds entry end offsets after the first entry.
// Takes data ([]byte) which holds at least eight bytes of slab payload.
// Takes skipSplitCheck (bool) which disables the rune boundary check.
// Takes maxEntryBytes (uint64) which limits each entry length.
// Takes state (packedSlabState) which holds the validated first entry.
//
// Returns error which reports bounds, limit, UTF-8, ordering or trailing-byte violations.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-STRING
//rocq:requires len(data) >= stringSlabKeyBytes claim=P-SLAB-STRING
//rocq:requires state.start <= state.end && state.end <= uint64(len(data)) claim=P-SLAB-STRING
//rocq:generator params=remaining,data,state generatePackedLoop32
func verifyPackedStringSlab32Loop(
	remaining, data []byte,
	skipSplitCheck bool,
	maxEntryBytes uint64,
	state packedSlabState,
) error {
	dataLength := uint64(len(data))
	safeKeyLimit := dataLength - stringSlabKeyBytes
	previousStart, previousEnd, previousKey := state.start, state.end, state.key
	if skipSplitCheck {
		for len(remaining) >= int(slabEntrySize) && previousEnd <= safeKeyLimit {
			end := uint64(binary.LittleEndian.Uint32(remaining))
			key, status := packedASCIIKey(data, previousEnd, end, dataLength, maxEntryBytes)
			if status != packedEntryOK || !packedKeysOrdered(data, previousStart, previousEnd, end, previousKey, key) {
				return packedEntryError(status)
			}
			previousStart, previousEnd, previousKey = previousEnd, end, key
			remaining = remaining[slabEntrySize:]
		}
		return verifyPackedStringSlabTail(remaining, data, false, true, maxEntryBytes, packedSlabState{start: previousStart, end: previousEnd, key: previousKey})
	}
	for len(remaining) >= int(slabEntrySize) && previousEnd <= safeKeyLimit {
		end := uint64(binary.LittleEndian.Uint32(remaining))
		key, status := packedUTF8Key(data, previousEnd, end, dataLength, maxEntryBytes)
		if status != packedEntryOK || !packedKeysOrdered(data, previousStart, previousEnd, end, previousKey, key) {
			return packedEntryError(status)
		}
		previousStart, previousEnd, previousKey = previousEnd, end, key
		remaining = remaining[slabEntrySize:]
	}
	return verifyPackedStringSlabTail(remaining, data, false, false, maxEntryBytes, packedSlabState{start: previousStart, end: previousEnd, key: previousKey})
}

// verifyPackedStringSlab16CheckedASCII checks string order without testing rune
// boundaries.
//
// Takes remaining ([]byte) which holds pre-checked 16-bit end offsets after the first.
// Takes data ([]byte) which holds at least eight bytes of slab payload.
// Takes state (packedSlabState) which holds the validated first entry.
//
// Returns error which reports ErrUnsorted if any adjacent entries are out of order.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-STRING
//rocq:requires len(data) >= stringSlabKeyBytes claim=P-SLAB-STRING
//rocq:requires state.start <= state.end && state.end <= uint64(len(data)) claim=P-SLAB-STRING
//rocq:requires len(remaining)%2 == 0 claim=P-SLAB-STRING
//rocq:requires len(remaining) < 2 || state.end < uint64(remaining[0])+256*uint64(remaining[1]) claim=P-SLAB-STRING
//rocq:requires forall i in [0,len(remaining)/2): slabEndsWithin16(remaining,2*i,len(data)) && (i == 0 || slabOrdered16(remaining,2*i)) claim=P-SLAB-STRING
//rocq:generator params=remaining,data,state generateCheckedSlab
func verifyPackedStringSlab16CheckedASCII(
	remaining, data []byte,
	state packedSlabState,
) error {
	safeKeyLimit := uint64(len(data)) - stringSlabKeyBytes
	previousStart, previousEnd, previousKey := state.start, state.end, state.key
	for len(remaining) >= int(slabEntrySize16) && previousEnd <= safeKeyLimit {
		end := uint64(binary.LittleEndian.Uint16(remaining))
		key := binary.BigEndian.Uint64(data[previousEnd:]) &
			stringSlabPrefixMasks[min(end-previousEnd, stringSlabKeyBytes)]
		if !packedKeysOrdered(data, previousStart, previousEnd, end, previousKey, key) {
			return ErrUnsorted
		}
		previousStart, previousEnd, previousKey = previousEnd, end, key
		remaining = remaining[slabEntrySize16:]
	}
	return verifyPackedStringSlabTail(remaining, data, true, true, maxOffsets16Bytes, packedSlabState{start: previousStart, end: previousEnd, key: previousKey})
}

// verifyPackedStringSlab16Loop checks 16-bit string entries with separate ASCII and UTF-8
// loops.
//
// Takes remaining ([]byte) which holds entry end offsets after the first entry.
// Takes data ([]byte) which holds at least eight bytes of slab payload.
// Takes skipSplitCheck (bool) which disables the rune boundary check.
// Takes maxEntryBytes (uint64) which limits each entry length.
// Takes state (packedSlabState) which holds the validated first entry.
//
// Returns error which reports bounds, limit, UTF-8, ordering or trailing-byte violations.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-STRING
//rocq:requires len(data) >= stringSlabKeyBytes claim=P-SLAB-STRING
//rocq:requires state.start <= state.end && state.end <= uint64(len(data)) claim=P-SLAB-STRING
//rocq:generator params=remaining,data,state generatePackedLoop16
func verifyPackedStringSlab16Loop(
	remaining, data []byte,
	skipSplitCheck bool,
	maxEntryBytes uint64,
	state packedSlabState,
) error {
	dataLength := uint64(len(data))
	safeKeyLimit := dataLength - stringSlabKeyBytes
	if !skipSplitCheck {
		for len(remaining) >= int(slabEntrySize16) && state.end <= safeKeyLimit {
			end := uint64(binary.LittleEndian.Uint16(remaining))
			key, status := packedUTF8Key(data, state.end, end, dataLength, maxEntryBytes)
			if status != packedEntryOK || !packedKeysOrdered(data, state.start, state.end, end, state.key, key) {
				return packedEntryError(status)
			}
			state = packedSlabState{start: state.end, end: end, key: key}
			remaining = remaining[slabEntrySize16:]
		}
		return verifyPackedStringSlabTail(remaining, data, true, false, maxEntryBytes, state)
	}
	for len(remaining) >= int(slabEntrySize16) && state.end <= safeKeyLimit {
		end := uint64(binary.LittleEndian.Uint16(remaining))
		key, status := packedASCIIKey(data, state.end, end, dataLength, maxEntryBytes)
		if status != packedEntryOK || !packedKeysOrdered(data, state.start, state.end, end, state.key, key) {
			return packedEntryError(status)
		}
		state = packedSlabState{start: state.end, end: end, key: key}
		remaining = remaining[slabEntrySize16:]
	}
	return verifyPackedStringSlabTail(remaining, data, true, true, maxEntryBytes, state)
}

// packedASCIIKey checks bounds and length and reads the eight-byte prefix key.
//
// Takes data ([]byte) which holds at least previousEnd+8 payload bytes.
// Takes previousEnd (uint64) which gives the current entry's start offset.
// Takes end (uint64) which gives the current entry's end offset.
// Takes dataLength (uint64) which gives len(data).
// Takes maxEntryBytes (uint64) which limits each entry length.
//
// Returns uint64 which holds the masked eight-byte prefix key on success.
// Returns uint8 which is packedEntryOK on success or an error code otherwise.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func packedASCIIKey(data []byte, previousEnd, end, dataLength, maxEntryBytes uint64) (uint64, uint8) {
	length := end - previousEnd
	if length-1 >= dataLength-previousEnd {
		return 0, packedEntryBounds
	}
	if length > maxEntryBytes {
		return 0, packedEntryLimit
	}
	return binary.BigEndian.Uint64(data[previousEnd:]) &
		stringSlabPrefixMasks[min(length, stringSlabKeyBytes)], packedEntryOK
}

// packedUTF8Key checks bounds, length and rune start and reads the prefix key.
//
// Takes data ([]byte) which holds at least previousEnd+8 payload bytes.
// Takes previousEnd (uint64) which gives the current entry's start offset.
// Takes end (uint64) which gives the current entry's end offset.
// Takes dataLength (uint64) which gives len(data).
// Takes maxEntryBytes (uint64) which limits each entry length.
//
// Returns uint64 which holds the masked eight-byte prefix key on success.
// Returns uint8 which is packedEntryOK on success or an error code otherwise.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func packedUTF8Key(data []byte, previousEnd, end, dataLength, maxEntryBytes uint64) (uint64, uint8) {
	length := end - previousEnd
	if length-1 >= dataLength-previousEnd {
		return 0, packedEntryBounds
	}
	if length > maxEntryBytes {
		return 0, packedEntryLimit
	}
	if data[previousEnd]&utf8ContinuationMask == utf8ContinuationTag {
		return 0, packedEntryUTF8
	}
	return binary.BigEndian.Uint64(data[previousEnd:]) &
		stringSlabPrefixMasks[min(length, stringSlabKeyBytes)], packedEntryOK
}

// packedEntryError maps an entry validation status code to its sentinel error.
//
// Takes status (uint8) which holds a non-zero status code.
//
// Returns error which is the matching sentinel error.
//
//go:noinline
func packedEntryError(status uint8) error {
	switch status {
	case packedEntryBounds:
		return ErrBoundsViolation
	case packedEntryLimit:
		return ErrLimitExceeded
	case packedEntryUTF8:
		return ErrInvalidUTF8
	default:
		return ErrUnsorted
	}
}

// slabOffsetStep returns the byte width of one slab offset entry.
//
// Takes offsets16 (bool) which selects 16-bit offsets if true or 32-bit offsets if false.
//
// Returns int which is two for 16-bit offsets and four for 32-bit offsets.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func slabOffsetStep(offsets16 bool) int {
	if offsets16 {
		return int(slabEntrySize16)
	}
	return int(slabEntrySize)
}

// packedKeysOrdered checks whether adjacent entries are in strict byte order.
//
// Takes data ([]byte) which holds the slab's string bytes.
// Takes previousStart (uint64) which gives the start of the previous entry.
// Takes previousEnd (uint64) which gives the boundary between the adjacent entries.
// Takes currentEnd (uint64) which gives the end of the current entry.
// Takes previousKey (uint64) which holds the previous entry's eight-byte prefix key.
// Takes currentKey (uint64) which holds the current entry's eight-byte prefix key.
//
// Returns bool which reports whether the previous entry sorts before the next.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires previousStart <= previousEnd && previousEnd <= currentEnd && currentEnd <= uint64(len(data)) claim=P-SLAB-STRING
//rocq:nopanic claim=P-SLAB-STRING
//rocq:ensures previousKey < currentKey ==> result claim=P-SLAB-STRING
//rocq:ensures previousKey > currentKey ==> !result claim=P-SLAB-STRING
func packedKeysOrdered(
	data []byte,
	previousStart, previousEnd, currentEnd uint64,
	previousKey, currentKey uint64,
) bool {
	return previousKey < currentKey ||
		(previousKey == currentKey && packedEqualKeyAscending(data, previousStart, previousEnd, currentEnd))
}

// packedEqualKeyAscending checks whether adjacent entries with equal eight-byte prefixes
// are in strictly ascending byte order.
//
// Takes data ([]byte) which holds the slab's string bytes.
// Takes previousStart (uint64) which gives the start of the previous entry.
// Takes previousEnd (uint64) which gives the boundary between the adjacent entries.
// Takes currentEnd (uint64) which gives the end of the current entry.
//
// Returns bool which reports whether the previous entry sorts before the next.
//
//go:noinline
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows data claim=P-SLAB-STRING
//rocq:requires previousStart <= previousEnd && previousEnd <= currentEnd && currentEnd <= uint64(len(data)) claim=P-SLAB-STRING
//rocq:nopanic claim=P-SLAB-STRING
//rocq:ensures previousEnd-previousStart <= 8 || currentEnd-previousEnd <= 8 ==> result == (previousEnd-previousStart < currentEnd-previousEnd) claim=P-SLAB-STRING
//rocq:ensures previousEnd-previousStart > 8 && currentEnd-previousEnd > 8 && old(data[previousStart+8]) < old(data[previousEnd+8]) ==> result claim=P-SLAB-STRING
//rocq:ensures previousEnd-previousStart > 8 && currentEnd-previousEnd > 8 && old(data[previousStart+8]) > old(data[previousEnd+8]) ==> !result claim=P-SLAB-STRING
//rocq:generator params=data,previousStart,previousEnd,currentEnd generateEqualKeyPair
//rocq:proof rocq/proofs/wire/packedEqualKeyAscending.v#packedEqualKeyAscending_contract
func packedEqualKeyAscending(data []byte, previousStart, previousEnd, currentEnd uint64) bool {
	previousLength := previousEnd - previousStart
	currentLength := currentEnd - previousEnd
	if previousLength <= stringSlabKeyBytes || currentLength <= stringSlabKeyBytes {
		return previousLength < currentLength
	}
	previous := data[previousStart+stringSlabKeyBytes : previousEnd]
	current := data[previousEnd+stringSlabKeyBytes : currentEnd]
	if previous[0] != current[0] {
		return previous[0] < current[0]
	}
	return bytes.Compare(previous, current) < 0
}

// initPackedSlabFirst checks the first entry and computes its prefix key.
//
// Takes firstEnd (uint64) which gives the end offset of the first entry.
// Takes data ([]byte) which holds the slab's string bytes.
// Takes dataLength (uint64) which gives the byte length of data.
// Takes maxEntryBytes (uint64) which limits the first entry length.
//
// Returns packedSlabState which describes the validated first entry.
// Returns error which reports ErrBoundsViolation or ErrLimitExceeded.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires dataLength == len(data) claim=P-SLAB-STRING
func initPackedSlabFirst(
	firstEnd uint64,
	data []byte,
	dataLength, maxEntryBytes uint64,
) (packedSlabState, error) {
	if firstEnd == 0 || firstEnd > dataLength {
		return packedSlabState{}, ErrBoundsViolation
	}
	if firstEnd > maxEntryBytes {
		return packedSlabState{}, ErrLimitExceeded
	}
	return packedSlabState{
		start: 0,
		end:   firstEnd,
		key:   packedFirstKey(data, firstEnd, dataLength),
	}, nil
}

// packedFirstKey reads the big-endian prefix key of the first slab entry.
//
// Takes data ([]byte) which holds the slab's string bytes.
// Takes end (uint64) which gives the end offset of the first entry.
// Takes dataLength (uint64) which gives the byte length of data.
//
// Returns uint64 which holds up to eight left-aligned entry bytes.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires end <= dataLength && dataLength == len(data) claim=P-SLAB-STRING
func packedFirstKey(data []byte, end, dataLength uint64) uint64 {
	if dataLength >= stringSlabKeyBytes {
		return binary.BigEndian.Uint64(data) & stringSlabPrefixMasks[min(end, stringSlabKeyBytes)]
	}
	return stringSlabTailKey(data[:end])
}

// verifyPackedStringSlabTail checks entries that start in the last seven bytes.
//
// The offsets count from the start of the whole data slice. If no complete offset
// remains, the final coverage check still rejects unused bytes of any length.
//
// Takes offsets ([]byte) which holds the remaining little-endian end offsets.
// Takes data ([]byte) which holds the slab's string bytes.
// Takes offsets16 (bool) which selects 16-bit offsets if true or 32-bit offsets if false.
// Takes skipSplitCheck (bool) which disables the rune boundary check.
// Takes maxEntryBytes (uint64) which limits each entry length.
// Takes state (packedSlabState) which holds the previous entry's range and prefix key.
//
// Returns error which reports a malformed or oversized entry, a split rune, incorrect
// order or trailing data.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-STRING
//rocq:borrows offsets claim=P-SLAB-STRING
//rocq:borrows data claim=P-SLAB-STRING
//rocq:requires state.start <= state.end && state.end <= uint64(len(data)) claim=P-SLAB-STRING
//rocq:requires uint64(len(data))-state.end < stringSlabKeyBytes || len(offsets) < 2 || (!offsets16 && len(offsets) < 4) claim=P-SLAB-STRING
//rocq:generator params=offsets,data,offsets16,state generateTailSlab
func verifyPackedStringSlabTail(
	offsets, data []byte,
	offsets16, skipSplitCheck bool,
	maxEntryBytes uint64,
	state packedSlabState,
) error {
	dataLength := uint64(len(data))
	step := slabOffsetStep(offsets16)
	for offsetPosition := 0; offsetPosition+step <= len(offsets); offsetPosition += step {
		var end uint64
		if offsets16 {
			end = uint64(binary.LittleEndian.Uint16(offsets[offsetPosition : offsetPosition+step]))
		} else {
			end = uint64(binary.LittleEndian.Uint32(offsets[offsetPosition : offsetPosition+step]))
		}
		length := end - state.end
		if length-1 >= dataLength-state.end {
			return ErrBoundsViolation
		}
		if length > maxEntryBytes {
			return ErrLimitExceeded
		}
		if splitsRune(data[state.end], skipSplitCheck) {
			return ErrInvalidUTF8
		}
		key := stringSlabTailKey(data[state.end:end])
		if !packedKeysOrdered(data, state.start, state.end, end, state.key, key) {
			return ErrUnsorted
		}
		state = packedSlabState{start: state.end, end: end, key: key}
	}
	return checkSlabDataCovered(state.end, dataLength)
}

// stringSlabTailKey pads an entry near the end of the slab to an eight-byte key.
//
// Takes tail ([]byte) which holds no more than eight entry bytes.
//
// Returns uint64 which holds the left-aligned entry bytes in big-endian order.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires len(tail) <= stringSlabKeyBytes claim=P-SLAB-STRING
func stringSlabTailKey(tail []byte) uint64 {
	var key uint64
	for index, value := range tail {
		key |= uint64(value) << ((stringSlabKeyBytes - 1 - uint(index)) * bitsPerByte)
	}
	return key
}

// splitsRune reports whether an entry that starts with firstByte begins inside a rune.
//
// Takes firstByte (byte) which is the first byte of a slab entry.
// Takes skipUTF8 (bool) which disables the check.
//
// Returns bool which is true when the check is enabled and firstByte is a UTF-8
// continuation byte.
//
//rocq:inline callers=verifyStringSlabEntries claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SLAB-STRING
//rocq:ensures result == (!skipUTF8 && (firstByte & 0xC0) == 0x80) claim=P-SLAB-STRING
//rocq:proof rocq/proofs/wire/splitsRune.v#splitsRune_contract
func splitsRune(firstByte byte, skipUTF8 bool) bool {
	return !skipUTF8 && firstByte&utf8ContinuationMask == utf8ContinuationTag
}

// checkSlabDataCovered checks that the entries end exactly at the end of the data area.
//
// Takes end (uint64) which is the end offset of the last entry, or zero for none.
// Takes dataLength (uint64) which is the length of the data area.
//
// Returns error which is ErrNonCanonical when bytes follow the last entry.
//
//rocq:inline callers=verifyStringSlabEntries claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SLAB-STRING
//rocq:ensures (result == nil) == (end == dataLength) claim=P-SLAB-STRING
//rocq:proof rocq/proofs/wire/checkSlabDataCovered.v#checkSlabDataCovered_contract
func checkSlabDataCovered(end, dataLength uint64) error {
	if end != dataLength {
		return ErrNonCanonical
	}
	return nil
}

// stringsStrictlyAscending compares adjacent strings in byte order.
//
// Takes previous ([]byte) which holds the preceding string.
// Takes current ([]byte) which holds the following string.
// Takes previousFirstByte (byte) which supplies the first byte of previous.
// Takes currentFirstByte (byte) which supplies the first byte of current.
//
// Returns bool which reports whether previous sorts strictly before current.
//
//rocq:inline callers=verifyStringSlabEntries claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:borrows previous claim=P-SLAB-STRING
//rocq:borrows current claim=P-SLAB-STRING
//rocq:requires len(previous) > 0 && len(current) > 0 && previousFirstByte == previous[0] && currentFirstByte == current[0] claim=P-SLAB-STRING
//rocq:nopanic claim=P-SLAB-STRING
//rocq:ensures previousFirstByte != currentFirstByte ==> result == (previousFirstByte < currentFirstByte) claim=P-SLAB-STRING
//rocq:ensures previous == current ==> !result claim=P-SLAB-STRING
//rocq:proof rocq/proofs/wire/stringsStrictlyAscending.v#stringsStrictlyAscending_contract
func stringsStrictlyAscending(previous, current []byte, previousFirstByte, currentFirstByte byte) bool {
	if currentFirstByte != previousFirstByte {
		return currentFirstByte > previousFirstByte
	}
	return bytes.Compare(previous, current) < 0
}

// splitSlab checks the table size and leading zero before borrowing offsets and data.
//
// Takes section ([]byte) which contains the offsets and entry data.
// Takes count (uint32) which gives the declared entry count.
//
// Returns offsets ([]byte) which holds the end offset of each entry, without the leading
// zero.
// Returns data ([]byte) which holds the entry data.
// Returns err (error) which is ErrBoundsViolation when the offset table does not fit and
// ErrNonCanonical when the first offset is not zero.
//
//rocq:inline callers=verifyStringSlabSection,verifyBlobSlabSection claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-STRING
//rocq:borrows section claim=P-SLAB-STRING
//rocq:nopanic claim=P-SLAB-STRING
//rocq:ensures len(section) < (count + 1) * slabEntrySize ==> result.2 != nil claim=P-SLAB-STRING
//rocq:ensures result.2 == nil ==> uint64(len(result.0)) == uint64(count) * slabEntrySize claim=P-SLAB-STRING
//rocq:ensures result.2 == nil ==> uint64(len(result.0)) + uint64(len(result.1)) + slabEntrySize == uint64(len(section)) claim=P-SLAB-STRING
//rocq:proof rocq/proofs/wire/splitSlab.v#splitSlab_contract
func splitSlab(section []byte, count uint32) (offsets, data []byte, err error) {
	offsetsEnd := (uint64(count) + 1) * slabEntrySize
	if uint64(len(section)) < offsetsEnd {
		return nil, nil, ErrBoundsViolation
	}
	if binary.LittleEndian.Uint32(section[:slabEntrySize]) != 0 {
		return nil, nil, ErrNonCanonical
	}
	return section[slabEntrySize:offsetsEnd], section[offsetsEnd:], nil
}

// splitSlab16 checks the table size, initial offset and 16-bit payload limit.
//
// Takes section ([]byte) which contains the offsets and data.
// Takes count (uint32) which gives the declared number of entries.
//
// Returns offsets ([]byte) which borrows the end offsets without the leading zero.
// Returns data ([]byte) which borrows the payload.
// Returns err (error) which is ErrBoundsViolation for a short table or data longer than
// 65,535 bytes, or ErrNonCanonical for a nonzero initial offset.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-STRING
//rocq:borrows section claim=P-SLAB-STRING
//rocq:nopanic claim=P-SLAB-STRING
//rocq:ensures len(section) < (count + 1) * slabEntrySize16 ==> result.2 != nil claim=P-SLAB-STRING
//rocq:ensures result.2 == nil ==> uint64(len(result.0)) == uint64(count) * slabEntrySize16 && uint64(len(result.1)) <= maxOffsets16Bytes claim=P-SLAB-STRING
//rocq:proof rocq/proofs/wire/splitSlab16.v#splitSlab16_contract
func splitSlab16(section []byte, count uint32) (offsets, data []byte, err error) {
	offsetsEnd := (uint64(count) + 1) * slabEntrySize16
	if uint64(len(section)) < offsetsEnd {
		return nil, nil, ErrBoundsViolation
	}
	if binary.LittleEndian.Uint16(section[:slabEntrySize16]) != 0 {
		return nil, nil, ErrNonCanonical
	}
	data = section[offsetsEnd:]
	if uint64(len(data)) > maxOffsets16Bytes {
		return nil, nil, ErrBoundsViolation
	}
	return section[slabEntrySize16:offsetsEnd], data, nil
}

// verifyBlobSlabSection16 checks a blob slab with 16-bit offsets.
//
// Takes section ([]byte) which contains the offsets and data.
// Takes count (uint32) which gives the declared number of entries.
// Takes maxEntryBytes (uint64) which limits each blob's length.
//
// Returns error which reports the first offset, size or coverage violation.
func verifyBlobSlabSection16(section []byte, count uint32, maxEntryBytes uint64) error {
	offsets, data, err := splitSlab16(section, count)
	if err != nil {
		return err
	}
	dataLength := uint64(len(data))
	if count >= minVectorBlobEntries16 {
		table := section[:min(uint64(len(section)), (uint64(count)+1)*slabEntrySize16)]
		if validBlobOffsets16(table, uint16(min(dataLength, maxOffsets16Bytes)), uint16(min(maxEntryBytes, maxOffsets16Bytes))) {
			return nil
		}
	}
	var previousOffset uint16
	for len(offsets) >= int(slabEntrySize16) {
		high := binary.LittleEndian.Uint16(offsets)
		offsets = offsets[slabEntrySize16:]
		if high <= previousOffset || uint64(high) > dataLength {
			return ErrBoundsViolation
		}
		if uint64(high-previousOffset) > maxEntryBytes {
			return ErrLimitExceeded
		}
		previousOffset = high
	}
	if uint64(previousOffset) != dataLength {
		return ErrNonCanonical
	}
	return nil
}

// verifyStringSlabSection16 checks a string slab with 16-bit offsets.
//
// Takes section ([]byte) which contains the offsets and data.
// Takes count (uint32) which gives the declared number of entries.
// Takes skipUTF8 (bool) which disables UTF-8 and rune boundary checks.
// Takes maxEntryBytes (uint64) which limits each string's length.
//
// Returns error which reports invalid offsets, an oversized entry, invalid UTF-8 or
// strings outside strict byte order.
func verifyStringSlabSection16(section []byte, count uint32, skipUTF8 bool, maxEntryBytes uint64) error {
	offsets, data, err := splitSlab16(section, count)
	if err != nil {
		return err
	}
	skipSplitCheck := skipUTF8
	if !skipUTF8 {
		valid, allASCII := validateUTF8(data)
		if !valid {
			return ErrInvalidUTF8
		}
		skipSplitCheck = allASCII
	}
	offsetsChecked := false
	if skipSplitCheck && count >= minVectorBlobEntries16 {
		table := section[:min(uint64(len(section)), (uint64(count)+1)*slabEntrySize16)]
		offsetsChecked = validBlobOffsets16(table, uint16(min(uint64(len(data)), maxOffsets16Bytes)), uint16(min(maxEntryBytes, maxOffsets16Bytes)))
	}
	return verifyPackedStringSlab16(offsets, data, skipSplitCheck, maxEntryBytes, offsetsChecked)
}
