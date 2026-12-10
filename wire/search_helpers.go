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

package wire

import (
	"bytes"
	"encoding/binary"
)

// StringKeyIndex locates a sorted record slice and the string slab holding its keys.
//
// Set RefVector when the slice is stored as a fixed vector of one-based record references
// into Section; leave RefVector zero for direct record table slices.
type StringKeyIndex struct {
	// Buffer borrows the verified wire frame.
	Buffer []byte

	// StringOffsets borrows the string slab's offset table bytes.
	StringOffsets []byte

	// StringData borrows the string slab's concatenated UTF-8 payload bytes.
	StringData []byte

	// Section locates the record table holding the key field.
	Section SectionMeta

	// RefVector optionally locates a fixed vector of 4-byte record references.
	RefVector SectionMeta

	// Start gives the zero-based index of the first element in the slice.
	Start uint32

	// Count gives the slice length.
	//
	// Verified counts fit in int. On 32-bit systems, a larger count than math.MaxInt32 makes
	// exact searches fail and lower bounds return zero.
	Count uint32

	// KeyOffset gives the byte offset of the 4-byte string reference inside each record.
	KeyOffset uint32

	// StringCount gives the number of entries in the string slab.
	StringCount uint32

	// Offsets16 reports whether StringOffsets stores 16-bit entries.
	Offsets16 bool
}

// LowerBoundStringKey returns the first slice index whose string key is at least key.
//
// Takes index (StringKeyIndex) which locates the sorted slice and string slab.
// Takes key (string) which supplies the search key or prefix.
//
// Returns int which is in [0, index.Count].
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:terminates claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result >= 0 claim=P-CODEGEN-VIEWSHARE
//rocq:ensures index.Count <= MaxWireBytesV1 ==> result <= int(index.Count) claim=P-CODEGEN-VIEWSHARE
//rocq:proof rocq/proofs/wire/LowerBoundStringKey.v#LowerBoundStringKey_contract
func LowerBoundStringKey(index StringKeyIndex, key string) int {
	low, high := 0, int(index.Count)
	//rocq:decreases high - low
	for low < high {
		middle := low + (high-low)/2
		if CompareBytesString(stringKeyBytesAt(index, middle), key) < 0 {
			low = middle + 1
		} else {
			high = middle
		}
	}
	return low
}

// FindStringKey searches a sorted record slice for an exact string key match.
//
// Takes index (StringKeyIndex) which locates the sorted slice and string slab.
// Takes key (string) which supplies the key to match.
//
// Returns int which gives the matched slice index or zero when absent.
// Returns bool which reports whether an exact match was found.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:terminates claim=P-CODEGEN-VIEWSHARE
//rocq:ensures !result.1 ==> result.0 == 0 claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result.1 ==> result.0 >= 0 && result.0 < int(index.Count) claim=P-CODEGEN-VIEWSHARE
//rocq:proof rocq/proofs/wire/FindStringKey.v#FindStringKey_contract
func FindStringKey(index StringKeyIndex, key string) (int, bool) {
	low, high := 0, int(index.Count)
	//rocq:decreases high - low
	for low < high {
		middle := low + (high-low)/2
		order := CompareBytesString(stringKeyBytesAt(index, middle), key)
		if order == 0 {
			return middle, true
		}
		if order < 0 {
			low = middle + 1
		} else {
			high = middle
		}
	}
	return 0, false
}

// LowerBoundStringKeyBytes returns the first slice index whose string key is at least
// key.
//
// Takes index (StringKeyIndex) which locates the sorted slice and string slab.
// Takes key ([]byte) which supplies the search key or prefix bytes.
//
// Returns int which is in [0, index.Count].
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows key claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:terminates claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result >= 0 claim=P-CODEGEN-VIEWSHARE
//rocq:ensures index.Count <= MaxWireBytesV1 ==> result <= int(index.Count) claim=P-CODEGEN-VIEWSHARE
//rocq:proof rocq/proofs/wire/LowerBoundStringKeyBytes.v#LowerBoundStringKeyBytes_contract
//rocq:theorem rocq/proofs/wire/LowerBoundStringKeyBytesSorted.v#LowerBoundStringKeyBytes_sorted claim=P-CODEGEN-VIEWSHARE
func LowerBoundStringKeyBytes(index StringKeyIndex, key []byte) int {
	low, high := 0, int(index.Count)
	//rocq:decreases high - low
	for low < high {
		middle := low + (high-low)/2
		if bytes.Compare(stringKeyBytesAt(index, middle), key) < 0 {
			low = middle + 1
		} else {
			high = middle
		}
	}
	return low
}

// FindStringKeyBytes searches a sorted record slice for an exact byte-slice key match.
//
// Takes index (StringKeyIndex) which locates the sorted slice and string slab.
// Takes key ([]byte) which supplies the key bytes to match.
//
// Returns int which gives the matched slice index or zero when absent.
// Returns bool which reports whether an exact match was found.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows key claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:terminates claim=P-CODEGEN-VIEWSHARE
//rocq:ensures !result.1 ==> result.0 == 0 claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result.1 ==> result.0 >= 0 && result.0 < int(index.Count) claim=P-CODEGEN-VIEWSHARE
//rocq:proof rocq/proofs/wire/FindStringKeyBytes.v#FindStringKeyBytes_contract
//rocq:theorem rocq/proofs/wire/FindStringKeyBytesSorted.v#FindStringKeyBytes_sorted claim=P-CODEGEN-VIEWSHARE
func FindStringKeyBytes(index StringKeyIndex, key []byte) (int, bool) {
	low, high := 0, int(index.Count)
	//rocq:decreases high - low
	for low < high {
		middle := low + (high-low)/2
		order := bytes.Compare(stringKeyBytesAt(index, middle), key)
		if order == 0 {
			return middle, true
		}
		if order < 0 {
			low = middle + 1
		} else {
			high = middle
		}
	}
	return 0, false
}

// stringKeyBytesAt borrows the UTF-8 key bytes for element position within index.
//
// Takes index (StringKeyIndex) which locates the sorted slice and string slab.
// Takes position (int) which selects the zero-based element inside the slice.
//
// Returns []byte which borrows the entry's key bytes or is nil for empty or missing keys.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:borrows result from=index claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures cap(result) == len(result) claim=P-CODEGEN-VIEWSHARE
//rocq:proof rocq/proofs/wire/stringKeyBytesAt.v#stringKeyBytesAt_contract
func stringKeyBytesAt(index StringKeyIndex, position int) []byte {
	if position < 0 || uint64(position) >= uint64(index.Count) || uint64(index.KeyOffset)+verifyRefWidth > uint64(index.Section.Stride) {
		return nil
	}
	positionU64 := uint64(position)
	var recordRow uint64
	if index.RefVector.Present {
		refOffset := uint64(index.RefVector.Offset) + (uint64(index.Start)+positionU64)*verifyRefWidth
		if refOffset+verifyRefWidth > uint64(len(index.Buffer)) {
			return nil
		}
		ref := binary.LittleEndian.Uint32(index.Buffer[refOffset : refOffset+verifyRefWidth])
		if ref == 0 {
			return nil
		}
		recordRow = uint64(ref - 1)
	} else {
		recordRow = uint64(index.Start) + positionU64
		if recordRow > low32Mask {
			return nil
		}
	}
	keyOffset := uint64(index.Section.Offset) + recordRow*uint64(index.Section.Stride) + uint64(index.KeyOffset)
	if keyOffset+verifyRefWidth > uint64(len(index.Buffer)) {
		return nil
	}
	reference := binary.LittleEndian.Uint32(index.Buffer[keyOffset : keyOffset+verifyRefWidth])
	return lookupSplitSlabBytes(index.StringOffsets, index.StringData, index.StringCount, reference, index.Offsets16)
}

// lookupSplitSlabBytes borrows one string or blob entry from split offset and data
// slices.
//
// Takes offsets ([]byte) which holds the little-endian offset table.
// Takes data ([]byte) which holds the concatenated entry bytes.
// Takes count (uint32) which gives the number of entries in the slab.
// Takes reference (uint32) which selects a one-based entry or zero for empty.
// Takes offsets16 (bool) which selects 16-bit offsets when true.
//
// Returns []byte which borrows the selected entry without spare capacity, or nil for zero
// or an out-of-range reference.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:borrows offsets claim=P-CODEGEN-VIEWSHARE
//rocq:borrows result from=data claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures cap(result) == len(result) claim=P-CODEGEN-VIEWSHARE
//rocq:ensures reference == 0 || reference > count ==> len(result) == 0 claim=P-CODEGEN-VIEWSHARE
//rocq:proof rocq/proofs/wire/lookupSplitSlabBytes.v#lookupSplitSlabBytes_contract
func lookupSplitSlabBytes(offsets, data []byte, count, reference uint32, offsets16 bool) []byte {
	if reference == 0 || reference > count {
		return nil
	}
	idx := uint64(reference - 1)
	if offsets16 {
		pos := idx * slabEntrySize16
		if pos+verifyRefWidth > uint64(len(offsets)) {
			return nil
		}
		pair := binary.LittleEndian.Uint32(offsets[pos : pos+verifyRefWidth])
		start := uint64(pair & low16Mask)
		end := uint64(pair >> uint16OffsetShift)
		if end < start || end > uint64(len(data)) {
			return nil
		}
		return data[start:end:end]
	}
	pos := idx * slabEntrySize
	if pos+wordSize > uint64(len(offsets)) {
		return nil
	}
	pair := binary.LittleEndian.Uint64(offsets[pos : pos+wordSize])
	start := pair & low32Mask
	end := pair >> uint32Shift
	if end < start || end > uint64(len(data)) {
		return nil
	}
	return data[start:end:end]
}
