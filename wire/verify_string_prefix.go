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
	"encoding/binary"
)

const (
	// verifyRefPairBits shifts a loaded 64-bit pair down to its second 32-bit reference.
	verifyRefPairBits = 32

	// verifyRefPairFields counts the string fields fused into one 64-bit pair load.
	verifyRefPairFields = 2

	// verifyLowerRefMask selects the lower 32-bit reference from a 64-bit pair load.
	verifyLowerRefMask uint64 = 0xffffffff
)

// markVerifiedStringPrefix records string references from a SIMD-verified table prefix.
//
// Takes verified ([]byte) which holds records already checked for bounds and padding.
// Takes offsets ([4]uint32) which holds the string field offsets.
// Takes fieldCount (int) which counts the active string fields (1..4).
// Takes stride (int) which gives one record's byte width.
// Takes stringCount (uint32) which gives the string slab entry count.
// Takes seen ([]uint64) which receives the reference bits.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows verified claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
func markVerifiedStringPrefix(
	verified []byte,
	offsets [verifyMaxStringGroupFields]uint32,
	fieldCount, stride int,
	stringCount uint32,
	seen []uint64,
) {
	if uint64(stringCount) < bitsPerWord {
		markPrefixSingleWord(verified, offsets, fieldCount, stride, stringCount, seen)
		return
	}
	if stringCount < verifySmallStringMax && len(seen) >= verifySmallBitsetWords {
		markPrefixSmallBitset(verified, offsets, fieldCount, stride, (*[verifySmallBitsetWords]uint64)(seen))
		return
	}
	if len(seen) > int(stringCount>>verifyBitsetShift) {
		markPrefixGeneralBitset(verified, offsets, fieldCount, stride, seen)
	}
}

// isAdjacentStringPair reports whether a record has exactly two adjacent 32-bit string
// fields that fit within one 64-bit load inside stride.
//
// Takes offsets ([4]uint32) which holds the string field offsets.
// Takes fieldCount (int) which counts the active string fields.
// Takes stride (int) which gives one record's byte width.
//
// Returns bool which is true when fused 64-bit loads are valid.
//
//rocq:inline claim=P-PERF-INLINE
func isAdjacentStringPair(offsets [verifyMaxStringGroupFields]uint32, fieldCount, stride int) bool {
	return fieldCount == verifyRefPairFields &&
		offsets[1] == offsets[0]+verifyRefWidth &&
		int(offsets[0])+verifySliceFieldWidth <= stride
}

// markPrefixSingleWord marks references for slabs with fewer than 64 entries.
//
// Takes verified ([]byte) which holds the SIMD-verified prefix.
// Takes offsets ([4]uint32) which holds the string field offsets.
// Takes fieldCount (int) which counts the active string fields (1..4).
// Takes stride (int) which gives one record's byte width.
// Takes stringCount (uint32) which gives the string slab entry count.
// Takes seen ([]uint64) which holds at least one bitset word.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows verified claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
func markPrefixSingleWord(
	verified []byte,
	offsets [verifyMaxStringGroupFields]uint32,
	fieldCount, stride int,
	stringCount uint32,
	seen []uint64,
) {
	if len(seen) == 0 {
		return
	}
	want := (uint64(1) << (stringCount + 1)) - verifyRefPairFields
	if isAdjacentStringPair(offsets, fieldCount, stride) {
		seen[0] |= markPrefixSingleWordPair(verified, int(offsets[0]), stride, seen[0], want)
		return
	}
	seenMask := seen[0]
	groupWidth := verifyGroupRecords * stride
	for len(verified) >= groupWidth {
		mask0 := recordSingleWordMask(verified, 0, offsets, fieldCount)
		mask1 := recordSingleWordMask(verified, stride, offsets, fieldCount)
		mask2 := recordSingleWordMask(verified, verifyRefPairFields*stride, offsets, fieldCount)
		mask3 := recordSingleWordMask(verified, verifyThirdItem*stride, offsets, fieldCount)
		seenMask |= (mask0 | mask1) | (mask2 | mask3)
		verified = verified[groupWidth:]
		if seenMask&want == want {
			break
		}
	}
	if seenMask&want != want {
		for len(verified) >= stride {
			seenMask |= recordSingleWordMask(verified, 0, offsets, fieldCount)
			verified = verified[stride:]
		}
	}
	seen[0] |= seenMask
}

// markPrefixSingleWordPair marks two adjacent uint32 string references per record into a
// single 64-bit word using fused 64-bit loads.
//
// Takes verified ([]byte) which holds the SIMD-verified prefix.
// Takes offset (int) which locates the first string field inside each record.
// Takes stride (int) which gives one record's byte width.
// Takes seenMask (uint64) which holds the bits already marked.
// Takes want (uint64) which holds the bitmask of all non-zero string indices.
//
// Returns uint64 which holds the updated bitmask.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows verified claim=P-CODEGEN-DET
func markPrefixSingleWordPair(verified []byte, offset, stride int, seenMask, want uint64) uint64 {
	const bitMask = uint64(verifyBitsetMask)
	groupWidth := verifyGroupRecords * stride
	stride2 := verifyRefPairFields * stride
	stride3 := verifyThirdItem * stride
	for len(verified) >= groupWidth {
		group := verified[:groupWidth]
		pair0 := binary.LittleEndian.Uint64(group[offset:])
		mask0 := uint64(1)<<(pair0&bitMask) | uint64(1)<<((pair0>>verifyRefPairBits)&bitMask)
		pair1 := binary.LittleEndian.Uint64(group[stride+offset:])
		mask1 := uint64(1)<<(pair1&bitMask) | uint64(1)<<((pair1>>verifyRefPairBits)&bitMask)
		pair2 := binary.LittleEndian.Uint64(group[stride2+offset:])
		mask2 := uint64(1)<<(pair2&bitMask) | uint64(1)<<((pair2>>verifyRefPairBits)&bitMask)
		pair3 := binary.LittleEndian.Uint64(group[stride3+offset:])
		mask3 := uint64(1)<<(pair3&bitMask) | uint64(1)<<((pair3>>verifyRefPairBits)&bitMask)
		seenMask |= (mask0 | mask1) | (mask2 | mask3)
		verified = verified[groupWidth:]
		if seenMask&want == want {
			return seenMask
		}
	}
	for len(verified) >= stride {
		pair := binary.LittleEndian.Uint64(verified[offset:])
		seenMask |= uint64(1)<<(pair&bitMask) | uint64(1)<<((pair>>verifyRefPairBits)&bitMask)
		verified = verified[stride:]
	}
	return seenMask
}

// recordSingleWordMask combines 1..4 string reference bits into one bitset word.
//
// Takes data ([]byte) which holds the record bytes.
// Takes base (int) which locates the record inside data.
// Takes offsets ([4]uint32) which holds the string field offsets.
// Takes fieldCount (int) which counts the active string fields (1..4).
//
// Returns uint64 which sets one bit per referenced string index.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows data claim=P-CODEGEN-DET
func recordSingleWordMask(data []byte, base int, offsets [verifyMaxStringGroupFields]uint32, fieldCount int) uint64 {
	mask := uint64(1) << (binary.LittleEndian.Uint32(data[base+int(offsets[0]):]) & verifyBitsetMask)
	if fieldCount >= verifyRefPairFields {
		mask |= uint64(1) << (binary.LittleEndian.Uint32(data[base+int(offsets[1]):]) & verifyBitsetMask)
	}
	if fieldCount >= verifyThirdItem {
		mask |= uint64(1) << (binary.LittleEndian.Uint32(data[base+int(offsets[2]):]) & verifyBitsetMask)
	}
	if fieldCount >= verifyMaxStringGroupFields {
		mask |= uint64(1) << (binary.LittleEndian.Uint32(data[base+int(offsets[verifyThirdItem]):]) & verifyBitsetMask)
	}
	return mask
}

// markPrefixSmallBitset marks references into a fixed 16-word stack bitset.
//
// Takes verified ([]byte) which holds the SIMD-verified prefix.
// Takes offsets ([4]uint32) which holds the string field offsets.
// Takes fieldCount (int) which counts the active string fields (1..4).
// Takes stride (int) which gives one record's byte width.
// Takes bits (*[16]uint64) which receives the reference bits without bounds checks.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows verified claim=P-CODEGEN-DET
func markPrefixSmallBitset(
	verified []byte,
	offsets [verifyMaxStringGroupFields]uint32,
	fieldCount, stride int,
	bits *[verifySmallBitsetWords]uint64,
) {
	if isAdjacentStringPair(offsets, fieldCount, stride) {
		markPrefixSmallBitsetPair(verified, int(offsets[0]), stride, bits)
		return
	}
	groupWidth := verifyGroupRecords * stride
	for len(verified) >= groupWidth {
		markSmallRecord(verified, 0, offsets, fieldCount, bits)
		markSmallRecord(verified, stride, offsets, fieldCount, bits)
		markSmallRecord(verified, verifyRefPairFields*stride, offsets, fieldCount, bits)
		markSmallRecord(verified, verifyThirdItem*stride, offsets, fieldCount, bits)
		verified = verified[groupWidth:]
	}
	for len(verified) >= stride {
		markSmallRecord(verified, 0, offsets, fieldCount, bits)
		verified = verified[stride:]
	}
}

// markPrefixSmallBitsetPair marks two adjacent uint32 string references per record into a
// fixed 16-word bitset using fused 64-bit loads.
//
// Takes verified ([]byte) which holds the SIMD-verified prefix.
// Takes offset (int) which locates the first string field inside each record.
// Takes stride (int) which gives one record's byte width.
// Takes bits (*[16]uint64) which receives the reference bits without bounds checks.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows verified claim=P-CODEGEN-DET
func markPrefixSmallBitsetPair(verified []byte, offset, stride int, bits *[verifySmallBitsetWords]uint64) {
	const (
		bitMask    = uint64(verifyBitsetMask)
		wordMask   = uint64(verifySmallBitsetMask)
		upperShift = verifyRefPairBits + verifyBitsetShift
	)
	groupWidth := verifyGroupRecords * stride
	stride2 := verifyRefPairFields * stride
	stride3 := verifyThirdItem * stride
	for len(verified) >= groupWidth {
		group := verified[:groupWidth]
		pair0 := binary.LittleEndian.Uint64(group[offset:])
		bits[(pair0>>verifyBitsetShift)&wordMask] |= uint64(1) << (pair0 & bitMask)
		bits[(pair0>>upperShift)&wordMask] |= uint64(1) << ((pair0 >> verifyRefPairBits) & bitMask)
		pair1 := binary.LittleEndian.Uint64(group[stride+offset:])
		bits[(pair1>>verifyBitsetShift)&wordMask] |= uint64(1) << (pair1 & bitMask)
		bits[(pair1>>upperShift)&wordMask] |= uint64(1) << ((pair1 >> verifyRefPairBits) & bitMask)
		pair2 := binary.LittleEndian.Uint64(group[stride2+offset:])
		bits[(pair2>>verifyBitsetShift)&wordMask] |= uint64(1) << (pair2 & bitMask)
		bits[(pair2>>upperShift)&wordMask] |= uint64(1) << ((pair2 >> verifyRefPairBits) & bitMask)
		pair3 := binary.LittleEndian.Uint64(group[stride3+offset:])
		bits[(pair3>>verifyBitsetShift)&wordMask] |= uint64(1) << (pair3 & bitMask)
		bits[(pair3>>upperShift)&wordMask] |= uint64(1) << ((pair3 >> verifyRefPairBits) & bitMask)
		verified = verified[groupWidth:]
	}
	for len(verified) >= stride {
		pair := binary.LittleEndian.Uint64(verified[offset:])
		bits[(pair>>verifyBitsetShift)&wordMask] |= uint64(1) << (pair & bitMask)
		bits[(pair>>upperShift)&wordMask] |= uint64(1) << ((pair >> verifyRefPairBits) & bitMask)
		verified = verified[stride:]
	}
}

// markSmallRecord sets bits in a fixed 16-word bitset for one record's string fields.
//
// Takes data ([]byte) which holds the record bytes.
// Takes base (int) which locates the record inside data.
// Takes offsets ([4]uint32) which holds the string field offsets.
// Takes fieldCount (int) which counts the active string fields (1..4).
// Takes bits (*[16]uint64) which receives the reference bits.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows data claim=P-CODEGEN-DET
func markSmallRecord(data []byte, base int, offsets [verifyMaxStringGroupFields]uint32, fieldCount int, bits *[verifySmallBitsetWords]uint64) {
	ref0 := binary.LittleEndian.Uint32(data[base+int(offsets[0]):])
	bits[(ref0>>verifyBitsetShift)&verifySmallBitsetMask] |= uint64(1) << (ref0 & verifyBitsetMask)
	if fieldCount >= verifyRefPairFields {
		ref1 := binary.LittleEndian.Uint32(data[base+int(offsets[1]):])
		bits[(ref1>>verifyBitsetShift)&verifySmallBitsetMask] |= uint64(1) << (ref1 & verifyBitsetMask)
	}
	if fieldCount >= verifyThirdItem {
		ref2 := binary.LittleEndian.Uint32(data[base+int(offsets[2]):])
		bits[(ref2>>verifyBitsetShift)&verifySmallBitsetMask] |= uint64(1) << (ref2 & verifyBitsetMask)
	}
	if fieldCount >= verifyMaxStringGroupFields {
		ref3 := binary.LittleEndian.Uint32(data[base+int(offsets[verifyThirdItem]):])
		bits[(ref3>>verifyBitsetShift)&verifySmallBitsetMask] |= uint64(1) << (ref3 & verifyBitsetMask)
	}
}

// markPrefixGeneralBitset marks references into a general-sized string bitset.
//
// Takes verified ([]byte) which holds the SIMD-verified prefix.
// Takes offsets ([4]uint32) which holds the string field offsets.
// Takes fieldCount (int) which counts the active string fields (1..4).
// Takes stride (int) which gives one record's byte width.
// Takes seen ([]uint64) which receives the reference bits.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows verified claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
func markPrefixGeneralBitset(
	verified []byte,
	offsets [verifyMaxStringGroupFields]uint32,
	fieldCount, stride int,
	seen []uint64,
) {
	if isAdjacentStringPair(offsets, fieldCount, stride) {
		markPrefixGeneralBitsetPair(verified, int(offsets[0]), stride, seen)
		return
	}
	groupWidth := verifyGroupRecords * stride
	for len(verified) >= groupWidth {
		markGeneralRecord(verified, 0, offsets, fieldCount, seen)
		markGeneralRecord(verified, stride, offsets, fieldCount, seen)
		markGeneralRecord(verified, verifyRefPairFields*stride, offsets, fieldCount, seen)
		markGeneralRecord(verified, verifyThirdItem*stride, offsets, fieldCount, seen)
		verified = verified[groupWidth:]
	}
	for len(verified) >= stride {
		markGeneralRecord(verified, 0, offsets, fieldCount, seen)
		verified = verified[stride:]
	}
}

// markPrefixGeneralBitsetPair marks two adjacent uint32 string references per record into
// a general-sized bitset using fused 64-bit loads.
//
// Takes verified ([]byte) which holds the SIMD-verified prefix.
// Takes offset (int) which locates the first string field inside each record.
// Takes stride (int) which gives one record's byte width.
// Takes seen ([]uint64) which receives the reference bits.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows verified claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
func markPrefixGeneralBitsetPair(verified []byte, offset, stride int, seen []uint64) {
	const (
		bitMask    = uint64(verifyBitsetMask)
		upperShift = verifyRefPairBits + verifyBitsetShift
	)
	groupWidth := verifyGroupRecords * stride
	stride2 := verifyRefPairFields * stride
	stride3 := verifyThirdItem * stride
	for len(verified) >= groupWidth {
		group := verified[:groupWidth]
		pair0 := binary.LittleEndian.Uint64(group[offset:])
		seen[(pair0&verifyLowerRefMask)>>verifyBitsetShift] |= uint64(1) << (pair0 & bitMask)
		seen[pair0>>upperShift] |= uint64(1) << ((pair0 >> verifyRefPairBits) & bitMask)
		pair1 := binary.LittleEndian.Uint64(group[stride+offset:])
		seen[(pair1&verifyLowerRefMask)>>verifyBitsetShift] |= uint64(1) << (pair1 & bitMask)
		seen[pair1>>upperShift] |= uint64(1) << ((pair1 >> verifyRefPairBits) & bitMask)
		pair2 := binary.LittleEndian.Uint64(group[stride2+offset:])
		seen[(pair2&verifyLowerRefMask)>>verifyBitsetShift] |= uint64(1) << (pair2 & bitMask)
		seen[pair2>>upperShift] |= uint64(1) << ((pair2 >> verifyRefPairBits) & bitMask)
		pair3 := binary.LittleEndian.Uint64(group[stride3+offset:])
		seen[(pair3&verifyLowerRefMask)>>verifyBitsetShift] |= uint64(1) << (pair3 & bitMask)
		seen[pair3>>upperShift] |= uint64(1) << ((pair3 >> verifyRefPairBits) & bitMask)
		verified = verified[groupWidth:]
	}
	for len(verified) >= stride {
		pair := binary.LittleEndian.Uint64(verified[offset:])
		seen[(pair&verifyLowerRefMask)>>verifyBitsetShift] |= uint64(1) << (pair & bitMask)
		seen[pair>>upperShift] |= uint64(1) << ((pair >> verifyRefPairBits) & bitMask)
		verified = verified[stride:]
	}
}

// markGeneralRecord sets bits in seen for one record's string fields.
//
// Takes data ([]byte) which holds the record bytes.
// Takes base (int) which locates the record inside data.
// Takes offsets ([4]uint32) which holds the string field offsets.
// Takes fieldCount (int) which counts the active string fields (1..4).
// Takes seen ([]uint64) which receives the reference bits.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows data claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
func markGeneralRecord(data []byte, base int, offsets [verifyMaxStringGroupFields]uint32, fieldCount int, seen []uint64) {
	ref0 := binary.LittleEndian.Uint32(data[base+int(offsets[0]):])
	seen[ref0>>verifyBitsetShift] |= uint64(1) << (ref0 & verifyBitsetMask)
	if fieldCount >= verifyRefPairFields {
		ref1 := binary.LittleEndian.Uint32(data[base+int(offsets[1]):])
		seen[ref1>>verifyBitsetShift] |= uint64(1) << (ref1 & verifyBitsetMask)
	}
	if fieldCount >= verifyThirdItem {
		ref2 := binary.LittleEndian.Uint32(data[base+int(offsets[2]):])
		seen[ref2>>verifyBitsetShift] |= uint64(1) << (ref2 & verifyBitsetMask)
	}
	if fieldCount >= verifyMaxStringGroupFields {
		ref3 := binary.LittleEndian.Uint32(data[base+int(offsets[verifyThirdItem]):])
		seen[ref3>>verifyBitsetShift] |= uint64(1) << (ref3 & verifyBitsetMask)
	}
}

// boundedMaskHeaderValid checks that a 96-byte block mask can describe the records.
//
// Takes stride (uint32) which gives the record byte width.
// Takes fieldCount (int) which counts the string fields (1..4).
//
// Returns bool which is true when whole records fill the block and the count is in range.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-STRING-RECORDS
//rocq:nopanic claim=P-CODEGEN-STRING-RECORDS
//rocq:ensures result == (stride >= verifyRefWidth && RecordBlockSize%stride == 0 && fieldCount >= 1 && fieldCount <= verifyMaxStringGroupFields) claim=P-CODEGEN-STRING-RECORDS
func boundedMaskHeaderValid(stride uint32, fieldCount int) bool {
	return stride >= verifyRefWidth && RecordBlockSize%stride == 0 && fieldCount >= 1 && fieldCount <= verifyMaxStringGroupFields
}

// tiledBlockMaskCovers reports whether a block mask covers the same words of each record.
//
// Takes actual (uint32) which has one bit per 32-bit word of the 96-byte block.
// Takes recordMask (uint32) which has one bit per needed word of the first record.
// Takes strideWords (uint32) which gives the record width in 32-bit words.
//
// Returns bool which is false when a needed bit is clear or strideWords is zero.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-STRING-RECORDS
//rocq:nopanic claim=P-CODEGEN-STRING-RECORDS
//rocq:terminates claim=P-CODEGEN-STRING-RECORDS
func tiledBlockMaskCovers(actual, recordMask, strideWords uint32) bool {
	if strideWords == 0 {
		return false
	}
	const blockWords = RecordBlockSize / verifyRefWidth
	var required uint32
	for shift := uint32(0); shift < blockWords; shift += strideWords {
		required |= recordMask << shift
	}
	return actual&required == required
}

// boundedMaskCoversStrings checks that the 96-byte block mask covers every string field.
//
// An incomplete mask requires a record-by-record scan to check the omitted references.
//
// Takes spec (*StringRecordSpec) which holds the stride, string offsets and mask.
// Takes fieldCount (int) which counts the active string fields (1..4).
//
// Returns bool which is true when every string field word is selected.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-STRING-RECORDS
//rocq:requires spec != nil claim=P-CODEGEN-STRING-RECORDS
//rocq:nopanic claim=P-CODEGEN-STRING-RECORDS
//rocq:terminates claim=P-CODEGEN-STRING-RECORDS
//rocq:ensures spec.Stride < verifyRefWidth || RecordBlockSize % spec.Stride != 0 ==> !result claim=P-CODEGEN-STRING-RECORDS
func boundedMaskCoversStrings(spec *StringRecordSpec, fieldCount int) bool {
	stride := spec.Stride
	if !boundedMaskHeaderValid(stride, fieldCount) {
		return false
	}
	offsets := spec.StrOffsets[:fieldCount]
	if stride%verifyRefWidth == 0 {
		var recordMask uint32
		for _, offset := range offsets {
			if offset > stride-verifyRefWidth || offset%verifyRefWidth != 0 {
				return false
			}
			recordMask |= uint32(1) << (offset / verifyRefWidth)
		}
		return tiledBlockMaskCovers(spec.BoundedMask, recordMask, stride/verifyRefWidth)
	}
	for start := uint32(0); start < RecordBlockSize; start += stride {
		for _, offset := range offsets {
			position := start + offset
			if offset > stride-verifyRefWidth || position%verifyRefWidth != 0 ||
				spec.BoundedMask&(uint32(1)<<(position/verifyRefWidth)) == 0 {
				return false
			}
		}
	}
	return true
}

// validStringRecordSpec checks that every string reference and padding span fits inside
// spec.Stride.
//
// Takes spec (*StringRecordSpec) which describes the record layout.
// Takes fieldCount (int) which counts the string fields (1..4).
//
// Returns bool which is false for a nil spec, a count out of range or a field outside the
// record.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-STRING-RECORDS
//rocq:nopanic claim=P-CODEGEN-STRING-RECORDS
func validStringRecordSpec(spec *StringRecordSpec, fieldCount int) bool {
	if spec == nil || spec.Stride == 0 || fieldCount < 1 || fieldCount > verifyMaxStringGroupFields ||
		spec.PadCount > verifyMaxStringGroupFields {
		return false
	}
	stride := uint64(spec.Stride)
	for index := range fieldCount {
		if uint64(spec.StrOffsets[index])+verifyRefWidth > stride {
			return false
		}
	}
	for index := range int(spec.PadCount) {
		if uint64(spec.PadOffsets[index])+uint64(spec.PadLengths[index]) > stride {
			return false
		}
	}
	return true
}

// paddingMaskCoversRecord checks that spec.PaddingMask covers the padding of one record.
//
// Takes spec (*StringRecordSpec) which describes the padding ranges and the block mask.
// Takes start (uint32) which gives the record's byte offset in the 96-byte block.
// Takes padCount (int) which counts the padding ranges (0..4).
//
// Returns bool which is false when a padding word is missing from the mask.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-STRING-RECORDS
//rocq:requires spec != nil claim=P-CODEGEN-STRING-RECORDS
//rocq:nopanic claim=P-CODEGEN-STRING-RECORDS
//rocq:terminates claim=P-CODEGEN-STRING-RECORDS
func paddingMaskCoversRecord(spec *StringRecordSpec, start uint32, padCount int) bool {
	stride := uint64(spec.Stride)
	for index := range padCount {
		length := spec.PadLengths[index]
		if length == 0 {
			continue
		}
		offset := spec.PadOffsets[index]
		if uint64(offset)+uint64(length) > stride {
			return false
		}
		firstWord := (start + offset) / verifyRefWidth
		lastWord := (start + offset + length - 1) / verifyRefWidth
		for word := firstWord; word <= lastWord; word++ {
			if spec.PaddingMask&(uint32(1)<<word) == 0 {
				return false
			}
		}
	}
	return true
}

// paddingMaskCoversPadding checks that spec.PaddingMask covers all padding in a block.
//
// An incomplete mask requires a record-by-record scan to check the omitted padding.
//
// Takes spec (*StringRecordSpec) which describes the padding ranges and the block mask.
//
// Returns bool which is true when the 96-byte block mask covers every padding byte.
func paddingMaskCoversPadding(spec *StringRecordSpec) bool {
	if spec.PadCount == 0 {
		return true
	}
	stride := spec.Stride
	if stride == 0 || RecordBlockSize%stride != 0 || spec.PadCount > verifyMaxStringGroupFields {
		return false
	}
	padCount := int(spec.PadCount)
	if stride%verifyRefWidth == 0 {
		var recordMask uint32
		for index := range padCount {
			length := spec.PadLengths[index]
			if length == 0 {
				continue
			}
			offset := spec.PadOffsets[index]
			if uint64(offset)+uint64(length) > uint64(stride) {
				return false
			}
			firstWord := offset / verifyRefWidth
			lastWord := (offset + length - 1) / verifyRefWidth
			recordMask |= ((uint32(1) << (lastWord - firstWord + 1)) - 1) << firstWord
		}
		return tiledBlockMaskCovers(spec.PaddingMask, recordMask, stride/verifyRefWidth)
	}
	for start := uint32(0); start < RecordBlockSize; start += stride {
		if !paddingMaskCoversRecord(spec, start, padCount) {
			return false
		}
	}
	return true
}
