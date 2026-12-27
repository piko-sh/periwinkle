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

// BlobWriter appends blobs directly to a reserved blob slab.
//
// The zero value accepts only empty blobs. Use a separate writer for each concurrent
// encode.
type BlobWriter struct {
	// err holds the first bounds error since Reset, or nil.
	err error

	// offsets holds the offset table entries not yet written.
	offsets []byte

	// data holds the blob bytes not yet written.
	data []byte

	// currentOffset is the end offset of the last blob written.
	currentOffset uint32

	// count tracks the number of non-empty blobs written.
	count uint32

	// offsets16 selects two-byte offsets instead of four-byte offsets.
	offsets16 bool
}

// Reset borrows a slab with 32-bit offsets and writes the leading zero.
//
// Give the writer exclusive access to the slab while appending blobs. The writer borrows
// the slab until the next Reset or ResetWithFlags.
//
// A slab shorter than its offset table records ErrBoundsViolation and leaves no room for
// later non-empty blobs.
//
// Takes slab ([]byte) which reserves SlabLength(count, dataLength) bytes.
// Takes count (uint64) which counts the non-empty blobs to append.
//
//rocq:allocates 0 claim=P-PERF-SLABWRITER
//rocq:requires self != nil claim=P-PERF-SLABWRITER
//rocq:ensures count >= len(slab) / slabEntrySize ==> self.err != nil claim=P-PERF-SLABWRITER
func (w *BlobWriter) Reset(slab []byte, count uint64) {
	w.ResetWithFlags(slab, count, 0)
}

// ResetWithFlags borrows a slab and writes the leading zero offset.
//
// The writer borrows the slab until the next Reset or ResetWithFlags. Give the writer
// exclusive access while appending blobs. If the offset table does not fit, the writer
// records ErrBoundsViolation and rejects non-empty blobs.
//
// Takes slab ([]byte) which reserves the slab bytes.
// Takes count (uint64) which counts the non-empty blobs to append.
// Takes flags (uint8) which selects 16-bit offsets when SectionFlagOffsets16 is set.
//
//rocq:allocates 0 claim=P-PERF-SLABWRITER
//rocq:requires self != nil claim=P-PERF-SLABWRITER
//rocq:ensures self.count == 0 && self.currentOffset == 0 claim=P-PERF-SLABWRITER
//rocq:ensures self.err != nil ==> len(self.offsets) == 0 && len(self.data) == 0 claim=P-PERF-SLABWRITER
//rocq:ensures self.err == nil ==> len(self.offsets) + len(self.data) < len(slab) claim=P-PERF-SLABWRITER
func (w *BlobWriter) ResetWithFlags(slab []byte, count uint64, flags uint8) {
	w.currentOffset = 0
	w.count = 0
	w.offsets16 = flags&SectionFlagOffsets16 != 0
	entrySize := slabEntrySize
	if w.offsets16 {
		entrySize = slabEntrySize16
	}
	if count >= uint64(len(slab))/entrySize {
		w.err = ErrBoundsViolation
		w.offsets = nil
		w.data = nil
		return
	}
	w.err = nil
	offsetsLength := (count + 1) * entrySize
	_ = slab[offsetsLength-1]
	w.offsets = slab[:offsetsLength]
	w.data = slab[offsetsLength:]
	if w.offsets16 {
		binary.LittleEndian.PutUint16(w.offsets[:slabEntrySize16], 0)
		w.offsets = w.offsets[slabEntrySize16:]
		return
	}
	binary.LittleEndian.PutUint32(w.offsets[:slabEntrySize], 0)
	w.offsets = w.offsets[slabEntrySize:]
}

// Append copies a non-empty blob into the slab and returns its reference.
//
// Append records ErrBoundsViolation and leaves the slab unchanged if the blob or its
// offset does not fit. With 16-bit offsets the total payload cannot exceed 65,535 bytes.
//
// Takes blob ([]byte) which is the blob to store.
//
// Returns uint32 which is the one-based reference, or zero for empty input or failure.
//
//rocq:inline claim=P-PERF-SLABWRITER
//rocq:allocates 0 claim=P-PERF-SLABWRITER
//rocq:requires self != nil claim=P-PERF-SLABWRITER
//rocq:ensures len(blob) == 0 ==> result == 0 claim=P-PERF-SLABWRITER
//rocq:ensures len(blob) > old(len(self.data)) ==> result == 0 && self.err != nil claim=P-PERF-SLABWRITER
//rocq:ensures len(self.data) <= old(len(self.data)) && len(self.offsets) <= old(len(self.offsets)) claim=P-PERF-SLABWRITER
//rocq:ensures result != 0 ==> result == self.count && len(self.data) + len(blob) == old(len(self.data)) claim=P-PERF-SLABWRITER
//rocq:ensures result != 0 ==> uint64(self.currentOffset) == uint64(old(self.currentOffset)) + uint64(len(blob)) claim=P-PERF-SLABWRITER
//rocq:ensures result == 0 ==> self.count == old(self.count) && self.currentOffset == old(self.currentOffset) claim=P-PERF-SLABWRITER
//rocq:ensures result == 0 ==> len(self.data) == old(len(self.data)) && len(self.offsets) == old(len(self.offsets)) claim=P-PERF-SLABWRITER
func (w *BlobWriter) Append(blob []byte) uint32 {
	if len(blob) == 0 {
		return 0
	}
	return w.appendNonEmpty(blob)
}

// Err reports the writer's current bounds error.
//
// Returns error which is ErrBoundsViolation after a failed Reset or Append, or nil.
//
//rocq:inline claim=P-PERF-SLABWRITER
//rocq:allocates 0 claim=P-PERF-SLABWRITER
//rocq:requires self != nil claim=P-PERF-SLABWRITER
func (w *BlobWriter) Err() error {
	return w.err
}

// Finish checks that the writer filled every reserved offset and data byte.
//
// A zero-value writer succeeds.
//
// Returns error which reports an earlier write error or ErrBoundsViolation for an
// incomplete slab.
//
//rocq:inline claim=P-PERF-SLABWRITER
//rocq:allocates 0 claim=P-PERF-SLABWRITER
//rocq:requires self != nil claim=P-PERF-SLABWRITER
//rocq:ensures (result == nil) == (self.err == nil && len(self.offsets) == 0 && len(self.data) == 0) claim=P-PERF-SLABWRITER
func (w *BlobWriter) Finish() error {
	if w.err != nil {
		return w.err
	}
	if len(w.offsets) != 0 || len(w.data) != 0 {
		return ErrBoundsViolation
	}
	return nil
}

// appendNonEmpty copies a blob and writes its end offset.
//
// Takes blob ([]byte) which holds a non-empty payload.
//
// Returns uint32 which gives the one-based reference or zero if the writer records
// ErrBoundsViolation.
//
//go:noinline
//rocq:allocates 0 claim=P-PERF-SLABWRITER
//rocq:requires self != nil claim=P-PERF-SLABWRITER
func (w *BlobWriter) appendNonEmpty(blob []byte) uint32 {
	if w.offsets16 {
		if len(blob) > len(w.data) || len(w.offsets) < int(slabEntrySize16) ||
			uint64(w.currentOffset)+uint64(len(blob)) > maxOffsets16Bytes {
			w.err = ErrBoundsViolation
			return 0
		}
		w.data = w.data[copy(w.data, blob):]
		next := uint64(w.currentOffset) + uint64(len(blob))
		w.currentOffset = uint32(min(next, maxOffsets16Bytes))
		binary.LittleEndian.PutUint16(w.offsets[:slabEntrySize16], uint16(min(next, maxOffsets16Bytes)))
		w.offsets = w.offsets[slabEntrySize16:]
		w.count++
		return w.count
	}
	if len(blob) > len(w.data) || len(w.offsets) < int(slabEntrySize) ||
		uint64(w.currentOffset)+uint64(len(blob)) > low32Mask {
		w.err = ErrBoundsViolation
		return 0
	}
	w.data = w.data[copy(w.data, blob):]
	w.currentOffset += uint32(uint64(len(blob)) & low32Mask)
	binary.LittleEndian.PutUint32(w.offsets[:slabEntrySize], w.currentOffset)
	w.offsets = w.offsets[slabEntrySize:]
	w.count++
	return w.count
}

// UseOffsets16 reports whether a slab with dataLength payload bytes uses 16-bit offsets.
//
// Takes dataLength (uint64) which sums the entry payload lengths.
//
// Returns bool which is true when all offsets fit in uint16.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SLAB-STRING
func UseOffsets16(dataLength uint64) bool {
	return dataLength <= maxOffsets16Bytes
}

// SlabLength calculates the byte length of a slab with 32-bit offsets.
//
// Takes count (uint64) which counts the entries.
// Takes dataLength (uint64) which sums the entry lengths.
//
// Returns uint64 which is 4*(count+1) + dataLength modulo 2^64.
//
//rocq:inline claim=P-PERF-SLABWRITER
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-PERF-SLABWRITER
//rocq:nopanic claim=P-PERF-SLABWRITER
//rocq:ensures count < 0x3FFFFFFFFFFFFFFF && dataLength <= 0xFFFFFFFFFFFFFFFF - (count + 1) * slabEntrySize ==> result == (count + 1) * slabEntrySize + dataLength claim=P-PERF-SLABWRITER
//rocq:proof rocq/proofs/wire/SlabLength.v#SlabLength_contract
func SlabLength(count, dataLength uint64) uint64 {
	return (count+1)*slabEntrySize + dataLength
}

// SlabLength16 calculates the byte length of a slab with 16-bit offsets.
//
// Takes count (uint64) which counts the entries.
// Takes dataLength (uint64) which sums the entry lengths.
//
// Returns uint64 which is 2*(count+1) + dataLength modulo 2^64.
//
//rocq:inline claim=P-PERF-SLABWRITER
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-PERF-SLABWRITER
//rocq:nopanic claim=P-PERF-SLABWRITER
//rocq:ensures count < 0x7FFFFFFFFFFFFFFF && dataLength <= 0xFFFFFFFFFFFFFFFF - (count + 1) * slabEntrySize16 ==> result == (count + 1) * slabEntrySize16 + dataLength claim=P-PERF-SLABWRITER
//rocq:proof rocq/proofs/wire/SlabLength16.v#SlabLength16_contract
func SlabLength16(count, dataLength uint64) uint64 {
	return (count+1)*slabEntrySize16 + dataLength
}

// CompactSlabLength returns the canonical byte length and section flags for a slab.
//
// Slabs whose payload fits within 65,535 bytes use 16-bit offsets (SectionFlagOffsets16).
// Larger slabs use 32-bit offsets.
//
// Takes count (uint64) which counts the entries.
// Takes dataLength (uint64) which sums the entry lengths.
//
// Returns uint64 which gives the canonical slab byte length.
// Returns uint8 which is SectionFlagOffsets16 or zero.
//
//rocq:inline claim=P-PERF-SLABWRITER
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-PERF-SLABWRITER
//rocq:nopanic claim=P-PERF-SLABWRITER
//rocq:ensures dataLength <= maxOffsets16Bytes ==> result.1 == SectionFlagOffsets16 claim=P-PERF-SLABWRITER
//rocq:ensures dataLength > maxOffsets16Bytes ==> result.1 == 0 claim=P-PERF-SLABWRITER
//rocq:ensures dataLength<=maxOffsets16Bytes && count<0x7FFFFFFFFFFFFFFF && dataLength<=0xFFFFFFFFFFFFFFFF-(count+1)*2 ==> result.0==(count+1)*2+dataLength claim=P-PERF-SLABWRITER
//rocq:ensures dataLength>maxOffsets16Bytes && count<0x3FFFFFFFFFFFFFFF && dataLength<=0xFFFFFFFFFFFFFFFF-(count+1)*4 ==> result.0==(count+1)*4+dataLength claim=P-PERF-SLABWRITER
//rocq:proof rocq/proofs/wire/CompactSlabLength.v#CompactSlabLength_contract
func CompactSlabLength(count, dataLength uint64) (uint64, uint8) {
	if UseOffsets16(dataLength) {
		return SlabLength16(count, dataLength), SectionFlagOffsets16
	}
	return SlabLength(count, dataLength), 0
}
