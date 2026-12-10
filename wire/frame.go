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
	"math"
)

const (
	// minPrefilledBlobSize limits prefilling to large payloads.
	minPrefilledBlobSize = 32 << 10

	// blobFrameGrowthStep leaves room for small increases in frame size.
	blobFrameGrowthStep = 8 << 10
)

var (
	// blobFrameZeros supplies zeroed layout bytes and spare capacity.
	blobFrameZeros [blobFrameGrowthStep]byte
)

// LayoutFrame places sections on eight-byte boundaries after a full header and directory.
//
// LayoutFrame writes each offset to the descriptor's ByteOffset and the matching schema
// slot. Earlier offsets can remain set after an error.
//
// Takes descriptors ([]SectionDescriptor) which lists present sections in ascending ID
// order with their ByteLength fields set.
// Takes slots ([]uint16) which gives the schema slot of each descriptor.
// Takes sectionOffsets ([]uint32) which receives each section's offset by slot.
// Takes destinationLength (int) which counts the bytes already in the destination.
//
// Returns uint64 which is the frame length rounded up to a multiple of eight, or zero on
// failure.
// Returns error which is ErrInvalidDirectory for missing or out-of-range slots, or
// ErrLimitExceeded when the section count or byte length exceeds the format or
// destination bounds.
//
//rocq:allocates 0 claim=P-PERF-FRAME
//rocq:no-narrowing claim=P-PERF-FRAME
//rocq:ensures result.1 == nil ==> (result.0 & 7) == 0 claim=P-PERF-FRAME
//rocq:ensures result.1 == nil ==> result.0 <= MaxWireBytesV1 claim=P-PERF-FRAME
func LayoutFrame(descriptors []SectionDescriptor, slots []uint16, sectionOffsets []uint32, destinationLength int) (uint64, error) {
	return LayoutFrameWithFlags(0, descriptors, slots, sectionOffsets, destinationLength)
}

// LayoutFrameWithFlags aligns sections after the selected header and directory.
//
// Each section starts on an eight-byte boundary. The function writes the offset to both
// the descriptor and its schema slot. An error can leave earlier offsets in place.
//
// Takes flags (uint16) which selects ShortHeaderSize when FlagShortHeader is set.
// Takes descriptors ([]SectionDescriptor) which lists present sections in ascending ID
// order with their ByteLength fields set.
// Takes slots ([]uint16) which gives the schema slot of each descriptor.
// Takes sectionOffsets ([]uint32) which receives each section's offset by slot.
// Takes destinationLength (int) which counts the bytes already in the destination.
//
// Returns uint64 which is the frame length rounded up to a multiple of eight, or zero on
// failure.
// Returns error which is ErrInvalidDirectory for missing or out-of-range slots or
// ErrLimitExceeded for excessive section counts, sizes or destination lengths.
//
//rocq:allocates 0 claim=P-PERF-FRAME
//rocq:no-narrowing claim=P-PERF-FRAME
//rocq:ensures result.1 == nil ==> (result.0 & 7) == 0 claim=P-PERF-FRAME
//rocq:ensures result.1 == nil ==> result.0 <= MaxWireBytesV1 claim=P-PERF-FRAME
func LayoutFrameWithFlags(flags uint16, descriptors []SectionDescriptor, slots []uint16, sectionOffsets []uint32, destinationLength int) (uint64, error) {
	if len(slots) < len(descriptors) {
		return 0, ErrInvalidDirectory
	}
	if len(descriptors) > math.MaxUint16 {
		return 0, ErrLimitExceeded
	}
	cursor := HeaderByteSize(flags) + uint64(len(descriptors))*uint64(SectionDescriptorSize)
	for index := range descriptors {
		offset := Align8(cursor)
		if offset > MaxWireBytesV1 || uint64(descriptors[index].ByteLength) > MaxWireBytesV1-offset {
			return 0, ErrLimitExceeded
		}
		slot := int(slots[index])
		if slot >= len(sectionOffsets) {
			return 0, ErrInvalidDirectory
		}
		descriptors[index].ByteOffset = uint32(min(offset, math.MaxUint32))
		sectionOffsets[slot] = uint32(min(offset, math.MaxUint32))
		cursor = offset + uint64(descriptors[index].ByteLength)
	}
	totalLength := Align8(cursor)
	if totalLength > MaxWireBytesV1 || destinationLength < 0 {
		return 0, ErrLimitExceeded
	}
	if totalLength > uint64(math.MaxInt)-uint64(destinationLength) {
		return 0, ErrLimitExceeded
	}
	return totalLength, nil
}

// GrowFrameWithBlob allocates a frame and copies its single blob after the offset table.
//
// The table uses 16-bit offsets for blobs up to 65,535 bytes and 32-bit offsets
// otherwise. The destination prefix is preserved. Other frame bytes and spare capacity
// are zeroed.
//
// The blob must be at least 32 KiB, with at most 8 KiB of other frame data. Use ordinary
// growth if the total size fits in twice the current capacity or the lengths fall outside
// these bounds.
//
// Takes destination ([]byte) which supplies the prefix to preserve.
// Takes frameSize (int) which counts the complete frame without the prefix.
// Takes slabOffset (uint32) which locates the single-blob slab within the frame.
// Takes blob ([]byte) which supplies the payload to copy.
//
// Returns frame ([]byte) which holds the prefix and frame, or nil to use ordinary growth.
// Returns copied ([]byte) which borrows the payload in frame without spare capacity, or
// is nil when frame is nil.
//
//rocq:grows
//rocq:no-narrowing claim=P-PERF-FRAME
func GrowFrameWithBlob(destination []byte, frameSize int, slabOffset uint32, blob []byte) (frame, copied []byte) {
	if len(blob) < minPrefilledBlobSize || frameSize < 0 ||
		frameSize > math.MaxInt-len(destination) || frameSize > int(MaxWireBytesV1) {
		return nil, nil
	}
	tableLength := SlabLength(1, 0)
	if UseOffsets16(uint64(len(blob))) {
		tableLength = SlabLength16(1, 0)
	}
	leading := uint64(slabOffset) + tableLength
	overhead := frameSize - len(blob)
	if overhead < 0 || overhead > len(blobFrameZeros) || leading > uint64(overhead) {
		return nil, nil
	}
	size := len(destination) + frameSize
	if cap(destination) >= size-cap(destination) {
		return nil, nil
	}
	spare := min((-size)&(blobFrameGrowthStep-1), math.MaxInt-size)
	storage := bytes.Join([][]byte{
		destination,
		blobFrameZeros[:leading],
		blob,
		blobFrameZeros[:uint64(overhead)-leading],
		blobFrameZeros[:spare],
	}, nil)
	start := uint64(len(destination)) + leading
	end := start + uint64(len(blob))
	return storage[:size], storage[start:end:end]
}

// WriteFrameDirectory writes a frame's header and its section directory.
//
// Pass no descriptors for a compact root. An error can leave the header and earlier
// descriptors written.
//
// Takes output ([]byte) which receives the encoded header and descriptors.
// Takes header (Header) which supplies the header fields.
// Takes descriptors ([]SectionDescriptor) which lists the sections in directory order.
//
// Returns error which is ErrTruncated when the header or a descriptor does not fit.
//
//rocq:allocates 0 claim=P-PERF-FRAME
func WriteFrameDirectory(output []byte, header Header, descriptors []SectionDescriptor) error {
	if err := WriteFrameHeader(output, header); err != nil {
		return err
	}
	headerSize := int(min(HeaderByteSize(header.Flags), HeaderSize))
	directory := output[min(len(output), headerSize):]
	for index := range descriptors {
		if err := writeSectionDescriptor(directory, descriptors[index]); err != nil {
			return err
		}
		directory = directory[SectionDescriptorSize:]
	}
	return nil
}
