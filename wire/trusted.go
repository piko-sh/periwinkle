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
	"slices"
)

// TrustedRootRecord borrows the first root record without verifying the frame.
//
// Use bytes known to match the expected schema and root. Keep the buffer unchanged while
// the record is in use. The lookup checks bounds but skips the checksum, schema identity,
// directory validation and payload checks. A compact root uses all bytes after the
// header.
//
// Takes buffer ([]byte) which contains the trusted frame.
// Takes sectionID (uint16) which identifies the expected root.
// Takes minimumStride (uint32) which gives the width of the original record layout.
//
// Returns []byte which aliases the root record and has capacity equal to its stride.
// Returns error which is ErrTruncated for a short header or directory,
// ErrInvalidDirectory for a missing or mismatched root, a non-record section, an empty
// table or an invalid stride, or ErrBoundsViolation if the record extends beyond the
// buffer.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows result.0 from=buffer claim=P-PERF-ZEROALLOC
func TrustedRootRecord(buffer []byte, sectionID uint16, minimumStride uint32) ([]byte, error) {
	if len(buffer) < ShortHeaderSize {
		return nil, ErrTruncated
	}
	if binary.LittleEndian.Uint16(buffer[headerRootSectionOffset:]) != sectionID {
		return nil, ErrInvalidDirectory
	}
	flags := buffer[headerFlagsOffset]
	headerSize := uint64(HeaderSize)
	if flags&byte(FlagShortHeader) != 0 {
		headerSize = ShortHeaderSize
	}
	if uint64(len(buffer)) < headerSize {
		return nil, ErrTruncated
	}
	count := int(binary.LittleEndian.Uint16(buffer[headerSectionCountOffset:]))
	directory := buffer[headerSize:]
	if count == 0 && validCompactRoot(flags, uint64(len(directory)), headerSize, minimumStride) {
		return slices.Clip(directory), nil
	}
	return trustedRootRecordScan(buffer, directory, count, sectionID, minimumStride)
}

// trustedRootRecordScan borrows the first root record from an explicit directory.
//
// Takes buffer ([]byte) which holds the trusted frame.
// Takes directory ([]byte) which starts at the first descriptor.
// Takes count (int) which counts the descriptors.
// Takes sectionID (uint16) which identifies the root table.
// Takes minimumStride (uint32) which gives the minimum record width in bytes.
//
// Returns []byte which aliases the first record with no spare capacity on success.
// Returns error which is ErrTruncated for a short directory, ErrInvalidDirectory for a
// missing or invalid root table or ErrBoundsViolation for a record beyond the frame.
//
//go:noinline
func trustedRootRecordScan(buffer, directory []byte, count int, sectionID uint16, minimumStride uint32) ([]byte, error) {
	directorySize := count * SectionDescriptorSize
	if directorySize > len(directory) {
		return nil, ErrTruncated
	}
	directory = directory[:directorySize]
	for len(directory) >= SectionDescriptorSize {
		raw := (*[SectionDescriptorSize]byte)(directory)
		if binary.LittleEndian.Uint16(raw[descriptorIDOffset:]) == sectionID {
			stride := binary.LittleEndian.Uint32(raw[descriptorLengthOrStrideOffset:])
			if raw[descriptorKindOffset] != SectionKindRecordTable || stride == 0 || stride < minimumStride ||
				binary.LittleEndian.Uint32(raw[descriptorRecordCountOffset:]) == 0 {
				return nil, ErrInvalidDirectory
			}
			start := binary.LittleEndian.Uint32(raw[descriptorByteOffsetOffset:])
			end := uint64(start) + uint64(stride)
			if end > uint64(len(buffer)) {
				return nil, ErrBoundsViolation
			}
			return buffer[start:end:end], nil
		}
		directory = directory[SectionDescriptorSize:]
	}
	return nil, ErrInvalidDirectory
}

// validCompactRoot checks the flag and record width of a trusted compact frame.
//
// Takes flags (byte) which holds the low byte of the header flags.
// Takes stride (uint64) which counts all bytes after the header.
// Takes headerSize (uint64) which is ShortHeaderSize or HeaderSize.
// Takes minimumStride (uint32) which gives the width of the original record layout.
//
// Returns bool which reports whether one aligned record fits the v1 size limit.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func validCompactRoot(flags byte, stride, headerSize uint64, minimumStride uint32) bool {
	return flags&byte(FlagCompactRoot) != 0 && stride&recordStrideAlignmentMask == 0 &&
		stride-1 < MaxWireBytesV1-headerSize && stride >= uint64(minimumStride)
}
