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

// compactRootDescriptor describes the single record in a compact frame.
//
// Takes frameLength (uint64) which counts the complete frame bytes.
// Takes headerSize (uint64) which is ShortHeaderSize or HeaderSize.
// Takes rootID (uint16) which identifies the implicit record table.
//
// Returns SectionDescriptor which gives the root's offset and stride on success.
// Returns error which reports invalid frame bounds, root ID or stride.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func compactRootDescriptor(frameLength, headerSize uint64, rootID uint16) (SectionDescriptor, error) {
	if frameLength < headerSize || frameLength > MaxWireBytesV1 {
		return SectionDescriptor{}, ErrBoundsViolation
	}
	stride := uint32(frameLength - headerSize)
	if rootID < SectionIDFirstSchema || rootID == SectionIDReservedMax ||
		stride == 0 || stride&recordStrideAlignmentMask != 0 {
		return SectionDescriptor{}, ErrInvalidDirectory
	}
	return SectionDescriptor{
		ByteOffset:   uint32(min(headerSize, HeaderSize)),
		ByteLength:   stride,
		RecordCount:  1,
		RecordStride: stride,
		ID:           rootID,
		Kind:         SectionKindRecordTable,
		Flags:        0,
	}, nil
}

// verifyEmptyDirectory checks frames that have no explicit descriptors.
//
// Takes buffer ([]byte) which holds the complete frame and its checked header.
// Takes headerSize (uint64) which gives the wire byte length of the frame header.
// Takes limits (*VerifyLimits) which supplies the normalised verification settings.
// Takes specs ([]SectionSpec) which describes the schema's slots in ascending ID order.
// Takes sections ([]SectionMeta) which receives the implicit section when known.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which reports malformed padding or an implicit section violation.
func verifyEmptyDirectory(buffer []byte, headerSize uint64, limits *VerifyLimits, specs []SectionSpec, sections []SectionMeta, diagnostic *VerifyDiagnostic) error {
	raw := (*[ShortHeaderSize]byte)(buffer[:ShortHeaderSize])
	if binary.LittleEndian.Uint16(raw[headerFlagsOffset:headerTotalLengthOffset])&FlagCompactRoot == 0 {
		if !canonicalTailPadding(buffer, headerSize) {
			return directoryFailure(diagnostic, 0, headerSize, "non-zero or unaligned tail padding", ErrNonCanonical)
		}
		return nil
	}
	rootID := binary.LittleEndian.Uint16(raw[headerRootSectionOffset:headerCompatibilityIDOffset])
	descriptor, err := compactRootDescriptor(uint64(len(buffer)), headerSize, rootID)
	if err != nil {
		return directoryFailure(diagnostic, rootID, headerSize, "invalid compact root", err)
	}
	slot := nextSpecFor(specs, 0, rootID)
	if slot < len(specs) && specs[slot].ID == rootID &&
		specs[slot].Kind == SectionKindRecordTable && specs[slot].Stride == descriptor.RecordStride &&
		descriptor.RecordStride <= limits.MaxRecordStride && limits.MaxRecordsTotal >= 1 {
		sections[slot] = SectionMeta{
			Offset: uint32(min(headerSize, HeaderSize)), ByteLength: descriptor.ByteLength, Count: 1,
			Stride: descriptor.RecordStride, Present: true, Flags: 0,
		}
		return nil
	}
	var totalRecords uint64
	check := directoryCheck{
		limits: limits, diagnostic: diagnostic, totalRecords: &totalRecords,
		offset: headerSize, byteLength: uint64(descriptor.ByteLength), recordCount: 1,
		recordStride: descriptor.RecordStride, id: rootID, kind: SectionKindRecordTable, flags: 0,
	}
	return check.classify(specs, slot, sections)
}

// scanEmptyDirectory checks a frame without explicit descriptors.
//
// Takes buffer ([]byte) which holds the complete frame and its checked header.
// Takes header (*Header) which describes the frame.
// Takes sectionID (uint16) which identifies the requested section.
// Takes limits (*VerifyLimits) which supplies the normalised verification settings.
//
// Returns SectionSlice which borrows the root if that section was requested.
// Returns error which reports a malformed root, exceeded limit or missing section.
func scanEmptyDirectory(buffer []byte, header *Header, sectionID uint16, limits *VerifyLimits) (SectionSlice, error) {
	headerSize := HeaderByteSize(header.Flags)
	if header.Flags&FlagCompactRoot == 0 {
		return finishDirectoryScan(buffer, headerSize, false, nil)
	}
	stride := header.TotalByteLength - uint32(min(headerSize, HeaderSize))
	if stride == 0 {
		return SectionSlice{}, ErrInvalidDirectory
	}
	if stride > limits.MaxRecordStride || limits.MaxRecordsTotal < 1 {
		return SectionSlice{}, ErrLimitExceeded
	}
	return compactRootSection(buffer, headerSize, header.RootSectionID, sectionID, stride)
}

// compactRootSection borrows the implicit record table from a checked compact frame.
//
// Takes buffer ([]byte) which holds the complete verified compact frame.
// Takes headerSize (uint64) which locates the start of the implicit root record.
// Takes rootID (uint16) which identifies the root record table.
// Takes sectionID (uint16) which identifies the requested section.
// Takes stride (uint32) which gives the checked width of the implicit root.
//
// Returns SectionSlice which borrows the root if that section was requested.
// Returns error which is ErrInvalidDirectory when another section was requested.
func compactRootSection(buffer []byte, headerSize uint64, rootID, sectionID uint16, stride uint32) (SectionSlice, error) {
	if sectionID != rootID || headerSize > uint64(len(buffer)) {
		return SectionSlice{}, ErrInvalidDirectory
	}
	return SectionSlice{
		Data: buffer[headerSize:len(buffer):len(buffer)],
		Descriptor: SectionDescriptor{
			ByteOffset: uint32(min(headerSize, HeaderSize)), ByteLength: stride, RecordCount: 1,
			RecordStride: stride, ID: rootID, Kind: SectionKindRecordTable, Flags: 0,
		},
	}, nil
}
