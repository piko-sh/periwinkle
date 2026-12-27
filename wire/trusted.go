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

const (
	// trustedLowByteMask keeps the low byte of the header flags before they become a byte.
	trustedLowByteMask = 0xff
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
			if raw[descriptorKindOffset] != SectionKindRecordTable || stride == 0 || stride&recordStrideAlignmentMask != 0 || stride < minimumStride ||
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

// OpenTrustedDirectory fills in section metadata for a frame that was verified before.
//
// It does not check the checksum, schema identity, UTF-8, padding or the record graph. It
// only checks what keeps reads inside buffer: the header length and TotalByteLength, the
// directory size, that each known section lies inside buffer, that count times stride
// does not overflow, and that the root section matches rootSectionID and has at least one
// record of the minimum stride.
//
// Takes buffer ([]byte) which contains the trusted frame.
// Takes specs ([]SectionSpec) which lists the schema's section slots in ascending ID
// order.
// Takes rootSectionID (uint16) which identifies the expected root section.
// Takes sections ([]SectionMeta) which receives populated section metadata by slot.
//
// Returns Header which holds the parsed header fields.
// Returns error which is ErrTruncated, ErrInvalidDirectory or ErrBoundsViolation on
// structural failure. A TotalByteLength that differs from len(buffer) is
// ErrBoundsViolation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-DIR
func OpenTrustedDirectory(buffer []byte, specs []SectionSpec, rootSectionID uint16, sections []SectionMeta) (Header, error) {
	if len(sections) < len(specs) {
		return Header{}, ErrBoundsViolation
	}
	clear(sections)
	header, headerSize, err := parseTrustedHeader(buffer, rootSectionID)
	if err != nil {
		return Header{}, err
	}
	rootSlot := findSectionSpecSlot(specs, rootSectionID)
	if rootSlot < 0 || specs[rootSlot].Kind != SectionKindRecordTable {
		return Header{}, ErrInvalidDirectory
	}
	if header.SectionCount == 0 {
		if err := populateTrustedCompactRoot(buffer, header, headerSize, &specs[rootSlot], &sections[rootSlot]); err != nil {
			return Header{}, err
		}
		return header, nil
	}
	if err := scanTrustedDirectory(buffer, header.SectionCount, headerSize, specs, sections); err != nil {
		return Header{}, err
	}
	if !sections[rootSlot].Present || sections[rootSlot].Count == 0 {
		return Header{}, ErrInvalidDirectory
	}
	return header, nil
}

// trustedSlabSplit computes the byte length of a slab's offset table.
//
// Takes byteLength (uint32) which counts the bytes of the whole slab.
// Takes count (uint32) which gives the number of slab entries.
// Takes offsets16 (bool) which reports whether the slab uses 16-bit offsets.
//
// Returns offsetsBytes (uint64) which counts the bytes of the offset table.
// Returns ok (bool) which reports whether the table fits in byteLength.
//
//rocq:inline callers=TrustedSlabSlices claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-SLAB
//rocq:ensures offsets16 ==> result.0 == (uint64(count) + 1) * slabEntrySize16 claim=P-WIRE-SLAB
//rocq:ensures !offsets16 ==> result.0 == (uint64(count) + 1) * slabEntrySize claim=P-WIRE-SLAB
//rocq:ensures result.1 == (result.0 <= uint64(byteLength)) claim=P-WIRE-SLAB
func trustedSlabSplit(byteLength, count uint32, offsets16 bool) (offsetsBytes uint64, ok bool) {
	offsetsBytes = (uint64(count) + 1) * slabEntrySize
	if offsets16 {
		offsetsBytes >>= 1
	}
	return offsetsBytes, offsetsBytes <= uint64(byteLength)
}

// TrustedSlabSlices slices a string or blob slab into its offset table and payload data
// after checking bounds against buffer.
//
// Takes buffer ([]byte) which holds the trusted frame.
// Takes meta (SectionMeta) which locates the slab section.
// Takes offsets16 (bool) which selects 2-byte offsets when true and 4-byte offsets
// otherwise. It must match the SectionFlagOffsets16 bit of meta.Flags.
//
// Returns offsets ([]byte) which borrows the offset table bytes.
// Returns data ([]byte) which borrows the slab payload bytes.
// Returns ok (bool) which is false when meta is absent or out of bounds.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-SLAB
//rocq:ensures !result.2 ==> len(result.0) == 0 && len(result.1) == 0 claim=P-WIRE-SLAB
//rocq:ensures result.2 ==> meta.Present && len(result.0) + len(result.1) <= len(buffer) claim=P-WIRE-SLAB
//rocq:ensures result.2 ==> uint64(len(result.0)) + uint64(len(result.1)) == uint64(meta.ByteLength) claim=P-WIRE-SLAB
//rocq:ensures result.2 && offsets16 ==> uint64(len(result.0)) == (uint64(meta.Count) + 1) * slabEntrySize16 claim=P-WIRE-SLAB
//rocq:ensures result.2 && !offsets16 ==> uint64(len(result.0)) == (uint64(meta.Count) + 1) * slabEntrySize claim=P-WIRE-SLAB
func TrustedSlabSlices(buffer []byte, meta SectionMeta, offsets16 bool) (offsets, data []byte, ok bool) {
	offsetsBytes, valid := trustedSlabSplit(meta.ByteLength, meta.Count, offsets16)
	end := uint64(meta.Offset) + uint64(meta.ByteLength)
	if !meta.Present || !valid || end > uint64(len(buffer)) {
		return nil, nil, false
	}
	slab := buffer[meta.Offset:end:end]
	return slab[:offsetsBytes:offsetsBytes], slab[offsetsBytes:], true
}

// parseTrustedHeader reads header fields and checks only the lengths and rootSectionID.
//
// Takes buffer ([]byte) which holds the trusted frame.
// Takes rootSectionID (uint16) which identifies the expected root section.
//
// Returns Header which holds the decoded header fields.
// Returns uint64 which gives the header byte length (ShortHeaderSize or HeaderSize).
// Returns error which is ErrTruncated, ErrInvalidDirectory or ErrBoundsViolation on
// failure.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-DIR
func parseTrustedHeader(buffer []byte, rootSectionID uint16) (Header, uint64, error) {
	if len(buffer) < ShortHeaderSize {
		return Header{}, 0, ErrTruncated
	}
	_ = buffer[ShortHeaderSize-1]
	flags := binary.LittleEndian.Uint16(buffer[headerFlagsOffset:])
	headerSize := uint64(HeaderSize)
	if flags&FlagShortHeader != 0 {
		headerSize = ShortHeaderSize
	} else if len(buffer) < HeaderSize {
		return Header{}, 0, ErrTruncated
	}
	gotRoot := binary.LittleEndian.Uint16(buffer[headerRootSectionOffset:])
	if gotRoot != rootSectionID {
		return Header{}, 0, ErrInvalidDirectory
	}
	totalByteLength := binary.LittleEndian.Uint32(buffer[headerTotalLengthOffset:])
	if uint64(totalByteLength) != uint64(len(buffer)) {
		return Header{}, 0, ErrBoundsViolation
	}
	header := Header{
		SchemaCompatibilityID: binary.LittleEndian.Uint64(buffer[headerCompatibilityIDOffset:]),
		TotalByteLength:       totalByteLength,
		PayloadCRC32C:         0,
		FormatVersion:         binary.LittleEndian.Uint16(buffer[headerVersionOffset:]),
		Flags:                 flags,
		SectionCount:          binary.LittleEndian.Uint16(buffer[headerSectionCountOffset:]),
		RootSectionID:         gotRoot,
		SchemaFingerprint:     [fingerprintSize]byte{},
	}
	if headerSize == HeaderSize {
		_ = buffer[HeaderSize-1]
		header.PayloadCRC32C = binary.LittleEndian.Uint32(buffer[headerChecksumOffset:])
		copy(header.SchemaFingerprint[:], buffer[headerFingerprintOffset:HeaderSize])
	}
	return header, headerSize, nil
}

// populateTrustedCompactRoot checks a compact root layout and fills rootMeta.
//
// Takes buffer ([]byte) which holds the trusted frame.
// Takes header (Header) which supplies the frame flags.
// Takes headerSize (uint64) which gives the header byte length.
// Takes rootSpec (*SectionSpec) which supplies the minimum root stride.
// Takes rootMeta (*SectionMeta) which receives the root section metadata.
//
// Returns error which is ErrInvalidDirectory when the compact root shape is invalid.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-DIR
func populateTrustedCompactRoot(buffer []byte, header Header, headerSize uint64, rootSpec *SectionSpec, rootMeta *SectionMeta) error {
	stride := uint64(len(buffer)) - headerSize
	minimumStride := trustedSpecMinStride(rootSpec)
	if !validCompactRoot(byte(header.Flags&trustedLowByteMask), stride, headerSize, minimumStride) || stride > MaxWireBytesV1 {
		return ErrInvalidDirectory
	}
	*rootMeta = SectionMeta{
		Offset:     uint32(headerSize), //nolint:gosec // G115: headerSize is 24 or 48
		ByteLength: uint32(stride),
		Count:      1,
		Stride:     uint32(stride),
		Present:    true,
		Flags:      0,
	}
	return nil
}

// scanTrustedDirectory validates structural bounds of every directory entry and records
// matching slots in sections.
//
// Takes buffer ([]byte) which holds the trusted frame.
// Takes sectionCount (uint16) which counts explicit directory descriptors.
// Takes headerSize (uint64) which locates the start of the directory.
// Takes specs ([]SectionSpec) which lists known schema slots in ascending ID order.
// Takes sections ([]SectionMeta) which receives matched slot metadata.
//
// Returns error which is ErrTruncated, ErrInvalidDirectory or ErrBoundsViolation on
// failure.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-DIR
func scanTrustedDirectory(buffer []byte, sectionCount uint16, headerSize uint64, specs []SectionSpec, sections []SectionMeta) error {
	totalLength := uint64(len(buffer))
	directorySize := uint64(sectionCount) * uint64(SectionDescriptorSize)
	if directorySize > totalLength-headerSize {
		return ErrTruncated
	}
	directory := buffer[headerSize : headerSize+directorySize]
	specCursor := 0
	specLen := len(specs)
	for len(directory) >= SectionDescriptorSize {
		raw := (*[SectionDescriptorSize]byte)(directory)
		id := binary.LittleEndian.Uint16(raw[descriptorIDOffset:descriptorByteOffsetOffset])
		var slot int
		if specCursor < specLen && specs[specCursor].ID == id {
			slot = specCursor
			specCursor++
		} else {
			slot = matchTrustedSpecSlot(specs, id, &specCursor, specLen)
		}
		if slot >= 0 {
			if err := applyTrustedDescriptorSlot(raw, totalLength, &specs[slot], &sections[slot]); err != nil {
				return err
			}
		}
		directory = directory[SectionDescriptorSize:]
	}
	return nil
}

// matchTrustedSpecSlot resolves non-adjacent or out-of-order directory section IDs.
//
// Takes specs ([]SectionSpec) which lists known schema slots in ascending ID order.
// Takes id (uint16) which identifies the directory entry section ID.
// Takes cursor (*int) which tracks the next expected slot in specs.
// Takes specLen (int) which holds len(specs).
//
// Returns int which gives the matched slot index or -1 when id is unknown.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-DIR
func matchTrustedSpecSlot(specs []SectionSpec, id uint16, cursor *int, specLen int) int {
	position := *cursor
	if position < specLen && specs[position].ID < id {
		position++
		for position < specLen && specs[position].ID < id {
			position++
		}
		if position < specLen && specs[position].ID == id {
			*cursor = position + 1
			return position
		}
		*cursor = position
		return -1
	}
	return findSectionSpecSlot(specs, id)
}

// applyTrustedDescriptorSlot checks bounds of one matched descriptor and stores its meta.
//
// Takes raw (*[SectionDescriptorSize]byte) which holds one encoded descriptor.
// Takes totalLength (uint64) which holds len(buffer).
// Takes spec (*SectionSpec) which describes the matched schema slot.
// Takes dest (*SectionMeta) which receives the validated section metadata.
//
// Returns error which is ErrInvalidDirectory or ErrBoundsViolation on structural error.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-DIR
func applyTrustedDescriptorSlot(raw *[SectionDescriptorSize]byte, totalLength uint64, spec *SectionSpec, dest *SectionMeta) error {
	if dest.Present || raw[descriptorKindOffset] != spec.Kind {
		return ErrInvalidDirectory
	}
	flags := raw[descriptorFlagsOffset]
	offset := uint64(binary.LittleEndian.Uint32(raw[descriptorByteOffsetOffset:descriptorRecordCountOffset]))
	count := binary.LittleEndian.Uint32(raw[descriptorRecordCountOffset:descriptorLengthOrStrideOffset])
	lengthOrStride := binary.LittleEndian.Uint32(raw[descriptorLengthOrStrideOffset:SectionDescriptorSize])
	stride, byteLength, err := trustedDescriptorExtent(spec, spec.Kind, flags, count, lengthOrStride)
	if err != nil {
		return err
	}
	if offset > totalLength || byteLength > totalLength-offset || byteLength > MaxWireBytesV1 {
		return ErrBoundsViolation
	}
	*dest = SectionMeta{
		Offset:     uint32(offset), //nolint:gosec // G115: originally read as uint32
		ByteLength: uint32(byteLength),
		Count:      count,
		Stride:     stride,
		Present:    true,
		Flags:      flags,
	}
	return nil
}

// trustedDescriptorExtent validates the stride and byte length of one matched descriptor.
//
// Takes spec (*SectionSpec) which defines the expected slot shape.
// Takes kind (uint8) which gives the section kind.
// Takes flags (uint8) which gives the section flags.
// Takes count (uint32) which gives the record or slab entry count.
// Takes lengthOrStride (uint32) which holds stride for tables/vectors or length for
// slabs.
//
// Returns stride (uint32) which gives the verified stride or zero for slabs.
// Returns byteLength (uint64) which gives the verified byte extent.
// Returns err (error) which is ErrInvalidDirectory or ErrBoundsViolation on mismatch.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-DIR
func trustedDescriptorExtent(spec *SectionSpec, kind, flags uint8, count, lengthOrStride uint32) (stride uint32, byteLength uint64, err error) {
	switch kind {
	case SectionKindRecordTable:
		minimumStride := trustedSpecMinStride(spec)
		if lengthOrStride == 0 || lengthOrStride < minimumStride || lengthOrStride&recordStrideAlignmentMask != 0 {
			return 0, 0, ErrInvalidDirectory
		}
		return lengthOrStride, uint64(count) * uint64(lengthOrStride), nil
	case SectionKindFixedVector:
		if lengthOrStride == 0 || lengthOrStride != spec.Stride {
			return 0, 0, ErrInvalidDirectory
		}
		return lengthOrStride, uint64(count) * uint64(lengthOrStride), nil
	case SectionKindStringSlab, SectionKindBlobSlab:
		entryWidth := uint64(slabOffsetStep(flags&SectionFlagOffsets16 != 0)) //nolint:gosec // G115: slabOffsetStep returns 2 or 4
		if (uint64(count)+1)*entryWidth > uint64(lengthOrStride) {
			return 0, 0, ErrBoundsViolation
		}
		return 0, uint64(lengthOrStride), nil
	default:
		return 0, 0, ErrInvalidDirectory
	}
}

// trustedSpecMinStride returns the epoch-0 minimum record stride for spec.
//
// Takes spec (*SectionSpec) which describes a record table slot.
//
// Returns uint32 which holds spec.Strides[0] when present or spec.Stride otherwise.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-DIR
func trustedSpecMinStride(spec *SectionSpec) uint32 {
	if len(spec.Strides) > 0 {
		return spec.Strides[0]
	}
	return spec.Stride
}

// findSectionSpecSlot binary-searches sorted specs for sectionID.
//
// Takes specs ([]SectionSpec) which is sorted by ascending ID.
// Takes sectionID (uint16) which identifies the section to find.
//
// Returns int which indexes specs or is -1 when sectionID is absent.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-DIR
func findSectionSpecSlot(specs []SectionSpec, sectionID uint16) int {
	low, high := 0, len(specs)
	for low < high {
		middle := low + (high-low)/2
		if specs[middle].ID < sectionID {
			low = middle + 1
		} else {
			high = middle
		}
	}
	if low < len(specs) && specs[low].ID == sectionID {
		return low
	}
	return -1
}
