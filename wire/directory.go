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
	"math"
	"slices"
)

const (
	// recordStrideAlignmentMask selects the low bits a record stride must clear.
	recordStrideAlignmentMask = 7
)

// SectionSpec describes one schema slot for directory verification.
type SectionSpec struct {
	// Strides lists the end offsets of record epochs in ascending order.
	Strides []uint32

	// Stride gives the fixed vector element width, the latest record width (the last entry
	// in Strides) or zero for a slab.
	Stride uint32

	// ID is the section ID of the slot.
	ID uint16

	// Kind is the section kind the slot expects.
	Kind uint8
}

// slabMessages stores diagnostics for one slab kind to avoid allocating on failure.
type slabMessages struct {
	// descriptor reports a wrong kind or a non-zero stride.
	descriptor string

	// count reports an entry count above the limit.
	count string

	// short reports a slab too short for its offset table.
	short string
}

var (
	// stringSlabMessages holds the diagnostics for the string slab.
	stringSlabMessages = slabMessages{
		descriptor: "invalid string slab descriptor",
		count:      "string count exceeds limit",
		short:      "string slab shorter than offset table",
	}

	// blobSlabMessages holds the diagnostics for the blob slab.
	blobSlabMessages = slabMessages{
		descriptor: "invalid blob slab descriptor",
		count:      "blob count exceeds limit",
		short:      "blob slab shorter than offset table",
	}
)

// directoryEntry holds the decoded scalar fields of one directory entry.
type directoryEntry struct {
	// offset is the section's byte offset.
	offset uint64

	// byteLength is the section's byte length.
	byteLength uint64

	// recordCount is the section's record or entry count.
	recordCount uint32

	// recordStride is the section's record stride.
	recordStride uint32

	// id is the section ID.
	id uint16

	// kind is the section kind.
	kind uint8

	// flags holds the section descriptor flags.
	flags uint8
}

// fitsPlacement checks a section's order and aligned range.
//
// Takes bufferLength (uint64) which counts the bytes in the whole frame.
// Takes cursor (uint64) which gives the end of the previous section or directory.
// Takes minimumID (uint32) which gives the lowest ID after earlier descriptors.
//
// Returns bool which reports whether the section is in order and fits the frame.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:nopanic claim=P-WIRE-DIR
//rocq:ensures result ==> c.id != SectionIDReservedMax && uint32(c.id) >= minimumID claim=P-WIRE-DIR
//rocq:ensures result ==> (c.offset & 7) == 0 && c.offset >= cursor && c.offset <= bufferLength && c.byteLength <= bufferLength - c.offset claim=P-WIRE-DIR
//rocq:proof rocq/proofs/wire/directoryEntry_fitsPlacement.v#directoryEntry_fitsPlacement_contract
func (c directoryEntry) fitsPlacement(bufferLength, cursor uint64, minimumID uint32) bool {
	_, inBounds := validateSectionBoundsCore(cursor, c.offset, c.byteLength, bufferLength)
	return inBounds && uint32(c.id) >= minimumID && c.id != SectionIDReservedMax
}

// matchesTableSpec checks a descriptor's table kind, stride, byte length and record
// budget against a schema slot's expected kind and stride.
//
// Takes specKind (uint8) which gives the schema slot's expected section kind.
// Takes specStride (uint32) which gives the schema slot's expected entry stride.
// Takes maxRecordStride (uint32) which caps the allowed record stride.
// Takes maxRecordsTotal (uint64) which caps the total record count across the frame.
// Takes totalRecords (uint64) which counts records already accepted in earlier sections.
//
// Returns bool which reports whether the descriptor satisfies every table constraint.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:nopanic claim=P-WIRE-DIR
//rocq:requires totalRecords <= maxRecordsTotal claim=P-WIRE-DIR
//rocq:ensures result ==> c.kind == specKind && c.recordStride == specStride && c.recordStride > 0 && c.recordStride <= maxRecordStride claim=P-WIRE-DIR
//rocq:ensures result ==> uint64(c.recordCount) * uint64(c.recordStride) == c.byteLength && uint64(c.recordCount) <= maxRecordsTotal - totalRecords claim=P-WIRE-DIR
//rocq:proof rocq/proofs/wire/directoryEntry_matchesTableSpec.v#directoryEntry_matchesTableSpec_contract
func (c directoryEntry) matchesTableSpec(
	specKind uint8,
	specStride, maxRecordStride uint32,
	maxRecordsTotal, totalRecords uint64,
) bool {
	return c.kind == specKind && c.recordStride == specStride &&
		(specKind == SectionKindFixedVector || (specKind == SectionKindRecordTable && c.recordStride&recordStrideAlignmentMask == 0)) &&
		c.recordStride-1 < maxRecordStride &&
		uint64(c.recordCount)*uint64(c.recordStride) == c.byteLength &&
		uint64(c.recordCount) <= maxRecordsTotal-totalRecords
}

// meta describes the section range and shape for a known slot.
//
// Returns SectionMeta which locates the present section.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:nopanic claim=P-WIRE-DIR
//rocq:ensures result.Present && result.Count == c.recordCount && result.Stride == c.recordStride && result.Flags == c.flags claim=P-WIRE-DIR
//rocq:proof rocq/proofs/wire/directoryEntry_meta.v#directoryEntry_meta_contract
func (c directoryEntry) meta() SectionMeta {
	return SectionMeta{
		Offset:     uint32(min(c.offset, math.MaxUint32)),
		ByteLength: uint32(min(c.byteLength, math.MaxUint32)),
		Count:      c.recordCount,
		Stride:     c.recordStride,
		Present:    true,
		Flags:      c.flags,
	}
}

// tableShapeFitsBudget checks whether an unknown record table or fixed vector satisfies
// kind, alignment, byte length and remaining record budget constraints.
//
// Takes maxRecordStride (uint32) which caps the allowed record stride.
// Takes maxRecordsTotal (uint64) which caps the total record count across the frame.
// Takes totalRecords (uint64) which counts records already accepted in earlier sections.
//
// Returns bool which reports whether the section fits within all limits.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:nopanic claim=P-WIRE-DIR
//rocq:requires totalRecords <= maxRecordsTotal claim=P-WIRE-DIR
//rocq:ensures result ==> c.id >= SectionIDFirstSchema && c.recordStride > 0 && c.recordStride <= maxRecordStride claim=P-WIRE-DIR
//rocq:ensures result ==> uint64(c.recordCount) * uint64(c.recordStride) == c.byteLength && uint64(c.recordCount) <= maxRecordsTotal - totalRecords claim=P-WIRE-DIR
//rocq:proof rocq/proofs/wire/directoryEntry_tableShapeFitsBudget.v#directoryEntry_tableShapeFitsBudget_contract
func (c directoryEntry) tableShapeFitsBudget(maxRecordStride uint32, maxRecordsTotal, totalRecords uint64) bool {
	tableKind := c.kind == SectionKindFixedVector || (c.kind == SectionKindRecordTable && c.recordStride&recordStrideAlignmentMask == 0)
	return c.id >= SectionIDFirstSchema && tableKind && c.recordStride-1 < maxRecordStride &&
		uint64(c.recordCount)*uint64(c.recordStride) == c.byteLength &&
		uint64(c.recordCount) <= maxRecordsTotal-totalRecords
}

// holdsRoot reports whether the descriptor is the root record table with at least one
// record.
//
// Takes rootID (uint16) which is the header's root section ID.
//
// Returns bool which is true for a non-empty record table with the root ID.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:nopanic claim=P-WIRE-DIR
//rocq:ensures result == (c.id == rootID && c.kind == SectionKindRecordTable && c.recordCount > 0) claim=P-WIRE-DIR
//rocq:proof rocq/proofs/wire/directoryEntry_holdsRoot.v#directoryEntry_holdsRoot_contract
func (c directoryEntry) holdsRoot(rootID uint16) bool {
	return c.id == rootID && c.kind == SectionKindRecordTable && c.recordCount > 0
}

// directoryCheck carries the fields of one directory entry through the checks.
type directoryCheck struct {
	// limits holds the verification limits.
	limits *VerifyLimits

	// diagnostic receives the failure details, or is nil.
	diagnostic *VerifyDiagnostic

	// totalRecords counts the records and vector elements seen so far.
	totalRecords *uint64

	directoryEntry
}

// classify checks a descriptor and records metadata if the schema recognises its ID.
//
// Takes specs ([]SectionSpec) which describes the schema's slots.
// Takes slot (int) which is the candidate slot from nextSpecFor.
// Takes sections ([]SectionMeta) which receives the metadata of a known section.
//
// Returns error which reports the first violation.
func (c *directoryCheck) classify(specs []SectionSpec, slot int, sections []SectionMeta) error {
	if slot == len(specs) || specs[slot].ID != c.id {
		if c.limits.Mode == VerifyStrictCanonical {
			return c.fail("unknown section in strict mode", ErrInvalidDirectory)
		}
		return c.shape()
	}
	if err := c.known(&specs[slot]); err != nil {
		return err
	}
	sections[slot] = c.meta()
	return nil
}

// canonicalSection checks padding and rejects empty sections in strict mode.
//
// Takes buffer ([]byte) which holds the frame with checked section bounds.
// Takes cursor (uint64) which marks the start of the section's leading padding.
//
// Returns bool which reports whether the padding and record count are valid.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (c *directoryCheck) canonicalSection(buffer []byte, cursor uint64) bool {
	return (c.offset == cursor || AllZero(buffer[cursor:c.offset])) &&
		(c.recordCount != 0 || c.limits.Mode != VerifyStrictCanonical)
}

// matchesTable checks a known descriptor against a fixed vector or record table spec.
//
// The unsigned subtraction rejects zero and checks the maximum stride in one comparison.
//
// Takes spec (*SectionSpec) which describes the section with the same ID.
//
// Returns bool which reports whether the descriptor fits the table spec and limits.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (c *directoryCheck) matchesTable(spec *SectionSpec) bool {
	return c.matchesTableSpec(spec.Kind, spec.Stride, c.limits.MaxRecordStride, c.limits.MaxRecordsTotal, *c.totalRecords)
}

// placement checks a descriptor's position and rejects empty sections in strict mode.
//
// Section ID errors take precedence over alignment errors, followed by non-zero padding,
// invalid bounds and an empty section.
//
// Takes buffer ([]byte) which holds the whole frame.
// Takes descriptorOffset (uint64) which locates the descriptor in the frame.
// Takes cursor (uint64) which is the end of the previous section or directory.
// Takes minimumID (uint32) which gives the lowest ID after earlier descriptors.
//
// Returns error which reports the first violation.
func (c *directoryCheck) placement(buffer []byte, descriptorOffset, cursor uint64, minimumID uint32) error {
	totalLength := uint64(len(buffer))
	if c.id == SectionIDReservedMax || uint32(c.id) < minimumID {
		return directoryFailure(c.diagnostic, c.id, descriptorOffset+descriptorIDOffset, "section IDs not strictly ascending", ErrInvalidDirectory)
	}
	_, inBounds := validateSectionBoundsCore(cursor, c.offset, c.byteLength, totalLength)
	if !inBounds && (c.offset != Align8(cursor) || c.offset > totalLength) {
		return directoryFailure(c.diagnostic, c.id, descriptorOffset+descriptorByteOffsetOffset, "section offset not contiguous 8-byte aligned", ErrInvalidDirectory)
	}
	if c.offset > cursor && !AllZero(buffer[cursor:c.offset]) {
		return directoryFailure(c.diagnostic, c.id, cursor, "non-zero inter-section padding", ErrNonCanonical)
	}
	if !inBounds {
		return directoryFailure(c.diagnostic, c.id, descriptorOffset+descriptorLengthOrStrideOffset, "section exceeds buffer length", ErrBoundsViolation)
	}
	if c.limits.Mode == VerifyStrictCanonical && c.recordCount == 0 {
		return c.fail("empty section forbidden in strict mode", ErrNonCanonical)
	}
	return nil
}

// read loads the fields of one 16-byte section descriptor into the check.
//
// Takes raw (*[SectionDescriptorSize]byte) which holds one descriptor.
func (c *directoryCheck) read(raw *[SectionDescriptorSize]byte) {
	c.kind = raw[descriptorKindOffset]
	c.flags = raw[descriptorFlagsOffset]
	c.id = binary.LittleEndian.Uint16(raw[descriptorIDOffset:descriptorByteOffsetOffset])
	c.offset = uint64(binary.LittleEndian.Uint32(raw[descriptorByteOffsetOffset:descriptorRecordCountOffset]))
	c.recordCount = binary.LittleEndian.Uint32(raw[descriptorRecordCountOffset:descriptorLengthOrStrideOffset])
	lengthOrStride := binary.LittleEndian.Uint32(raw[descriptorLengthOrStrideOffset:SectionDescriptorSize])
	if c.kind == SectionKindRecordTable || c.kind == SectionKindFixedVector {
		c.recordStride = lengthOrStride
		c.byteLength = uint64(c.recordCount) * uint64(c.recordStride)
	} else {
		c.recordStride = 0
		c.byteLength = uint64(lengthOrStride)
	}
}

// tableShapeFits charges entries of a well-formed record table or fixed vector.
//
// Use shape to check other section kinds or diagnose failures.
//
// Returns bool which reports whether the section was accepted and charged.
func (c *directoryCheck) tableShapeFits() bool {
	if !c.tableShapeFitsBudget(c.limits.MaxRecordStride, c.limits.MaxRecordsTotal, *c.totalRecords) {
		return false
	}
	*c.totalRecords += uint64(c.recordCount)
	return true
}

// known checks a descriptor whose ID matches a schema slot.
//
// Takes spec (*SectionSpec) which describes the slot.
//
// Returns error which reports the first violation.
func (c *directoryCheck) known(spec *SectionSpec) error {
	switch spec.Kind {
	case SectionKindStringSlab:
		return c.slab(spec.Kind, &stringSlabMessages, c.limits.MaxStrings)
	case SectionKindBlobSlab:
		return c.slab(spec.Kind, &blobSlabMessages, c.limits.MaxBlobs)
	case SectionKindFixedVector:
		return c.fixedVector(spec)
	case SectionKindRecordTable:
		return c.recordTable(spec)
	default:
		return c.fail("unknown slot", ErrInvalidDirectory)
	}
}

// fixedVector checks the kind, stride and size of a known fixed vector.
//
// Takes spec (*SectionSpec) which gives the element stride.
//
// Returns error which reports the first violation.
func (c *directoryCheck) fixedVector(spec *SectionSpec) error {
	if c.kind != SectionKindFixedVector || c.recordStride != spec.Stride {
		return c.fail("invalid fixed vector kind or stride", ErrInvalidDirectory)
	}
	if c.recordStride > c.limits.MaxRecordStride {
		return c.fail("fixed vector stride exceeds MaxRecordStride", ErrLimitExceeded)
	}
	return c.table("fixed vector byte length mismatch")
}

// recordTable checks the kind, stride and size of a known record table.
//
// Takes spec (*SectionSpec) which lists the accepted strides.
//
// Returns error which reports the first violation.
func (c *directoryCheck) recordTable(spec *SectionSpec) error {
	if c.kind != SectionKindRecordTable || c.recordStride == 0 || c.recordStride&recordStrideAlignmentMask != 0 {
		return c.fail("invalid record table kind or stride", ErrInvalidDirectory)
	}
	if c.recordStride > c.limits.MaxRecordStride {
		return c.fail("record stride exceeds MaxRecordStride", ErrLimitExceeded)
	}
	switch {
	case c.limits.Mode == VerifyStrictCanonical:
		if c.recordStride != spec.Stride {
			return c.fail("non-canonical record stride", ErrNonCanonical)
		}
	case c.recordStride <= spec.Stride:
		if len(spec.Strides) == 0 {
			if c.recordStride != spec.Stride {
				return c.fail("mid-epoch split record stride", ErrInvalidDirectory)
			}
		} else if !slices.Contains(spec.Strides, c.recordStride) {
			return c.fail("mid-epoch split record stride", ErrInvalidDirectory)
		}
	}
	return c.table("record table byte length mismatch")
}

// shape checks a section by its kind alone, without a schema slot.
//
// Compatible mode skips unrecognised nonzero kinds whose IDs are not reserved for a slab.
// Strict mode rejects unrecognised kinds.
//
// Returns error which reports the first violation.
func (c *directoryCheck) shape() error {
	switch c.kind {
	case SectionKindRecordTable:
		return c.unknownRecordTable()
	case SectionKindFixedVector:
		return c.unknownFixedVector()
	case SectionKindStringSlab:
		if c.id != SectionIDStringSlab {
			return c.fail("invalid string slab descriptor", ErrInvalidDirectory)
		}
		return c.slab(SectionKindStringSlab, &stringSlabMessages, c.limits.MaxStrings)
	case SectionKindBlobSlab:
		if c.id != SectionIDBlobSlab {
			return c.fail("invalid blob slab descriptor", ErrInvalidDirectory)
		}
		return c.slab(SectionKindBlobSlab, &blobSlabMessages, c.limits.MaxBlobs)
	default:
		if c.kind == 0 || c.id < SectionIDFirstSchema || c.limits.Mode == VerifyStrictCanonical {
			return c.fail("unsupported v1 section kind", ErrInvalidDirectory)
		}
		return nil
	}
}

// unknownRecordTable checks the stride and size of a record table the schema does not
// declare.
//
// Returns error which reports the first violation.
func (c *directoryCheck) unknownRecordTable() error {
	if c.id < SectionIDFirstSchema || c.recordStride == 0 || c.recordStride&recordStrideAlignmentMask != 0 {
		return c.fail("invalid unknown record stride", ErrInvalidDirectory)
	}
	if c.recordStride > c.limits.MaxRecordStride {
		return c.fail("unknown record stride exceeds limit", ErrLimitExceeded)
	}
	return c.table("unknown record size overflow")
}

// unknownFixedVector checks the stride and size of a fixed vector the schema does not
// declare.
//
// Returns error which reports the first violation.
func (c *directoryCheck) unknownFixedVector() error {
	if c.id < SectionIDFirstSchema || c.recordStride == 0 {
		return c.fail("invalid unknown fixed vector stride", ErrInvalidDirectory)
	}
	if c.recordStride > c.limits.MaxRecordStride {
		return c.fail("unknown fixed vector stride exceeds limit", ErrLimitExceeded)
	}
	return c.table("unknown fixed vector size overflow")
}

// slab checks the kind, entry count, offset width and size of a slab.
//
// Takes kind (uint8) which is the expected slab kind.
// Takes messages (*slabMessages) which supplies the slab's diagnostic messages.
// Takes limit (uint32) which caps the entry count.
//
// Returns error which reports the first violation.
func (c *directoryCheck) slab(kind uint8, messages *slabMessages, limit uint32) error {
	if c.kind != kind || c.recordStride != 0 {
		return c.fail(messages.descriptor, ErrInvalidDirectory)
	}
	if c.recordCount > limit {
		return c.fail(messages.count, ErrLimitExceeded)
	}
	offsets16 := c.flags&SectionFlagOffsets16 != 0
	entrySize := slabEntrySize
	if offsets16 {
		entrySize = slabEntrySize16
	}
	tableBytes := (uint64(c.recordCount) + 1) * entrySize
	if c.byteLength < tableBytes {
		return c.fail(messages.short, ErrBoundsViolation)
	}
	dataBytes := c.byteLength - tableBytes
	if offsets16 && dataBytes > math.MaxUint16 {
		return c.fail("16-bit slab exceeds 65535 data bytes", ErrBoundsViolation)
	}
	if c.limits.Mode == VerifyStrictCanonical && offsets16 != (dataBytes <= math.MaxUint16) {
		return c.fail("non-canonical slab offset width", ErrNonCanonical)
	}
	return nil
}

// table checks a table's length and charges its entries to the frame.
//
// Both factors are uint32, so their product always fits in a uint64.
//
// Takes message (string) which describes a length mismatch.
//
// Returns error which reports a length mismatch or an exhausted record budget.
func (c *directoryCheck) table(message string) error {
	if uint64(c.recordCount)*uint64(c.recordStride) != c.byteLength {
		return c.fail(message, ErrBoundsViolation)
	}
	if uint64(c.recordCount) > c.limits.MaxRecordsTotal-*c.totalRecords {
		return c.fail("total records exceed limit", ErrLimitExceeded)
	}
	*c.totalRecords += uint64(c.recordCount)
	return nil
}

// fail reports a directory violation at the section's offset.
//
// Takes message (string) which describes the violation.
// Takes err (error) which is the sentinel to return.
//
// Returns error which is err.
func (c *directoryCheck) fail(message string, err error) error {
	return directoryFailure(c.diagnostic, c.id, c.offset, message, err)
}

// VerifyDirectory checks a frame's section directory against a schema's slots.
//
// Section IDs must increase strictly. Each section starts at the next eight-byte
// boundary. Padding between sections and after the last section must be zero.
//
// A compact root counts as one implicit record table. Strict mode requires the current
// record stride and rejects empty or unknown sections. Compatible mode accepts earlier
// epoch boundaries and wider records. It checks the shape of unknown sections but skips
// unrecognised nonzero kinds with unreserved IDs.
//
// A slab with 16-bit offsets can hold at most 65,535 data bytes. Strict mode requires
// 16-bit offsets when the data fits.
//
// Absent slots keep their previous metadata. Clear reused storage before calling
// VerifyDirectory. A failure can leave metadata for earlier sections in place.
//
// Takes buffer ([]byte) which holds the whole frame with a verified header.
// Takes sectionCount (uint16) which is the header's section count.
// Takes limits (*VerifyLimits) which holds normalised verification limits.
// Takes specs ([]SectionSpec) which describes the schema's slots in ascending ID order.
// Takes sections ([]SectionMeta) which receives metadata for known sections by slot and
// must be at least as long as specs.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which reports the first directory violation, or ErrInvalidValue when
// limits is nil.
//
//rocq:allocates 0 claim=P-WIRE-DIR,P-CODEGEN-PERF
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:borrows buffer claim=P-WIRE-DIR
func VerifyDirectory(buffer []byte, sectionCount uint16, limits *VerifyLimits, specs []SectionSpec, sections []SectionMeta, diagnostic *VerifyDiagnostic) error {
	headerSize, directoryEnd, err := resolveDirectoryBounds(buffer, sectionCount, limits, len(specs), len(sections), diagnostic)
	if err != nil {
		return err
	}
	directory := buffer[headerSize:directoryEnd]
	if len(directory) < SectionDescriptorSize {
		return verifyEmptyDirectory(buffer, headerSize, limits, specs, sections, diagnostic)
	}
	totalLength := uint64(len(buffer))
	cursor := directoryEnd
	var minimumID uint32
	var totalRecords uint64
	nextSpec := 0
	check := directoryCheck{
		limits: limits, diagnostic: diagnostic, totalRecords: &totalRecords,
		offset: 0, byteLength: 0, recordCount: 0, recordStride: 0, id: 0, kind: 0, flags: 0,
	}
	for len(directory) >= SectionDescriptorSize {
		descriptorOffset := directoryEnd - uint64(len(directory))
		raw := (*[SectionDescriptorSize]byte)(directory)
		directory = directory[SectionDescriptorSize:]
		if !validSectionFlags(raw[descriptorKindOffset], raw[descriptorFlagsOffset]) {
			return directoryFailure(diagnostic, 0, descriptorOffset+descriptorFlagsOffset, "unsupported section flags", ErrUnsupportedFlags)
		}
		check.read(raw)
		if !check.fitsPlacement(totalLength, cursor, minimumID) || !check.canonicalSection(buffer, cursor) {
			return check.placement(buffer, descriptorOffset, cursor, minimumID)
		}
		minimumID = uint32(check.id) + 1
		nextSpec = nextSpecFor(specs, nextSpec, check.id)
		if nextSpec < len(specs) && specs[nextSpec].ID == check.id && check.matchesTable(&specs[nextSpec]) {
			totalRecords += uint64(check.recordCount)
			sections[nextSpec] = check.meta()
		} else if err := check.classify(specs, nextSpec, sections); err != nil {
			return err
		}
		cursor = check.offset + check.byteLength
	}
	if !canonicalTailPadding(buffer, cursor) {
		return directoryFailure(diagnostic, 0, cursor, "non-zero or unaligned tail padding", ErrNonCanonical)
	}
	return nil
}

// resolveDirectoryBounds checks that the directory and its metadata fit.
//
// Takes buffer ([]byte) which holds the frame.
// Takes sectionCount (uint16) which counts explicit descriptors.
// Takes limits (*VerifyLimits) which must be present for verification.
// Takes specCount (int) which counts schema slots.
// Takes sectionSliceLen (int) which counts available metadata slots.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns headerSize (uint64) which gives the header length in bytes or zero on failure.
// Returns directoryEnd (uint64) which gives the exclusive directory end or zero on
// failure.
// Returns err (error) which is ErrInvalidValue for nil limits or ErrBoundsViolation for a
// short buffer or too few metadata slots.
func resolveDirectoryBounds(
	buffer []byte,
	sectionCount uint16,
	limits *VerifyLimits,
	specCount int,
	sectionSliceLen int,
	diagnostic *VerifyDiagnostic,
) (headerSize, directoryEnd uint64, err error) {
	if limits == nil {
		return 0, 0, directoryFailure(diagnostic, 0, 0, "missing verification limits", ErrInvalidValue)
	}
	totalLength := uint64(len(buffer))
	if totalLength < ShortHeaderSize {
		return 0, 0, directoryFailure(diagnostic, 0, 0, "directory exceeds buffer length", ErrBoundsViolation)
	}
	headerSize = HeaderByteSize(binary.LittleEndian.Uint16(buffer[headerFlagsOffset:headerTotalLengthOffset]))
	directoryEnd = headerSize + uint64(sectionCount)*uint64(SectionDescriptorSize)
	if directoryEnd > totalLength || sectionSliceLen < specCount {
		return 0, 0, directoryFailure(diagnostic, 0, 0, "directory exceeds buffer length", ErrBoundsViolation)
	}
	return headerSize, directoryEnd, nil
}

// scanDirectoryForSection checks every descriptor before returning the requested section.
//
// It applies the placement and shape rules of VerifyDirectory without a schema, so every
// section is checked by its kind alone.
//
// Takes buffer ([]byte) which holds the frame with a validated header.
// Takes header (*Header) which supplies the parsed frame header.
// Takes sectionID (uint16) which identifies the requested section.
// Takes limits (*VerifyLimits) which supplies the normalised verification settings.
//
// Returns SectionSlice which borrows the requested bytes from the frame on success.
// Returns error which reports the first directory failure or a missing root or requested
// section.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:borrows result.0 from=buffer claim=P-WIRE-DIR
//rocq:requires header != nil && limits != nil claim=P-WIRE-DIR
func scanDirectoryForSection(buffer []byte, header *Header, sectionID uint16, limits *VerifyLimits) (SectionSlice, error) {
	headerSize := HeaderByteSize(header.Flags)
	directoryEnd := headerSize + uint64(header.SectionCount)*uint64(SectionDescriptorSize)
	directory := buffer[headerSize:directoryEnd]
	if len(directory) < SectionDescriptorSize {
		return scanEmptyDirectory(buffer, header, sectionID, limits)
	}
	cursor := directoryEnd
	var (
		target       *[SectionDescriptorSize]byte
		totalRecords uint64
		minimumID    uint32
		foundRoot    bool
	)
	check := directoryCheck{
		limits: limits, diagnostic: nil, totalRecords: &totalRecords,
		offset: 0, byteLength: 0, recordCount: 0, recordStride: 0, id: 0, kind: 0, flags: 0,
	}
	for len(directory) >= SectionDescriptorSize {
		descriptorOffset := directoryEnd - uint64(len(directory))
		raw := (*[SectionDescriptorSize]byte)(directory)
		directory = directory[SectionDescriptorSize:]
		if !validSectionFlags(raw[descriptorKindOffset], raw[descriptorFlagsOffset]) {
			return SectionSlice{}, ErrUnsupportedFlags
		}
		check.read(raw)
		if !check.fitsPlacement(uint64(len(buffer)), cursor, minimumID) || !check.canonicalSection(buffer, cursor) {
			return SectionSlice{}, check.placement(buffer, descriptorOffset, cursor, minimumID)
		}
		if !check.tableShapeFits() {
			if err := check.shape(); err != nil {
				return SectionSlice{}, err
			}
		}
		minimumID = uint32(check.id) + 1
		cursor = check.offset + check.byteLength
		foundRoot = check.holdsRoot(header.RootSectionID) || foundRoot
		if check.id == sectionID {
			target = raw
		}
	}
	return finishDirectoryScan(buffer, cursor, foundRoot, target)
}

// finishDirectoryScan checks the tail padding and the root after a schema-less scan and
// borrows the requested section.
//
// Takes buffer ([]byte) which holds the whole frame.
// Takes cursor (uint64) which is the end of the last section.
// Takes foundRoot (bool) which reports whether the root record table holds a record.
// Takes target (*[SectionDescriptorSize]byte) which holds the requested descriptor, or is
// nil when the frame has no such section.
//
// Returns SectionSlice which borrows the requested bytes from the frame on success.
// Returns error which is ErrNonCanonical for bad tail padding and ErrInvalidDirectory for
// a missing root or section.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:borrows result.0 from=buffer claim=P-WIRE-DIR
func finishDirectoryScan(buffer []byte, cursor uint64, foundRoot bool, target *[SectionDescriptorSize]byte) (SectionSlice, error) {
	if !canonicalTailPadding(buffer, cursor) {
		return SectionSlice{}, ErrNonCanonical
	}
	if !foundRoot || target == nil {
		return SectionSlice{}, ErrInvalidDirectory
	}
	descriptor := decodeSectionDescriptor(target)
	offset := uint64(descriptor.ByteOffset)
	end := offset + uint64(descriptor.ByteLength)
	if end > uint64(len(buffer)) {
		return SectionSlice{}, ErrInvalidDirectory
	}
	return SectionSlice{Data: buffer[offset:end:end], Descriptor: descriptor}, nil
}

// canonicalTailPadding reports whether the bytes after the last section are zero padding
// that ends the buffer on an 8-byte boundary.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes cursor (uint64) which is the end of the last section.
//
// Returns bool which is true when the tail padding is canonical.
func canonicalTailPadding(buffer []byte, cursor uint64) bool {
	totalLength := uint64(len(buffer))
	return Align8(cursor) == totalLength && (cursor >= totalLength || AllZero(buffer[cursor:totalLength]))
}

// nextSpecFor finds the first remaining slot whose ID is at least id.
//
// Takes specs ([]SectionSpec) which describes the schema's slots in ascending ID order.
// Takes cursor (int) which is the index reached for the previous descriptor.
// Takes id (uint16) which is the current descriptor's ID.
//
// Returns int which is the index of the first spec with an ID of at least id, or
// len(specs).
func nextSpecFor(specs []SectionSpec, cursor int, id uint16) int {
	for cursor < len(specs) && specs[cursor].ID < id {
		cursor++
	}
	return cursor
}

// directoryFailure records a directory diagnostic when one is requested.
//
// Takes diagnostic (*VerifyDiagnostic) which receives the details, or is nil.
// Takes sectionID (uint16) which identifies the section.
// Takes byteOffset (uint64) which locates the violation.
// Takes message (string) which describes the violation.
// Takes err (error) which is the sentinel to return.
//
// Returns error which is err.
//
//go:noinline
func directoryFailure(diagnostic *VerifyDiagnostic, sectionID uint16, byteOffset uint64, message string, err error) error {
	if diagnostic != nil {
		*diagnostic = VerifyDiagnostic{Message: message, ByteOffset: byteOffset, RecordIndex: 0, SectionID: sectionID, Phase: PhaseDirectory}
	}
	return err
}
