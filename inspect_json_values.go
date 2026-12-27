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

package periwinkle

import (
	"encoding/binary"
	"fmt"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

const (
	// inspectWidth1 is the byte width of an 8-bit value.
	inspectWidth1 = 1

	// inspectWidth2 is the byte width of a 16-bit value.
	inspectWidth2 = 2

	// inspectWidth4 is the byte width of a 32-bit value.
	inspectWidth4 = 4

	// inspectWidth8 is the byte width of a 64-bit value.
	inspectWidth8 = 8

	// inspectRefWidth is the byte width of a string, blob or record reference.
	inspectRefWidth = inspectWidth4

	// inspectUnionPaddingEnd is the last padding byte between a union tag and its payload.
	inspectUnionPaddingEnd = 3

	// inspectSliceWidth is the byte width of a (start, count) slice or map field.
	inspectSliceWidth = 8

	// inspectUnionWidth is the byte width of a tagged union slot.
	inspectUnionWidth = 8

	// inspectUnionPayloadOffset locates the 4-byte payload inside a union slot.
	inspectUnionPayloadOffset = 4

	// inspectUnionTagNone is the union tag that marks an empty slot.
	inspectUnionTagNone = 0

	// inspectMaxUint8 is the largest canonical 8-bit union payload.
	inspectMaxUint8 = 0xFF

	// inspectMaxUint16 is the largest canonical 16-bit union payload.
	inspectMaxUint16 = 0xFFFF

	// inspectSlotBits is the number of section slots indexed by a bitmap word.
	inspectSlotBits = 64

	// inspectBitsPerByte converts presence mask bytes to bits.
	inspectBitsPerByte = 8
)

// inspectVectorTarget names one slice target section whose elements need value checks.
type inspectVectorTarget struct {
	// elementType indexes the element descriptor in wire.JSONSchema.Types.
	elementType uint16

	// slot locates the vector section in the frame directory.
	slot uint16

	// isRefVector reports that record elements are stored as 4-byte references.
	isRefVector bool
}

// inspectValueChecker checks every stored value of a frame against the schema before the
// frame is rendered as JSON.
//
// The JSON walker only reads values reachable from the root and renders some invalid
// values, such as out-of-range string references, as empty output. The checker walks
// every record row and vector element once so that such frames fail instead.
type inspectValueChecker struct {
	// definition supplies record epochs, padding and enum openness.
	definition *schema.Schema

	// jsonSchema supplies the field layout used for rendering.
	jsonSchema *wire.JSONSchema

	// verifier checks referenced dynamic value trees when the schema uses value.
	verifier *wire.ValueVerifier

	// frame supplies the verified frame bytes, sections and slab counts.
	frame wire.JSONFrame

	// maxSliceLength caps the element count of each slice or map field when non-zero.
	maxSliceLength uint32

	// strict rejects unknown values of open enums and non-zero starts on empty slices.
	strict bool
}

// checkFrame checks record tables and slice vectors in order.
//
// Takes vectors ([]inspectVectorTarget) which lists the slice target sections.
//
// Returns error which reports the first invalid value, reference or padding byte.
//
//rocq:requires self != nil && self.definition != nil && self.jsonSchema != nil claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkFrame(vectors []inspectVectorTarget) error {
	for recordIndex := range c.jsonSchema.Records {
		record := &c.jsonSchema.Records[recordIndex]
		if err := c.checkRecordTable(recordIndex, record.Slot); err != nil {
			return err
		}
	}
	for index := range vectors {
		if err := c.checkVector(&vectors[index]); err != nil {
			return err
		}
	}
	return nil
}

// checkRecordTable checks every row of one record table.
//
// Takes recordIndex (int) which indexes the record in both schemas.
// Takes slot (uint16) which locates the table in the frame directory.
//
// Returns error which reports the first invalid row.
//
//rocq:requires self != nil && self.definition != nil && self.jsonSchema != nil claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkRecordTable(recordIndex int, slot uint16) error {
	meta, ok := c.section(slot)
	if !ok {
		return nil
	}
	if recordIndex < 0 || recordIndex >= len(c.definition.Records) || recordIndex >= len(c.jsonSchema.Records) {
		return wire.ErrInvalidValue
	}
	if !inspectRowsFit(c.frame.Buffer, meta) {
		return wire.ErrBoundsViolation
	}
	for rowIndex := range meta.Count {
		rowOffset := uint64(meta.Offset) + uint64(rowIndex)*uint64(meta.Stride)
		if err := c.checkRecordRow(recordIndex, rowOffset, meta.Stride); err != nil {
			return fmt.Errorf("record %q row %d: %w", c.definition.Records[recordIndex].Name, rowIndex, err)
		}
	}
	return nil
}

// checkRecordRow checks the padding, presence mask and fields of one record row.
//
// Takes recordIndex (int) which indexes the record in both schemas.
// Takes rowOffset (uint64) which locates the row in the frame.
// Takes stride (uint32) which gives the row width written by the encoder.
//
// Returns error which reports the first invalid byte or value in the row.
//
//rocq:requires self != nil && self.definition != nil && self.jsonSchema != nil claim=P-INSPECT-JSON
//rocq:requires recordIndex >= 0 && recordIndex < len(self.definition.Records) && recordIndex < len(self.jsonSchema.Records) claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkRecordRow(recordIndex int, rowOffset uint64, stride uint32) error {
	if err := c.checkRecordEpochs(&c.definition.Records[recordIndex], rowOffset, stride); err != nil {
		return err
	}
	fields := c.jsonSchema.Records[recordIndex].Fields
	for index := range fields {
		field := &fields[index]
		if field.EpochEnd > 0 && stride < field.EpochEnd {
			continue
		}
		if field.HasBitmask && !c.bitSet(rowOffset+uint64(field.BitmaskOffset), uint32(field.BitmaskSize), field.BitmaskBit) {
			continue
		}
		if err := c.checkValue(&field.Type, rowOffset+uint64(field.Offset)); err != nil {
			return fmt.Errorf("field %q: %w", field.Name, err)
		}
	}
	return nil
}

// checkRecordEpochs checks the padding and presence mask of every epoch the row holds.
//
// Takes declaration (*schema.RecordDeclaration) which supplies the epoch layouts.
// Takes rowOffset (uint64) which locates the row in the frame.
// Takes stride (uint32) which gives the row width written by the encoder.
//
// Returns error which reports the first non-zero padding byte or unused presence bit.
//
//rocq:requires self != nil && declaration != nil claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkRecordEpochs(declaration *schema.RecordDeclaration, rowOffset uint64, stride uint32) error {
	for epochIndex := range declaration.Epochs {
		epoch := &declaration.Epochs[epochIndex]
		if epochIndex > 0 && stride < epoch.EndOffset {
			return nil
		}
		if err := c.checkPads(rowOffset, epoch.Pads); err != nil {
			return err
		}
		if err := c.checkPresenceMask(rowOffset, epoch); err != nil {
			return err
		}
	}
	return nil
}

// checkPresenceMask rejects presence bits that no field uses.
//
// Takes rowOffset (uint64) which locates the row in the frame.
// Takes epoch (*schema.EpochLayout) which describes the mask position and field count.
//
// Returns error which is wire.ErrNonCanonical when an unused bit is set.
//
//rocq:requires self != nil && epoch != nil claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkPresenceMask(rowOffset uint64, epoch *schema.EpochLayout) error {
	if epoch.BitmaskSize == 0 {
		return nil
	}
	if rowOffset > uint64(len(c.frame.Buffer)) || epoch.BitmaskSize > inspectWidth8 {
		return wire.ErrBoundsViolation
	}
	if uint32(epoch.BitmaskFieldCount) >= epoch.BitmaskSize*inspectBitsPerByte {
		return nil
	}
	mask, ok := readUintBits(c.frame.Buffer, rowOffset+uint64(epoch.BitmaskOffset), epoch.BitmaskSize)
	if !ok {
		return wire.ErrBoundsViolation
	}
	if mask>>epoch.BitmaskFieldCount != 0 {
		return fmt.Errorf("unused presence bits set: %w", wire.ErrNonCanonical)
	}
	return nil
}

// checkVector checks every element of one slice target section.
//
// Takes target (*inspectVectorTarget) which describes the section and element type.
//
// Returns error which reports the first invalid element.
//
//rocq:requires self != nil && self.definition != nil && self.jsonSchema != nil && target != nil claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkVector(target *inspectVectorTarget) error {
	if int(target.elementType) >= len(c.jsonSchema.Types) {
		return wire.ErrInvalidValue
	}
	elementSpec := &c.jsonSchema.Types[target.elementType]
	if elementSpec.Kind == wire.JSONKindRecord && !target.isRefVector {
		return c.checkRecordVector(int(elementSpec.TargetIndex), target.slot)
	}
	meta, ok := c.section(target.slot)
	if !ok {
		return nil
	}
	if !inspectRowsFit(c.frame.Buffer, meta) {
		return wire.ErrBoundsViolation
	}
	required := *elementSpec
	required.Optional = false
	for index := range meta.Count {
		elementOffset := uint64(meta.Offset) + uint64(index)*uint64(meta.Stride)
		if err := c.checkValue(&required, elementOffset); err != nil {
			return fmt.Errorf("vector slot %d element %d: %w", target.slot, index, err)
		}
	}
	return nil
}

// checkRecordVector checks a slice target section that stores record rows inline.
//
// Takes recordIndex (int) which indexes the element record.
// Takes slot (uint16) which locates the vector section.
//
// Returns error which reports the first invalid row.
//
//rocq:requires self != nil && self.definition != nil && self.jsonSchema != nil claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkRecordVector(recordIndex int, slot uint16) error {
	if recordIndex < 0 || recordIndex >= len(c.jsonSchema.Records) {
		return wire.ErrInvalidValue
	}
	if c.jsonSchema.Records[recordIndex].Slot == slot {
		return nil
	}
	return c.checkRecordTable(recordIndex, slot)
}

// checkValue checks one stored value at byteOffset.
//
// Takes spec (*wire.JSONTypeSpec) which describes the stored type.
// Takes byteOffset (uint64) which locates the value in the frame.
//
// Returns error which reports an invalid value, reference or padding byte.
//
//rocq:requires self != nil && self.definition != nil && self.jsonSchema != nil && spec != nil claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkValue(spec *wire.JSONTypeSpec, byteOffset uint64) error {
	switch spec.Kind {
	case wire.JSONKindBool:
		if byteOffset >= uint64(len(c.frame.Buffer)) {
			return wire.ErrBoundsViolation
		}
		if c.frame.Buffer[byteOffset] > 1 {
			return fmt.Errorf("invalid bool: %w", wire.ErrInvalidValue)
		}
	case wire.JSONKindString:
		return c.checkSlabRef(byteOffset, c.frame.StringCount, "string")
	case wire.JSONKindBytes:
		return c.checkSlabRef(byteOffset, c.frame.BlobCount, "blob")
	case wire.JSONKindEnum:
		return c.checkEnumAt(spec.TargetIndex, byteOffset)
	case wire.JSONKindStruct:
		return c.checkStruct(spec.TargetIndex, byteOffset)
	case wire.JSONKindArray:
		return c.checkArray(spec, byteOffset)
	case wire.JSONKindUnion:
		return c.checkUnion(spec.TargetIndex, byteOffset)
	case wire.JSONKindRecord:
		reference, ok := readReference(c.frame.Buffer, byteOffset)
		if !ok {
			return wire.ErrBoundsViolation
		}
		return c.checkRecordRef(spec.TargetIndex, reference, spec.Optional)
	case wire.JSONKindSlice, wire.JSONKindMap:
		return c.checkRange(spec, byteOffset)
	case wire.JSONKindValue:
		reference, ok := readReference(c.frame.Buffer, byteOffset)
		if !ok {
			return wire.ErrBoundsViolation
		}
		return c.checkDynamicValue(reference)
	case wire.JSONKindUnit, wire.JSONKindU8, wire.JSONKindI8, wire.JSONKindU16, wire.JSONKindI16,
		wire.JSONKindU32, wire.JSONKindI32, wire.JSONKindU64, wire.JSONKindI64, wire.JSONKindF32,
		wire.JSONKindF64:
	}
	return nil
}

// checkSlabRef checks that a 4-byte slab reference is zero or names an entry.
//
// Takes byteOffset (uint64) which locates the reference.
// Takes count (uint32) which gives the number of slab entries.
// Takes label (string) which names the slab in errors.
//
// Returns error which is wire.ErrBoundsViolation for an out-of-range reference.
//
//rocq:requires self != nil claim=P-INSPECT-JSON
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (c *inspectValueChecker) checkSlabRef(byteOffset uint64, count uint32, label string) error {
	reference, ok := readReference(c.frame.Buffer, byteOffset)
	if !ok {
		return wire.ErrBoundsViolation
	}
	if reference > count {
		return fmt.Errorf("%s reference %d exceeds %d entries: %w", label, reference, count, wire.ErrBoundsViolation)
	}
	return nil
}

// checkEnumAt reads and checks one stored enum value.
//
// Takes enumIndex (uint16) which indexes the enum in both schemas.
// Takes byteOffset (uint64) which locates the value.
//
// Returns error which reports a value outside the declared set.
//
//rocq:requires self != nil && self.jsonSchema != nil && self.definition != nil claim=P-INSPECT-JSON
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (c *inspectValueChecker) checkEnumAt(enumIndex uint16, byteOffset uint64) error {
	if int(enumIndex) >= len(c.jsonSchema.Enums) || int(enumIndex) >= len(c.definition.Enums) {
		return wire.ErrInvalidValue
	}
	width := jsonKindWidth(c.jsonSchema.Enums[enumIndex].Underlying)
	bits, ok := readUintBits(c.frame.Buffer, byteOffset, width)
	if !ok {
		return wire.ErrBoundsViolation
	}
	return c.checkEnumBits(enumIndex, bits)
}

// checkEnumBits checks raw enum bits against the declared values.
//
// Open enums accept unknown values unless strict mode is on.
//
// Takes enumIndex (uint16) which indexes the enum in both schemas.
// Takes bits (uint64) which holds the raw stored value.
//
// Returns error which is wire.ErrInvalidValue for a rejected value.
//
//rocq:requires self != nil && self.jsonSchema != nil && self.definition != nil claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkEnumBits(enumIndex uint16, bits uint64) error {
	if int(enumIndex) >= len(c.jsonSchema.Enums) || int(enumIndex) >= len(c.definition.Enums) {
		return wire.ErrInvalidValue
	}
	if c.definition.Enums[enumIndex].Open && !c.strict {
		return nil
	}
	enumSpec := &c.jsonSchema.Enums[enumIndex]
	for index := range enumSpec.Entries {
		if enumSpec.Entries[index].Value == bits {
			return nil
		}
	}
	return fmt.Errorf("unknown %s value %d: %w", enumSpec.Name, bits, wire.ErrInvalidValue)
}

// checkStruct checks the padding and fields of one inline struct.
//
// Takes structIndex (uint16) which indexes the struct in both schemas.
// Takes byteOffset (uint64) which locates the struct.
//
// Returns error which reports the first invalid byte or value.
//
//rocq:requires self != nil && self.jsonSchema != nil && self.definition != nil claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkStruct(structIndex uint16, byteOffset uint64) error {
	if int(structIndex) >= len(c.jsonSchema.Structs) || int(structIndex) >= len(c.definition.Structs) {
		return wire.ErrInvalidValue
	}
	spec := &c.jsonSchema.Structs[structIndex]
	if !inspectSpan(c.frame.Buffer, byteOffset, uint64(spec.Size)) {
		return wire.ErrBoundsViolation
	}
	if err := c.checkPads(byteOffset, c.definition.Structs[structIndex].Pads); err != nil {
		return err
	}
	for index := range spec.Fields {
		field := &spec.Fields[index]
		if err := c.checkValue(&field.Type, byteOffset+uint64(field.Offset)); err != nil {
			return fmt.Errorf("field %q: %w", field.Name, err)
		}
	}
	return nil
}

// inspectArrayChecks counts distinct element locations in a fixed array.
//
// Elements without data occupy zero bytes. They all share one type and offset, so checking
// the first element covers the entire array.
//
// Takes length (uint32) which counts the declared elements.
// Takes stride (uint32) which gives their byte spacing.
//
// Returns uint32 which counts the positions to inspect.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline callers=inspectValueChecker.checkArray claim=P-PERF-INLINE
//rocq:nopanic claim=P-INSPECT-JSON
//rocq:ensures stride != 0 ==> result == length claim=P-INSPECT-JSON
//rocq:ensures length == 0 ==> result == 0 claim=P-INSPECT-JSON
//rocq:ensures length != 0 && stride == 0 ==> result == 1 claim=P-INSPECT-JSON
func inspectArrayChecks(length, stride uint32) uint32 {
	if stride == 0 {
		return min(length, 1)
	}
	return length
}

// checkArray checks every element of one inline fixed-length array.
//
// Takes spec (*wire.JSONTypeSpec) which describes the array.
// Takes byteOffset (uint64) which locates the first element.
//
// Returns error which reports the first invalid element.
//
//rocq:requires self != nil && self.definition != nil && self.jsonSchema != nil && spec != nil claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkArray(spec *wire.JSONTypeSpec, byteOffset uint64) error {
	if int(spec.TargetIndex) >= len(c.jsonSchema.Types) {
		return wire.ErrInvalidValue
	}
	if !inspectSpan(c.frame.Buffer, byteOffset, uint64(spec.ArrayLen)*uint64(spec.ElemStride)) {
		return wire.ErrBoundsViolation
	}
	elementSpec := &c.jsonSchema.Types[spec.TargetIndex]
	for index := range inspectArrayChecks(spec.ArrayLen, spec.ElemStride) {
		if err := c.checkValue(elementSpec, byteOffset+uint64(index)*uint64(spec.ElemStride)); err != nil {
			return fmt.Errorf("element %d: %w", index, err)
		}
	}
	return nil
}

// checkUnion checks the tag, padding and payload of one union slot.
//
// Takes unionIndex (uint16) which indexes the union in wire.JSONSchema.Unions.
// Takes byteOffset (uint64) which locates the slot.
//
// Returns error which reports an unknown tag, padding bytes or an invalid payload.
//
//rocq:requires self != nil && self.definition != nil && self.jsonSchema != nil claim=P-INSPECT-JSON
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (c *inspectValueChecker) checkUnion(unionIndex uint16, byteOffset uint64) error {
	if int(unionIndex) >= len(c.jsonSchema.Unions) {
		return wire.ErrInvalidValue
	}
	if byteOffset > uint64(len(c.frame.Buffer)) {
		return wire.ErrBoundsViolation
	}
	slot := c.frame.Buffer[byteOffset:]
	if len(slot) < inspectUnionWidth {
		return wire.ErrBoundsViolation
	}
	if slot[1] != 0 || slot[2] != 0 || slot[inspectUnionPaddingEnd] != 0 {
		return fmt.Errorf("non-zero union padding: %w", wire.ErrNonCanonical)
	}
	tag := slot[0]
	payload := binary.LittleEndian.Uint32(slot[inspectUnionPayloadOffset:])
	if tag == inspectUnionTagNone {
		if payload != 0 {
			return fmt.Errorf("empty union with payload: %w", wire.ErrNonCanonical)
		}
		return nil
	}
	unionSpec := &c.jsonSchema.Unions[unionIndex]
	for index := range unionSpec.Variants {
		variant := &unionSpec.Variants[index]
		if variant.Tag == tag {
			if err := c.checkUnionPayload(&variant.Payload, payload); err != nil {
				return fmt.Errorf("variant %q: %w", variant.Name, err)
			}
			return nil
		}
	}
	return fmt.Errorf("unknown union tag %d: %w", tag, wire.ErrInvalidValue)
}

// checkUnionPayload checks the 4-byte payload of one union variant.
//
// Takes spec (*wire.JSONTypeSpec) which describes the payload type.
// Takes payload (uint32) which holds the stored payload.
//
// Returns error which reports an invalid or non-canonical payload.
//
//rocq:requires self != nil && self.definition != nil && self.jsonSchema != nil && spec != nil claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkUnionPayload(spec *wire.JSONTypeSpec, payload uint32) error {
	switch spec.Kind {
	case wire.JSONKindUnit:
		if payload != 0 {
			return fmt.Errorf("unit variant with payload: %w", wire.ErrNonCanonical)
		}
	case wire.JSONKindBool:
		if payload > 1 {
			return fmt.Errorf("invalid bool: %w", wire.ErrInvalidValue)
		}
	case wire.JSONKindU8, wire.JSONKindI8:
		if payload > inspectMaxUint8 {
			return fmt.Errorf("wide 8-bit payload: %w", wire.ErrNonCanonical)
		}
	case wire.JSONKindU16, wire.JSONKindI16:
		if payload > inspectMaxUint16 {
			return fmt.Errorf("wide 16-bit payload: %w", wire.ErrNonCanonical)
		}
	case wire.JSONKindEnum:
		return c.checkEnumBits(spec.TargetIndex, uint64(payload))
	case wire.JSONKindString:
		if payload > c.frame.StringCount {
			return fmt.Errorf("string reference %d exceeds %d entries: %w", payload, c.frame.StringCount, wire.ErrBoundsViolation)
		}
	case wire.JSONKindBytes:
		if payload > c.frame.BlobCount {
			return fmt.Errorf("blob reference %d exceeds %d entries: %w", payload, c.frame.BlobCount, wire.ErrBoundsViolation)
		}
	case wire.JSONKindRecord:
		return c.checkRecordRef(spec.TargetIndex, payload, false)
	case wire.JSONKindValue:
		return c.checkDynamicValue(payload)
	case wire.JSONKindU32, wire.JSONKindI32, wire.JSONKindU64, wire.JSONKindI64, wire.JSONKindF32,
		wire.JSONKindF64, wire.JSONKindStruct, wire.JSONKindArray, wire.JSONKindSlice, wire.JSONKindMap,
		wire.JSONKindUnion:
	}
	return nil
}

// checkRecordRef checks that a one-based record reference names a stored row.
//
// Takes recordIndex (uint16) which indexes the target record.
// Takes reference (uint32) which holds the stored reference.
// Takes optional (bool) which allows a zero reference.
//
// Returns error which is wire.ErrBoundsViolation for a zero or out-of-range reference.
//
//rocq:requires self != nil && self.jsonSchema != nil claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkRecordRef(recordIndex uint16, reference uint32, optional bool) error {
	if reference == 0 {
		if optional {
			return nil
		}
		return fmt.Errorf("zero record reference: %w", wire.ErrBoundsViolation)
	}
	if int(recordIndex) >= len(c.jsonSchema.Records) {
		return wire.ErrInvalidValue
	}
	meta, ok := c.section(c.jsonSchema.Records[recordIndex].Slot)
	if !ok || reference > meta.Count {
		return fmt.Errorf("record reference %d out of range: %w", reference, wire.ErrBoundsViolation)
	}
	return nil
}

// checkRange checks that a (start, count) slice or map field stays inside its section.
//
// Takes spec (*wire.JSONTypeSpec) which names the target section.
// Takes byteOffset (uint64) which locates the field.
//
// Returns error which is wire.ErrBoundsViolation for a range outside the section.
//
//rocq:requires self != nil && spec != nil claim=P-INSPECT-JSON
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (c *inspectValueChecker) checkRange(spec *wire.JSONTypeSpec, byteOffset uint64) error {
	if byteOffset > uint64(len(c.frame.Buffer)) {
		return wire.ErrBoundsViolation
	}
	slot := c.frame.Buffer[byteOffset:]
	if len(slot) < inspectSliceWidth {
		return wire.ErrBoundsViolation
	}
	start := binary.LittleEndian.Uint32(slot)
	count := binary.LittleEndian.Uint32(slot[inspectRefWidth:])
	if count == 0 {
		if c.strict && start != 0 {
			return fmt.Errorf("empty slice has non-zero start %d: %w", start, wire.ErrNonCanonical)
		}
		return nil
	}
	if c.maxSliceLength > 0 && count > c.maxSliceLength {
		return fmt.Errorf("slice length %d exceeds limit %d: %w", count, c.maxSliceLength, wire.ErrLimitExceeded)
	}
	meta, ok := c.section(spec.TargetSlot)
	if !ok || uint64(start)+uint64(count) > uint64(meta.Count) {
		return fmt.Errorf("range %d+%d out of bounds: %w", start, count, wire.ErrBoundsViolation)
	}
	return nil
}

// checkPads rejects non-zero bytes in padding spans.
//
// Takes baseOffset (uint64) which locates the containing row or struct.
// Takes pads ([]schema.PadSpan) which lists the spans relative to baseOffset.
//
// Returns error which is wire.ErrNonCanonical for a non-zero padding byte.
//
//rocq:requires self != nil claim=P-INSPECT-JSON
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (c *inspectValueChecker) checkPads(baseOffset uint64, pads []schema.PadSpan) error {
	if baseOffset > uint64(len(c.frame.Buffer)) {
		return wire.ErrBoundsViolation
	}
	for index := range pads {
		start := baseOffset + uint64(pads[index].Offset)
		end := start + uint64(pads[index].Length)
		if end > uint64(len(c.frame.Buffer)) {
			return wire.ErrBoundsViolation
		}
		for _, value := range c.frame.Buffer[start:end] {
			if value != 0 {
				return fmt.Errorf("non-zero padding at byte %d: %w", start, wire.ErrNonCanonical)
			}
		}
	}
	return nil
}

// bitSet reports whether one presence bit is set.
//
// Takes maskOffset (uint64) which locates the presence mask.
// Takes size (uint32) which gives the mask width in bytes.
// Takes bit (uint8) which selects the bit.
//
// Returns bool which is true when the bit is set and the mask is readable.
//
//rocq:requires self != nil claim=P-INSPECT-JSON
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline callers=inspectValueChecker.checkRecordRow claim=P-PERF-INLINE
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (c *inspectValueChecker) bitSet(maskOffset uint64, size uint32, bit uint8) bool {
	if size > inspectWidth8 || uint32(bit) >= size*inspectBitsPerByte || size&(size-1) != 0 || !inspectSpan(c.frame.Buffer, maskOffset, uint64(size)) {
		return false
	}
	index := maskOffset + uint64(bit/inspectBitsPerByte)
	return index < uint64(len(c.frame.Buffer)) && c.frame.Buffer[index]&(1<<(bit%inspectBitsPerByte)) != 0
}

// section returns the metadata of a present section.
//
// Takes slot (uint16) which locates the section in the directory.
//
// Returns wire.SectionMeta which describes the section.
// Returns bool which is false when the slot is unknown or the section is absent.
//
//rocq:requires self != nil claim=P-INSPECT-JSON
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline callers=inspectValueChecker.checkRecordTable,inspectValueChecker.checkVector,inspectValueChecker.checkRange,inspectValueChecker.checkRecordRef claim=P-PERF-INLINE
func (c *inspectValueChecker) section(slot uint16) (wire.SectionMeta, bool) {
	if int(slot) >= len(c.frame.Sections) || !c.frame.Sections[slot].Present {
		return wire.SectionMeta{}, false
	}
	return c.frame.Sections[slot], true
}

// buildInspectVectorTargets lists each distinct slice target section once.
//
// Takes jsonSchema (*wire.JSONSchema) which supplies the record field layouts.
//
// Returns []inspectVectorTarget which holds one entry per distinct section slot.
//
//rocq:requires jsonSchema != nil claim=P-INSPECT-JSON
func buildInspectVectorTargets(jsonSchema *wire.JSONSchema) []inspectVectorTarget {
	var seen [wire.DefaultMaxSections / inspectSlotBits]uint64
	count := markInspectSlots(jsonSchema, seen[:])
	if count < 0 {
		return wideInspectVectors(jsonSchema)
	}
	return takeInspectSlots(jsonSchema, seen[:], count)
}

// wideInspectVectors lists the targets of a schema with slots past the default limit.
//
// Its bitmap covers every 16-bit slot. A separate function keeps that bitmap off the stack
// of buildInspectVectorTargets.
//
// Takes jsonSchema (*wire.JSONSchema) which describes the record fields.
//
// Returns []inspectVectorTarget which holds one entry per distinct section slot.
//
//rocq:requires jsonSchema != nil claim=P-INSPECT-JSON
func wideInspectVectors(jsonSchema *wire.JSONSchema) []inspectVectorTarget {
	var seen [1 << 16 / inspectSlotBits]uint64
	count := markInspectSlots(jsonSchema, seen[:])
	return takeInspectSlots(jsonSchema, seen[:], count)
}

// markInspectSlots marks and counts the distinct slice slots.
//
// Takes jsonSchema (*wire.JSONSchema) which describes the record fields.
// Takes seen ([]uint64) which is an empty bitmap that receives one bit per slot.
//
// Returns int which counts the marked slots, or is -1 when a slot does not fit in seen.
//
//rocq:requires jsonSchema != nil claim=P-INSPECT-JSON
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func markInspectSlots(jsonSchema *wire.JSONSchema, seen []uint64) int {
	count := 0
	for recordIndex := range jsonSchema.Records {
		fields := jsonSchema.Records[recordIndex].Fields
		for index := range fields {
			spec := &fields[index].Type
			if spec.Kind != wire.JSONKindSlice {
				continue
			}
			word, mask := spec.TargetSlot/inspectSlotBits, uint64(1)<<(spec.TargetSlot%inspectSlotBits)
			if int(word) >= len(seen) {
				return -1
			}
			if seen[word]&mask == 0 {
				seen[word] |= mask
				count++
			}
		}
	}
	return count
}

// takeInspectSlots builds one target for each slot that markInspectSlots marked.
//
// It clears a bit on first use, so the first declaration describes a shared vector.
//
// Takes jsonSchema (*wire.JSONSchema) which describes the record fields.
// Takes seen ([]uint64) which holds all selected slots.
// Takes count (int) which is the number of set bits in seen.
//
// Returns []inspectVectorTarget which holds the targets in declaration order.
//
//rocq:requires jsonSchema != nil && count >= 0 claim=P-INSPECT-JSON
func takeInspectSlots(jsonSchema *wire.JSONSchema, seen []uint64, count int) []inspectVectorTarget {
	if count == 0 {
		return nil
	}
	targets := make([]inspectVectorTarget, 0, count)
	for recordIndex := range jsonSchema.Records {
		fields := jsonSchema.Records[recordIndex].Fields
		for index := range fields {
			spec := &fields[index].Type
			if spec.Kind != wire.JSONKindSlice {
				continue
			}
			word, mask := spec.TargetSlot/inspectSlotBits, uint64(1)<<(spec.TargetSlot%inspectSlotBits)
			if seen[word]&mask == 0 {
				continue
			}
			seen[word] &^= mask
			targets = append(targets, inspectVectorTarget{elementType: spec.TargetIndex, slot: spec.TargetSlot, isRefVector: spec.IsRefVector})
		}
	}
	return targets
}

// jsonKindWidth returns the stored byte width of an integer kind.
//
// Takes kind (wire.JSONKind) which names the integer kind.
//
// Returns uint32 which gives the width in bytes, or 0 for other kinds.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline callers=inspectValueChecker.checkEnumAt claim=P-PERF-INLINE
//rocq:nopanic claim=P-INSPECT-JSON
//rocq:ensures result == 0 || result == 1 || result == 2 || result == 4 || result == 8 claim=P-INSPECT-JSON
func jsonKindWidth(kind wire.JSONKind) uint32 {
	switch kind {
	case wire.JSONKindU8, wire.JSONKindI8, wire.JSONKindBool:
		return inspectWidth1
	case wire.JSONKindU16, wire.JSONKindI16:
		return inspectWidth2
	case wire.JSONKindU32, wire.JSONKindI32, wire.JSONKindF32:
		return inspectWidth4
	case wire.JSONKindU64, wire.JSONKindI64, wire.JSONKindF64:
		return inspectWidth8
	default:
		return 0
	}
}

// readReference reads a little-endian 4-byte reference.
//
// Takes buffer ([]byte) which holds the frame.
// Takes byteOffset (uint64) which locates the reference.
//
// Returns uint32 which holds the reference.
// Returns bool which is false for an out-of-bounds read.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline callers=inspectValueChecker.checkValue,inspectValueChecker.checkSlabRef claim=P-PERF-INLINE
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-INSPECT-JSON
//rocq:ensures result.1 == (byteOffset <= uint64(len(buffer)) && uint64(len(buffer)) - byteOffset >= 4) claim=P-INSPECT-JSON
//rocq:ensures !result.1 ==> result.0 == 0 claim=P-INSPECT-JSON
func readReference(buffer []byte, byteOffset uint64) (uint32, bool) {
	if byteOffset > uint64(len(buffer)) {
		return 0, false
	}
	raw := buffer[byteOffset:]
	if len(raw) < inspectRefWidth {
		return 0, false
	}
	return binary.LittleEndian.Uint32(raw), true
}

// readUintBits reads a little-endian unsigned value of 1, 2, 4 or 8 bytes.
//
// Takes buffer ([]byte) which holds the frame.
// Takes byteOffset (uint64) which locates the value.
// Takes width (uint32) which gives the byte width.
//
// Returns uint64 which holds the value.
// Returns bool which is false for an unsupported width or an out-of-bounds read.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline callers=inspectValueChecker.checkPresenceMask,inspectValueChecker.checkEnumAt claim=P-PERF-INLINE
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-INSPECT-JSON
//rocq:ensures result.1 == ((width == 1 || width == 2 || width == 4 || width == 8) && byteOffset <= uint64(len(buffer)) && uint64(width) <= uint64(len(buffer)) - byteOffset) claim=P-INSPECT-JSON
//rocq:ensures !result.1 ==> result.0 == 0 claim=P-INSPECT-JSON
func readUintBits(buffer []byte, byteOffset uint64, width uint32) (uint64, bool) {
	if byteOffset >= uint64(len(buffer)) {
		return 0, false
	}
	raw := buffer[byteOffset:]
	switch width {
	case inspectWidth1:
		return uint64(raw[0]), true
	case inspectWidth2:
		if len(raw) >= inspectWidth2 {
			return uint64(binary.LittleEndian.Uint16(raw)), true
		}
	case inspectWidth4:
		if len(raw) >= inspectWidth4 {
			return uint64(binary.LittleEndian.Uint32(raw)), true
		}
	case inspectWidth8:
		if len(raw) >= inspectWidth8 {
			return binary.LittleEndian.Uint64(raw), true
		}
	}
	return 0, false
}

// inspectSpan validates a half-open range without forming a wrapping end.
//
// Takes buffer ([]byte) which bounds the range.
// Takes offset (uint64) which is the first byte.
// Takes size (uint64) which counts bytes in the range.
//
// Returns bool which reports whether the entire range fits.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline callers=inspectValueChecker.checkArray,inspectValueChecker.checkStruct,inspectValueChecker.bitSet claim=P-PERF-INLINE
//rocq:nopanic claim=P-INSPECT-JSON
//rocq:ensures result == (size <= uint64(len(buffer)) && offset <= uint64(len(buffer)) - size) claim=P-INSPECT-JSON
func inspectSpan(buffer []byte, offset, size uint64) bool {
	return offset <= uint64(len(buffer)) && size <= uint64(len(buffer))-offset
}

// inspectRowsFit checks the whole table before walking its rows. Count,
// stride and start are uint32, so their product plus the start fits in uint64.
//
// Takes buffer ([]byte) which contains the frame.
// Takes meta (wire.SectionMeta) which gives the location, stride and row count.
//
// Returns bool which reports whether all declared rows fit.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline callers=inspectValueChecker.checkRecordTable,inspectValueChecker.checkVector claim=P-PERF-INLINE
//rocq:nopanic claim=P-INSPECT-JSON
//rocq:ensures meta.Count == 0 ==> result claim=P-INSPECT-JSON
//rocq:ensures meta.Count > 0 && meta.Stride == 0 ==> !result claim=P-INSPECT-JSON
func inspectRowsFit(buffer []byte, meta wire.SectionMeta) bool {
	return meta.Count == 0 || meta.Stride != 0 && uint64(meta.Offset)+uint64(meta.Count)*uint64(meta.Stride) <= uint64(len(buffer))
}
