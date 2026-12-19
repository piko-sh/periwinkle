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
	"encoding/hex"
	"errors"
	"math"
	"strconv"
)

const (
	// jsonDecimalBase formats integer values in base 10.
	jsonDecimalBase = 10

	// jsonBitmaskWidth1 gives the byte width of an 8-bit epoch presence bitmask.
	jsonBitmaskWidth1 = 1

	// jsonBitmaskWidth2 gives the byte width of a 16-bit epoch presence bitmask.
	jsonBitmaskWidth2 = 2

	// jsonBitmaskWidth4 gives the byte width of a 32-bit epoch presence bitmask.
	jsonBitmaskWidth4 = 4

	// jsonBitmaskWidth8 gives the byte width of a 64-bit epoch presence bitmask.
	jsonBitmaskWidth8 = 8

	// jsonNullLiteral holds the canonical JSON null token.
	jsonNullLiteral = "null"

	// jsonMask8 selects the low 8 bits of a raw scalar bit pattern.
	jsonMask8 uint64 = 0xFF

	// jsonMask16 selects the low 16 bits of a raw scalar bit pattern.
	jsonMask16 uint64 = 0xFFFF

	// jsonMask32 selects the low 32 bits of a raw scalar bit pattern.
	jsonMask32 uint64 = 0xFFFFFFFF

	// jsonMask64 selects all 64 bits of a raw scalar bit pattern.
	jsonMask64 uint64 = 0xFFFFFFFFFFFFFFFF

	// jsonSign8 marks the sign bit of an 8-bit two's complement integer.
	jsonSign8 uint64 = 0x80

	// jsonSign16 marks the sign bit of a 16-bit two's complement integer.
	jsonSign16 uint64 = 0x8000

	// jsonSign32 marks the sign bit of a 32-bit two's complement integer.
	jsonSign32 uint64 = 0x80000000

	// jsonSign64 marks the sign bit of a 64-bit two's complement integer.
	jsonSign64 uint64 = 0x8000000000000000
)

// JSONKind selects how a field, element or union payload is decoded from wire bytes.
type JSONKind uint8

const (
	// JSONKindUnit represents a payload-free union variant.
	JSONKindUnit JSONKind = iota

	// JSONKindBool encodes a 1-byte wire Boolean as true or false.
	JSONKindBool

	// JSONKindU8 encodes an unsigned 8-bit integer.
	JSONKindU8

	// JSONKindI8 encodes a signed 8-bit integer.
	JSONKindI8

	// JSONKindU16 encodes a little-endian unsigned 16-bit integer.
	JSONKindU16

	// JSONKindI16 encodes a little-endian signed 16-bit integer.
	JSONKindI16

	// JSONKindU32 encodes a little-endian unsigned 32-bit integer.
	JSONKindU32

	// JSONKindI32 encodes a little-endian signed 32-bit integer.
	JSONKindI32

	// JSONKindU64 encodes a little-endian unsigned 64-bit integer.
	JSONKindU64

	// JSONKindI64 encodes a little-endian signed 64-bit integer.
	JSONKindI64

	// JSONKindF32 encodes a little-endian float32 as a JSON number or quoted non-finite
	// value.
	JSONKindF32

	// JSONKindF64 encodes a little-endian float64 as a JSON number or quoted non-finite
	// value.
	JSONKindF64

	// JSONKindString encodes a 4-byte string slab reference as an escaped JSON string.
	JSONKindString

	// JSONKindBytes encodes a 4-byte blob slab reference as base64 or null.
	JSONKindBytes

	// JSONKindEnum encodes an enumeration by its declared name or Type(value).
	JSONKindEnum

	// JSONKindStruct encodes an inline fixed-layout struct as a JSON object.
	JSONKindStruct

	// JSONKindUnion encodes an 8-byte tagged union slot as {"type":...} or null.
	JSONKindUnion

	// JSONKindRecord encodes a 4-byte record reference as a JSON object or null.
	JSONKindRecord

	// JSONKindArray encodes an inline fixed-length array as a JSON array.
	JSONKindArray

	// JSONKindSlice encodes an 8-byte (start, count) section slice as a JSON array.
	JSONKindSlice

	// JSONKindMap encodes an 8-byte (start, count) desugared map table as a JSON object.
	JSONKindMap

	// JSONKindValue encodes a 4-byte dynamic value reference natively as JSON.
	JSONKindValue
)

// JSONEnumEntry maps one raw integer enum value to its schema member name.
type JSONEnumEntry struct {
	// Name holds the declared schema member name.
	Name string

	// Value holds the raw zero-extended wire bit pattern for this member.
	Value uint64
}

// JSONEnumSpec describes one schema enumeration for reflection-free JSON formatting.
type JSONEnumSpec struct {
	// Name holds the generated Go type name used for unknown open-enum formatting.
	Name string

	// Entries lists all declared enum members.
	Entries []JSONEnumEntry

	// Underlying selects the integer scalar kind (JSONKindU8..JSONKindI64).
	Underlying JSONKind
}

// JSONTypeSpec describes the wire encoding of a field, array element, slice element or
// union payload.
type JSONTypeSpec struct {
	// DefaultString holds the schema default for a required string from a newer epoch.
	DefaultString string

	// DefaultBits holds the raw default bit pattern for a scalar or enum from a newer epoch.
	DefaultBits uint64

	// ElemStride gives the wire byte width of one array or fixed-vector element.
	ElemStride uint32

	// ArrayLen gives the element count for JSONKindArray.
	ArrayLen uint32

	// TargetIndex indexes Records, Structs, Unions, Enums or Types depending on Kind.
	TargetIndex uint16

	// TargetSlot locates the section slot for JSONKindSlice and JSONKindMap.
	TargetSlot uint16

	// Kind selects the wire decoding rule for the type.
	Kind JSONKind

	// Optional allows a zero record reference to encode as null.
	Optional bool

	// IsRefVector reports that a record slice stores 4-byte references in TargetSlot.
	IsRefVector bool
}

// JSONFieldSpec describes one non-deprecated field of a record or inline struct.
type JSONFieldSpec struct {
	// Name holds the schema field name written as the JSON object key.
	Name string

	// Type describes the field's wire representation and JSON encoding.
	Type JSONTypeSpec

	// Offset locates the field within its containing record or struct.
	Offset uint32

	// EpochEnd gives the record stride the field requires (0 for epoch 0 or structs).
	EpochEnd uint32

	// BitmaskOffset locates the epoch presence bitmask within the record.
	BitmaskOffset uint32

	// BitmaskSize gives the byte width of the presence bitmask (1, 2, 4 or 8).
	BitmaskSize uint8

	// BitmaskBit selects the presence bit inside the epoch bitmask.
	BitmaskBit uint8

	// HasBitmask reports whether an optional presence bit guards the field.
	HasBitmask bool
}

// JSONRecordSpec describes one record table in a schema for JSON encoding.
type JSONRecordSpec struct {
	// Fields lists non-deprecated fields in canonical schema declaration order.
	Fields []JSONFieldSpec

	// Slot locates this record's section in JSONFrame.Sections.
	Slot uint16

	// Cycle identifies the cyclic SCC index, or is negative outside every cycle.
	Cycle int16

	// IsDepthNode reports whether entering this record counts against MaxDepth.
	IsDepthNode bool
}

// JSONStructSpec describes one inline fixed-layout struct for JSON encoding.
type JSONStructSpec struct {
	// Fields lists struct fields in canonical schema declaration order.
	Fields []JSONFieldSpec

	// Size gives the wire byte width of the struct.
	Size uint32
}

// JSONUnionVariantSpec describes one tagged variant inside a JSONUnionSpec.
type JSONUnionVariantSpec struct {
	// Name holds the schema variant name written under "type".
	Name string

	// Payload describes the 4-byte payload encoding (JSONKindUnit for unit variants).
	Payload JSONTypeSpec

	// Tag holds the wire union discriminant byte.
	Tag uint8
}

// JSONUnionSpec describes one tagged union type for JSON encoding.
type JSONUnionSpec struct {
	// Variants lists all declared non-None union variants.
	Variants []JSONUnionVariantSpec

	// Cycle identifies the cyclic SCC index shared with an enclosing record, or -1.
	Cycle int16
}

// JSONSchema describes the layout used to encode a frame as JSON.
//
// Writers escape record, field, variant and enum names. An out-of-range descriptor index
// returns ErrInvalidValue.
type JSONSchema struct {
	// Records holds every record table descriptor referenced by index.
	Records []JSONRecordSpec

	// Structs holds every inline struct descriptor referenced by index.
	Structs []JSONStructSpec

	// Unions holds every tagged union descriptor referenced by index.
	Unions []JSONUnionSpec

	// Enums holds every enumeration descriptor referenced by index.
	Enums []JSONEnumSpec

	// Types holds nested element descriptors for arrays and slices.
	Types []JSONTypeSpec
}

// JSONFrame borrows a verified wire frame and its slab slices for JSON encoding.
type JSONFrame struct {
	// Buffer borrows the verified wire frame bytes.
	Buffer []byte

	// Sections borrows verified section metadata indexed by schema slot.
	Sections []SectionMeta

	// StringOffsets borrows the string slab offset table bytes.
	StringOffsets []byte

	// StringData borrows the string slab UTF-8 payload bytes.
	StringData []byte

	// BlobOffsets borrows the blob slab offset table bytes.
	BlobOffsets []byte

	// BlobData borrows the blob slab payload bytes.
	BlobData []byte

	// StringCount counts entries in the string slab.
	StringCount uint32

	// BlobCount counts entries in the blob slab.
	BlobCount uint32

	// StringOffsets16 reports whether StringOffsets uses 16-bit entries.
	StringOffsets16 bool

	// BlobOffsets16 reports whether BlobOffsets uses 16-bit entries.
	BlobOffsets16 bool
}

// jsonFieldError names the innermost field whose value failed to encode as JSON.
type jsonFieldError struct {
	// err holds the underlying failure.
	err error

	// field holds the schema name of the field.
	field string
}

// Error describes the failure and the field it occurred in.
//
// Returns string which is the underlying message followed by the quoted field name.
func (e *jsonFieldError) Error() string {
	return e.err.Error() + ": JSON field " + strconv.Quote(e.field)
}

// Unwrap exposes the underlying failure to errors.Is and errors.As.
//
// Returns error which is the wrapped failure.
func (e *jsonFieldError) Unwrap() error {
	return e.err
}

// jsonWalker carries immutable schema, frame and limit state across recursive encoding.
type jsonWalker struct {
	// schema supplies static layout descriptors.
	schema *JSONSchema

	// frame supplies verified wire bytes and slab slices.
	frame *JSONFrame

	// maxBytes limits len(destination) across the entire JSON output.
	maxBytes int

	// maxDepth limits tree and DAG recursion depth.
	maxDepth uint32
}

// appendRecordRow encodes one present record row as a JSON object.
//
// Takes record (*JSONRecordSpec) which describes the record's fields and cycle.
// Takes meta (SectionMeta) which locates the record table in w.frame.Buffer.
// Takes rowIndex (uint32) which selects the zero-based row in meta.
// Takes destination ([]byte) which receives the appended JSON object.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth or byte limits or out-of-bounds reads.
func (w *jsonWalker) appendRecordRow(
	record *JSONRecordSpec,
	meta SectionMeta,
	rowIndex uint32,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	if depth > w.maxDepth || len(destination) > w.maxBytes {
		return nil, jsonLimitError(depth)
	}
	rowOffset := uint64(meta.Offset) + uint64(rowIndex)*uint64(meta.Stride)
	if rowOffset+uint64(meta.Stride) > uint64(len(w.frame.Buffer)) {
		return nil, ErrBoundsViolation
	}
	if len(record.Fields) == 0 {
		destination = append(destination, '{', '}')
		if len(destination) > w.maxBytes {
			return nil, ErrLimitExceeded
		}
		return destination, nil
	}
	var err error
	for index := range record.Fields {
		field := &record.Fields[index]
		destination = appendJSONKey(destination, index, field.Name)
		destination, err = w.appendRecordField(field, rowOffset, meta.Stride, record.Cycle, destination, depth)
		if err != nil {
			return nil, wrapJSONFieldError(err, field.Name)
		}
	}
	destination = append(destination, '}')
	if len(destination) > w.maxBytes {
		return nil, ErrLimitExceeded
	}
	return destination, nil
}

// appendRecordField encodes one field of a record row, handling epoch defaults and
// optional presence bitmasks.
//
// Takes field (*JSONFieldSpec) which describes the field layout and type.
// Takes rowOffset (uint64) which locates the record start in w.frame.Buffer.
// Takes recordStride (uint32) which gives the record's actual wire stride.
// Takes sourceCycle (int16) which identifies the enclosing record's cyclic component.
// Takes destination ([]byte) which receives the appended JSON value.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports limit or bounds failures.
func (w *jsonWalker) appendRecordField(
	field *JSONFieldSpec,
	rowOffset uint64,
	recordStride uint32,
	sourceCycle int16,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	if field.EpochEnd > 0 && recordStride < field.EpochEnd {
		return w.appendAbsentField(field, destination, depth)
	}
	if field.HasBitmask && !w.bitmaskPresent(rowOffset, field) {
		return append(destination, jsonNullLiteral...), nil
	}
	return w.appendWireValue(&field.Type, rowOffset+uint64(field.Offset), sourceCycle, destination, depth)
}

// appendAbsentField encodes a field omitted by an older record epoch.
//
// Takes field (*JSONFieldSpec) which describes the field's type and defaults.
// Takes destination ([]byte) which receives the appended JSON value.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth or byte limits.
func (w *jsonWalker) appendAbsentField(field *JSONFieldSpec, destination []byte, depth uint32) ([]byte, error) {
	if field.HasBitmask || field.Type.Kind == JSONKindUnion || (field.Type.Kind == JSONKindRecord && field.Type.Optional) {
		return append(destination, jsonNullLiteral...), nil
	}
	return w.appendDefaultValue(&field.Type, destination, depth)
}

// appendDefaultValue writes the schema default or zero value for a field from a newer
// epoch.
//
// Takes spec (*JSONTypeSpec) which describes the type and default value.
// Takes destination ([]byte) which receives the appended JSON value.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth or byte limits, or ErrInvalidValue for a descriptor
// index outside the schema.
func (w *jsonWalker) appendDefaultValue(spec *JSONTypeSpec, destination []byte, depth uint32) ([]byte, error) {
	switch spec.Kind {
	case JSONKindBool, JSONKindU8, JSONKindI8, JSONKindU16, JSONKindI16,
		JSONKindU32, JSONKindI32, JSONKindU64, JSONKindI64, JSONKindF32, JSONKindF64:
		return appendScalarBitsJSON(destination, spec.Kind, spec.DefaultBits), nil
	case JSONKindEnum:
		if int(spec.TargetIndex) >= len(w.schema.Enums) {
			return nil, ErrInvalidValue
		}
		return w.appendEnumBits(spec.TargetIndex, spec.DefaultBits, destination), nil
	case JSONKindString:
		return appendJSONTextLimit(destination, spec.DefaultString, w.maxBytes)
	case JSONKindBytes, JSONKindRecord, JSONKindUnion, JSONKindUnit, JSONKindValue:
		return append(destination, jsonNullLiteral...), nil
	case JSONKindSlice:
		return append(destination, '[', ']'), nil
	case JSONKindMap:
		return append(destination, '{', '}'), nil
	case JSONKindStruct:
		return w.appendZeroStruct(spec.TargetIndex, destination, depth)
	case JSONKindArray:
		return w.appendZeroArray(spec, destination, depth)
	}
	return destination, nil
}

// appendWireValue reads and encodes one wire value at byteOffset within w.frame.Buffer.
//
// Takes spec (*JSONTypeSpec) which describes the wire value type.
// Takes byteOffset (uint64) which locates the value in w.frame.Buffer.
// Takes sourceCycle (int16) which identifies the enclosing cyclic component.
// Takes destination ([]byte) which receives the appended JSON value.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds failures.
func (w *jsonWalker) appendWireValue(
	spec *JSONTypeSpec,
	byteOffset uint64,
	sourceCycle int16,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	switch spec.Kind {
	case JSONKindBool, JSONKindU8, JSONKindI8, JSONKindU16, JSONKindI16,
		JSONKindU32, JSONKindI32, JSONKindU64, JSONKindI64, JSONKindF32, JSONKindF64:
		return appendWireScalarJSON(destination, w.frame.Buffer, byteOffset, spec.Kind)
	case JSONKindString:
		return w.appendWireString(byteOffset, destination)
	case JSONKindBytes:
		return w.appendWireBytes(byteOffset, destination)
	case JSONKindEnum:
		return w.appendWireEnum(spec.TargetIndex, byteOffset, destination)
	case JSONKindStruct:
		return w.appendWireStruct(spec.TargetIndex, byteOffset, destination, depth)
	case JSONKindUnion:
		return w.appendWireUnion(spec.TargetIndex, byteOffset, sourceCycle, destination, depth)
	case JSONKindRecord:
		return w.appendWireRecordRef(spec.TargetIndex, byteOffset, sourceCycle, destination, depth)
	case JSONKindArray:
		return w.appendWireArray(spec, byteOffset, sourceCycle, destination, depth)
	case JSONKindSlice:
		return w.appendWireSlice(spec, byteOffset, sourceCycle, destination, depth)
	case JSONKindMap:
		return w.appendWireMap(spec, byteOffset, sourceCycle, destination, depth)
	case JSONKindValue:
		return w.appendWireDynamicValue(spec, byteOffset, destination, depth)
	case JSONKindUnit:
		return append(destination, jsonNullLiteral...), nil
	}
	return destination, nil
}

// appendWireString reads a 4-byte string reference and appends the escaped JSON string.
//
// Takes byteOffset (uint64) which locates the 4-byte string reference.
// Takes destination ([]byte) which receives the appended JSON string.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports bounds, out-of-range references or maxBytes violations.
func (w *jsonWalker) appendWireString(byteOffset uint64, destination []byte) ([]byte, error) {
	if byteOffset+verifyRefWidth > uint64(len(w.frame.Buffer)) {
		return nil, ErrBoundsViolation
	}
	raw, err := w.stringBytes(binary.LittleEndian.Uint32(w.frame.Buffer[byteOffset : byteOffset+verifyRefWidth]))
	if err != nil {
		return nil, err
	}
	return appendJSONStringLimit(destination, raw, w.maxBytes)
}

// appendWireBytes reads a 4-byte blob reference and appends base64 JSON or null.
//
// Takes byteOffset (uint64) which locates the 4-byte blob reference.
// Takes destination ([]byte) which receives the appended JSON string or null.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports bounds, out-of-range references or maxBytes violations.
func (w *jsonWalker) appendWireBytes(byteOffset uint64, destination []byte) ([]byte, error) {
	if byteOffset+verifyRefWidth > uint64(len(w.frame.Buffer)) {
		return nil, ErrBoundsViolation
	}
	raw, err := w.blobBytes(binary.LittleEndian.Uint32(w.frame.Buffer[byteOffset : byteOffset+verifyRefWidth]))
	if err != nil {
		return nil, err
	}
	return appendJSONBase64Limit(destination, raw, w.maxBytes)
}

// stringBytes resolves a StringRef against the frame's string slab.
//
// Takes ref (uint32) which is 0 for the empty string or a 1-based StringSlab reference.
//
// Returns []byte which borrows the string bytes, or nil for ref 0.
// Returns error which wraps ErrBoundsViolation when ref is past the end of the slab.
func (w *jsonWalker) stringBytes(ref uint32) ([]byte, error) {
	if ref > w.frame.StringCount {
		return nil, errJSONSlabReference
	}
	return lookupSplitSlabBytes(w.frame.StringOffsets, w.frame.StringData, w.frame.StringCount, ref, w.frame.StringOffsets16), nil
}

// blobBytes resolves a BlobRef against the frame's blob slab.
//
// Takes ref (uint32) which is 0 for empty bytes or a 1-based BlobSlab reference.
//
// Returns []byte which borrows the blob bytes, or nil for ref 0.
// Returns error which wraps ErrBoundsViolation when ref is past the end of the slab.
func (w *jsonWalker) blobBytes(ref uint32) ([]byte, error) {
	if ref > w.frame.BlobCount {
		return nil, errJSONSlabReference
	}
	return lookupSplitSlabBytes(w.frame.BlobOffsets, w.frame.BlobData, w.frame.BlobCount, ref, w.frame.BlobOffsets16), nil
}

// appendWireEnum reads an enumeration scalar from wire bytes and formats its name.
//
// Takes enumIndex (uint16) which selects the enum descriptor in w.schema.Enums.
// Takes byteOffset (uint64) which locates the underlying scalar in w.frame.Buffer.
// Takes destination ([]byte) which receives the quoted enum name.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports invalid descriptors or out-of-bounds reads.
func (w *jsonWalker) appendWireEnum(enumIndex uint16, byteOffset uint64, destination []byte) ([]byte, error) {
	if int(enumIndex) >= len(w.schema.Enums) {
		return nil, ErrInvalidValue
	}
	enumSpec := &w.schema.Enums[enumIndex]
	bits, err := readScalarBits(w.frame.Buffer, byteOffset, enumSpec.Underlying)
	if err != nil {
		return nil, err
	}
	return w.appendEnumBits(enumIndex, bits, destination), nil
}

// appendEnumBits appends the quoted enum name or Type(number) for raw scalar bits.
//
// Takes enumIndex (uint16) which selects a descriptor in w.schema.Enums that the caller
// has checked.
// Takes bits (uint64) which holds the zero-extended wire scalar bits.
// Takes destination ([]byte) which receives the quoted enum string.
//
// Returns []byte which contains the updated output buffer.
func (w *jsonWalker) appendEnumBits(enumIndex uint16, bits uint64, destination []byte) []byte {
	enumSpec := &w.schema.Enums[enumIndex]
	for index := range enumSpec.Entries {
		if enumSpec.Entries[index].Value == bits {
			return appendJSONText(destination, enumSpec.Entries[index].Name)
		}
	}
	destination = append(destination, '"')
	destination = appendJSONTextContents(destination, enumSpec.Name)
	destination = append(destination, '(')
	destination = appendScalarBitsJSON(destination, enumSpec.Underlying, bits)
	return append(destination, ')', '"')
}

// appendWireStruct encodes an inline struct at byteOffset as a JSON object.
//
// Takes structIndex (uint16) which selects the struct descriptor in w.schema.Structs.
// Takes byteOffset (uint64) which locates the inline struct in w.frame.Buffer.
// Takes destination ([]byte) which receives the appended JSON object.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds failures.
func (w *jsonWalker) appendWireStruct(
	structIndex uint16,
	byteOffset uint64,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	if depth > w.maxDepth || len(destination) > w.maxBytes {
		return nil, jsonLimitError(depth)
	}
	if int(structIndex) >= len(w.schema.Structs) {
		return nil, ErrInvalidValue
	}
	spec := &w.schema.Structs[structIndex]
	if byteOffset+uint64(spec.Size) > uint64(len(w.frame.Buffer)) {
		return nil, ErrBoundsViolation
	}
	if len(spec.Fields) == 0 {
		destination = append(destination, '{', '}')
		if len(destination) > w.maxBytes {
			return nil, ErrLimitExceeded
		}
		return destination, nil
	}
	var err error
	for index := range spec.Fields {
		field := &spec.Fields[index]
		destination = appendJSONKey(destination, index, field.Name)
		destination, err = w.appendWireValue(&field.Type, byteOffset+uint64(field.Offset), -1, destination, depth)
		if err != nil {
			return nil, wrapJSONFieldError(err, field.Name)
		}
	}
	destination = append(destination, '}')
	if len(destination) > w.maxBytes {
		return nil, ErrLimitExceeded
	}
	return destination, nil
}

// appendZeroStruct encodes an all-zero struct value for fields from a newer epoch.
//
// Takes structIndex (uint16) which selects the struct descriptor in w.schema.Structs.
// Takes destination ([]byte) which receives the appended JSON object.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth or byte limits.
func (w *jsonWalker) appendZeroStruct(structIndex uint16, destination []byte, depth uint32) ([]byte, error) {
	if depth > w.maxDepth || len(destination) > w.maxBytes {
		return nil, jsonLimitError(depth)
	}
	if int(structIndex) >= len(w.schema.Structs) {
		return nil, ErrInvalidValue
	}
	spec := &w.schema.Structs[structIndex]
	if len(spec.Fields) == 0 {
		destination = append(destination, '{', '}')
		if len(destination) > w.maxBytes {
			return nil, ErrLimitExceeded
		}
		return destination, nil
	}
	var err error
	for index := range spec.Fields {
		field := &spec.Fields[index]
		destination = appendJSONKey(destination, index, field.Name)
		destination, err = w.appendDefaultValue(&field.Type, destination, depth)
		if err != nil {
			return nil, wrapJSONFieldError(err, field.Name)
		}
	}
	destination = append(destination, '}')
	if len(destination) > w.maxBytes {
		return nil, ErrLimitExceeded
	}
	return destination, nil
}

// appendWireUnion encodes an 8-byte tagged union slot as {"type":...} or null.
//
// Takes unionIndex (uint16) which selects the union descriptor in w.schema.Unions.
// Takes byteOffset (uint64) which locates the 8-byte union slot in w.frame.Buffer.
// Takes sourceCycle (int16) which identifies the enclosing cyclic component.
// Takes destination ([]byte) which receives the appended JSON value.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds failures.
func (w *jsonWalker) appendWireUnion(
	unionIndex uint16,
	byteOffset uint64,
	sourceCycle int16,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	if int(unionIndex) >= len(w.schema.Unions) {
		return nil, ErrInvalidValue
	}
	unionSpec := &w.schema.Unions[unionIndex]
	nextDepth := uint32(0)
	if sourceCycle >= 0 && unionSpec.Cycle == sourceCycle {
		nextDepth = depth
	}
	if nextDepth > w.maxDepth || len(destination) > w.maxBytes {
		return nil, jsonLimitError(nextDepth)
	}
	if byteOffset+dagUnionSlotWidth > uint64(len(w.frame.Buffer)) {
		return nil, ErrBoundsViolation
	}
	tag := w.frame.Buffer[byteOffset]
	payload := binary.LittleEndian.Uint32(w.frame.Buffer[byteOffset+dagUnionPayloadOffset : byteOffset+dagUnionSlotWidth])
	var err error
	matched := false
	for index := range unionSpec.Variants {
		variant := &unionSpec.Variants[index]
		if variant.Tag != tag {
			continue
		}
		matched = true
		destination, err = w.appendUnionVariant(variant, payload, unionSpec.Cycle, destination, nextDepth)
		if err != nil {
			return nil, err
		}
		break
	}
	if !matched {
		if tag != 0 {
			return nil, errJSONUnionTag
		}
		destination = append(destination, jsonNullLiteral...)
	}
	if len(destination) > w.maxBytes {
		return nil, ErrLimitExceeded
	}
	return destination, nil
}

// appendUnionVariant encodes one matched union variant and its 4-byte payload.
//
// Takes variant (*JSONUnionVariantSpec) which describes the matched variant.
// Takes payload (uint32) which holds the 4-byte union payload word.
// Takes unionCycle (int16) which identifies the enclosing union's cyclic component.
// Takes destination ([]byte) which receives the appended JSON object.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds failures.
func (w *jsonWalker) appendUnionVariant(
	variant *JSONUnionVariantSpec,
	payload uint32,
	unionCycle int16,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	destination = append(destination, `{"type":`...)
	destination = appendJSONText(destination, variant.Name)
	if variant.Payload.Kind == JSONKindUnit {
		return append(destination, '}'), nil
	}
	destination = append(destination, `,"value":`...)
	var err error
	switch variant.Payload.Kind {
	case JSONKindBool, JSONKindU8, JSONKindI8, JSONKindU16, JSONKindI16, JSONKindU32, JSONKindI32, JSONKindF32:
		destination = appendScalarBitsJSON(destination, variant.Payload.Kind, uint64(payload))
	case JSONKindEnum:
		if int(variant.Payload.TargetIndex) >= len(w.schema.Enums) {
			return nil, ErrInvalidValue
		}
		destination = w.appendEnumBits(variant.Payload.TargetIndex, uint64(payload), destination)
	case JSONKindString:
		var raw []byte
		if raw, err = w.stringBytes(payload); err == nil {
			destination, err = appendJSONStringLimit(destination, raw, w.maxBytes)
		}
	case JSONKindBytes:
		var raw []byte
		if raw, err = w.blobBytes(payload); err == nil {
			destination, err = appendJSONBase64Limit(destination, raw, w.maxBytes)
		}
	case JSONKindRecord:
		destination, err = w.appendRecordByRef(variant.Payload.TargetIndex, payload, unionCycle, destination, depth)
	case JSONKindValue:
		destination, err = w.appendDynamicValueByRef(&variant.Payload, payload, destination, depth)
	default:
		return nil, ErrInvalidValue
	}
	if err != nil {
		return nil, err
	}
	return append(destination, '}'), nil
}

// appendWireRecordRef reads a 4-byte one-based record reference and encodes the record.
//
// Takes recordIndex (uint16) which selects the target record in w.schema.Records.
// Takes byteOffset (uint64) which locates the 4-byte reference in w.frame.Buffer.
// Takes sourceCycle (int16) which identifies the enclosing cyclic component.
// Takes destination ([]byte) which receives the appended JSON object or null.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds failures.
func (w *jsonWalker) appendWireRecordRef(
	recordIndex uint16,
	byteOffset uint64,
	sourceCycle int16,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	if byteOffset+verifyRefWidth > uint64(len(w.frame.Buffer)) {
		return nil, ErrBoundsViolation
	}
	ref := binary.LittleEndian.Uint32(w.frame.Buffer[byteOffset : byteOffset+verifyRefWidth])
	return w.appendRecordByRef(recordIndex, ref, sourceCycle, destination, depth)
}

// appendRecordByRef resolves a one-based record reference and encodes the target row.
//
// Takes recordIndex (uint16) which selects the target record in w.schema.Records.
// Takes ref (uint32) which holds the one-based record reference (zero encodes as null).
// Takes sourceCycle (int16) which identifies the enclosing cyclic component.
// Takes destination ([]byte) which receives the appended JSON object or null.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds failures.
func (w *jsonWalker) appendRecordByRef(
	recordIndex uint16,
	ref uint32,
	sourceCycle int16,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	if ref == 0 {
		if w.maxBytes-len(destination) < jsonNullBytes {
			return nil, ErrLimitExceeded
		}
		return append(destination, jsonNullLiteral...), nil
	}
	if int(recordIndex) >= len(w.schema.Records) {
		return nil, ErrInvalidValue
	}
	target := &w.schema.Records[recordIndex]
	if int(target.Slot) >= len(w.frame.Sections) {
		return nil, ErrInvalidValue
	}
	meta := w.frame.Sections[target.Slot]
	if !meta.Present || ref > meta.Count {
		return nil, ErrBoundsViolation
	}
	nextDepth := nextJSONRecordDepth(sourceCycle, target, depth)
	return w.appendRecordRow(target, meta, ref-1, destination, nextDepth)
}

// appendWireArray encodes an inline fixed-length array at byteOffset as a JSON array.
//
// Takes spec (*JSONTypeSpec) which supplies ArrayLen, ElemStride and element type index.
// Takes byteOffset (uint64) which locates the array start in w.frame.Buffer.
// Takes sourceCycle (int16) which identifies the enclosing cyclic component.
// Takes destination ([]byte) which receives the appended JSON array.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds failures.
func (w *jsonWalker) appendWireArray(
	spec *JSONTypeSpec,
	byteOffset uint64,
	sourceCycle int16,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	if int(spec.TargetIndex) >= len(w.schema.Types) {
		return nil, ErrInvalidValue
	}
	elemSpec := &w.schema.Types[spec.TargetIndex]
	destination = append(destination, '[')
	var err error
	for index := uint32(0); index < spec.ArrayLen; index++ {
		if index > 0 {
			destination = append(destination, ',')
		}
		if len(destination) > w.maxBytes {
			return nil, ErrLimitExceeded
		}
		elemOffset := byteOffset + uint64(index)*uint64(spec.ElemStride)
		destination, err = w.appendWireValue(elemSpec, elemOffset, sourceCycle, destination, depth)
		if err != nil {
			return nil, err
		}
	}
	return append(destination, ']'), nil
}

// appendZeroArray encodes a zero-filled fixed-length array for fields from a newer epoch.
//
// Takes spec (*JSONTypeSpec) which supplies ArrayLen and element type index.
// Takes destination ([]byte) which receives the appended JSON array.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth or byte limits.
func (w *jsonWalker) appendZeroArray(spec *JSONTypeSpec, destination []byte, depth uint32) ([]byte, error) {
	if int(spec.TargetIndex) >= len(w.schema.Types) {
		return nil, ErrInvalidValue
	}
	elemSpec := &w.schema.Types[spec.TargetIndex]
	destination = append(destination, '[')
	var err error
	for index := uint32(0); index < spec.ArrayLen; index++ {
		if index > 0 {
			destination = append(destination, ',')
		}
		if len(destination) > w.maxBytes {
			return nil, ErrLimitExceeded
		}
		destination, err = w.appendDefaultValue(elemSpec, destination, depth)
		if err != nil {
			return nil, err
		}
	}
	return append(destination, ']'), nil
}

// appendWireSlice encodes an 8-byte (start, count) slice field as a JSON array.
//
// Takes spec (*JSONTypeSpec) which supplies the target section slot and element type.
// Takes byteOffset (uint64) which locates the 8-byte slice descriptor in w.frame.Buffer.
// Takes sourceCycle (int16) which identifies the enclosing cyclic component.
// Takes destination ([]byte) which receives the appended JSON array.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds failures.
func (w *jsonWalker) appendWireSlice(
	spec *JSONTypeSpec,
	byteOffset uint64,
	sourceCycle int16,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	if byteOffset+verifySliceFieldWidth > uint64(len(w.frame.Buffer)) {
		return nil, ErrBoundsViolation
	}
	start := binary.LittleEndian.Uint32(w.frame.Buffer[byteOffset : byteOffset+verifyRefWidth])
	count := binary.LittleEndian.Uint32(w.frame.Buffer[byteOffset+verifyRefWidth : byteOffset+verifySliceFieldWidth])
	destination = append(destination, '[')
	if count == 0 {
		return append(destination, ']'), nil
	}
	if int(spec.TargetIndex) >= len(w.schema.Types) || int(spec.TargetSlot) >= len(w.frame.Sections) {
		return nil, ErrInvalidValue
	}
	elemSpec := &w.schema.Types[spec.TargetIndex]
	section := w.frame.Sections[spec.TargetSlot]
	if !section.Present || uint64(start)+uint64(count) > uint64(section.Count) {
		return nil, ErrBoundsViolation
	}
	var err error
	for index := range count {
		if index > 0 {
			destination = append(destination, ',')
		}
		if len(destination) > w.maxBytes {
			return nil, ErrLimitExceeded
		}
		destination, err = w.appendSliceElement(spec, elemSpec, section, start+index, sourceCycle, destination, depth)
		if err != nil {
			return nil, err
		}
	}
	return append(destination, ']'), nil
}

// appendSliceElement encodes one element of a record table, reference vector or fixed
// vector slice.
//
// Takes sliceSpec (*JSONTypeSpec) which reports whether TargetSlot is a reference vector.
// Takes elemSpec (*JSONTypeSpec) which describes the element's wire type.
// Takes section (SectionMeta) which locates the backing slice section.
// Takes entryIndex (uint32) which selects the zero-based element index in sec.
// Takes sourceCycle (int16) which identifies the enclosing cyclic component.
// Takes destination ([]byte) which receives the appended JSON value.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds failures.
func (w *jsonWalker) appendSliceElement(
	sliceSpec, elemSpec *JSONTypeSpec,
	section SectionMeta,
	entryIndex uint32,
	sourceCycle int16,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	if elemSpec.Kind == JSONKindRecord && !sliceSpec.IsRefVector {
		if int(elemSpec.TargetIndex) >= len(w.schema.Records) {
			return nil, ErrInvalidValue
		}
		target := &w.schema.Records[elemSpec.TargetIndex]
		nextDepth := nextJSONRecordDepth(sourceCycle, target, depth)
		return w.appendRecordRow(target, section, entryIndex, destination, nextDepth)
	}
	elementOffset := uint64(section.Offset) + uint64(entryIndex)*uint64(section.Stride)
	return w.appendWireValue(elemSpec, elementOffset, sourceCycle, destination, depth)
}

// appendWireMap encodes an 8-byte (start, count) desugared map section as a JSON object.
//
// Takes spec (*JSONTypeSpec) which selects the synthetic map record and section slot.
// Takes byteOffset (uint64) which locates the 8-byte slice descriptor in w.frame.Buffer.
// Takes sourceCycle (int16) which identifies the enclosing cyclic component.
// Takes destination ([]byte) which receives the appended JSON object.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds failures.
func (w *jsonWalker) appendWireMap(
	spec *JSONTypeSpec,
	byteOffset uint64,
	sourceCycle int16,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	if byteOffset+verifySliceFieldWidth > uint64(len(w.frame.Buffer)) {
		return nil, ErrBoundsViolation
	}
	start := binary.LittleEndian.Uint32(w.frame.Buffer[byteOffset : byteOffset+verifyRefWidth])
	count := binary.LittleEndian.Uint32(w.frame.Buffer[byteOffset+verifyRefWidth : byteOffset+verifySliceFieldWidth])
	destination = append(destination, '{')
	if count == 0 {
		return append(destination, '}'), nil
	}
	mapRecord, section, err := w.resolveMapSection(spec, start, count)
	if err != nil {
		return nil, err
	}
	for index := range count {
		if index > 0 {
			destination = append(destination, ',')
		}
		if len(destination) > w.maxBytes {
			return nil, ErrLimitExceeded
		}
		rowOffset := uint64(section.Offset) + uint64(start+index)*uint64(section.Stride)
		destination, err = w.appendMapEntry(mapRecord, rowOffset, section.Stride, sourceCycle, destination, depth)
		if err != nil {
			return nil, err
		}
	}
	return append(destination, '}'), nil
}

// resolveMapSection validates and returns the synthetic map record and backing section.
//
// Takes spec (*JSONTypeSpec) which selects the map record and section slot.
// Takes start (uint32) which gives the first map entry index.
// Takes count (uint32) which gives the map entry count.
//
// Returns *JSONRecordSpec which describes the key and value fields.
// Returns SectionMeta which locates the map entry table.
// Returns error which reports invalid descriptors or out-of-bounds slices.
func (w *jsonWalker) resolveMapSection(spec *JSONTypeSpec, start, count uint32) (*JSONRecordSpec, SectionMeta, error) {
	if int(spec.TargetIndex) >= len(w.schema.Records) || int(spec.TargetSlot) >= len(w.frame.Sections) {
		return nil, SectionMeta{}, ErrInvalidValue
	}
	mapRecord := &w.schema.Records[spec.TargetIndex]
	if len(mapRecord.Fields) < 2 {
		return nil, SectionMeta{}, ErrInvalidValue
	}
	section := w.frame.Sections[spec.TargetSlot]
	if !section.Present || uint64(start)+uint64(count) > uint64(section.Count) {
		return nil, SectionMeta{}, ErrBoundsViolation
	}
	return mapRecord, section, nil
}

// appendMapEntry appends one "key":value pair for a desugared map row.
//
// Takes mapRecord (*JSONRecordSpec) which supplies the key and value field layouts.
// Takes rowOffset (uint64) which locates the map entry row in w.frame.Buffer.
// Takes stride (uint32) which gives the map entry row stride.
// Takes sourceCycle (int16) which identifies the enclosing cyclic component.
// Takes destination ([]byte) which receives the appended key-value pair.
// Takes depth (uint32) which tracks the active cycle recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds failures.
func (w *jsonWalker) appendMapEntry(
	mapRecord *JSONRecordSpec,
	rowOffset uint64,
	stride uint32,
	sourceCycle int16,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	destination, err := w.appendWireString(rowOffset+uint64(mapRecord.Fields[0].Offset), destination)
	if err != nil {
		return nil, err
	}
	destination = append(destination, ':')
	return w.appendRecordField(&mapRecord.Fields[1], rowOffset, stride, sourceCycle, destination, depth)
}

// bitmaskPresent reports whether field's optional presence bit is set in rowOffset.
//
// Takes rowOffset (uint64) which locates the record start in w.frame.Buffer.
// Takes field (*JSONFieldSpec) which locates the bitmask and bit position.
//
// Returns bool which is true when the optional field is present.
func (w *jsonWalker) bitmaskPresent(rowOffset uint64, field *JSONFieldSpec) bool {
	maskOffset := rowOffset + uint64(field.BitmaskOffset)
	var mask uint64
	switch field.BitmaskSize {
	case jsonBitmaskWidth1:
		if maskOffset+jsonBitmaskWidth1 > uint64(len(w.frame.Buffer)) {
			return false
		}
		mask = uint64(w.frame.Buffer[maskOffset])
	case jsonBitmaskWidth2:
		if maskOffset+jsonBitmaskWidth2 > uint64(len(w.frame.Buffer)) {
			return false
		}
		mask = uint64(binary.LittleEndian.Uint16(w.frame.Buffer[maskOffset : maskOffset+jsonBitmaskWidth2]))
	case jsonBitmaskWidth4:
		if maskOffset+jsonBitmaskWidth4 > uint64(len(w.frame.Buffer)) {
			return false
		}
		mask = uint64(binary.LittleEndian.Uint32(w.frame.Buffer[maskOffset : maskOffset+jsonBitmaskWidth4]))
	case jsonBitmaskWidth8:
		if maskOffset+jsonBitmaskWidth8 > uint64(len(w.frame.Buffer)) {
			return false
		}
		mask = binary.LittleEndian.Uint64(w.frame.Buffer[maskOffset : maskOffset+jsonBitmaskWidth8])
	default:
		return false
	}
	return mask&(uint64(1)<<field.BitmaskBit) != 0
}

// AppendJSONEnvelopePrefix appends the standard inspection JSON envelope prefix up to the
// root payload value.
//
// Takes destination ([]byte) which receives the appended envelope prefix.
// Takes revision (string) which supplies the schema revision label (such as "V1") and is
// escaped as JSON string contents.
// Takes header (*Header) which supplies the frame compatibility ID and fingerprint, or
// nil for zeros.
//
// Returns []byte which contains destination followed by the JSON envelope prefix.
func AppendJSONEnvelopePrefix(destination []byte, revision string, header *Header) []byte {
	var compatibilityID uint64
	var fingerprint [fingerprintSize]byte
	if header != nil {
		compatibilityID = header.SchemaCompatibilityID
		fingerprint = header.SchemaFingerprint
	}
	var compatibilityBytes [wordSize]byte
	destination = append(destination, `{"revision":"`...)
	destination = appendJSONTextContents(destination, revision)
	destination = append(destination, `","schemaCompatibilityID":"0x`...)
	destination = hex.AppendEncode(destination, binary.BigEndian.AppendUint64(compatibilityBytes[:0], compatibilityID))
	destination = append(destination, `","schemaFingerprint":"`...)
	destination = hex.AppendEncode(destination, fingerprint[:])
	return append(destination, `","payload":`...)
}

// AppendJSONFromSchema encodes the first row of a root record as JSON.
//
// The byte and depth limits follow [AppendJSONRecordFromSchema].
//
// Takes schema (*JSONSchema) which supplies the static layout descriptors.
// Takes frame (*JSONFrame) which borrows the verified frame and slab slices.
// Takes recordIndex (uint16) which selects the root record in schema.Records.
// Takes destination ([]byte) which receives the appended JSON bytes.
// Takes maxBytes (int) which limits the total result length including any prefix.
// Takes maxDepth (uint32) which limits traversal depth across cyclic components.
//
// Returns []byte which contains destination followed by the encoded JSON on success.
// Returns error which reports invalid inputs, ErrLimitExceeded or ErrJSONDepthExceeded.
func AppendJSONFromSchema(
	schema *JSONSchema,
	frame *JSONFrame,
	recordIndex uint16,
	destination []byte,
	maxBytes int,
	maxDepth uint32,
) ([]byte, error) {
	return AppendJSONRecordFromSchema(schema, frame, recordIndex, 0, destination, maxBytes, maxDepth)
}

// AppendJSONRecordFromSchema encodes one record row as JSON.
//
// A non-positive maxBytes selects DefaultMaxJSONBytes. A zero maxDepth selects
// DefaultMaxDepth. Traversal depth never exceeds MaxJSONDepth. Errors within a field name
// the innermost field and wrap the underlying error.
//
// Takes schema (*JSONSchema) which supplies the static layout descriptors.
// Takes frame (*JSONFrame) which borrows the verified frame and slab slices.
// Takes recordIndex (uint16) which selects the record in schema.Records.
// Takes rowIndex (uint32) which selects the zero-based row within the record section.
// Takes destination ([]byte) which receives the appended JSON bytes.
// Takes maxBytes (int) which limits total destination length including any prefix.
// Takes maxDepth (uint32) which limits traversal depth across cyclic components.
//
// Returns []byte which contains destination followed by the encoded JSON on success.
// Returns error which reports invalid inputs, ErrLimitExceeded or ErrJSONDepthExceeded.
func AppendJSONRecordFromSchema(
	schema *JSONSchema,
	frame *JSONFrame,
	recordIndex uint16,
	rowIndex uint32,
	destination []byte,
	maxBytes int,
	maxDepth uint32,
) ([]byte, error) {
	if maxBytes <= 0 {
		maxBytes = DefaultMaxJSONBytes
	}
	if maxDepth == 0 {
		maxDepth = DefaultMaxDepth
	}
	if schema == nil || frame == nil || int(recordIndex) >= len(schema.Records) {
		return nil, ErrInvalidValue
	}
	record := &schema.Records[recordIndex]
	if int(record.Slot) >= len(frame.Sections) {
		return nil, ErrInvalidValue
	}
	meta := frame.Sections[record.Slot]
	if !meta.Present || rowIndex >= meta.Count {
		return nil, ErrInvalidValue
	}
	walker := jsonWalker{
		schema:   schema,
		frame:    frame,
		maxBytes: maxBytes,
		maxDepth: min(maxDepth, MaxJSONDepth),
	}
	startDepth := uint32(0)
	if record.IsDepthNode {
		startDepth = 1
	}
	return walker.appendRecordRow(record, meta, rowIndex, destination, startDepth)
}

// appendJSONKey appends the separator and quoted name that open an object member.
//
// Takes destination ([]byte) which receives the member key.
// Takes index (int) which is zero for the first member of the object.
// Takes name (string) which is the member name to escape.
//
// Returns []byte which contains destination followed by the key and a colon.
//
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
func appendJSONKey(destination []byte, index int, name string) []byte {
	if index == 0 {
		destination = append(destination, '{')
	} else {
		destination = append(destination, ',')
	}
	destination = appendJSONText(destination, name)
	return append(destination, ':')
}

// wrapJSONFieldError names the field whose value failed, unless an inner field is already
// named.
//
// Wrapping once keeps the message size independent of the nesting depth.
//
// Takes err (error) which is the failure.
// Takes field (string) which is the schema name of the field.
//
// Returns error which wraps err.
func wrapJSONFieldError(err error, field string) error {
	if _, named := errors.AsType[*jsonFieldError](err); named {
		return err
	}
	return &jsonFieldError{err: err, field: field}
}

// nextJSONRecordDepth computes the recursion depth for entering target from sourceCycle.
//
// Takes sourceCycle (int16) which identifies the caller's cyclic component, or -1.
// Takes target (*JSONRecordSpec) which describes the record being entered.
// Takes currentDepth (uint32) which gives the caller's active cycle depth.
//
// Returns uint32 which gives the depth passed to appendRecordRow.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-LINEAGE-CANONICAL
//rocq:borrows target claim=P-LINEAGE-CANONICAL
//rocq:requires target != nil claim=P-LINEAGE-CANONICAL
//rocq:nopanic claim=P-LINEAGE-CANONICAL
//rocq:ensures sourceCycle < 0 && target.IsDepthNode ==> result == 1 claim=P-LINEAGE-CANONICAL
//rocq:ensures sourceCycle < 0 && !target.IsDepthNode ==> result == 0 claim=P-LINEAGE-CANONICAL
//rocq:ensures sourceCycle >= 0 && target.Cycle == sourceCycle && !target.IsDepthNode ==> result == currentDepth claim=P-LINEAGE-CANONICAL
func nextJSONRecordDepth(sourceCycle int16, target *JSONRecordSpec, currentDepth uint32) uint32 {
	sameCycle := sourceCycle >= 0 && target.Cycle == sourceCycle
	switch {
	case sameCycle && target.IsDepthNode:
		return currentDepth + 1
	case sameCycle:
		return currentDepth
	case target.IsDepthNode:
		return 1
	default:
		return 0
	}
}

// appendWireScalarJSON reads one little-endian scalar from buffer and appends its JSON.
//
// Takes destination ([]byte) which receives the formatted scalar.
// Takes buffer ([]byte) which holds the wire bytes.
// Takes byteOffset (uint64) which locates the scalar within buffer.
// Takes kind (JSONKind) which selects the scalar width and formatting rule.
//
// Returns []byte which contains destination followed by the formatted scalar.
// Returns error which is ErrBoundsViolation when buffer is too short.
func appendWireScalarJSON(destination, buffer []byte, byteOffset uint64, kind JSONKind) ([]byte, error) {
	bits, err := readScalarBits(buffer, byteOffset, kind)
	if err != nil {
		return nil, err
	}
	return appendScalarBitsJSON(destination, kind, bits), nil
}

// readScalarBits reads the raw little-endian bit pattern for a scalar kind.
//
// Takes buffer ([]byte) which holds the wire bytes.
// Takes byteOffset (uint64) which locates the scalar within buffer.
// Takes kind (JSONKind) which selects the wire width (1, 2, 4 or 8 bytes).
//
// Returns uint64 which holds the zero-extended scalar bits.
// Returns error which is ErrBoundsViolation when buffer is too short.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-JSON
//rocq:borrows buffer claim=P-WIRE-JSON
//rocq:nopanic claim=P-WIRE-JSON
//rocq:ensures result.1 != nil ==> result.0 == 0 claim=P-WIRE-JSON
func readScalarBits(buffer []byte, byteOffset uint64, kind JSONKind) (uint64, error) {
	bufferLength := uint64(len(buffer))
	switch kind {
	case JSONKindBool, JSONKindU8, JSONKindI8:
		if byteOffset > bufferLength || bufferLength-byteOffset < jsonBitmaskWidth1 {
			return 0, ErrBoundsViolation
		}
		return uint64(buffer[byteOffset]), nil
	case JSONKindU16, JSONKindI16:
		if byteOffset > bufferLength || bufferLength-byteOffset < jsonBitmaskWidth2 {
			return 0, ErrBoundsViolation
		}
		return uint64(binary.LittleEndian.Uint16(buffer[byteOffset : byteOffset+jsonBitmaskWidth2])), nil
	case JSONKindU32, JSONKindI32, JSONKindF32:
		if byteOffset > bufferLength || bufferLength-byteOffset < jsonBitmaskWidth4 {
			return 0, ErrBoundsViolation
		}
		return uint64(binary.LittleEndian.Uint32(buffer[byteOffset : byteOffset+jsonBitmaskWidth4])), nil
	case JSONKindU64, JSONKindI64, JSONKindF64:
		if byteOffset > bufferLength || bufferLength-byteOffset < jsonBitmaskWidth8 {
			return 0, ErrBoundsViolation
		}
		return binary.LittleEndian.Uint64(buffer[byteOffset : byteOffset+jsonBitmaskWidth8]), nil
	default:
		return 0, ErrInvalidValue
	}
}

// appendScalarBitsJSON formats raw scalar bits into canonical JSON.
//
// Takes destination ([]byte) which receives the formatted scalar.
// Takes kind (JSONKind) which selects the scalar type.
// Takes bits (uint64) which holds the raw zero-extended scalar bits.
//
// Returns []byte which contains destination followed by the formatted scalar.
func appendScalarBitsJSON(destination []byte, kind JSONKind, bits uint64) []byte {
	switch kind {
	case JSONKindBool:
		return strconv.AppendBool(destination, bits != 0)
	case JSONKindU8:
		return strconv.AppendUint(destination, bits&jsonMask8, jsonDecimalBase)
	case JSONKindI8:
		return appendSignedBitsJSON(destination, bits&jsonMask8, jsonSign8, jsonMask8)
	case JSONKindU16:
		return strconv.AppendUint(destination, bits&jsonMask16, jsonDecimalBase)
	case JSONKindI16:
		return appendSignedBitsJSON(destination, bits&jsonMask16, jsonSign16, jsonMask16)
	case JSONKindU32:
		return strconv.AppendUint(destination, bits&jsonMask32, jsonDecimalBase)
	case JSONKindI32:
		return appendSignedBitsJSON(destination, bits&jsonMask32, jsonSign32, jsonMask32)
	case JSONKindU64:
		return strconv.AppendUint(destination, bits, jsonDecimalBase)
	case JSONKindI64:
		return appendSignedBitsJSON(destination, bits, jsonSign64, jsonMask64)
	case JSONKindF32:
		return appendJSONFloat32(destination, math.Float32frombits(uint32(min(bits&jsonMask32, math.MaxUint32))))
	case JSONKindF64:
		return appendJSONFloat64(destination, math.Float64frombits(bits))
	default:
		return destination
	}
}

// appendSignedBitsJSON formats a two's complement signed integer from its raw bits.
//
// Takes destination ([]byte) which receives the formatted decimal number.
// Takes bits (uint64) which holds the masked two's complement bit pattern.
// Takes signBit (uint64) which identifies the sign bit for the integer width.
// Takes widthMask (uint64) which selects all bits of the integer width.
//
// Returns []byte which contains destination followed by the signed decimal string.
func appendSignedBitsJSON(destination []byte, bits, signBit, widthMask uint64) []byte {
	if bits&signBit != 0 {
		destination = append(destination, '-')
		magnitude := (^bits + 1) & widthMask
		return strconv.AppendUint(destination, magnitude, jsonDecimalBase)
	}
	return strconv.AppendUint(destination, bits, jsonDecimalBase)
}
