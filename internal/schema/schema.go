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

package schema

import (
	"fmt"
	"iter"
	"slices"
	"strconv"
	"strings"
)

const (
	// DefaultMaxDiagnostics bounds retained error and warning reports per schema.
	DefaultMaxDiagnostics = 64

	// maximumPreviewRunes limits quoted user text in messages, in code points.
	maximumPreviewRunes = 128

	// SectionKindRecordTable identifies a fixed-stride 8-byte aligned record arena.
	SectionKindRecordTable uint8 = 1

	// SectionKindStringSlab identifies the sorted deduplicated UTF-8 string slab.
	SectionKindStringSlab uint8 = 2

	// SectionKindBlobSlab identifies the sequential owned binary blob slab.
	SectionKindBlobSlab uint8 = 3

	// SectionKindFixedVector identifies a contiguous fixed-stride element vector.
	SectionKindFixedVector uint8 = 4

	// SectionIDStringSlab is the fixed directory identifier for StringSlab.
	SectionIDStringSlab uint16 = 0

	// SectionIDBlobSlab is the fixed directory identifier for BlobSlab.
	SectionIDBlobSlab uint16 = 1

	// SectionIDFirstSchema is the first directory identifier assignable to schemas.
	SectionIDFirstSchema uint16 = 2

	// SectionIDReservedMax is the reserved sentinel section identifier.
	SectionIDReservedMax uint16 = 0xFFFF

	// RecordAlignment is the mandatory byte alignment of every record epoch stride.
	RecordAlignment uint32 = 8

	// ReferenceSize is the wire width in bytes of a 1-based reference handle.
	ReferenceSize uint32 = 4

	// ReferenceAlignment is the natural byte alignment of a 1-based reference handle.
	ReferenceAlignment uint32 = 4

	// SliceReferenceSize counts the bytes in a slice start and count.
	SliceReferenceSize uint32 = 8

	// SliceReferenceAlignment is the natural byte alignment of a slice reference.
	SliceReferenceAlignment uint32 = 4

	// UnionSize is the wire width in bytes of an indirect-arena tagged union slot.
	UnionSize uint32 = 8

	// UnionAlignment sets the byte alignment of a tagged union slot.
	UnionAlignment uint32 = 4

	// MaxPresenceBitsPerEpoch caps the number of bitmask fields per epoch.
	MaxPresenceBitsPerEpoch = 64

	// MaxInlineUnionPayloadBytes is the largest scalar width inlined in a union slot.
	MaxInlineUnionPayloadBytes uint32 = 4

	// SyntheticMapRecordPrefix is the reserved name prefix for desugared map records.
	SyntheticMapRecordPrefix = "_Map_"

	// SyntheticVectorSectionPrefix prefixes the names of owned vector sections.
	SyntheticVectorSectionPrefix = "_Vector_"

	// syntheticValueNodeSectionName names the synthetic dynamic value node table.
	syntheticValueNodeSectionName = "_Value"

	// syntheticValueMapSectionName names the synthetic dynamic value map entry table.
	syntheticValueMapSectionName = "_ValueMapEntry"

	// ValueNodeStride is the fixed wire width in bytes of one dynamic value node.
	ValueNodeStride uint32 = 16

	// ValueMapEntryStride is the fixed wire width in bytes of one dynamic value map entry.
	ValueMapEntryStride uint32 = 8

	// scalarWidth1 sets the width of a 1-byte scalar.
	scalarWidth1 uint32 = 1

	// scalarWidth2 sets the width of a 2-byte scalar.
	scalarWidth2 uint32 = 2

	// scalarWidth4 sets the width of a 4-byte scalar.
	scalarWidth4 uint32 = 4

	// scalarWidth8 sets the width of an eight-byte scalar.
	scalarWidth8 uint32 = 8

	// FingerprintBytes is the byte width of the schema fingerprint.
	FingerprintBytes = 16

	// labelUnknown labels unrecognised schema kinds.
	labelUnknown = "unknown"

	// labelString names the string type in schema syntax.
	labelString = "string"

	// labelBool names the boolean type in schema syntax.
	labelBool = "bool"

	// asciiCaseDelta converts between uppercase and lowercase ASCII letters.
	asciiCaseDelta = 'a' - 'A'
)

// Severity classifies the importance of a schema diagnostic.
type Severity uint8

const (
	// SeverityError indicates a fatal schema error that blocks code generation.
	SeverityError Severity = iota

	// SeverityWarning indicates a non-fatal schema advisory.
	SeverityWarning
)

// ScalarKind identifies a built-in scalar type in a Periwinkle schema.
type ScalarKind uint8

const (
	// ScalarNone represents an unset or non-scalar kind.
	ScalarNone ScalarKind = iota

	// ScalarBool is the 1-byte boolean scalar.
	ScalarBool

	// ScalarU8 is the 1-byte unsigned integer scalar.
	ScalarU8

	// ScalarI8 is the 1-byte signed integer scalar.
	ScalarI8

	// ScalarU16 is the 2-byte unsigned integer scalar.
	ScalarU16

	// ScalarI16 is the 2-byte signed integer scalar.
	ScalarI16

	// ScalarU32 is the 4-byte unsigned integer scalar.
	ScalarU32

	// ScalarI32 is the 4-byte signed integer scalar.
	ScalarI32

	// ScalarU64 is the 8-byte unsigned integer scalar.
	ScalarU64

	// ScalarI64 is the 8-byte signed integer scalar.
	ScalarI64

	// ScalarF32 is the 4-byte IEEE-754 single-precision float scalar.
	ScalarF32

	// ScalarF64 is the 8-byte IEEE-754 double-precision float scalar.
	ScalarF64
)

// TypeKind classifies the syntactic form of a TypeExpression.
type TypeKind uint8

const (
	// TypeScalar represents a built-in scalar type.
	TypeScalar TypeKind = iota

	// TypeString represents a UTF-8 string reference.
	TypeString

	// TypeBytes represents a sequential binary blob reference.
	TypeBytes

	// TypeNamed represents a reference to an enum, struct, union, or record.
	TypeNamed

	// TypeArray represents a fixed-length inline array [N]T.
	TypeArray

	// TypeSlice represents a variable-length slice []T.
	TypeSlice

	// TypeMap represents a string-keyed sorted map map[string]V.
	TypeMap

	// TypeValue represents the built-in recursive dynamic value type.
	TypeValue
)

// GraphKind classifies the ownership and reference graph policy of a record.
type GraphKind uint8

const (
	// GraphOwned indicates a record strictly owned via a sequential cursor.
	GraphOwned GraphKind = iota

	// GraphTree indicates a recursive tree anchor verified in canonical BFS order.
	GraphTree

	// GraphDAG indicates a recursive DAG anchor verified in topological order.
	GraphDAG

	// GraphShared indicates a shared table referenced by index.
	GraphShared
)

// DefaultKind identifies the literal kind of a field default value.
type DefaultKind uint8

const (
	// DefaultNone indicates the field has no explicit default literal.
	DefaultNone DefaultKind = iota

	// DefaultBool indicates a boolean default literal.
	DefaultBool

	// DefaultInt indicates a signed integer default literal.
	DefaultInt

	// DefaultUint indicates an unsigned integer default literal.
	DefaultUint

	// DefaultFloat indicates a floating-point default literal.
	DefaultFloat

	// DefaultEnum indicates an enum variant name default literal.
	DefaultEnum

	// DefaultString indicates a string default literal.
	DefaultString
)

// UnionPayloadKind classifies how a union variant stores its payload in the 8-byte slot.
type UnionPayloadKind uint8

const (
	// UnionPayloadUnit indicates a tag-only variant whose 4-byte payload is zero.
	UnionPayloadUnit UnionPayloadKind = iota

	// UnionPayloadScalar indicates an inline scalar of width 1 to 4 bytes.
	UnionPayloadScalar

	// UnionPayloadEnum indicates an inline enum of width 1 to 4 bytes.
	UnionPayloadEnum

	// UnionPayloadString indicates a 4-byte StringRef payload.
	UnionPayloadString

	// UnionPayloadBytes indicates a 4-byte BlobRef payload.
	UnionPayloadBytes

	// UnionPayloadRecord indicates a 1-based Ref into the target record section.
	UnionPayloadRecord

	// UnionPayloadValue indicates a 4-byte dynamic value reference into _Value.
	UnionPayloadValue
)

// String returns the textual name of s.
//
// Returns string which names the kind or reports an unknown value.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures len(result) > 0 claim=P-SCHEMA-LAYOUT
func (s Severity) String() string {
	switch s {
	case SeverityError:
		return "error"
	case SeverityWarning:
		return "warning"
	default:
		return labelUnknown
	}
}

// Position records a 1-based source location in a schema file.
type Position struct {
	// File identifies the input when a filename was supplied.
	File string

	// Line records the one-based source line.
	Line int

	// Column records the one-based source column.
	Column int

	// Offset indexes the first byte from the start of the input.
	Offset int
}

// String formats the source position as file:line:column or line:column.
//
// Returns string which is empty when File is empty and Line is non-positive.
func (p Position) String() string {
	if p.File != "" {
		return fmt.Sprintf("%s:%d:%d", p.File, p.Line, p.Column)
	}
	if p.Line > 0 {
		return fmt.Sprintf("%d:%d", p.Line, p.Column)
	}
	return ""
}

// Diagnostic reports a structured schema validation or resolution finding.
type Diagnostic struct {
	// Code identifies the violated constraint.
	Code string

	// Message describes the finding.
	Message string

	// Position locates the finding in the source.
	Position Position

	// Severity distinguishes errors from warnings.
	Severity Severity
}

// String formats d for human-readable output.
//
// Returns string which combines the source position, code and message.
func (d Diagnostic) String() string {
	location := d.Position.String()
	if location != "" {
		return fmt.Sprintf("%s: %s [%s]: %s", location, d.Severity.String(), d.Code, d.Message)
	}
	return fmt.Sprintf("%s [%s]: %s", d.Severity.String(), d.Code, d.Message)
}

// String returns the schema syntax name of k.
//
// Returns string which names the scalar or is empty for an invalid kind.
func (k ScalarKind) String() string {
	return k.GoType()
}

// Size returns the wire width in bytes of k, or 0 for ScalarNone.
//
// Returns uint32 which gives the scalar width in bytes or zero for an invalid kind.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:compiler-differential reference=noopt claim=P-SCHEMA-LAYOUT
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures result == 0 || result == 1 || result == 2 || result == 4 || result == 8 claim=P-SCHEMA-LAYOUT
//rocq:ensures (result == 0) == (self == ScalarNone || self > ScalarF64) claim=P-SCHEMA-LAYOUT
//rocq:ensures (self == ScalarBool || self == ScalarU8 || self == ScalarI8) ==> result == 1 claim=P-SCHEMA-LAYOUT
//rocq:ensures (self == ScalarU16 || self == ScalarI16) ==> result == 2 claim=P-SCHEMA-LAYOUT
//rocq:ensures (self == ScalarU32 || self == ScalarI32 || self == ScalarF32) ==> result == 4 claim=P-SCHEMA-LAYOUT
//rocq:ensures (self == ScalarU64 || self == ScalarI64 || self == ScalarF64) ==> result == 8 claim=P-SCHEMA-LAYOUT
func (k ScalarKind) Size() uint32 {
	switch k {
	case ScalarBool, ScalarU8, ScalarI8:
		return scalarWidth1
	case ScalarU16, ScalarI16:
		return scalarWidth2
	case ScalarU32, ScalarI32, ScalarF32:
		return scalarWidth4
	case ScalarU64, ScalarI64, ScalarF64:
		return scalarWidth8
	default:
		return 0
	}
}

// Alignment returns the natural alignment in bytes of k, or 0 for ScalarNone.
//
// Returns uint32 which gives the byte alignment or zero for an invalid kind.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures result == 0 || result == 1 || result == 2 || result == 4 || result == 8 claim=P-SCHEMA-LAYOUT
//rocq:ensures (result == 0) == (self == ScalarNone || self > ScalarF64) claim=P-SCHEMA-LAYOUT
//rocq:ensures (self == ScalarBool || self == ScalarU8 || self == ScalarI8) ==> result == 1 claim=P-SCHEMA-LAYOUT
//rocq:ensures (self == ScalarU16 || self == ScalarI16) ==> result == 2 claim=P-SCHEMA-LAYOUT
//rocq:ensures (self == ScalarU32 || self == ScalarI32 || self == ScalarF32) ==> result == 4 claim=P-SCHEMA-LAYOUT
//rocq:ensures (self == ScalarU64 || self == ScalarI64 || self == ScalarF64) ==> result == 8 claim=P-SCHEMA-LAYOUT
func (k ScalarKind) Alignment() uint32 {
	return k.Size()
}

// GoType returns the corresponding Go built-in type name for k.
//
// Returns string which names the Go type or is empty for an unknown scalar.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures (result == "") == (self == ScalarNone || self > ScalarF64) claim=P-SCHEMA-LAYOUT
//rocq:ensures self >= ScalarBool && self <= ScalarF64 ==> len(result) > 0 claim=P-SCHEMA-LAYOUT
func (k ScalarKind) GoType() string {
	switch k {
	case ScalarBool:
		return labelBool
	case ScalarU8:
		return "uint8"
	case ScalarI8:
		return "int8"
	case ScalarU16:
		return "uint16"
	case ScalarI16:
		return "int16"
	case ScalarU32:
		return "uint32"
	case ScalarI32:
		return "int32"
	case ScalarU64:
		return "uint64"
	case ScalarI64:
		return "int64"
	case ScalarF32:
		return "float32"
	case ScalarF64:
		return "float64"
	default:
		return ""
	}
}

// IsFloat reports whether k is an IEEE-754 floating-point scalar.
//
// Returns bool which reports whether the scalar stores a floating-point number.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures result == (self == ScalarF32 || self == ScalarF64) claim=P-SCHEMA-LAYOUT
func (k ScalarKind) IsFloat() bool {
	return k == ScalarF32 || k == ScalarF64
}

// IsInteger reports whether k is a signed or unsigned integer scalar.
//
// Returns bool which reports whether the scalar stores an integer.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures result == (self >= ScalarU8 && self <= ScalarI64) claim=P-SCHEMA-LAYOUT
func (k ScalarKind) IsInteger() bool {
	switch k {
	case ScalarU8, ScalarI8, ScalarU16, ScalarI16, ScalarU32, ScalarI32, ScalarU64, ScalarI64:
		return true
	default:
		return false
	}
}

// IsSigned reports whether k is a signed integer scalar.
//
// Returns bool which reports whether the scalar stores a signed integer.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures result == (self == ScalarI8 || self == ScalarI16 || self == ScalarI32 || self == ScalarI64) claim=P-SCHEMA-LAYOUT
//rocq:ensures result ==> (self >= ScalarU8 && self <= ScalarI64) claim=P-SCHEMA-LAYOUT
func (k ScalarKind) IsSigned() bool {
	switch k {
	case ScalarI8, ScalarI16, ScalarI32, ScalarI64:
		return true
	default:
		return false
	}
}

// InlineUnionCapable reports whether k fits inline inside a 4-byte union payload slot.
//
// Returns bool which reports whether the payload fits the inline union slot.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures result == ((self >= ScalarBool && self <= ScalarI32) || self == ScalarF32) claim=P-SCHEMA-LAYOUT
//rocq:ensures self == ScalarNone || self == ScalarU64 || self == ScalarI64 || self == ScalarF64 || self > ScalarF64 ==> !result claim=P-SCHEMA-LAYOUT
func (k ScalarKind) InlineUnionCapable() bool {
	size := k.Size()
	return size >= scalarWidth1 && size <= MaxInlineUnionPayloadBytes
}

// String returns the textual name of k.
//
// Returns string which names the kind or reports an unknown value.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures len(result) > 0 claim=P-SCHEMA-LAYOUT
func (k TypeKind) String() string {
	switch k {
	case TypeScalar:
		return "scalar"
	case TypeString:
		return labelString
	case TypeBytes:
		return "bytes"
	case TypeNamed:
		return "named"
	case TypeArray:
		return "array"
	case TypeSlice:
		return "slice"
	case TypeMap:
		return "map"
	case TypeValue:
		return "value"
	default:
		return labelUnknown
	}
}

// TypeExpression represents a parsed type expression in a schema declaration.
type TypeExpression struct {
	// Element points to the element type of an array or slice.
	Element *TypeExpression

	// Key points to the key type of a map.
	Key *TypeExpression

	// Value points to the value type of a map.
	Value *TypeExpression

	// Qualifier names the optional import alias preceding Name for a qualified type.
	Qualifier string

	// Name names the referenced type for a named expression.
	Name string

	// Position locates the type expression in the source.
	Position Position

	// ArrayLength counts elements in a fixed array.
	ArrayLength uint32

	// Kind identifies the type expression form.
	Kind TypeKind

	// Scalar identifies the built-in scalar type.
	Scalar ScalarKind

	// Optional marks a type that permits an absent field.
	Optional bool
}

// String renders t in canonical .pwk type syntax.
//
// Returns string which contains the canonical type spelling.
func (t TypeExpression) String() string {
	prefix := ""
	if t.Optional {
		prefix = "?"
	}
	switch t.Kind {
	case TypeScalar:
		return prefix + t.Scalar.String()
	case TypeString:
		return prefix + labelString
	case TypeBytes:
		return prefix + "[]byte"
	case TypeNamed:
		if t.Qualifier != "" {
			return prefix + t.Qualifier + "." + t.Name
		}
		return prefix + t.Name
	case TypeArray:
		if t.Element == nil {
			return prefix + "[" + strconv.FormatUint(uint64(t.ArrayLength), 10) + "]"
		}
		return prefix + "[" + strconv.FormatUint(uint64(t.ArrayLength), 10) + "]" + t.Element.String()
	case TypeSlice:
		if t.Element == nil {
			return "[]"
		}
		return "[]" + t.Element.String()
	case TypeMap:
		keyText := ""
		if t.Key != nil {
			keyText = t.Key.String()
		}
		valueText := ""
		if t.Value != nil {
			valueText = t.Value.String()
		}
		return "map[" + keyText + "]" + valueText
	case TypeValue:
		return prefix + "value"
	default:
		return ""
	}
}

// String returns the annotation name of g.
//
// Returns string which names the ownership annotation.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures len(result) > 0 claim=P-SCHEMA-LAYOUT
func (g GraphKind) String() string {
	switch g {
	case GraphOwned:
		return "owned"
	case GraphTree:
		return "@tree"
	case GraphDAG:
		return "@dag"
	case GraphShared:
		return "@shared"
	default:
		return labelUnknown
	}
}

// String returns the textual name of k.
//
// Returns string which names the kind or reports an unknown value.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures len(result) > 0 claim=P-SCHEMA-LAYOUT
func (k DefaultKind) String() string {
	switch k {
	case DefaultNone:
		return "none"
	case DefaultBool:
		return labelBool
	case DefaultInt:
		return "int"
	case DefaultUint:
		return "uint"
	case DefaultFloat:
		return "float"
	case DefaultEnum:
		return "enum"
	case DefaultString:
		return labelString
	default:
		return labelUnknown
	}
}

// DefaultLiteral stores an explicit default value attached to a record field.
type DefaultLiteral struct {
	// StringValue stores the string default.
	StringValue string

	// EnumValue names the default enum member.
	EnumValue string

	// IntValue stores the signed integer default.
	IntValue int64

	// UintValue stores the unsigned integer default.
	UintValue uint64

	// FloatValue stores the floating-point default.
	FloatValue float64

	// Kind selects the active default or marks an absent default.
	Kind DefaultKind

	// BoolValue stores the boolean default.
	BoolValue bool
}

// EnumValue represents a single named enumerator inside an enum declaration.
type EnumValue struct {
	// Name stores the schema identifier.
	Name string

	// Comment preserves the leading declaration comment.
	Comment string

	// Position locates the declaration in the schema source.
	Position Position

	// Value stores the integer assigned to the member.
	Value int64
}

// EnumDeclaration declares a dense integer enumeration type.
type EnumDeclaration struct {
	// Values lists enum members in declaration order.
	Values []EnumValue

	// Name stores the schema identifier.
	Name string

	// Comment preserves the leading declaration comment.
	Comment string

	// Position locates the declaration in the schema source.
	Position Position

	// Underlying identifies the integer storage type.
	Underlying ScalarKind

	// Open allows enum values outside the declared set.
	Open bool
}

// PadSpan describes a contiguous verified zero-padding byte range [Offset,
// Offset+Length).
type PadSpan struct {
	// Offset locates the start in bytes.
	Offset uint32

	// Length counts consecutive padding bytes.
	Length uint32
}

// StructField declares a single inline field inside a non-evolvable struct.
type StructField struct {
	// Name stores the schema identifier.
	Name string

	// Comment preserves the leading declaration comment.
	Comment string

	// Position locates the declaration in the schema source.
	Position Position

	// Type describes the declared field type.
	Type TypeExpression

	// Offset locates the start in bytes.
	Offset uint32

	// Size counts bytes in the wire layout.
	Size uint32

	// Alignment specifies the required byte alignment.
	Alignment uint32

	// RawIEEE754 preserves the floating-point bit pattern when set.
	RawIEEE754 bool
}

// StructDeclaration declares a fixed-layout, non-evolvable inline value struct.
type StructDeclaration struct {
	// Fields lists fields in declaration order.
	Fields []StructField

	// Pads lists byte ranges that must contain zeroes.
	Pads []PadSpan

	// DuplicateAttributes records repeated declaration attributes for vetting.
	DuplicateAttributes []string

	// Name stores the schema identifier.
	Name string

	// Comment preserves the leading declaration comment.
	Comment string

	// SortedBy names the field used to order slice elements of the struct.
	SortedBy string

	// Position locates the declaration in the schema source.
	Position Position

	// SortedByFieldIndex selects the sort field or is negative when unresolved.
	SortedByFieldIndex int

	// Size counts bytes in the wire layout.
	Size uint32

	// Alignment specifies the required byte alignment.
	Alignment uint32
}

// fieldIndex returns the declaration index of name in s.Fields or -1.
//
// Takes name (string) which names the field to locate.
//
// Returns int which indexes s.Fields or is -1 when name is empty or missing.
func (s *StructDeclaration) fieldIndex(name string) int {
	if name == "" {
		return -1
	}
	return slices.IndexFunc(s.Fields, func(field StructField) bool { return field.Name == name })
}

// String returns the textual name of k.
//
// Returns string which names the kind or reports an unknown value.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures len(result) > 0 claim=P-SCHEMA-LAYOUT
func (k UnionPayloadKind) String() string {
	switch k {
	case UnionPayloadUnit:
		return "unit"
	case UnionPayloadScalar:
		return "scalar"
	case UnionPayloadEnum:
		return "enum"
	case UnionPayloadString:
		return labelString
	case UnionPayloadBytes:
		return "bytes"
	case UnionPayloadRecord:
		return "record"
	case UnionPayloadValue:
		return "value"
	default:
		return labelUnknown
	}
}

// UnionVariant represents a single tagged arm of a union declaration.
type UnionVariant struct {
	// Payload points to the payload type or is nil for a unit variant.
	Payload *TypeExpression

	// Name stores the schema identifier.
	Name string

	// Comment preserves the leading declaration comment.
	Comment string

	// Position locates the declaration in the schema source.
	Position Position

	// PayloadSize counts bytes occupied by the encoded payload.
	PayloadSize uint32

	// TargetSectionID identifies the referenced wire section.
	TargetSectionID uint16

	// Tag selects the active union variant.
	Tag uint8

	// PayloadKind selects the payload encoding.
	PayloadKind UnionPayloadKind
}

// UnionDeclaration declares a tagged indirect-arena sum type.
type UnionDeclaration struct {
	// Variants lists the variants in declaration order.
	Variants []UnionVariant

	// Name stores the schema identifier.
	Name string

	// Comment preserves the leading declaration comment.
	Comment string

	// Position locates the declaration in the schema source.
	Position Position
}

// FieldLayout records the resolved byte placement of a record field within its epoch.
//
//rocq:invariant self.BitmaskBit < MaxPresenceBitsPerEpoch claim=P-SCHEMA-LAYOUT
type FieldLayout struct {
	// FieldIndex selects the field in declaration order.
	FieldIndex int

	// Offset locates the start in bytes.
	Offset uint32

	// Size counts bytes in the wire layout.
	Size uint32

	// Alignment specifies the required byte alignment.
	Alignment uint32

	// Epoch identifies the layout revision.
	Epoch uint32

	// BitmaskBit selects the presence bit when a mask is required.
	BitmaskBit uint8

	// HasBitmask reports whether the field has a presence bit.
	HasBitmask bool
}

// EpochLayout describes the resolved wire layout of a single record schema epoch.
//
//rocq:invariant self.BitmaskFieldCount <= MaxPresenceBitsPerEpoch claim=P-SCHEMA-LAYOUT
type EpochLayout struct {
	// Fields lists fields in wire placement order.
	Fields []FieldLayout

	// Pads lists byte ranges that must contain zeroes.
	Pads []PadSpan

	// Epoch identifies the layout revision.
	Epoch uint32

	// StartOffset locates the first byte of the epoch in a record.
	StartOffset uint32

	// EndOffset gives the aligned stride through this epoch.
	EndOffset uint32

	// BitmaskOffset locates the presence mask within the record.
	BitmaskOffset uint32

	// BitmaskSize counts bytes reserved for the presence mask.
	BitmaskSize uint32

	// BitmaskFieldCount counts fields represented in the presence mask.
	BitmaskFieldCount uint8
}

// FieldDeclaration declares a single field inside an evolvable record table.
type FieldDeclaration struct {
	// Name stores the schema identifier.
	Name string

	// Comment preserves the leading declaration comment.
	Comment string

	// DesugaredRecord names the synthetic map entry record when present.
	DesugaredRecord string

	// RenamedFrom stores the previous field name used to check logical digest IDs across
	// lineage revisions.
	RenamedFrom string

	// Position locates the declaration in the schema source.
	Position Position

	// Default supplies the field default when declared.
	Default DefaultLiteral

	// Type describes the declared field type.
	Type TypeExpression

	// Layout stores the resolved field placement.
	Layout FieldLayout

	// Since identifies the epoch that introduced the field.
	Since uint32

	// FieldID pins the field's logical digest ID when HasFieldID is set.
	FieldID uint32

	// TargetSectionID identifies the referenced wire section.
	TargetSectionID uint16

	// Deprecated retains the wire slot while retiring the field from the public API.
	Deprecated bool

	// Nullable distinguishes an absent optional string from an empty one.
	Nullable bool

	// RawIEEE754 preserves the floating-point bit pattern when set.
	RawIEEE754 bool

	// HasTargetSection distinguishes a section reference from an inline field.
	HasTargetSection bool

	// HasFieldID reports whether @field_id pins FieldID.
	HasFieldID bool

	// useSlabReference records whether a field already uses the short reference name.
	useSlabReference bool
}

// ReferenceMethodSuffix chooses the suffix for a string or blob reference accessor.
//
// Returns string which is SlabReference when another live field claims the Reference
// name, and Reference otherwise.
func (f *FieldDeclaration) ReferenceMethodSuffix() string {
	if f.useSlabReference {
		return "SlabReference"
	}
	return "Reference"
}

// RecordDeclaration declares an evolvable fixed-stride arena table.
type RecordDeclaration struct {
	// Fields lists fields in declaration order.
	Fields []FieldDeclaration

	// Epochs lists layouts in ascending epoch order.
	Epochs []EpochLayout

	// DuplicateAttributes lists repeated record attributes for validation.
	DuplicateAttributes []string

	// Name stores the schema identifier.
	Name string

	// Comment preserves the leading declaration comment.
	Comment string

	// SortedBy names the field used to order records.
	SortedBy string

	// Position locates the declaration in the schema source.
	Position Position

	// SCCIndex selects the resolved component or is negative before resolution.
	SCCIndex int

	// SortedByFieldIndex selects the sort field or is negative when unresolved.
	SortedByFieldIndex int

	// GraphAttributeCount counts ownership annotations on the record.
	GraphAttributeCount int

	// KnownStride gives the aligned record size through the last known epoch.
	KnownStride uint32

	// Epoch0Stride gives the aligned size of the original record layout.
	Epoch0Stride uint32

	// IntroducedEpoch identifies the first epoch that can reach the section.
	IntroducedEpoch uint32

	// Since stores the @since epoch of a secondary root or zero for other records.
	Since uint32

	// SectionID identifies the assigned wire directory entry.
	SectionID uint16

	// ExplicitID stores the requested section ID.
	ExplicitID uint16

	// Slot indexes the section in the sorted directory.
	Slot uint16

	// Graph selects the record ownership policy.
	Graph GraphKind

	// IsRoot marks a record declared as a root.
	IsRoot bool

	// HasExplicitID distinguishes a requested ID from automatic allocation.
	HasExplicitID bool

	// Synthetic marks a record generated for map entries.
	Synthetic bool

	// InCyclicSCC reports whether the record participates in a cycle.
	InCyclicSCC bool

	// IsSCCAnchor marks the designated tree or DAG anchor.
	IsSCCAnchor bool

	// IsSCCIntermediate marks a non-anchor member of a recursive component.
	IsSCCIntermediate bool
}

// ImportDeclaration records a single compile-time schema import directive.
type ImportDeclaration struct {
	// Alias stores the optional local qualifier for imported declarations.
	Alias string

	// Path stores the declared relative import path.
	Path string

	// Position locates the import directive in the schema source.
	Position Position
}

// ResolvedSection describes a single section in the resolved wire directory.
type ResolvedSection struct {
	// ElementType points to the element type for a vector section.
	ElementType *TypeExpression

	// Name identifies the section within the schema.
	Name string

	// OwnerRecord names the record containing the vector field.
	OwnerRecord string

	// OwnerField names the field owning the vector section.
	OwnerField string

	// RecordIndex selects the record declaration or is negative for other sections.
	RecordIndex int

	// Stride counts bytes between consecutive entries.
	Stride uint32

	// IntroducedEpoch identifies the first epoch that can reach the section.
	IntroducedEpoch uint32

	// SectionID identifies the assigned wire directory entry.
	SectionID uint16

	// Slot indexes the section in the sorted directory.
	Slot uint16

	// ReferenceTargetSectionID identifies the table referenced by vector elements.
	ReferenceTargetSectionID uint16

	// Kind selects the section encoding.
	Kind uint8

	// IsReferenceVector marks a vector whose elements are record references.
	IsReferenceVector bool

	// ElementRawIEEE754 preserves the floating-point bits of vector elements.
	ElementRawIEEE754 bool
}

// StronglyConnectedComponent describes a strongly connected component in the record
// reference graph.
type StronglyConnectedComponent struct {
	// Members lists the record indices in the component.
	Members []int

	// Intermediates lists the non-anchor records in traversal order.
	Intermediates []int

	// ID indexes the component in its schema.
	ID int

	// AnchorRecord selects the anchor record in the schema.
	AnchorRecord int

	// AnchorGraph identifies the graph policy of the anchor.
	AnchorGraph GraphKind

	// IsCyclic reports whether the component contains a cycle.
	IsCyclic bool
}

// Schema stores parsed declarations and their resolved wire layout.
type Schema struct {
	// enumIndex maps enum names to declaration indices.
	enumIndex map[string]int

	// structIndex maps struct names to declaration indices.
	structIndex map[string]int

	// unionIndex maps union names to declaration indices.
	unionIndex map[string]int

	// recordIndex maps record names to declaration indices.
	recordIndex map[string]int

	// sectionByID maps wire section IDs to directory slots.
	sectionByID map[uint16]int

	// Emit holds optional code generation surface defaults declared in the schema header. It
	// does not affect wire layout, canonical ASTs or fingerprints.
	Emit *EmitConfig

	// Name stores the schema identifier.
	Name string

	// Package names the target Go package.
	Package string

	// FileComment preserves the leading file comment.
	FileComment string

	// Imports lists schema import statements in source order.
	Imports []ImportDeclaration

	// Enums lists enum declarations in source order.
	Enums []EnumDeclaration

	// Structs lists inline struct declarations in source order.
	Structs []StructDeclaration

	// Unions lists union declarations in source order.
	Unions []UnionDeclaration

	// Records lists user records followed by synthetic map records.
	Records []RecordDeclaration

	// Sections lists resolved wire sections in ascending ID order.
	Sections []ResolvedSection

	// SCCs partitions the record reference graph into strongly connected components.
	SCCs []StronglyConnectedComponent

	// TopologicalVerifyOrder lists section IDs in verification order.
	TopologicalVerifyOrder []uint16

	// TopologicalRecordOrder lists record indices in verification order.
	TopologicalRecordOrder []int

	// CanonicalASTBytes holds the complete schema encoding used for the fingerprint.
	CanonicalASTBytes []byte

	// LineageASTBytes holds the epoch-zero encoding used for the compatibility ID.
	LineageASTBytes []byte

	// ResolutionDiagnostics records wire layout errors for later semantic checks.
	ResolutionDiagnostics []Diagnostic

	// RootRecordIndices lists every root record in declaration order. The first entry is the
	// primary root, which RootRecordIndex also selects.
	RootRecordIndices []int

	// Position locates the declaration in the schema source.
	Position Position

	// Limits holds the work budgets for resolution and checks of this schema.
	Limits WorkLimits

	// MaxDiagnostics limits retained diagnostics per operation.
	MaxDiagnostics int

	// RootRecordIndex selects the primary root record or is negative when absent.
	RootRecordIndex int

	// CompatibilityID identifies the epoch-zero wire contract.
	CompatibilityID uint64

	// ValueIntroducedEpoch identifies the earliest epoch referencing the built-in value
	// type.
	ValueIntroducedEpoch uint32

	// RootSectionID identifies the record table of the primary root.
	RootSectionID uint16

	// ValueNodeSectionID identifies the synthetic _Value table when UsesValue is true.
	ValueNodeSectionID uint16

	// ValueNodeSlot locates _Value in Sections when UsesValue is true.
	ValueNodeSlot uint16

	// ValueMapSectionID identifies the synthetic _ValueMapEntry table when UsesValue is
	// true.
	ValueMapSectionID uint16

	// ValueMapSlot locates _ValueMapEntry in Sections when UsesValue is true.
	ValueMapSlot uint16

	// Fingerprint identifies the complete resolved schema.
	Fingerprint [FingerprintBytes]byte

	// Resolved reports whether layout resolution completed, including failures.
	Resolved bool

	// UsesStrings reports whether a string slab is needed.
	UsesStrings bool

	// UsesBlobs reports whether a blob slab is needed.
	UsesBlobs bool

	// UsesValue reports whether any field or union references the built-in value type.
	UsesValue bool

	// Epoch0UsesStrings reports whether epoch zero needs a string slab.
	Epoch0UsesStrings bool

	// Epoch0UsesBlobs reports whether epoch zero needs a blob slab.
	Epoch0UsesBlobs bool
}

// EnumByName returns the enum declaration with the given name if present.
//
// Takes name (string) which identifies the declaration.
//
// Returns *EnumDeclaration which points into the schema or is nil when absent.
// Returns bool which reports whether the lookup succeeded.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures self == nil ==> result.0 == nil && !result.1 claim=P-SCHEMA-LAYOUT
func (s *Schema) EnumByName(name string) (*EnumDeclaration, bool) {
	if s == nil {
		return nil, false
	}
	if index, ok := s.enumIndex[name]; ok && index >= 0 && index < len(s.Enums) {
		return &s.Enums[index], true
	}
	if s.enumIndex != nil {
		return nil, false
	}
	for index := range s.Enums {
		if s.Enums[index].Name == name {
			return &s.Enums[index], true
		}
	}
	return nil, false
}

// StructByName returns the struct declaration with the given name if present.
//
// Takes name (string) which identifies the declaration.
//
// Returns *StructDeclaration which points into the schema or is nil when absent.
// Returns bool which reports whether the lookup succeeded.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures self == nil ==> result.0 == nil && !result.1 claim=P-SCHEMA-LAYOUT
func (s *Schema) StructByName(name string) (*StructDeclaration, bool) {
	if s == nil {
		return nil, false
	}
	if index, ok := s.structIndex[name]; ok && index >= 0 && index < len(s.Structs) {
		return &s.Structs[index], true
	}
	if s.structIndex != nil {
		return nil, false
	}
	for index := range s.Structs {
		if s.Structs[index].Name == name {
			return &s.Structs[index], true
		}
	}
	return nil, false
}

// UnionByName returns the union declaration with the given name if present.
//
// Takes name (string) which identifies the declaration.
//
// Returns *UnionDeclaration which points into the schema or is nil when absent.
// Returns bool which reports whether the lookup succeeded.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures self == nil ==> result.0 == nil && !result.1 claim=P-SCHEMA-LAYOUT
func (s *Schema) UnionByName(name string) (*UnionDeclaration, bool) {
	if s == nil {
		return nil, false
	}
	if index, ok := s.unionIndex[name]; ok && index >= 0 && index < len(s.Unions) {
		return &s.Unions[index], true
	}
	if s.unionIndex != nil {
		return nil, false
	}
	for index := range s.Unions {
		if s.Unions[index].Name == name {
			return &s.Unions[index], true
		}
	}
	return nil, false
}

// RecordByName returns the record declaration with the given name if present.
//
// Takes name (string) which identifies the declaration.
//
// Returns *RecordDeclaration which points into the schema or is nil when absent.
// Returns bool which reports whether the lookup succeeded.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures self == nil ==> result.0 == nil && !result.1 claim=P-SCHEMA-LAYOUT
func (s *Schema) RecordByName(name string) (*RecordDeclaration, bool) {
	if s == nil {
		return nil, false
	}
	if index, ok := s.recordIndex[name]; ok && index >= 0 && index < len(s.Records) {
		return &s.Records[index], true
	}
	if s.recordIndex != nil {
		return nil, false
	}
	for index := range s.Records {
		if s.Records[index].Name == name {
			return &s.Records[index], true
		}
	}
	return nil, false
}

// SectionByID returns the resolved section with the given wire SectionID if present.
//
// Takes sectionID (uint16) which identifies the wire section.
//
// Returns *ResolvedSection which points into the schema or is nil when absent.
// Returns bool which reports whether the lookup succeeded.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures self == nil ==> result.0 == nil && !result.1 claim=P-SCHEMA-LAYOUT
func (s *Schema) SectionByID(sectionID uint16) (*ResolvedSection, bool) {
	if s == nil {
		return nil, false
	}
	if index, ok := s.sectionByID[sectionID]; ok && index >= 0 && index < len(s.Sections) {
		return &s.Sections[index], true
	}
	if s.sectionByID != nil {
		return nil, false
	}
	for index := range s.Sections {
		if s.Sections[index].SectionID == sectionID {
			return &s.Sections[index], true
		}
	}
	return nil, false
}

// RootRecord finds the primary root record, if present.
//
// Returns *RecordDeclaration which points into the schema or is nil when absent.
// Returns bool which reports whether the lookup succeeded.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures self == nil ==> result.0 == nil && !result.1 claim=P-SCHEMA-LAYOUT
func (s *Schema) RootRecord() (*RecordDeclaration, bool) {
	if s == nil {
		return nil, false
	}
	if s.RootRecordIndex >= 0 && s.RootRecordIndex < len(s.Records) && s.Records[s.RootRecordIndex].IsRoot {
		return &s.Records[s.RootRecordIndex], true
	}
	for index := range s.Records {
		if s.Records[index].IsRoot {
			return &s.Records[index], true
		}
	}
	return nil, false
}

// RootRecords lists roots in declaration order, primary root first, before or after
// layout resolution.
//
// Returns []*RecordDeclaration which holds pointers into the schema or is empty for a nil
// schema or a schema without roots.
//
//rocq:ensures self == nil ==> len(result) == 0 claim=P-SCHEMA-LAYOUT
func (s *Schema) RootRecords() []*RecordDeclaration {
	if s == nil {
		return nil
	}
	if len(s.RootRecordIndices) > 0 {
		roots := make([]*RecordDeclaration, 0, len(s.RootRecordIndices))
		for _, index := range s.RootRecordIndices {
			if index >= 0 && index < len(s.Records) && s.Records[index].IsRoot {
				roots = append(roots, &s.Records[index])
			}
		}
		return roots
	}
	var roots []*RecordDeclaration
	for index := range s.Records {
		if s.Records[index].IsRoot {
			roots = append(roots, &s.Records[index])
		}
	}
	return roots
}

// FieldTargetRecords lists the records that a field references in a resolved schema.
//
// Targets include named records, slice elements, map entry records and record payloads of
// union variants.
//
// Takes field (*FieldDeclaration) which supplies the field to inspect.
//
// Returns iter.Seq[int] which yields record indices without allocating and yields nothing
// for a nil schema or field.
func (s *Schema) FieldTargetRecords(field *FieldDeclaration) iter.Seq[int] {
	return func(yield func(int) bool) {
		if s == nil || field == nil {
			return
		}
		yieldFieldTargetRecords(s, field, yield)
	}
}

// diagnosticsExceeded reports whether resolution has found too many errors. One extra
// finding lets LimitDiagnostics distinguish an exact fit from overflow.
//
// Takes diagnostics ([]Diagnostic) which lists findings in discovery order.
//
// Returns bool which reports whether further diagnostics would be discarded.
func (s *Schema) diagnosticsExceeded(diagnostics []Diagnostic) bool {
	return len(diagnostics) > effectiveDiagnosticLimit(s.MaxDiagnostics)
}

// ParseScalarKind resolves a .pwk scalar keyword into its ScalarKind.
//
// Takes name (string) which supplies the schema keyword.
//
// Returns ScalarKind which identifies the scalar or is ScalarNone for an unknown name.
// Returns bool which reports whether the keyword is recognised.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures !result.1 ==> result.0 == ScalarNone claim=P-SCHEMA-LAYOUT
//rocq:ensures result.1 ==> result.0 >= ScalarBool && result.0 <= ScalarF64 claim=P-SCHEMA-LAYOUT
func ParseScalarKind(name string) (ScalarKind, bool) {
	switch name {
	case labelBool:
		return ScalarBool, true
	case "uint8", "byte":
		return ScalarU8, true
	case "int8":
		return ScalarI8, true
	case "uint16":
		return ScalarU16, true
	case "int16":
		return ScalarI16, true
	case "uint32":
		return ScalarU32, true
	case "int32":
		return ScalarI32, true
	case "uint64":
		return ScalarU64, true
	case "int64":
		return ScalarI64, true
	case "float32":
		return ScalarF32, true
	case "float64":
		return ScalarF64, true
	default:
		return ScalarNone, false
	}
}

// ExportGoName removes underscores and capitalises the first letter of each word. Names
// already in UpperCamelCase retain their spelling.
//
// Takes name (string) which supplies the ASCII schema identifier.
//
// Returns string which contains the converted name, which can be empty for underscores
// alone.
//
//rocq:idempotent claim=P-SCHEMA-LAYOUT
//rocq:ensures len(result) <= len(name) claim=P-SCHEMA-LAYOUT
//rocq:ensures !rocq.contains(result, "_") claim=P-SCHEMA-LAYOUT
//rocq:ensures len(name) == 0 ==> result == "" claim=P-SCHEMA-LAYOUT
func ExportGoName(name string) string {
	if len(name) > 0 && name[0] >= 'A' && name[0] <= 'Z' && !strings.ContainsRune(name, '_') {
		return name
	}
	var builder strings.Builder
	builder.Grow(len(name))
	upperNext := true
	for index := range len(name) {
		character := name[index]
		if character == '_' {
			upperNext = true
			continue
		}
		if upperNext && character >= 'a' && character <= 'z' {
			character -= asciiCaseDelta
		}
		upperNext = false
		builder.WriteByte(character)
	}
	return builder.String()
}

// LimitDiagnostics truncates findings only when the count exceeds the effective limit. It
// clears discarded entries and replaces the last retained finding with a limit error so
// generation cannot proceed after a hidden failure.
//
// Takes diagnostics ([]Diagnostic) which collects earlier findings.
// Takes limit (int) which caps retained diagnostics or selects the default when
// non-positive.
//
// Returns []Diagnostic which aliases the input and records any omission in its final
// entry.
func LimitDiagnostics(diagnostics []Diagnostic, limit int) []Diagnostic {
	limit = effectiveDiagnosticLimit(limit)
	if len(diagnostics) <= limit {
		return diagnostics
	}
	diagnostics[limit-1] = newErrorDiagnostic(CodeLimit, diagnostics[limit-1].Position, fmt.Sprintf("diagnostic limit %d exceeded, further diagnostics omitted", limit))
	clear(diagnostics[limit:])
	return diagnostics[:limit:limit]
}

// SyntheticMapRecordName names the record that holds a map field's entries.
//
// The spelling affects the schema fingerprint. Layout resolution reports a collision if
// two fields produce the same name.
//
// Takes recordName (string) which names the record declaring the map field.
// Takes fieldName (string) which names the map field.
//
// Returns string which joins the prefix, record name and field name.
func SyntheticMapRecordName(recordName, fieldName string) string {
	return SyntheticMapRecordPrefix + recordName + "_" + fieldName
}

// QuotedPreview quotes at most the first 128 code points of user text for a message.
//
// Takes text (string) which supplies the text to quote.
//
// Returns string which holds the quoted prefix, followed by " (truncated)" when text is
// longer.
func QuotedPreview(text string) string {
	count := 0
	for offset := range text {
		if count == maximumPreviewRunes {
			return strconv.Quote(text[:offset]) + " (truncated)"
		}
		count++
	}
	return strconv.Quote(text)
}

// resolveReferenceNames reserves existing field names before naming slab accessors.
//
// Takes fields ([]FieldDeclaration) which lists the fields of one record.
func resolveReferenceNames(fields []FieldDeclaration) {
	claimed := make(map[string]struct{})
	for index := range fields {
		field := &fields[index]
		if !field.Deprecated {
			if base, ok := strings.CutSuffix(ExportGoName(field.Name), "Reference"); ok {
				claimed[base] = struct{}{}
			}
		}
	}
	if len(claimed) == 0 {
		return
	}
	for index := range fields {
		field := &fields[index]
		if field.Type.Kind == TypeString || field.Type.Kind == TypeBytes {
			_, field.useSlabReference = claimed[ExportGoName(field.Name)]
		}
	}
}

// effectiveDiagnosticLimit applies the default when the requested bound is non-positive.
//
// Takes limit (int) which gives the requested diagnostic count.
//
// Returns int which sets the maximum number of reported findings.
func effectiveDiagnosticLimit(limit int) int {
	if limit <= 0 {
		return DefaultMaxDiagnostics
	}
	return limit
}
