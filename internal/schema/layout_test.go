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

package schema_test

import (
	"fmt"
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func scalarType(kind schema.ScalarKind) schema.TypeExpression {
	return schema.TypeExpression{Kind: schema.TypeScalar, Scalar: kind}
}

func optionalScalarType(kind schema.ScalarKind) schema.TypeExpression {
	return schema.TypeExpression{Kind: schema.TypeScalar, Scalar: kind, Optional: true}
}

func stringType() schema.TypeExpression {
	return schema.TypeExpression{Kind: schema.TypeString}
}

func optionalStringType() schema.TypeExpression {
	return schema.TypeExpression{Kind: schema.TypeString, Optional: true}
}

func bytesType() schema.TypeExpression {
	return schema.TypeExpression{Kind: schema.TypeBytes}
}

func namedType(name string) schema.TypeExpression {
	return schema.TypeExpression{Kind: schema.TypeNamed, Name: name}
}

func optionalNamedType(name string) schema.TypeExpression {
	return schema.TypeExpression{Kind: schema.TypeNamed, Name: name, Optional: true}
}

func sliceType(element schema.TypeExpression) schema.TypeExpression {
	return schema.TypeExpression{Kind: schema.TypeSlice, Element: &element}
}

func arrayType(length uint32, element schema.TypeExpression) schema.TypeExpression {
	return schema.TypeExpression{Kind: schema.TypeArray, ArrayLength: length, Element: &element}
}

func mapType(key, value schema.TypeExpression) schema.TypeExpression {
	return schema.TypeExpression{Kind: schema.TypeMap, Key: &key, Value: &value}
}

func hasDiagnosticCode(diagnostics []schema.Diagnostic, code string) bool {
	for _, diagnostic := range diagnostics {
		if diagnostic.Code == code {
			return true
		}
	}
	return false
}

func TestStructFieldOffsetsAndAlignment(t *testing.T) {
	t.Parallel()

	definition := &schema.Schema{
		Name:    "struct_layout",
		Package: "structs_pwk",
		Enums: []schema.EnumDeclaration{
			{
				Name:       "RegisterKind",
				Underlying: schema.ScalarU8,
				Values: []schema.EnumValue{
					{Name: "Int", Value: 0},
					{Name: "Uint", Value: 1},
					{Name: "Float", Value: 2},
				},
			},
		},
		Structs: []schema.StructDeclaration{
			{
				Name: "Instruction",
				Fields: []schema.StructField{
					{Name: "opcode", Type: scalarType(schema.ScalarU8)},
					{Name: "a", Type: scalarType(schema.ScalarU8)},
					{Name: "b", Type: scalarType(schema.ScalarU8)},
					{Name: "c", Type: scalarType(schema.ScalarU8)},
				},
			},
			{
				Name: "ComplexValue",
				Fields: []schema.StructField{
					{Name: "real", Type: scalarType(schema.ScalarF64), RawIEEE754: true},
					{Name: "imaginary", Type: scalarType(schema.ScalarF64), RawIEEE754: true},
				},
			},
			{
				Name: "UpvalueDescriptor",
				Fields: []schema.StructField{
					{Name: "index", Type: scalarType(schema.ScalarU8)},
					{Name: "kind", Type: namedType("RegisterKind")},
					{Name: "is_local", Type: scalarType(schema.ScalarBool)},
					{Name: "is_indirect", Type: scalarType(schema.ScalarBool)},
					{Name: "original_kind", Type: namedType("RegisterKind")},
				},
			},
			{
				Name: "StructFieldLayout",
				Fields: []schema.StructField{
					{Name: "offset", Type: scalarType(schema.ScalarU32)},
					{Name: "type_index", Type: scalarType(schema.ScalarU16)},
					{Name: "field_type_idx", Type: scalarType(schema.ScalarU16)},
					{Name: "path", Type: arrayType(4, scalarType(schema.ScalarU8))},
					{Name: "path_len", Type: scalarType(schema.ScalarU8)},
					{Name: "kind", Type: scalarType(schema.ScalarU8)},
					{Name: "reg_kind", Type: scalarType(schema.ScalarU8)},
					{Name: "flags", Type: scalarType(schema.ScalarU8)},
				},
			},
			{
				Name: "SlotAllocation",
				Fields: []schema.StructField{
					{Name: "int_count", Type: scalarType(schema.ScalarU16)},
					{Name: "float_count", Type: scalarType(schema.ScalarU16)},
					{Name: "string_count", Type: scalarType(schema.ScalarU16)},
					{Name: "bool_count", Type: scalarType(schema.ScalarU16)},
					{Name: "uint_count", Type: scalarType(schema.ScalarU16)},
					{Name: "complex_count", Type: scalarType(schema.ScalarU16)},
					{Name: "general_count", Type: scalarType(schema.ScalarU16)},
				},
			},
			{
				Name: "SourcePosition",
				Fields: []schema.StructField{
					{Name: "line", Type: scalarType(schema.ScalarI32)},
					{Name: "column", Type: scalarType(schema.ScalarI16)},
					{Name: "file_id", Type: scalarType(schema.ScalarU16)},
					{Name: "inline_frame", Type: scalarType(schema.ScalarU16)},
					{Name: "inlined", Type: scalarType(schema.ScalarBool)},
				},
			},
			{
				Name: "Posting",
				Fields: []schema.StructField{
					{Name: "document_id", Type: scalarType(schema.ScalarU32)},
					{Name: "term_frequency", Type: scalarType(schema.ScalarU16)},
					{Name: "field_id", Type: scalarType(schema.ScalarU8)},
					{Name: "reserved", Type: scalarType(schema.ScalarU8)},
				},
			},
		},
	}

	diagnostics := resolveSchema(t, definition)
	require.Empty(t, diagnostics)

	type expectedStruct struct {
		name      string
		offsets   []uint32
		pads      []schema.PadSpan
		size      uint32
		alignment uint32
	}

	testCases := []expectedStruct{
		{
			name:      "Instruction",
			size:      4,
			alignment: 1,
			offsets:   []uint32{0, 1, 2, 3},
			pads:      []schema.PadSpan{},
		},
		{
			name:      "ComplexValue",
			size:      16,
			alignment: 8,
			offsets:   []uint32{0, 8},
			pads:      []schema.PadSpan{},
		},
		{
			name:      "UpvalueDescriptor",
			size:      5,
			alignment: 1,
			offsets:   []uint32{0, 1, 2, 3, 4},
			pads:      []schema.PadSpan{},
		},
		{
			name:      "StructFieldLayout",
			size:      16,
			alignment: 4,
			offsets:   []uint32{0, 4, 6, 8, 12, 13, 14, 15},
			pads:      []schema.PadSpan{},
		},
		{
			name:      "SlotAllocation",
			size:      14,
			alignment: 2,
			offsets:   []uint32{0, 2, 4, 6, 8, 10, 12},
			pads:      []schema.PadSpan{},
		},
		{
			name:      "SourcePosition",
			size:      12,
			alignment: 4,
			offsets:   []uint32{0, 4, 6, 8, 10},
			pads:      []schema.PadSpan{{Offset: 11, Length: 1}},
		},
		{
			name:      "Posting",
			size:      8,
			alignment: 4,
			offsets:   []uint32{0, 4, 6, 7},
			pads:      []schema.PadSpan{},
		},
	}

	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			declaration, ok := definition.StructByName(testCase.name)
			require.True(t, ok, "missing struct %s", testCase.name)
			assert.Equal(t, testCase.size, declaration.Size, "size")
			assert.Equal(t, testCase.alignment, declaration.Alignment, "align")
			assert.Equal(t, testCase.pads, declaration.Pads, "pads")
			require.Len(t, declaration.Fields, len(testCase.offsets), "field count")
			for index, expectedOffset := range testCase.offsets {
				assert.Equal(t, expectedOffset, declaration.Fields[index].Offset, "%s offset", declaration.Fields[index].Name)
			}
		})
	}
}

func TestStructInteriorAndTailPadsAndNesting(t *testing.T) {
	t.Parallel()

	definition := &schema.Schema{
		Name:    "nested_structs",
		Package: "nested_pwk",
		Structs: []schema.StructDeclaration{
			{
				Name: "Outer",
				Fields: []schema.StructField{
					{Name: "tag", Type: scalarType(schema.ScalarU8)},
					{Name: "inner", Type: namedType("Inner")},
					{Name: "tail", Type: scalarType(schema.ScalarU8)},
				},
			},
			{
				Name: "Inner",
				Fields: []schema.StructField{
					{Name: "a", Type: scalarType(schema.ScalarU8)},
					{Name: "b", Type: scalarType(schema.ScalarU32)},
					{Name: "c", Type: scalarType(schema.ScalarU8)},
				},
			},
		},
	}

	diagnostics := resolveSchema(t, definition)
	require.Empty(t, diagnostics)

	inner, ok := definition.StructByName("Inner")
	require.True(t, ok)
	assert.Equal(t, uint32(12), inner.Size)
	assert.Equal(t, uint32(4), inner.Alignment)
	assert.Equal(t, []schema.PadSpan{{Offset: 1, Length: 3}, {Offset: 9, Length: 3}}, inner.Pads)

	outer, ok := definition.StructByName("Outer")
	require.True(t, ok)
	assert.Equal(t, uint32(20), outer.Size)
	assert.Equal(t, uint32(4), outer.Alignment)
	assert.Equal(t, uint32(0), outer.Fields[0].Offset)
	assert.Equal(t, uint32(4), outer.Fields[1].Offset)
	assert.Equal(t, uint32(16), outer.Fields[2].Offset)
	assert.Equal(t, []schema.PadSpan{{Offset: 1, Length: 3}, {Offset: 17, Length: 3}}, outer.Pads)
}

func TestStructCycleAndInvalidFields(t *testing.T) {
	t.Parallel()

	definition := &schema.Schema{
		Name:    "bad_structs",
		Package: "bad_pwk",
		Structs: []schema.StructDeclaration{
			{
				Name: "CycleA",
				Fields: []schema.StructField{
					{Name: "b", Type: namedType("CycleB")},
				},
			},
			{
				Name: "CycleB",
				Fields: []schema.StructField{
					{Name: "a", Type: namedType("CycleA")},
				},
			},
			{
				Name: "BadFields",
				Fields: []schema.StructField{
					{Name: "opt", Type: optionalScalarType(schema.ScalarU8)},
					{Name: "str", Type: stringType()},
					{Name: "zero_arr", Type: arrayType(0, scalarType(schema.ScalarU8))},
					{Name: "rec", Type: namedType("SomeRec")},
					{Name: "uni", Type: namedType("SomeUnion")},
					{Name: "missing", Type: namedType("DoesNotExist")},
				},
			},
		},
		Unions: []schema.UnionDeclaration{
			{Name: "SomeUnion", Variants: []schema.UnionVariant{{Name: "Nil", Tag: 1}}},
		},
		Records: []schema.RecordDeclaration{
			{Name: "SomeRec", IsRoot: true},
		},
	}

	diagnostics := resolveSchema(t, definition)
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeCyclicStruct), "expected cyclic struct, got %v", diagnostics)
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeInvalidStructField), "expected invalid struct field, got %v", diagnostics)
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeInvalidArray), "expected invalid array, got %v", diagnostics)
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeUnknownType), "expected unknown type, got %v", diagnostics)
}

func TestRecordOffsetsAndTrailingPadding(t *testing.T) {
	t.Parallel()

	definition := &schema.Schema{
		Name:    "bytecode",
		Package: "bytecode_pwk",
		Enums: []schema.EnumDeclaration{
			{
				Name:       "TypeDescKind",
				Underlying: schema.ScalarU8,
				Values: []schema.EnumValue{
					{Name: "Invalid", Value: 0},
					{Name: "Bool", Value: 1},
				},
			},
		},
		Structs: []schema.StructDeclaration{
			{
				Name: "SourcePosition",
				Fields: []schema.StructField{
					{Name: "line", Type: scalarType(schema.ScalarI32)},
					{Name: "column", Type: scalarType(schema.ScalarI16)},
					{Name: "file_id", Type: scalarType(schema.ScalarU16)},
					{Name: "inline_frame", Type: scalarType(schema.ScalarU16)},
					{Name: "inlined", Type: scalarType(schema.ScalarBool)},
				},
			},
		},
		Records: []schema.RecordDeclaration{
			{
				Name: "InlineFrameEntry",
				Fields: []schema.FieldDeclaration{
					{Name: "call", Type: namedType("SourcePosition")},
					{Name: "function", Type: scalarType(schema.ScalarI32), Default: schema.DefaultLiteral{Kind: schema.DefaultInt, IntValue: -1}},
					{Name: "parent", Type: scalarType(schema.ScalarI32), Default: schema.DefaultLiteral{Kind: schema.DefaultInt, IntValue: -1}},
				},
			},
			{
				Name: "TypeDescField",
				Fields: []schema.FieldDeclaration{
					{Name: "name", Type: stringType()},
					{Name: "tag", Type: stringType()},
					{Name: "type_descriptor", Type: namedType("TypeDescriptor")},
					{Name: "offset", Type: scalarType(schema.ScalarU32)},
					{Name: "embedded", Type: scalarType(schema.ScalarBool)},
					{Name: "exported", Type: scalarType(schema.ScalarBool)},
				},
			},
			{
				Name:   "TypeDescriptor",
				IsRoot: true,
				Graph:  schema.GraphDAG,
				Fields: []schema.FieldDeclaration{
					{Name: "fields", Type: sliceType(namedType("TypeDescField"))},
					{Name: "params", Type: sliceType(namedType("TypeDescriptor"))},
					{Name: "results", Type: sliceType(namedType("TypeDescriptor"))},
					{Name: "name", Type: stringType()},
					{Name: "package_path", Type: stringType()},
					{Name: "element", Type: optionalNamedType("TypeDescriptor")},
					{Name: "key", Type: optionalNamedType("TypeDescriptor")},
					{Name: "value", Type: optionalNamedType("TypeDescriptor")},
					{Name: "kind", Type: namedType("TypeDescKind")},
					{Name: "variadic", Type: scalarType(schema.ScalarBool)},
				},
			},
		},
	}

	diagnostics := resolveSchema(t, definition)
	require.Empty(t, diagnostics)

	descriptor, ok := definition.RecordByName("TypeDescriptor")
	require.True(t, ok)
	assert.Equal(t, uint32(48), descriptor.Epoch0Stride)
	assert.Equal(t, uint32(48), descriptor.KnownStride)
	assert.Equal(t, uint32(0), descriptor.Fields[0].Layout.Offset)
	assert.Equal(t, uint32(8), descriptor.Fields[1].Layout.Offset)
	assert.Equal(t, uint32(16), descriptor.Fields[2].Layout.Offset)
	assert.Equal(t, uint32(24), descriptor.Fields[3].Layout.Offset)
	assert.Equal(t, uint32(28), descriptor.Fields[4].Layout.Offset)
	assert.Equal(t, uint32(32), descriptor.Fields[5].Layout.Offset)
	assert.Equal(t, uint32(36), descriptor.Fields[6].Layout.Offset)
	assert.Equal(t, uint32(40), descriptor.Fields[7].Layout.Offset)
	assert.Equal(t, uint32(44), descriptor.Fields[8].Layout.Offset)
	assert.Equal(t, uint32(45), descriptor.Fields[9].Layout.Offset)
	assert.Equal(t, []schema.PadSpan{{Offset: 46, Length: 2}}, descriptor.Epochs[0].Pads)

	frame, ok := definition.RecordByName("InlineFrameEntry")
	require.True(t, ok)
	assert.Equal(t, uint32(24), frame.Epoch0Stride)
	assert.Equal(t, []schema.PadSpan{{Offset: 20, Length: 4}}, frame.Epochs[0].Pads)

	descriptorField, ok := definition.RecordByName("TypeDescField")
	require.True(t, ok)
	assert.Equal(t, uint32(24), descriptorField.Epoch0Stride)
	assert.Equal(t, []schema.PadSpan{{Offset: 18, Length: 6}}, descriptorField.Epochs[0].Pads)
}

func TestMultiEpochEvolutionAndCompatibilityIDInvariance(t *testing.T) {
	t.Parallel()

	buildVersionZero := func() *schema.Schema {
		return &schema.Schema{
			Name:    "telemetry",
			Package: "telemetry_pwk",
			Enums: []schema.EnumDeclaration{
				{
					Name:       "EventType",
					Underlying: schema.ScalarU8,
					Open:       true,
					Values: []schema.EnumValue{
						{Name: "Started", Value: 0},
						{Name: "Completed", Value: 1},
					},
				},
				{
					Name:       "ClosedMode",
					Underlying: schema.ScalarU8,
					Open:       false,
					Values: []schema.EnumValue{
						{Name: "Fast", Value: 0},
						{Name: "Safe", Value: 1},
					},
				},
			},
			Records: []schema.RecordDeclaration{
				{
					Name:   "Event",
					IsRoot: true,
					Fields: []schema.FieldDeclaration{
						{Name: "name", Type: stringType()},
						{Name: "count", Type: scalarType(schema.ScalarU32)},
						{Name: "kind", Type: namedType("EventType")},
						{Name: "mode", Type: namedType("ClosedMode")},
					},
				},
			},
		}
	}

	versionZero := buildVersionZero()
	require.Empty(t, resolveSchema(t, versionZero))

	versionOne := buildVersionZero()
	versionOne.Records[0].Fields = append(versionOne.Records[0].Fields,
		schema.FieldDeclaration{Name: "sampled", Since: 1, Type: optionalScalarType(schema.ScalarBool)},
		schema.FieldDeclaration{Name: "duration_ns", Since: 1, Type: optionalScalarType(schema.ScalarI64)},
		schema.FieldDeclaration{Name: "ratio", Since: 1, Type: scalarType(schema.ScalarF64)},
		schema.FieldDeclaration{Name: "canonical_note", Since: 1, Type: optionalStringType(), Nullable: true},
	)
	require.Empty(t, resolveSchema(t, versionOne))

	versionTwo := buildVersionZero()
	versionTwo.Enums[0].Values = append(versionTwo.Enums[0].Values, schema.EnumValue{Name: "Failed", Value: 2})
	versionTwo.Records[0].Fields[1].Deprecated = true
	versionTwo.Records[0].Fields = append(versionTwo.Records[0].Fields,
		schema.FieldDeclaration{Name: "sampled", Since: 1, Type: optionalScalarType(schema.ScalarBool)},
		schema.FieldDeclaration{Name: "duration_ns", Since: 1, Type: optionalScalarType(schema.ScalarI64)},
		schema.FieldDeclaration{Name: "ratio", Since: 1, Type: scalarType(schema.ScalarF64)},
		schema.FieldDeclaration{Name: "canonical_note", Since: 1, Type: optionalStringType(), Nullable: true},
		schema.FieldDeclaration{Name: "tags", Since: 2, Type: sliceType(scalarType(schema.ScalarU32))},
		schema.FieldDeclaration{Name: "attrs", Since: 2, Type: mapType(stringType(), stringType())},
		schema.FieldDeclaration{Name: "blob", Since: 2, Type: bytesType()},
	)
	require.Empty(t, resolveSchema(t, versionTwo))

	initialRecord, _ := versionZero.RecordByName("Event")
	firstRecord, _ := versionOne.RecordByName("Event")
	secondRecord, _ := versionTwo.RecordByName("Event")

	assert.Equal(t, uint32(16), initialRecord.Epoch0Stride)
	assert.Equal(t, initialRecord.Epoch0Stride, firstRecord.Epoch0Stride)
	assert.Equal(t, initialRecord.Epoch0Stride, secondRecord.Epoch0Stride)
	assert.Equal(t, initialRecord.SectionID, firstRecord.SectionID)
	assert.Equal(t, initialRecord.SectionID, secondRecord.SectionID)
	assert.Equal(t, initialRecord.Epochs[0], firstRecord.Epochs[0])
	assert.Equal(t, initialRecord.Epochs[0], secondRecord.Epochs[0])

	for index := range 4 {
		assert.Equal(t, initialRecord.Fields[index].Layout, firstRecord.Fields[index].Layout, "epoch 0 field %d shifted in v1", index)
		assert.Equal(t, initialRecord.Fields[index].Layout, secondRecord.Fields[index].Layout, "epoch 0 field %d shifted in v2", index)
	}

	require.Len(t, firstRecord.Epochs, 2)
	firstEpoch := firstRecord.Epochs[1]
	assert.Equal(t, uint32(16), firstEpoch.StartOffset)
	assert.Equal(t, uint32(36), firstEpoch.BitmaskOffset)
	assert.Equal(t, uint32(1), firstEpoch.BitmaskSize)
	assert.Equal(t, uint8(3), firstEpoch.BitmaskFieldCount)
	assert.Equal(t, uint32(40), firstEpoch.EndOffset)
	assert.Equal(t, []schema.PadSpan{
		{Offset: 38, Length: 2},
	}, firstEpoch.Pads)

	assert.Equal(t, uint32(37), firstRecord.Fields[4].Layout.Offset)
	assert.True(t, firstRecord.Fields[4].Layout.HasBitmask)
	assert.Equal(t, uint8(0), firstRecord.Fields[4].Layout.BitmaskBit)

	assert.Equal(t, uint32(16), firstRecord.Fields[5].Layout.Offset)
	assert.True(t, firstRecord.Fields[5].Layout.HasBitmask)
	assert.Equal(t, uint8(1), firstRecord.Fields[5].Layout.BitmaskBit)

	assert.Equal(t, uint32(24), firstRecord.Fields[6].Layout.Offset)
	assert.False(t, firstRecord.Fields[6].Layout.HasBitmask)

	assert.Equal(t, uint32(32), firstRecord.Fields[7].Layout.Offset)
	assert.True(t, firstRecord.Fields[7].Layout.HasBitmask)
	assert.Equal(t, uint8(2), firstRecord.Fields[7].Layout.BitmaskBit)

	assert.Equal(t, firstRecord.Epochs[1], secondRecord.Epochs[1])
	require.Len(t, secondRecord.Epochs, 3)
	assert.Equal(t, uint32(40), secondRecord.Epochs[2].StartOffset)
	assert.Equal(t, uint32(64), secondRecord.KnownStride)

	assert.Equal(t, versionZero.CompatibilityID, versionOne.CompatibilityID, "CompatibilityID must stay constant when adding @since(1) fields")
	assert.Equal(t, versionZero.CompatibilityID, versionTwo.CompatibilityID, "CompatibilityID must stay constant when adding @since(2), @open enum value, and deprecation")
	assert.NotEqual(t, versionZero.Fingerprint, versionOne.Fingerprint)
	assert.NotEqual(t, versionOne.Fingerprint, versionTwo.Fingerprint)

	changedEnum := buildVersionZero()
	changedEnum.Enums[1].Values = append(changedEnum.Enums[1].Values, schema.EnumValue{Name: "Broken", Value: 2})
	require.Empty(t, resolveSchema(t, changedEnum))
	assert.NotEqual(t, versionZero.CompatibilityID, changedEnum.CompatibilityID)

	changedPackage := buildVersionZero()
	changedPackage.Package = "other_pwk"
	require.Empty(t, resolveSchema(t, changedPackage))
	assert.NotEqual(t, versionZero.CompatibilityID, changedPackage.CompatibilityID)

}

func TestReferenceAccessorsReserveLiveFields(t *testing.T) {
	t.Parallel()

	definition := &schema.Schema{
		Name:    "references",
		Package: "references_pwk",
		Records: []schema.RecordDeclaration{{
			Name:   "Root",
			IsRoot: true,
			Fields: []schema.FieldDeclaration{
				{Name: "title", Type: stringType()},
				{Name: "title_reference", Type: scalarType(schema.ScalarU32)},
				{Name: "data", Type: bytesType()},
				{Name: "DataReference", Type: scalarType(schema.ScalarU32), Deprecated: true},
			},
		}},
	}
	require.Empty(t, resolveSchema(t, definition))
	fields := definition.Records[0].Fields
	assert.Equal(t, "SlabReference", fields[0].ReferenceMethodSuffix())
	assert.Equal(t, "Reference", fields[2].ReferenceMethodSuffix())
	fields[1].Deprecated = true
	require.Empty(t, resolveSchema(t, definition))
	assert.Equal(t, "Reference", definition.Records[0].Fields[0].ReferenceMethodSuffix())
}

func TestEmptyRecordAndBitmaskWidthBoundaries(t *testing.T) {
	t.Parallel()

	makeOptionalFields := func(count int) []schema.FieldDeclaration {
		fields := make([]schema.FieldDeclaration, count)
		for index := range count {
			fields[index] = schema.FieldDeclaration{
				Name: fmt.Sprintf("f%d", index),
				Type: optionalScalarType(schema.ScalarBool),
			}
		}
		return fields
	}

	definition := &schema.Schema{
		Name:    "bitmasks",
		Package: "bitmasks_pwk",
		Records: []schema.RecordDeclaration{
			{Name: "Empty", IsRoot: true},
			{Name: "Mask8", Fields: makeOptionalFields(8)},
			{Name: "Mask9", Fields: makeOptionalFields(9)},
			{Name: "Mask17", Fields: makeOptionalFields(17)},
			{Name: "Mask33", Fields: makeOptionalFields(33)},
			{Name: "Mask64", Fields: makeOptionalFields(64)},
			{Name: "Mask65", Fields: makeOptionalFields(65)},
		},
	}

	diagnostics := resolveSchema(t, definition)
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeTooManyBitmaskFields), "expected too many bitmask fields, got %v", diagnostics)

	emptyRecord, _ := definition.RecordByName("Empty")
	assert.Equal(t, uint32(8), emptyRecord.Epoch0Stride)
	assert.Equal(t, []schema.PadSpan{{Offset: 0, Length: 8}}, emptyRecord.Epochs[0].Pads)

	wantWidths := map[string]uint32{
		"Mask8":  1,
		"Mask9":  2,
		"Mask17": 4,
		"Mask33": 8,
		"Mask64": 8,
	}
	for name, wantWidth := range wantWidths {
		record, ok := definition.RecordByName(name)
		require.True(t, ok)
		assert.Equal(t, wantWidth, record.Epochs[0].BitmaskSize, "%s bitmask width", name)
	}
}

func TestEpochBitmaskNaturalAlignmentPlacement(t *testing.T) {
	t.Parallel()

	definition := &schema.Schema{
		Name:    "bitmask_pack",
		Package: "bitmask_pack_pwk",
		Records: []schema.RecordDeclaration{
			{
				Name:   "Sample",
				IsRoot: true,
				Fields: []schema.FieldDeclaration{
					{Name: "ID", Type: scalarType(schema.ScalarU64)},
					{Name: "Score", Type: optionalScalarType(schema.ScalarU32)},
					{Name: "Mode", Type: scalarType(schema.ScalarU8)},
					{Name: "Active", Type: scalarType(schema.ScalarBool)},
				},
			},
			{
				Name: "Mask2WithWide",
				Fields: func() []schema.FieldDeclaration {
					fields := []schema.FieldDeclaration{
						{Name: "Wide", Type: scalarType(schema.ScalarU64)},
						{Name: "Mid", Type: scalarType(schema.ScalarU32)},
					}
					for index := range 9 {
						fields = append(fields, schema.FieldDeclaration{
							Name: fmt.Sprintf("flag_%d", index),
							Type: optionalScalarType(schema.ScalarBool),
						})
					}
					return fields
				}(),
			},
			{
				Name: "Mask4WithWide",
				Fields: func() []schema.FieldDeclaration {
					fields := []schema.FieldDeclaration{
						{Name: "Wide", Type: scalarType(schema.ScalarU64)},
					}
					for index := range 17 {
						fields = append(fields, schema.FieldDeclaration{
							Name: fmt.Sprintf("flag_%d", index),
							Type: optionalScalarType(schema.ScalarBool),
						})
					}
					return fields
				}(),
			},
		},
	}

	require.Empty(t, resolveSchema(t, definition))

	sample, ok := definition.RecordByName("Sample")
	require.True(t, ok)
	assert.Equal(t, uint32(16), sample.Epoch0Stride)
	assert.Equal(t, uint32(12), sample.Epochs[0].BitmaskOffset)
	assert.Equal(t, uint32(1), sample.Epochs[0].BitmaskSize)
	assert.Equal(t, []schema.PadSpan{{Offset: 15, Length: 1}}, sample.Epochs[0].Pads)

	mask2, ok := definition.RecordByName("Mask2WithWide")
	require.True(t, ok)
	assert.Equal(t, uint32(12), mask2.Epochs[0].BitmaskOffset)
	assert.Equal(t, uint32(2), mask2.Epochs[0].BitmaskSize)
	assert.Equal(t, uint32(24), mask2.Epoch0Stride)
	assert.Equal(t, []schema.PadSpan{{Offset: 23, Length: 1}}, mask2.Epochs[0].Pads)

	mask4, ok := definition.RecordByName("Mask4WithWide")
	require.True(t, ok)
	assert.Equal(t, uint32(8), mask4.Epochs[0].BitmaskOffset)
	assert.Equal(t, uint32(4), mask4.Epochs[0].BitmaskSize)
	assert.Equal(t, uint32(32), mask4.Epoch0Stride)
	assert.Equal(t, []schema.PadSpan{{Offset: 29, Length: 3}}, mask4.Epochs[0].Pads)
}

func TestUnionResolutionAndValidationDiagnostics(t *testing.T) {
	t.Parallel()

	byteType := scalarType(schema.ScalarU8)
	unsignedType := scalarType(schema.ScalarU64)
	textType := stringType()
	blob := bytesType()
	recordReference := namedType("Leaf")
	enumReference := namedType("SmallEnum")
	largeEnumReference := namedType("BigEnum")
	structReference := namedType("Box")
	sliceReference := sliceType(scalarType(schema.ScalarU8))
	unknownReference := namedType("NoSuchType")

	definition := &schema.Schema{
		Name:    "unions_and_diags",
		Package: "unions_pwk",
		Enums: []schema.EnumDeclaration{
			{Name: "SmallEnum", Underlying: schema.ScalarU16, Values: []schema.EnumValue{{Name: "A", Value: 0}}},
			{Name: "BigEnum", Underlying: schema.ScalarU64, Values: []schema.EnumValue{{Name: "A", Value: 0}}},
			{Name: "SmallEnum", Underlying: schema.ScalarU8},
		},
		Structs: []schema.StructDeclaration{
			{Name: "Box", Fields: []schema.StructField{{Name: "v", Type: scalarType(schema.ScalarU32)}}},
		},
		Unions: []schema.UnionDeclaration{
			{
				Name: "GoodUnion",
				Variants: []schema.UnionVariant{
					{Name: "Unit", Tag: 1},
					{Name: "Byte", Tag: 2, Payload: &byteType},
					{Name: "Enum", Tag: 3, Payload: &enumReference},
					{Name: "Text", Tag: 4, Payload: &textType},
					{Name: "Data", Tag: 5, Payload: &blob},
					{Name: "Node", Tag: 6, Payload: &recordReference},
				},
			},
			{
				Name: "BadUnion",
				Variants: []schema.UnionVariant{
					{Name: "WideScalar", Tag: 1, Payload: &unsignedType},
					{Name: "WideEnum", Tag: 2, Payload: &largeEnumReference},
					{Name: "StructVal", Tag: 3, Payload: &structReference},
					{Name: "SliceVal", Tag: 4, Payload: &sliceReference},
					{Name: "Missing", Tag: 5, Payload: &unknownReference},
				},
			},
		},
		Records: []schema.RecordDeclaration{
			{Name: "Leaf", HasExplicitID: true, ExplicitID: 1},
			{Name: "DupA", HasExplicitID: true, ExplicitID: 50},
			{Name: "DupB", HasExplicitID: true, ExplicitID: 50},
			{Name: "_Map_Root_collide", Fields: []schema.FieldDeclaration{}},
			{
				Name:   "Root",
				IsRoot: true,
				Fields: []schema.FieldDeclaration{
					{Name: "u", Type: namedType("GoodUnion")},
					{Name: "bad_map", Type: mapType(scalarType(schema.ScalarU32), scalarType(schema.ScalarU8))},
					{Name: "collide", Type: mapType(stringType(), scalarType(schema.ScalarU8))},
					{Name: "nested_slice", Type: sliceType(sliceType(scalarType(schema.ScalarU8)))},
					{Name: "skipped_epoch", Since: 2, Type: scalarType(schema.ScalarU32)},
				},
			},
		},
	}

	diagnostics := resolveSchema(t, definition)
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeDuplicateDeclaration), "expected duplicate type")
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeUnknownType), "expected unknown type")
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeInvalidSectionID), "expected invalid section ID")
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeDuplicateSectionID), "expected duplicate section ID")
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeReservedPrefix), "expected map name collision")
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeNonContiguousSince), "expected non-contiguous @since")
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeInvalidUnionPayload), "expected invalid union payload")
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeInvalidMap), "expected invalid map key")
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeInvalidSlice), "expected nested slice")

	goodUnion, ok := definition.UnionByName("GoodUnion")
	require.True(t, ok)
	assert.Equal(t, schema.UnionPayloadUnit, goodUnion.Variants[0].PayloadKind)
	assert.Equal(t, schema.UnionPayloadScalar, goodUnion.Variants[1].PayloadKind)
	assert.Equal(t, uint32(1), goodUnion.Variants[1].PayloadSize)
	assert.Equal(t, schema.UnionPayloadEnum, goodUnion.Variants[2].PayloadKind)
	assert.Equal(t, uint32(2), goodUnion.Variants[2].PayloadSize)
	assert.Equal(t, schema.UnionPayloadString, goodUnion.Variants[3].PayloadKind)
	assert.Equal(t, schema.UnionPayloadBytes, goodUnion.Variants[4].PayloadKind)
	assert.Equal(t, schema.UnionPayloadRecord, goodUnion.Variants[5].PayloadKind)
	assert.True(t, definition.UsesStrings)
	assert.True(t, definition.UsesBlobs)
}

func TestIRHelperMethodsAndNilSafety(t *testing.T) {
	t.Parallel()

	diagnostics := resolveSchema(t, nil)
	require.Len(t, diagnostics, 1)
	assert.Equal(t, schema.CodeNilSchema, diagnostics[0].Code)

	var nilSchema *schema.Schema
	_, ok := nilSchema.EnumByName("X")
	assert.False(t, ok)
	_, ok = nilSchema.StructByName("X")
	assert.False(t, ok)
	_, ok = nilSchema.UnionByName("X")
	assert.False(t, ok)
	_, ok = nilSchema.RecordByName("X")
	assert.False(t, ok)
	_, ok = nilSchema.SectionByID(0)
	assert.False(t, ok)
	_, ok = nilSchema.RootRecord()
	assert.False(t, ok)

	unresolved := &schema.Schema{
		Enums:   []schema.EnumDeclaration{{Name: "E"}},
		Structs: []schema.StructDeclaration{{Name: "S"}},
		Unions:  []schema.UnionDeclaration{{Name: "U"}},
		Records: []schema.RecordDeclaration{{Name: "R", IsRoot: true}},
		Sections: []schema.ResolvedSection{
			{SectionID: 2, Slot: 0},
		},
	}
	_, ok = unresolved.EnumByName("E")
	assert.True(t, ok)
	_, ok = unresolved.StructByName("S")
	assert.True(t, ok)
	_, ok = unresolved.UnionByName("U")
	assert.True(t, ok)
	_, ok = unresolved.RecordByName("R")
	assert.True(t, ok)
	_, ok = unresolved.SectionByID(2)
	assert.True(t, ok)
	_, ok = unresolved.RootRecord()
	assert.True(t, ok)

	allScalars := []schema.ScalarKind{
		schema.ScalarBool,
		schema.ScalarU8, schema.ScalarI8,
		schema.ScalarU16, schema.ScalarI16,
		schema.ScalarU32, schema.ScalarI32,
		schema.ScalarU64, schema.ScalarI64,
		schema.ScalarF32, schema.ScalarF64,
	}
	for _, kind := range allScalars {
		parsed, valid := schema.ParseScalarKind(kind.String())
		assert.True(t, valid)
		assert.Equal(t, kind, parsed)
		assert.NotEmpty(t, kind.GoType())
		assert.Equal(t, kind.Size(), kind.Alignment())
	}
	byteScalar, byteValid := schema.ParseScalarKind("byte")
	assert.True(t, byteValid)
	assert.Equal(t, schema.ScalarU8, byteScalar)
	_, valid := schema.ParseScalarKind("invalid")
	assert.False(t, valid)
	_, oldValid := schema.ParseScalarKind("u8")
	assert.False(t, oldValid)
	assert.Equal(t, "RunID", schema.ExportGoName("RunID"))
	assert.Equal(t, "TimestampNS", schema.ExportGoName("TimestampNS"))
	assert.Equal(t, "PRNGSeed", schema.ExportGoName("PRNGSeed"))
	assert.Equal(t, "HTTPStatus", schema.ExportGoName("HTTPStatus"))
	assert.Equal(t, "HTML", schema.ExportGoName("HTML"))
	assert.Equal(t, "RunId", schema.ExportGoName("run_id"))
	assert.Equal(t, "Line", schema.ExportGoName("line"))
	assert.Equal(t, uint32(0), schema.ScalarNone.Size())
	assert.Empty(t, schema.ScalarNone.GoType())
	assert.True(t, schema.ScalarF64.IsFloat())
	assert.False(t, schema.ScalarU32.IsFloat())
	assert.True(t, schema.ScalarI32.IsInteger())
	assert.False(t, schema.ScalarBool.IsInteger())
	assert.True(t, schema.ScalarI16.IsSigned())
	assert.False(t, schema.ScalarU16.IsSigned())
	assert.True(t, schema.ScalarF32.InlineUnionCapable())
	assert.False(t, schema.ScalarF64.InlineUnionCapable())
	assert.False(t, schema.ScalarI64.InlineUnionCapable())

	position := schema.Position{File: "test.pwk", Line: 12, Column: 4}
	assert.Equal(t, "test.pwk:12:4", position.String())
	assert.Equal(t, "5:2", (schema.Position{Line: 5, Column: 2}).String())
	assert.Empty(t, (schema.Position{}).String())

	diagnosticWithPosition := schema.Diagnostic{Code: "P040", Message: "bad cycle", Position: position, Severity: schema.SeverityError}
	assert.Contains(t, diagnosticWithPosition.String(), "test.pwk:12:4: error [P040]: bad cycle")
	diagnosticWithoutPosition := schema.Diagnostic{Code: "W001", Message: "note", Severity: schema.SeverityWarning}
	assert.Equal(t, "warning [W001]: note", diagnosticWithoutPosition.String())

	assert.Equal(t, "?[4]uint8", (schema.TypeExpression{
		Kind:        schema.TypeArray,
		Optional:    true,
		ArrayLength: 4,
		Element:     &schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU8},
	}).String())
	assert.Equal(t, "?[]byte", (schema.TypeExpression{
		Kind:     schema.TypeBytes,
		Optional: true,
	}).String())
	assert.Equal(t, "map[string][][]byte", mapType(stringType(), sliceType(bytesType())).String())
	assert.Equal(t, "@tree", schema.GraphTree.String())
	assert.Equal(t, "@dag", schema.GraphDAG.String())
	assert.Equal(t, "@shared", schema.GraphShared.String())
	assert.Equal(t, "owned", schema.GraphOwned.String())
	assert.Equal(t, "float", schema.DefaultFloat.String())
	assert.Equal(t, "record", schema.UnionPayloadRecord.String())
	assert.Equal(t, "slice", schema.TypeSlice.String())
}

func TestResolveBoundsWireOffsetsAndEpochs(t *testing.T) {
	t.Parallel()
	for _, field := range []schema.FieldDeclaration{
		{Name: "Later", Since: math.MaxUint32, Type: scalarType(schema.ScalarU32)},
		{Name: "Overflow", Type: arrayType(math.MaxUint32, scalarType(schema.ScalarU8))},
		{Name: "Aligned", Type: arrayType(math.MaxInt32-7, scalarType(schema.ScalarU8))},
	} {
		candidate := &schema.Schema{Records: []schema.RecordDeclaration{{Name: "Root", IsRoot: true, Fields: []schema.FieldDeclaration{field, {Name: "Tail", Type: scalarType(schema.ScalarU8)}}}}}
		require.NotEmpty(t, resolveSchema(t, candidate))
		require.Empty(t, candidate.CanonicalASTBytes)
		require.Zero(t, candidate.Fingerprint)
	}
}

func TestResolveReverseEpochChain(t *testing.T) {
	t.Parallel()
	const length = 512
	candidate := &schema.Schema{Records: make([]schema.RecordDeclaration, length)}
	for index := range candidate.Records {
		record := &candidate.Records[index]
		record.Name = fmt.Sprintf("Node%d", index)
		if index > 0 {
			record.Fields = []schema.FieldDeclaration{{Name: "Next", Type: namedType(candidate.Records[index-1].Name)}}
		}
	}
	root := &candidate.Records[length-1]
	root.IsRoot = true
	root.Fields[0].Since = 1
	root.Fields = append(root.Fields, schema.FieldDeclaration{Name: "ID", Type: scalarType(schema.ScalarU32)})
	require.Empty(t, resolveSchema(t, candidate))
	for index := range length - 1 {
		require.Equal(t, uint32(1), candidate.Records[index].IntroducedEpoch)
	}
}

func TestResolveReplacesUnionTarget(t *testing.T) {
	t.Parallel()

	for _, replacement := range []*schema.TypeExpression{nil, new(scalarType(schema.ScalarU32)), new(stringType())} {
		makeSchema := func(payload *schema.TypeExpression) *schema.Schema {
			return &schema.Schema{
				Name: "variants", Package: "variants_pwk",
				Unions: []schema.UnionDeclaration{{Name: "Choice", Variants: []schema.UnionVariant{
					{Name: "Item", Tag: 1, Payload: payload},
				}}},
				Records: []schema.RecordDeclaration{
					{Name: "Root", IsRoot: true, Fields: []schema.FieldDeclaration{{Name: "Choice", Type: namedType("Choice")}}},
					{Name: "Leaf", Fields: []schema.FieldDeclaration{{Name: "Value", Type: scalarType(schema.ScalarU32)}}},
				},
			}
		}
		updated := makeSchema(new(namedType("Leaf")))
		require.Empty(t, resolveSchema(t, updated))
		require.NotZero(t, updated.Unions[0].Variants[0].TargetSectionID)
		updated.Unions[0].Variants[0].Payload = replacement
		require.Empty(t, resolveSchema(t, updated))
		fresh := makeSchema(replacement)
		require.Empty(t, resolveSchema(t, fresh))
		require.Equal(t, fresh.Unions[0], updated.Unions[0])
		require.Equal(t, fresh.Fingerprint, updated.Fingerprint)
		require.Equal(t, fresh.CompatibilityID, updated.CompatibilityID)
	}
}

func TestResolveClearsRemovedMapRecords(t *testing.T) {
	t.Parallel()
	definition := &schema.Schema{Records: []schema.RecordDeclaration{{
		Name: "Root", IsRoot: true, Fields: []schema.FieldDeclaration{
			{Name: "Entries", Type: mapType(stringType(), scalarType(schema.ScalarU32))},
		},
	}}}
	require.Empty(t, resolveSchema(t, definition))
	require.Len(t, definition.Records, 2)
	previous := definition.Records
	definition.Records[0].Fields[0].Type = scalarType(schema.ScalarU32)
	require.Empty(t, resolveSchema(t, definition))
	require.Len(t, definition.Records, 1)
	require.Zero(t, previous[1])
}

func TestArrayNestingFindingHasAPosition(t *testing.T) {
	t.Parallel()
	element := scalarType(schema.ScalarU8)
	for depth := range schema.MaximumArrayNesting + 2 {
		element = arrayType(1, element)
		element.Position = schema.Position{File: "nested.pwk", Line: 6, Column: 4 + 3*(schema.MaximumArrayNesting+1-depth), Offset: 40}
	}
	for _, definition := range []*schema.Schema{
		{
			Records: []schema.RecordDeclaration{{Name: "Root", IsRoot: true, Fields: []schema.FieldDeclaration{{Name: "X", Type: element}}}},
		},
		{
			Structs: []schema.StructDeclaration{{Name: "Inner", Fields: []schema.StructField{{Name: "X", Type: element}}}},
			Records: []schema.RecordDeclaration{{Name: "Root", IsRoot: true, Fields: []schema.FieldDeclaration{{Name: "Value", Type: namedType("Inner")}}}},
		},
	} {
		diagnostics := resolveSchema(t, definition)
		require.NotEmpty(t, diagnostics)
		require.Equal(t, schema.CodeInvalidArray, diagnostics[0].Code)
		require.Contains(t, diagnostics[0].Message, "fixed array nesting exceeds limit 16")
		require.Equal(t, "nested.pwk", diagnostics[0].Position.File)
		require.Equal(t, 6, diagnostics[0].Position.Line)
	}
}

func TestInlineTypeFindingsQuoteABoundedPreview(t *testing.T) {
	t.Parallel()
	element := scalarType(schema.ScalarU8)
	for range 200 {
		element = arrayType(1, element)
	}
	definition := &schema.Schema{
		Structs: []schema.StructDeclaration{{Name: "Inner", Fields: []schema.StructField{{Name: "X", Type: sliceType(element)}}}},
		Records: []schema.RecordDeclaration{{Name: "Root", IsRoot: true, Fields: []schema.FieldDeclaration{
			{Name: "Value", Type: namedType("Inner")},
		}}},
		Limits: schema.WorkLimits{MaxTypeDepth: schema.MaximumTypeDepth},
	}
	diagnostics := resolveSchema(t, definition)
	require.NotEmpty(t, diagnostics)
	require.Equal(t, schema.CodeInvalidStructField, diagnostics[0].Code)
	require.Contains(t, diagnostics[0].Message, "(truncated)")
	require.Less(t, len(diagnostics[0].Message), 256)
}

func TestFieldNeedsBitmaskIncludesOptionalValue(t *testing.T) {
	t.Parallel()
	definition := &schema.Schema{}
	for _, optional := range []bool{false, true} {
		field := schema.FieldDeclaration{Name: "Opt", Type: schema.TypeExpression{Kind: schema.TypeValue, Optional: optional}}
		require.Equal(t, optional, schema.FieldNeedsBitmask(definition, &field), "optional=%t", optional)
	}
}
