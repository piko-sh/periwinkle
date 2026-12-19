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

package compatibility_test

import (
	"context"
	"errors"
	"fmt"
	"math"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	"piko.sh/periwinkle/internal/parser"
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

func hasCompatibilityCode(issues []compatibility.CompatibilityError, code string) bool {
	for _, err := range issues {
		if err.Code == code {
			return true
		}
	}
	return false
}

func minimalValidSchema() *schema.Schema {
	return &schema.Schema{
		Name:    "sample",
		Package: "sample_pwk",
		Records: []schema.RecordDeclaration{
			{
				Name:   "Root",
				IsRoot: true,
				Fields: []schema.FieldDeclaration{
					{Name: "id", Type: scalarType(schema.ScalarU32)},
				},
			},
		},
	}
}

func TestVetMixedFieldTypes(t *testing.T) {
	t.Parallel()

	textPayload := stringType()
	codePayload := scalarType(schema.ScalarU32)
	leafPayload := namedType("LeafNode")
	rawBlob := bytesType()

	definition := &schema.Schema{
		Name:    "rich_valid",
		Package: "rich_pwk",
		Enums: []schema.EnumDeclaration{
			{
				Name:       "Status",
				Underlying: schema.ScalarU8,
				Open:       true,
				Values: []schema.EnumValue{
					{Name: "Pending", Value: 0},
					{Name: "Active", Value: 1},
				},
			},
			{
				Name:       "SignedHint",
				Underlying: schema.ScalarI8,
				Values: []schema.EnumValue{
					{Name: "Auto", Value: -1},
					{Name: "Inline", Value: 0},
					{Name: "Block", Value: 1},
				},
			},
		},
		Structs: []schema.StructDeclaration{
			{
				Name: "ComplexValue",
				Fields: []schema.StructField{
					{Name: "real", Type: scalarType(schema.ScalarF64), RawIEEE754: true},
					{Name: "imaginary", Type: scalarType(schema.ScalarF64), RawIEEE754: true},
				},
			},
			{
				Name: "Posting",
				Fields: []schema.StructField{
					{Name: "doc_id", Type: scalarType(schema.ScalarU32)},
					{Name: "flags", Type: arrayType(4, scalarType(schema.ScalarU8))},
					{Name: "status", Type: namedType("Status")},
					{Name: "complex", Type: namedType("ComplexValue")},
				},
			},
		},
		Unions: []schema.UnionDeclaration{
			{
				Name: "ValuePayload",
				Variants: []schema.UnionVariant{
					{Name: "Nil", Tag: 1},
					{Name: "Code", Tag: 2, Payload: &codePayload},
					{Name: "Text", Tag: 3, Payload: &textPayload},
					{Name: "Blob", Tag: 4, Payload: &rawBlob},
					{Name: "Leaf", Tag: 5, Payload: &leafPayload},
				},
			},
		},
		Records: []schema.RecordDeclaration{
			{
				Name: "LeafNode",
				Fields: []schema.FieldDeclaration{
					{Name: "type", Type: stringType()},
					{Name: "string_bytes", Type: bytesType()},
					{Name: "kv", Type: sliceType(namedType("KeyValue"))},
				},
			},
			{
				Name: "KeyValue",
				Fields: []schema.FieldDeclaration{
					{Name: "key", Type: stringType()},
					{Name: "val", Type: stringType()},
				},
			},
			{
				Name:     "Term",
				SortedBy: "text",
				Fields: []schema.FieldDeclaration{
					{Name: "text", Type: stringType()},
					{Name: "postings", Type: sliceType(namedType("Posting"))},
				},
			},
			{
				Name:     "StatusEntry",
				SortedBy: "status",
				Fields: []schema.FieldDeclaration{
					{Name: "status", Type: namedType("Status")},
					{Name: "count", Type: scalarType(schema.ScalarU32)},
				},
			},
			{
				Name:  "TreeNode",
				Graph: schema.GraphTree,
				Fields: []schema.FieldDeclaration{
					{Name: "children", Type: sliceType(namedType("TreeNode"))},
				},
			},
			{
				Name:  "ExprNode",
				Graph: schema.GraphDAG,
				Fields: []schema.FieldDeclaration{
					{Name: "annotation", Type: optionalNamedType("GoAnnotation")},
					{Name: "args", Type: sliceType(namedType("ExprNode"))},
				},
			},
			{
				Name:  "GoAnnotation",
				Graph: schema.GraphShared,
				Fields: []schema.FieldDeclaration{
					{Name: "expr", Type: optionalNamedType("ExprNode")},
				},
			},
			{
				Name:          "Root",
				IsRoot:        true,
				HasExplicitID: true,
				ExplicitID:    10,
				Fields: []schema.FieldDeclaration{
					{Name: "name", Type: stringType()},
					{Name: "opt_note", Type: optionalStringType(), Nullable: true},
					{Name: "opt_flag", Type: optionalScalarType(schema.ScalarBool)},
					{Name: "opt_status", Type: optionalNamedType("Status")},
					{Name: "opt_posting", Type: optionalNamedType("Posting")},
					{Name: "opt_arr", Type: schema.TypeExpression{Kind: schema.TypeArray, ArrayLength: 2, Element: new(scalarType(schema.ScalarU16)), Optional: true}},
					{Name: "raw_floats", Type: sliceType(scalarType(schema.ScalarF64)), RawIEEE754: true},
					{Name: "raw_map", Type: mapType(stringType(), scalarType(schema.ScalarF32)), RawIEEE754: true},
					{Name: "str_map", Type: mapType(stringType(), sliceType(stringType()))},
					{Name: "default_i32", Type: scalarType(schema.ScalarI32), Default: schema.DefaultLiteral{Kind: schema.DefaultInt, IntValue: -1}},
					{Name: "default_u16", Type: scalarType(schema.ScalarU16), Default: schema.DefaultLiteral{Kind: schema.DefaultUint, UintValue: 50}},
					{Name: "default_f32", Type: scalarType(schema.ScalarF32), Default: schema.DefaultLiteral{Kind: schema.DefaultFloat, FloatValue: 1.25}},
					{Name: "default_bool", Type: scalarType(schema.ScalarBool), Default: schema.DefaultLiteral{Kind: schema.DefaultBool, BoolValue: true}},
					{Name: "default_enum", Type: namedType("Status"), Default: schema.DefaultLiteral{Kind: schema.DefaultEnum, EnumValue: "Active"}},
					{Name: "payload", Type: optionalNamedType("ValuePayload")},
					{Name: "terms", Type: sliceType(namedType("Term"))},
					{Name: "entries", Type: sliceType(namedType("StatusEntry"))},
					{Name: "kv", Type: sliceType(namedType("KeyValue"))},
					{Name: "tree", Type: optionalNamedType("TreeNode")},
					{Name: "expr", Type: optionalNamedType("ExprNode")},
					{Name: "ext_ann", Type: optionalNamedType("GoAnnotation")},
				},
			},
		},
	}

	diagnostics := compatibility.Vet(definition)
	require.Empty(t, diagnostics, "expected valid rich schema to pass Vet, got %v", diagnostics)

	secondDiagnostics := compatibility.Vet(definition)
	require.Empty(t, secondDiagnostics)
}

func TestVetRulesP001ThroughP014(t *testing.T) {
	t.Parallel()

	t.Run("P002_nil_schema", func(t *testing.T) {
		t.Parallel()
		diagnostics := compatibility.Vet(nil)
		require.True(t, hasDiagnosticCode(diagnostics, schema.CodeNilSchema))
	})

	t.Run("P001_missing_root", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records[0].IsRoot = false
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeMissingRoot), "got %v", diagnostics)
	})

	t.Run("multiple_roots_allowed", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records = append(definition.Records, schema.RecordDeclaration{
			Name: "SecondRoot", IsRoot: true, Fields: []schema.FieldDeclaration{{Name: "id", Type: scalarType(schema.ScalarU32)}},
		})
		diagnostics := compatibility.Vet(definition)
		assert.False(t, hasErrorDiagnostic(diagnostics), "got %v", diagnostics)
	})

	t.Run("P038_root_referenced", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records = append(definition.Records, schema.RecordDeclaration{
			Name: "SecondRoot", IsRoot: true, Fields: []schema.FieldDeclaration{{Name: "first", Type: namedType("Root")}},
		})
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeRootReferenced), "got %v", diagnostics)
	})

	t.Run("P039_since_on_primary_root", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records[0].Since = 1
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeInvalidRootSince), "got %v", diagnostics)
	})

	t.Run("P039_since_on_non_root", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records = append(definition.Records, schema.RecordDeclaration{
			Name: "Loose", Since: 1, Fields: []schema.FieldDeclaration{{Name: "id", Type: scalarType(schema.ScalarU32)}},
		})
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeInvalidRootSince), "got %v", diagnostics)
	})

	t.Run("P039_since_zero_is_the_default_epoch", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records[0].Since = 0
		definition.Records = append(definition.Records, schema.RecordDeclaration{
			Name: "Loose", Since: 0, Fields: []schema.FieldDeclaration{{Name: "id", Type: scalarType(schema.ScalarU32)}},
		})
		diagnostics := compatibility.Vet(definition)
		assert.False(t, hasDiagnosticCode(diagnostics, schema.CodeInvalidRootSince), "got %v", diagnostics)
	})

	t.Run("P003_duplicate_declarations", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Enums = []schema.EnumDeclaration{
			{Name: "Dup", Underlying: schema.ScalarU8, Values: []schema.EnumValue{{Name: "A", Value: 0}}},
		}
		definition.Structs = []schema.StructDeclaration{
			{Name: "Dup", Fields: []schema.StructField{{Name: "x", Type: scalarType(schema.ScalarU8)}}},
		}
		definition.Unions = []schema.UnionDeclaration{
			{Name: "Dup", Variants: []schema.UnionVariant{{Name: "V", Tag: 1}}},
		}
		definition.Records = append(definition.Records, schema.RecordDeclaration{Name: "Dup"})
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeDuplicateDeclaration), "got %v", diagnostics)
	})

	t.Run("P004_unknown_type_references", func(t *testing.T) {
		t.Parallel()
		unknown := namedType("Missing")
		definition := minimalValidSchema()
		definition.Structs = []schema.StructDeclaration{
			{Name: "BadS", Fields: []schema.StructField{
				{Name: "a", Type: namedType("NoStruct")},
				{Name: "b", Type: scalarType(schema.ScalarNone)},
			}},
		}
		definition.Unions = []schema.UnionDeclaration{
			{Name: "BadU", Variants: []schema.UnionVariant{
				{Name: "A", Tag: 1, Payload: &unknown},
				{Name: "B", Tag: 2, Payload: new(scalarType(schema.ScalarNone))},
			}},
		}
		definition.Records[0].Fields = append(definition.Records[0].Fields,
			schema.FieldDeclaration{Name: "f1", Type: namedType("NoRecord")},
			schema.FieldDeclaration{Name: "f2", Type: scalarType(schema.ScalarNone)},
			schema.FieldDeclaration{Name: "f3", Type: sliceType(namedType("NoSliceElem"))},
			schema.FieldDeclaration{Name: "f4", Type: mapType(stringType(), namedType("NoMapVal"))},
			schema.FieldDeclaration{Name: "f5", Type: schema.TypeExpression{Kind: schema.TypeSlice}},
			schema.FieldDeclaration{Name: "f6", Type: schema.TypeExpression{Kind: schema.TypeMap, Key: new(stringType())}},
			schema.FieldDeclaration{Name: "f7", Type: mapType(stringType(), sliceType(namedType("NoNestedVal")))},
			schema.FieldDeclaration{Name: "f8", Type: arrayType(2, namedType("NoArrElem"))},
		)
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeUnknownType), "got %v", diagnostics)
	})

	t.Run("P005_duplicate_field_and_variant_names", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Structs = []schema.StructDeclaration{
			{Name: "S", Fields: []schema.StructField{
				{Name: "x", Type: scalarType(schema.ScalarU8)},
				{Name: "x", Type: scalarType(schema.ScalarU8)},
			}},
		}
		definition.Unions = []schema.UnionDeclaration{
			{Name: "U", Variants: []schema.UnionVariant{
				{Name: "Same", Tag: 1},
				{Name: "Same", Tag: 2},
			}},
		}
		definition.Records[0].Fields = append(definition.Records[0].Fields, schema.FieldDeclaration{Name: "id", Type: scalarType(schema.ScalarU32)})
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeDuplicateField), "got %v", diagnostics)
	})

	t.Run("P006_duplicate_enum_name_and_value", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Enums = []schema.EnumDeclaration{
			{
				Name:       "E",
				Underlying: schema.ScalarU8,
				Values: []schema.EnumValue{
					{Name: "A", Value: 0},
					{Name: "A", Value: 1},
					{Name: "B", Value: 0},
				},
			},
		}
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeDuplicateEnum), "got %v", diagnostics)
	})

	t.Run("P007_enum_value_out_of_range", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Enums = []schema.EnumDeclaration{
			{Name: "E8", Underlying: schema.ScalarU8, Values: []schema.EnumValue{{Name: "TooBig", Value: 256}, {Name: "Neg", Value: -1}}},
			{Name: "EI8", Underlying: schema.ScalarI8, Values: []schema.EnumValue{{Name: "TooLow", Value: -129}}},
			{Name: "EU16", Underlying: schema.ScalarU16, Values: []schema.EnumValue{{Name: "TooBig", Value: 70000}}},
			{Name: "EI16", Underlying: schema.ScalarI16, Values: []schema.EnumValue{{Name: "TooBig", Value: 40000}}},
			{Name: "EU32", Underlying: schema.ScalarU32, Values: []schema.EnumValue{{Name: "TooBig", Value: math.MaxUint32 + 1}}},
			{Name: "EI32", Underlying: schema.ScalarI32, Values: []schema.EnumValue{{Name: "TooBig", Value: math.MaxInt32 + 1}}},
			{Name: "EU64", Underlying: schema.ScalarU64, Values: []schema.EnumValue{{Name: "Neg", Value: -1}}},
			{Name: "EI64", Underlying: schema.ScalarI64, Values: []schema.EnumValue{{Name: "Ok", Value: math.MinInt64}}},
		}
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeEnumOutOfRange), "got %v", diagnostics)
	})

	t.Run("P008_empty_enum_union_struct", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Enums = []schema.EnumDeclaration{{Name: "EmptyE", Underlying: schema.ScalarU8}}
		definition.Structs = []schema.StructDeclaration{{Name: "EmptyS"}}
		definition.Unions = []schema.UnionDeclaration{{Name: "EmptyU"}}
		diagnostics := compatibility.Vet(definition)
		count := 0
		for _, diagnostic := range diagnostics {
			if diagnostic.Code == schema.CodeEmptyDeclaration {
				count++
			}
		}
		assert.Equal(t, 3, count, "expected 3 P008 diagnostics, got %v", diagnostics)
	})

	t.Run("P009_invalid_explicit_id", func(t *testing.T) {
		t.Parallel()
		for _, badID := range []uint16{0, 1, 65535} {
			definition := minimalValidSchema()
			definition.Records[0].HasExplicitID = true
			definition.Records[0].ExplicitID = badID
			diagnostics := compatibility.Vet(definition)
			assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeInvalidSectionID), "id=%d got %v", badID, diagnostics)
		}
	})

	t.Run("P010_duplicate_explicit_id", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records[0].HasExplicitID = true
		definition.Records[0].ExplicitID = 5
		definition.Records = append(definition.Records, schema.RecordDeclaration{
			Name:          "Child",
			HasExplicitID: true,
			ExplicitID:    5,
		})
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeDuplicateSectionID), "got %v", diagnostics)
	})

	t.Run("P011_invalid_identifiers", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Package = "func"
		definition.Name = "9invalid"
		definition.Enums = []schema.EnumDeclaration{{Name: "_", Underlying: schema.ScalarU8, Values: []schema.EnumValue{{Name: "1bad", Value: 0}}}}
		definition.Structs = []schema.StructDeclaration{{Name: "GoodS", Fields: []schema.StructField{{Name: "bad-name", Type: scalarType(schema.ScalarU8)}}}}
		definition.Unions = []schema.UnionDeclaration{{Name: "GoodU", Variants: []schema.UnionVariant{{Name: "", Tag: 1}}}}
		definition.Records[0].Fields = append(definition.Records[0].Fields, schema.FieldDeclaration{Name: "9field", Type: scalarType(schema.ScalarU8)})
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeInvalidIdentifier), "got %v", diagnostics)
	})

	t.Run("P012_reserved_map_and_vec_prefixes", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records[0].Fields = append(definition.Records[0].Fields, schema.FieldDeclaration{
			Name: "items",
			Type: mapType(stringType(), scalarType(schema.ScalarU32)),
		})
		definition.Records = append(definition.Records,
			schema.RecordDeclaration{Name: "_Map_Root_items"},
			schema.RecordDeclaration{Name: "_Vector_Custom"},
		)
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeReservedPrefix), "got %v", diagnostics)
	})

	t.Run("P013_go_keywords_and_generated_method_collisions", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Structs = []schema.StructDeclaration{
			{Name: "chan", Fields: []schema.StructField{{Name: "decode", Type: scalarType(schema.ScalarU8)}}},
		}
		definition.Records[0].Fields = append(definition.Records[0].Fields,
			schema.FieldDeclaration{Name: "StringBytes", Type: stringType()},
			schema.FieldDeclaration{Name: "clone_string_slab", Type: stringType()},
			schema.FieldDeclaration{Name: "record_index", Type: scalarType(schema.ScalarU32)},
			schema.FieldDeclaration{Name: "len", Type: scalarType(schema.ScalarU32)},
			schema.FieldDeclaration{Name: "at", Type: scalarType(schema.ScalarU32)},
			schema.FieldDeclaration{Name: "reset", Type: scalarType(schema.ScalarBool)},
			schema.FieldDeclaration{Name: "encode", Type: scalarType(schema.ScalarBool)},
			schema.FieldDeclaration{Name: "decode", Type: scalarType(schema.ScalarBool)},
		)
		diagnostics := compatibility.Vet(definition)
		count := 0
		for _, diagnostic := range diagnostics {
			if diagnostic.Code == schema.CodeNameCollision {
				count++
			}
		}
		assert.GreaterOrEqual(t, count, 10, "expected >= 10 P013 collisions, got %v", diagnostics)
	})

	t.Run("P014_duplicate_record_attributes", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records[0].DuplicateAttributes = []string{"@id"}
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeDuplicateAttribute), "got %v", diagnostics)
	})
}

func TestVetRulesP020ThroughP037(t *testing.T) {
	t.Parallel()

	t.Run("P020_more_than_64_bitmask_fields_in_epoch", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		fields := make([]schema.FieldDeclaration, 65)
		for index := range 65 {
			fields[index] = schema.FieldDeclaration{
				Name: fmt.Sprintf("f%d", index),
				Type: optionalScalarType(schema.ScalarBool),
			}
		}
		definition.Records[0].Fields = fields
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeTooManyBitmaskFields), "got %v", diagnostics)
	})

	t.Run("P021_raw_ieee754_non_float", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Structs = []schema.StructDeclaration{
			{Name: "S", Fields: []schema.StructField{
				{Name: "bad_int", Type: scalarType(schema.ScalarI32), RawIEEE754: true},
			}},
		}
		definition.Records[0].Fields = append(definition.Records[0].Fields,
			schema.FieldDeclaration{Name: "bad_str", Type: stringType(), RawIEEE754: true},
			schema.FieldDeclaration{Name: "bad_slice", Type: sliceType(scalarType(schema.ScalarU64)), RawIEEE754: true},
		)
		diagnostics := compatibility.Vet(definition)
		count := 0
		for _, diagnostic := range diagnostics {
			if diagnostic.Code == schema.CodeInvalidRawIEEE754 {
				count++
			}
		}
		assert.Equal(t, 3, count, "got %v", diagnostics)
	})

	t.Run("P022_nullable_non_optional_string", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records[0].Fields = append(definition.Records[0].Fields,
			schema.FieldDeclaration{Name: "plain_str", Type: stringType(), Nullable: true},
			schema.FieldDeclaration{Name: "opt_int", Type: optionalScalarType(schema.ScalarU32), Nullable: true},
		)
		diagnostics := compatibility.Vet(definition)
		count := 0
		for _, diagnostic := range diagnostics {
			if diagnostic.Code == schema.CodeInvalidNullable {
				count++
			}
		}
		assert.Equal(t, 2, count, "got %v", diagnostics)
	})

	t.Run("P023_invalid_and_out_of_range_defaults", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Enums = []schema.EnumDeclaration{
			{Name: "Colour", Underlying: schema.ScalarU8, Values: []schema.EnumValue{{Name: "Red", Value: 0}}},
		}
		definition.Structs = []schema.StructDeclaration{
			{Name: "Pt", Fields: []schema.StructField{{Name: "x", Type: scalarType(schema.ScalarU32)}}},
		}
		definition.Records[0].Fields = append(definition.Records[0].Fields,
			schema.FieldDeclaration{Name: "bad_u8_hi", Type: scalarType(schema.ScalarU8), Default: schema.DefaultLiteral{Kind: schema.DefaultUint, UintValue: 256}},
			schema.FieldDeclaration{Name: "bad_u8_neg", Type: scalarType(schema.ScalarU8), Default: schema.DefaultLiteral{Kind: schema.DefaultInt, IntValue: -1}},
			schema.FieldDeclaration{Name: "bad_i8_hi", Type: scalarType(schema.ScalarI8), Default: schema.DefaultLiteral{Kind: schema.DefaultUint, UintValue: 128}},
			schema.FieldDeclaration{Name: "bad_i16_lo", Type: scalarType(schema.ScalarI16), Default: schema.DefaultLiteral{Kind: schema.DefaultInt, IntValue: -40000}},
			schema.FieldDeclaration{Name: "bad_i64_kind", Type: scalarType(schema.ScalarI64), Default: schema.DefaultLiteral{Kind: schema.DefaultBool, BoolValue: true}},
			schema.FieldDeclaration{Name: "bad_u64_kind", Type: scalarType(schema.ScalarU64), Default: schema.DefaultLiteral{Kind: schema.DefaultFloat, FloatValue: 1.5}},
			schema.FieldDeclaration{Name: "bad_bool", Type: scalarType(schema.ScalarBool), Default: schema.DefaultLiteral{Kind: schema.DefaultInt, IntValue: 1}},
			schema.FieldDeclaration{Name: "bad_f32_nan", Type: scalarType(schema.ScalarF32), Default: schema.DefaultLiteral{Kind: schema.DefaultFloat, FloatValue: math.NaN()}},
			schema.FieldDeclaration{Name: "bad_f32_ovf", Type: scalarType(schema.ScalarF32), Default: schema.DefaultLiteral{Kind: schema.DefaultFloat, FloatValue: math.MaxFloat64}},
			schema.FieldDeclaration{Name: "bad_f64_kind", Type: scalarType(schema.ScalarF64), Default: schema.DefaultLiteral{Kind: schema.DefaultString, StringValue: "1.0"}},
			schema.FieldDeclaration{Name: "bad_str", Type: stringType(), Default: schema.DefaultLiteral{Kind: schema.DefaultString, StringValue: "hi"}},
			schema.FieldDeclaration{Name: "bad_enum_val", Type: namedType("Colour"), Default: schema.DefaultLiteral{Kind: schema.DefaultEnum, EnumValue: "Blue"}},
			schema.FieldDeclaration{Name: "bad_enum_kind", Type: namedType("Colour"), Default: schema.DefaultLiteral{Kind: schema.DefaultInt, IntValue: 0}},
			schema.FieldDeclaration{Name: "bad_struct", Type: namedType("Pt"), Default: schema.DefaultLiteral{Kind: schema.DefaultInt, IntValue: 0}},
		)
		diagnostics := compatibility.Vet(definition)
		count := 0
		for _, diagnostic := range diagnostics {
			if diagnostic.Code == schema.CodeInvalidDefault {
				count++
			}
		}
		assert.Equal(t, 14, count, "expected 14 P023 errors, got %v", diagnostics)
	})

	t.Run("P024_default_on_optional_field", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records[0].Fields = append(definition.Records[0].Fields, schema.FieldDeclaration{
			Name:    "opt_val",
			Type:    optionalScalarType(schema.ScalarI32),
			Default: schema.DefaultLiteral{Kind: schema.DefaultInt, IntValue: 42},
		})
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeDefaultOnOptional), "got %v", diagnostics)
	})

	t.Run("P025_non_contiguous_and_overflow_since", func(t *testing.T) {
		t.Parallel()
		gapSchema := minimalValidSchema()
		gapSchema.Records[0].Fields = append(gapSchema.Records[0].Fields, schema.FieldDeclaration{
			Name:  "jumped",
			Since: 2,
			Type:  scalarType(schema.ScalarU32),
		})
		gapDiagnostics := compatibility.Vet(gapSchema)
		assert.True(t, hasDiagnosticCode(gapDiagnostics, schema.CodeNonContiguousSince), "got %v", gapDiagnostics)

		negativeSchema := minimalValidSchema()
		negativeSchema.Records[0].Fields = append(negativeSchema.Records[0].Fields, schema.FieldDeclaration{
			Name:  "wrapped_neg",
			Since: math.MaxUint32,
			Type:  scalarType(schema.ScalarU32),
		})
		negativeDiagnostics := compatibility.Vet(negativeSchema)
		assert.True(t, hasDiagnosticCode(negativeDiagnostics, schema.CodeNonContiguousSince), "got %v", negativeDiagnostics)
	})

	t.Run("P026_non_inlineable_struct_fields", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Unions = []schema.UnionDeclaration{{Name: "U", Variants: []schema.UnionVariant{{Name: "A", Tag: 1}}}}
		definition.Structs = []schema.StructDeclaration{
			{
				Name: "BadStruct",
				Fields: []schema.StructField{
					{Name: "f_opt", Type: optionalScalarType(schema.ScalarU8)},
					{Name: "f_str", Type: stringType()},
					{Name: "f_bytes", Type: bytesType()},
					{Name: "f_slice", Type: sliceType(scalarType(schema.ScalarU8))},
					{Name: "f_map", Type: mapType(stringType(), scalarType(schema.ScalarU8))},
					{Name: "f_rec", Type: namedType("Root")},
					{Name: "f_union", Type: namedType("U")},
				},
			},
		}
		diagnostics := compatibility.Vet(definition)
		count := 0
		for _, diagnostic := range diagnostics {
			if diagnostic.Code == schema.CodeInvalidStructField {
				count++
			}
		}
		assert.Equal(t, 7, count, "expected 7 P026 errors, got %v", diagnostics)
	})

	t.Run("P027_cyclic_struct", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Structs = []schema.StructDeclaration{
			{Name: "A", Fields: []schema.StructField{{Name: "b", Type: arrayType(2, namedType("B"))}}},
			{Name: "B", Fields: []schema.StructField{{Name: "a", Type: namedType("A")}}},
		}
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeCyclicStruct), "got %v", diagnostics)
	})

	t.Run("P028_invalid_fixed_arrays", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Unions = []schema.UnionDeclaration{{Name: "U", Variants: []schema.UnionVariant{{Name: "A", Tag: 1}}}}
		definition.Structs = []schema.StructDeclaration{
			{Name: "Big", Fields: []schema.StructField{{Name: "raw", Type: arrayType(65535, scalarType(schema.ScalarU64))}}},
		}
		definition.Records[0].Fields = append(definition.Records[0].Fields,
			schema.FieldDeclaration{Name: "zero_len", Type: arrayType(0, scalarType(schema.ScalarU8))},
			schema.FieldDeclaration{Name: "too_long", Type: arrayType(65536, scalarType(schema.ScalarU8))},
			schema.FieldDeclaration{Name: "opt_elem", Type: arrayType(2, optionalScalarType(schema.ScalarU8))},
			schema.FieldDeclaration{Name: "str_elem", Type: arrayType(2, stringType())},
			schema.FieldDeclaration{Name: "rec_elem", Type: arrayType(2, namedType("Root"))},
			schema.FieldDeclaration{Name: "union_elem", Type: arrayType(2, namedType("U"))},
			schema.FieldDeclaration{Name: "nil_elem", Type: schema.TypeExpression{Kind: schema.TypeArray, ArrayLength: 2}},
			schema.FieldDeclaration{Name: "overflow_bytes", Type: arrayType(65535, namedType("Big"))},
		)
		diagnostics := compatibility.Vet(definition)
		count := 0
		for _, diagnostic := range diagnostics {
			if diagnostic.Code == schema.CodeInvalidArray {
				count++
			}
		}
		assert.GreaterOrEqual(t, count, 8, "expected >= 8 P028 errors, got %v", diagnostics)
	})

	t.Run("P029_invalid_union_tags", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Unions = []schema.UnionDeclaration{
			{
				Name: "BadTags",
				Variants: []schema.UnionVariant{
					{Name: "Zero", Tag: 0},
					{Name: "One", Tag: 1},
					{Name: "DupOne", Tag: 1},
				},
			},
		}
		diagnostics := compatibility.Vet(definition)
		count := 0
		for _, diagnostic := range diagnostics {
			if diagnostic.Code == schema.CodeInvalidUnionTag {
				count++
			}
		}
		assert.Equal(t, 2, count, "got %v", diagnostics)
	})

	t.Run("P030_invalid_union_payloads", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Enums = []schema.EnumDeclaration{
			{Name: "BigEnum", Underlying: schema.ScalarU64, Values: []schema.EnumValue{{Name: "A", Value: 0}}},
		}
		definition.Structs = []schema.StructDeclaration{
			{Name: "Box", Fields: []schema.StructField{{Name: "v", Type: scalarType(schema.ScalarU32)}}},
		}
		definition.Unions = []schema.UnionDeclaration{
			{Name: "Inner", Variants: []schema.UnionVariant{{Name: "Unit", Tag: 1}}},
			{
				Name: "BadPayloads",
				Variants: []schema.UnionVariant{
					{Name: "V64", Tag: 1, Payload: new(scalarType(schema.ScalarI64))},
					{Name: "VEnum", Tag: 2, Payload: new(namedType("BigEnum"))},
					{Name: "VStruct", Tag: 3, Payload: new(namedType("Box"))},
					{Name: "VUnion", Tag: 4, Payload: new(namedType("Inner"))},
					{Name: "VSlice", Tag: 5, Payload: new(sliceType(scalarType(schema.ScalarU8)))},
					{Name: "VOpt", Tag: 6, Payload: new(optionalScalarType(schema.ScalarU32))},
				},
			},
		}
		diagnostics := compatibility.Vet(definition)
		count := 0
		for _, diagnostic := range diagnostics {
			if diagnostic.Code == schema.CodeInvalidUnionPayload {
				count++
			}
		}
		assert.Equal(t, 6, count, "expected 6 P030 errors, got %v", diagnostics)
	})

	t.Run("P031_ambiguous_union_owned_record", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records = append(definition.Records, schema.RecordDeclaration{
			Name:   "OwnedTarget",
			Fields: []schema.FieldDeclaration{{Name: "v", Type: scalarType(schema.ScalarU32)}},
		})
		definition.Unions = []schema.UnionDeclaration{
			{
				Name: "DupOwned",
				Variants: []schema.UnionVariant{
					{Name: "First", Tag: 1, Payload: new(namedType("OwnedTarget"))},
					{Name: "Second", Tag: 2, Payload: new(namedType("OwnedTarget"))},
				},
			},
		}
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeAmbiguousUnionOwner), "got %v", diagnostics)
	})

	t.Run("P032_and_P035_sorted_by_rules", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records = append(definition.Records,
			schema.RecordDeclaration{
				Name:     "MissingKey",
				SortedBy: "nonexistent",
				Fields:   []schema.FieldDeclaration{{Name: "k", Type: stringType()}},
			},
			schema.RecordDeclaration{
				Name:     "OptKey",
				SortedBy: "k",
				Fields:   []schema.FieldDeclaration{{Name: "k", Type: optionalStringType()}},
			},
			schema.RecordDeclaration{
				Name:     "FloatKey",
				SortedBy: "k",
				Fields:   []schema.FieldDeclaration{{Name: "k", Type: scalarType(schema.ScalarF64)}},
			},
			schema.RecordDeclaration{
				Name:     "DeprecatedKey",
				SortedBy: "k",
				Fields:   []schema.FieldDeclaration{{Name: "k", Type: stringType(), Deprecated: true}},
			},
		)
		diagnostics := compatibility.Vet(definition)
		invalidSortKeys := 0
		deprecatedSortKeys := 0
		for _, diagnostic := range diagnostics {
			switch diagnostic.Code {
			case schema.CodeInvalidSortedBy:
				invalidSortKeys++
			case schema.CodeDeprecatedSortedBy:
				deprecatedSortKeys++
			}
		}
		assert.Equal(t, 3, invalidSortKeys, "expected 3 P032 errors, got %v", diagnostics)
		assert.Equal(t, 1, deprecatedSortKeys, "expected 1 P035 error, got %v", diagnostics)
	})

	t.Run("P033_invalid_maps", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		optionalMap := mapType(stringType(), scalarType(schema.ScalarU32))
		optionalMap.Optional = true
		definition.Records[0].Fields = append(definition.Records[0].Fields,
			schema.FieldDeclaration{Name: "int_key", Type: mapType(scalarType(schema.ScalarU32), stringType())},
			schema.FieldDeclaration{Name: "nested_map", Type: mapType(stringType(), mapType(stringType(), stringType()))},
			schema.FieldDeclaration{Name: "opt_map", Type: optionalMap},
		)
		diagnostics := compatibility.Vet(definition)
		count := 0
		for _, diagnostic := range diagnostics {
			if diagnostic.Code == schema.CodeInvalidMap {
				count++
			}
		}
		assert.Equal(t, 3, count, "expected 3 P033 errors, got %v", diagnostics)
	})

	t.Run("P034_nested_and_optional_slices", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		optionalSlice := sliceType(scalarType(schema.ScalarU8))
		optionalSlice.Optional = true
		definition.Records[0].Fields = append(definition.Records[0].Fields,
			schema.FieldDeclaration{Name: "nested", Type: sliceType(sliceType(scalarType(schema.ScalarU8)))},
			schema.FieldDeclaration{Name: "map_slice", Type: sliceType(mapType(stringType(), scalarType(schema.ScalarU8)))},
			schema.FieldDeclaration{Name: "opt_slice", Type: optionalSlice},
			schema.FieldDeclaration{Name: "opt_elem", Type: sliceType(optionalScalarType(schema.ScalarU8))},
			schema.FieldDeclaration{Name: "map_nested_slice", Type: mapType(stringType(), sliceType(sliceType(scalarType(schema.ScalarU8))))},
		)
		diagnostics := compatibility.Vet(definition)
		count := 0
		for _, diagnostic := range diagnostics {
			if diagnostic.Code == schema.CodeInvalidSlice {
				count++
			}
		}
		assert.Equal(t, 5, count, "expected 5 P034 errors, got %v", diagnostics)
	})

	t.Run("P036_non_integer_enum_underlying", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Enums = []schema.EnumDeclaration{
			{Name: "FloatEnum", Underlying: schema.ScalarF32, Values: []schema.EnumValue{{Name: "A", Value: 0}}},
			{Name: "BoolEnum", Underlying: schema.ScalarBool, Values: []schema.EnumValue{{Name: "A", Value: 0}}},
		}
		diagnostics := compatibility.Vet(definition)
		count := 0
		for _, diagnostic := range diagnostics {
			if diagnostic.Code == schema.CodeInvalidEnumType {
				count++
			}
		}
		assert.Equal(t, 2, count, "got %v", diagnostics)
	})

	t.Run("P037_root_shared_or_sorted_by", func(t *testing.T) {
		t.Parallel()
		sharedSchema := minimalValidSchema()
		sharedSchema.Records[0].Graph = schema.GraphShared
		assert.True(t, hasDiagnosticCode(compatibility.Vet(sharedSchema), schema.CodeInvalidRootAttribute))

		sortedSchema := minimalValidSchema()
		sortedSchema.Records[0].SortedBy = "id"
		assert.True(t, hasDiagnosticCode(compatibility.Vet(sortedSchema), schema.CodeInvalidRootAttribute))
	})
}

func TestVetRulesP040ThroughP046(t *testing.T) {
	t.Parallel()

	t.Run("P040_shared_in_tree_scc", func(t *testing.T) {
		t.Parallel()
		definition := &schema.Schema{
			Name:    "p040",
			Package: "p040_pwk",
			Records: []schema.RecordDeclaration{
				{
					Name:   "Node",
					IsRoot: true,
					Graph:  schema.GraphTree,
					Fields: []schema.FieldDeclaration{{Name: "ann", Type: optionalNamedType("SharedAnn")}},
				},
				{
					Name:   "SharedAnn",
					Graph:  schema.GraphShared,
					Fields: []schema.FieldDeclaration{{Name: "back", Type: optionalNamedType("Node")}},
				},
			},
		}
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeSharedInTreeSCC), "got %v", diagnostics)
	})

	t.Run("P041_unannotated_cycle", func(t *testing.T) {
		t.Parallel()
		definition := &schema.Schema{
			Name:    "p041",
			Package: "p041_pwk",
			Records: []schema.RecordDeclaration{
				{
					Name:   "A",
					IsRoot: true,
					Fields: []schema.FieldDeclaration{{Name: "b", Type: optionalNamedType("B")}},
				},
				{
					Name:   "B",
					Fields: []schema.FieldDeclaration{{Name: "a", Type: optionalNamedType("A")}},
				},
			},
		}
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeUnannotatedCycle), "got %v", diagnostics)
	})

	t.Run("P042_multiple_anchors_in_scc", func(t *testing.T) {
		t.Parallel()
		definition := &schema.Schema{
			Name:    "p042",
			Package: "p042_pwk",
			Records: []schema.RecordDeclaration{
				{
					Name:   "A",
					IsRoot: true,
					Graph:  schema.GraphTree,
					Fields: []schema.FieldDeclaration{{Name: "b", Type: optionalNamedType("B")}},
				},
				{
					Name:   "B",
					Graph:  schema.GraphDAG,
					Fields: []schema.FieldDeclaration{{Name: "a", Type: optionalNamedType("A")}},
				},
			},
		}
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeMultipleAnchors), "got %v", diagnostics)
	})

	t.Run("P043_external_bypass_into_scc_intermediate", func(t *testing.T) {
		t.Parallel()
		definition := &schema.Schema{
			Name:    "p043",
			Package: "p043_pwk",
			Records: []schema.RecordDeclaration{
				{
					Name:   "Root",
					IsRoot: true,
					Fields: []schema.FieldDeclaration{
						{Name: "node", Type: optionalNamedType("Node")},
						{Name: "bypass", Type: optionalNamedType("Edge")},
					},
				},
				{
					Name:   "Node",
					Graph:  schema.GraphDAG,
					Fields: []schema.FieldDeclaration{{Name: "edges", Type: sliceType(namedType("Edge"))}},
				},
				{
					Name:   "Edge",
					Fields: []schema.FieldDeclaration{{Name: "target", Type: optionalNamedType("Node")}},
				},
			},
		}
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeExternalSCCBypass), "got %v", diagnostics)
	})

	t.Run("P044_conflicting_graph_attrs", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records[0].GraphAttributeCount = 2
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeConflictingGraphAttributes), "got %v", diagnostics)
	})

	t.Run("P045_tree_or_dag_on_non_recursive_record", func(t *testing.T) {
		t.Parallel()
		definition := minimalValidSchema()
		definition.Records[0].Graph = schema.GraphTree
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeNonRecursiveGraphAttribute), "got %v", diagnostics)

		graphSchema := minimalValidSchema()
		graphSchema.Records[0].Graph = schema.GraphDAG
		graphDiagnostics := compatibility.Vet(graphSchema)
		assert.True(t, hasDiagnosticCode(graphDiagnostics, schema.CodeNonRecursiveGraphAttribute), "got %v", graphDiagnostics)
	})

	t.Run("P046_tree_slice_targeting_shared_or_dag_in_same_scc", func(t *testing.T) {
		t.Parallel()
		definition := &schema.Schema{
			Name:    "p046",
			Package: "p046_pwk",
			Records: []schema.RecordDeclaration{
				{
					Name:   "TreeRoot",
					IsRoot: true,
					Graph:  schema.GraphTree,
					Fields: []schema.FieldDeclaration{
						{Name: "items", Type: sliceType(namedType("SharedItem"))},
					},
				},
				{
					Name:  "SharedItem",
					Graph: schema.GraphShared,
					Fields: []schema.FieldDeclaration{
						{Name: "owner", Type: optionalNamedType("TreeRoot")},
					},
				},
			},
		}
		diagnostics := compatibility.Vet(definition)
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeTreeSliceToSharedOrDAG), "got %v", diagnostics)
	})
}

func buildEvolutionEpoch0() *schema.Schema {
	code := scalarType(schema.ScalarU32)
	text := stringType()
	return &schema.Schema{
		Name:    "telemetry",
		Package: "telemetry_pwk",
		Enums: []schema.EnumDeclaration{
			{
				Name:       "EventStatus",
				Underlying: schema.ScalarU8,
				Open:       true,
				Values: []schema.EnumValue{
					{Name: "Pending", Value: 0},
					{Name: "Running", Value: 1},
				},
			},
			{
				Name:       "Priority",
				Underlying: schema.ScalarU8,
				Open:       false,
				Values: []schema.EnumValue{
					{Name: "Low", Value: 0},
					{Name: "High", Value: 1},
				},
			},
		},
		Structs: []schema.StructDeclaration{
			{
				Name: "HeaderMeta",
				Fields: []schema.StructField{
					{Name: "id", Type: scalarType(schema.ScalarU32)},
					{Name: "flags", Type: scalarType(schema.ScalarU16)},
					{Name: "level", Type: scalarType(schema.ScalarU16)},
				},
			},
		},
		Unions: []schema.UnionDeclaration{
			{
				Name: "EventPayload",
				Variants: []schema.UnionVariant{
					{Name: "Empty", Tag: 1},
					{Name: "Code", Tag: 2, Payload: &code},
					{Name: "Text", Tag: 3, Payload: &text},
				},
			},
		},
		Records: []schema.RecordDeclaration{
			{
				Name:     "TagEntry",
				SortedBy: "key",
				Fields: []schema.FieldDeclaration{
					{Name: "key", Type: stringType()},
					{Name: "val", Type: stringType()},
				},
			},
			{
				Name:   "Event",
				IsRoot: true,
				Fields: []schema.FieldDeclaration{
					{Name: "name", Type: stringType()},
					{Name: "count", Type: scalarType(schema.ScalarU32), Default: schema.DefaultLiteral{Kind: schema.DefaultUint, UintValue: 1}},
					{Name: "status", Type: namedType("EventStatus")},
					{Name: "priority", Type: namedType("Priority")},
					{Name: "meta", Type: namedType("HeaderMeta")},
					{Name: "payload", Type: optionalNamedType("EventPayload")},
					{Name: "tags", Type: sliceType(namedType("TagEntry"))},
					{Name: "score", Type: scalarType(schema.ScalarF64)},
				},
			},
		},
	}
}

func withoutEventField(definition *schema.Schema, name string) *schema.Schema {
	event := &definition.Records[1]
	event.Fields = slices.DeleteFunc(event.Fields, func(field schema.FieldDeclaration) bool { return field.Name == name })
	return definition
}

func buildEvolutionEpoch1() *schema.Schema {
	definition := buildEvolutionEpoch0()
	definition.Enums[0].Values = append(definition.Enums[0].Values, schema.EnumValue{Name: "Done", Value: 2})
	definition.Records = append(definition.Records, schema.RecordDeclaration{
		Name: "Attachment",
		Fields: []schema.FieldDeclaration{
			{Name: "filename", Type: stringType()},
			{Name: "size", Type: scalarType(schema.ScalarU64)},
		},
	})
	definition.Records[1].Fields = append(definition.Records[1].Fields,
		schema.FieldDeclaration{Name: "sampled", Since: 1, Type: optionalScalarType(schema.ScalarBool)},
		schema.FieldDeclaration{Name: "duration_ns", Since: 1, Type: scalarType(schema.ScalarI64)},
		schema.FieldDeclaration{Name: "note", Since: 1, Type: optionalStringType(), Nullable: true},
		schema.FieldDeclaration{Name: "attachment", Since: 1, Type: optionalNamedType("Attachment")},
	)
	return definition
}

func buildEvolutionEpoch2() *schema.Schema {
	definition := buildEvolutionEpoch1()
	definition.Enums[0].Values = append(definition.Enums[0].Values, schema.EnumValue{Name: "Failed", Value: 3})
	definition.Records[1].Fields[1].Deprecated = true
	definition.Records[1].Fields = append(definition.Records[1].Fields,
		schema.FieldDeclaration{Name: "labels", Since: 2, Type: mapType(stringType(), stringType())},
		schema.FieldDeclaration{Name: "metric_ids", Since: 2, Type: sliceType(scalarType(schema.ScalarU32))},
		schema.FieldDeclaration{Name: "raw_blob", Since: 2, Type: bytesType()},
	)
	return definition
}

func TestMultiEpochValidEvolution0To1To2(t *testing.T) {
	t.Parallel()

	versionZero := buildEvolutionEpoch0()
	versionOne := buildEvolutionEpoch1()
	versionTwo := buildEvolutionEpoch2()

	require.Empty(t, compatibility.Vet(versionZero))
	require.Empty(t, compatibility.Vet(versionOne))
	require.Empty(t, compatibility.Vet(versionTwo))

	require.Empty(t, compatibility.Check(versionZero, versionOne), "v0 -> v1 must be compatible")
	require.Empty(t, compatibility.Check(versionOne, versionTwo), "v1 -> v2 must be compatible")
	require.Empty(t, compatibility.Check(versionZero, versionTwo), "v0 -> v2 must be compatible")
	assert.Equal(t, versionZero.CompatibilityID, versionOne.CompatibilityID)
	assert.Equal(t, versionZero.CompatibilityID, versionTwo.CompatibilityID)
	assert.NotEqual(t, versionZero.Fingerprint, versionOne.Fingerprint)
	assert.NotEqual(t, versionOne.Fingerprint, versionTwo.Fingerprint)
}

func TestCompatibilityCheckRulesP080ThroughP090(t *testing.T) {
	t.Parallel()

	t.Run("CompatibilityError_String_formatting", func(t *testing.T) {
		t.Parallel()
		withSubject := compatibility.CompatibilityError{Code: schema.CodeIdentityChanged, Subject: "package", Message: "changed"}
		assert.Equal(t, "[P080] package: changed", withSubject.String())
		noSubject := compatibility.CompatibilityError{Code: schema.CodeIdentityChanged, Message: "changed"}
		assert.Equal(t, "[P080] changed", noSubject.String())
	})

	t.Run("P002_nil_schemas", func(t *testing.T) {
		t.Parallel()
		assert.True(t, hasCompatibilityCode(compatibility.Check(nil, buildEvolutionEpoch0()), schema.CodeNilSchema))
		assert.True(t, hasCompatibilityCode(compatibility.Check(buildEvolutionEpoch0(), nil), schema.CodeNilSchema))
	})

	t.Run("P080_identity_changes", func(t *testing.T) {
		t.Parallel()

		oldSchema := buildEvolutionEpoch0()
		newPackage := buildEvolutionEpoch0()
		newPackage.Package = "renamed_pwk"
		packageIssues := compatibility.Check(oldSchema, newPackage)
		assert.True(t, hasCompatibilityCode(packageIssues, schema.CodeIdentityChanged), "got %v", packageIssues)
		assert.True(t, hasCompatibilityCode(packageIssues, schema.CodeCompatibilityIDChanged), "got %v", packageIssues)

		newRoot := buildEvolutionEpoch0()
		newRoot.Records[1].Name = "RenamedEvent"
		rootIssues := compatibility.Check(oldSchema, newRoot)
		assert.True(t, hasCompatibilityCode(rootIssues, schema.CodeIdentityChanged), "got %v", rootIssues)

		noRoot := buildEvolutionEpoch0()
		noRoot.Records[1].IsRoot = false
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, noRoot), schema.CodeIdentityChanged))
	})

	t.Run("P081_compatibility_id_changed", func(t *testing.T) {
		t.Parallel()
		oldSchema := buildEvolutionEpoch0()
		newSchema := buildEvolutionEpoch0()
		resolveSchema(t, oldSchema)
		resolveSchema(t, newSchema)
		newSchema.CompatibilityID ^= 1
		issues := compatibility.Check(oldSchema, newSchema)
		assert.True(t, hasCompatibilityCode(issues, schema.CodeCompatibilityIDChanged), "got %v", issues)
	})

	t.Run("P082_struct_removed_reordered_resized_or_attr_changed", func(t *testing.T) {
		t.Parallel()
		oldSchema := buildEvolutionEpoch0()

		removed := withoutEventField(buildEvolutionEpoch0(), "meta")
		removed.Structs = nil
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, removed), schema.CodeStructChanged))

		reordered := buildEvolutionEpoch0()
		reordered.Structs[0].Fields[1], reordered.Structs[0].Fields[2] = reordered.Structs[0].Fields[2], reordered.Structs[0].Fields[1]
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, reordered), schema.CodeStructChanged))

		resized := buildEvolutionEpoch0()
		resized.Structs[0].Fields = append(resized.Structs[0].Fields, schema.StructField{Name: "extra", Type: scalarType(schema.ScalarU32)})
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, resized), schema.CodeStructChanged))

		rawChanged := buildEvolutionEpoch0()
		rawChanged.Structs[0].Fields[0].RawIEEE754 = true
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, rawChanged), schema.CodeStructChanged))
	})

	t.Run("P083_enum_breaking_changes", func(t *testing.T) {
		t.Parallel()
		oldSchema := buildEvolutionEpoch0()

		removed := withoutEventField(buildEvolutionEpoch0(), "priority")
		removed.Enums = removed.Enums[:1]
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, removed), schema.CodeEnumChanged))

		underlying := buildEvolutionEpoch0()
		underlying.Enums[0].Underlying = schema.ScalarU16
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, underlying), schema.CodeEnumChanged))

		droppedOpen := buildEvolutionEpoch0()
		droppedOpen.Enums[0].Open = false
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, droppedOpen), schema.CodeEnumChanged))

		removedValue := buildEvolutionEpoch0()
		removedValue.Enums[0].Values = removedValue.Enums[0].Values[:1]
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, removedValue), schema.CodeEnumChanged))

		changedEnumNumber := buildEvolutionEpoch0()
		changedEnumNumber.Enums[0].Values[1].Value = 99
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, changedEnumNumber), schema.CodeEnumChanged))

		addedClosed := buildEvolutionEpoch0()
		addedClosed.Enums[1].Values = append(addedClosed.Enums[1].Values, schema.EnumValue{Name: "Critical", Value: 2})
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, addedClosed), schema.CodeEnumChanged))
	})

	t.Run("P084_union_breaking_changes", func(t *testing.T) {
		t.Parallel()
		oldSchema := buildEvolutionEpoch0()

		removed := withoutEventField(buildEvolutionEpoch0(), "payload")
		removed.Unions = nil
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, removed), schema.CodeUnionChanged))

		removedVariant := buildEvolutionEpoch0()
		removedVariant.Unions[0].Variants = removedVariant.Unions[0].Variants[:2]
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, removedVariant), schema.CodeUnionChanged))

		addedVariant := buildEvolutionEpoch0()
		addedVariant.Unions[0].Variants = append(addedVariant.Unions[0].Variants, schema.UnionVariant{Name: "Extra", Tag: 4})
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, addedVariant), schema.CodeUnionChanged))

		changedTag := buildEvolutionEpoch0()
		changedTag.Unions[0].Variants[1].Tag = 9
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, changedTag), schema.CodeUnionChanged))

		changedPayload := buildEvolutionEpoch0()
		changedPayload.Unions[0].Variants[1].Payload = new(scalarType(schema.ScalarI32))
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, changedPayload), schema.CodeUnionChanged))
	})

	t.Run("P085_record_removed_or_section_id_changed", func(t *testing.T) {
		t.Parallel()
		oldSchema := buildEvolutionEpoch0()

		removed := withoutEventField(buildEvolutionEpoch0(), "tags")
		removed.Records = removed.Records[1:]
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, removed), schema.CodeRecordSectionChanged))

		shiftedID := buildEvolutionEpoch0()
		shiftedID.Records[0].HasExplicitID = true
		shiftedID.Records[0].ExplicitID = 50
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, shiftedID), schema.CodeRecordSectionChanged))
	})

	t.Run("P086_record_graph_or_sorted_by_changed", func(t *testing.T) {
		t.Parallel()
		oldSchema := buildEvolutionEpoch0()

		graphChanged := buildEvolutionEpoch0()
		graphChanged.Records[0].Graph = schema.GraphShared
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, graphChanged), schema.CodeRecordPolicyChanged))

		sortedChanged := buildEvolutionEpoch0()
		sortedChanged.Records[0].SortedBy = "val"
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, sortedChanged), schema.CodeRecordPolicyChanged))
	})

	t.Run("P087_field_deleted_instead_of_deprecated", func(t *testing.T) {
		t.Parallel()
		oldSchema := buildEvolutionEpoch0()
		deleted := buildEvolutionEpoch0()
		deleted.Records[1].Fields = append(deleted.Records[1].Fields[:1], deleted.Records[1].Fields[2:]...)
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, deleted), schema.CodeFieldDeleted))
	})

	t.Run("P088_existing_field_mutated", func(t *testing.T) {
		t.Parallel()
		oldSchema := buildEvolutionEpoch1()

		typeChanged := buildEvolutionEpoch1()
		typeChanged.Records[1].Fields[1].Type = scalarType(schema.ScalarI32)
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, typeChanged), schema.CodeFieldChanged))

		defaultChanged := buildEvolutionEpoch1()
		defaultChanged.Records[1].Fields[1].Default = schema.DefaultLiteral{Kind: schema.DefaultUint, UintValue: 9}
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, defaultChanged), schema.CodeFieldChanged))

		rawChanged := buildEvolutionEpoch1()
		rawChanged.Records[1].Fields[7].RawIEEE754 = true
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, rawChanged), schema.CodeFieldChanged))

		nullableChanged := buildEvolutionEpoch1()
		nullableChanged.Records[1].Fields[10].Nullable = false
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, nullableChanged), schema.CodeFieldChanged))

		reorderedBitmask := buildEvolutionEpoch1()
		reorderedBitmask.Records[1].Fields[8], reorderedBitmask.Records[1].Fields[10] =
			reorderedBitmask.Records[1].Fields[10], reorderedBitmask.Records[1].Fields[8]
		assert.True(t, hasCompatibilityCode(compatibility.Check(oldSchema, reorderedBitmask), schema.CodeFieldChanged))
	})

	t.Run("P089_new_field_added_to_published_epoch", func(t *testing.T) {
		t.Parallel()
		originalVersionZero := buildEvolutionEpoch0()
		invalidVersionZero := buildEvolutionEpoch0()
		invalidVersionZero.Records[1].Fields = append(invalidVersionZero.Records[1].Fields, schema.FieldDeclaration{
			Name:  "sneaky_epoch0",
			Since: 0,
			Type:  scalarType(schema.ScalarU8),
		})
		assert.True(t, hasCompatibilityCode(compatibility.Check(originalVersionZero, invalidVersionZero), schema.CodePublishedEpochAdded))

		originalVersionOne := buildEvolutionEpoch1()
		invalidVersionOne := buildEvolutionEpoch1()
		invalidVersionOne.Records[1].Fields = append(invalidVersionOne.Records[1].Fields, schema.FieldDeclaration{
			Name:  "sneaky_epoch1",
			Since: 1,
			Type:  scalarType(schema.ScalarU64),
		})
		versionOneIssues := compatibility.Check(originalVersionOne, invalidVersionOne)
		assert.True(t, hasCompatibilityCode(versionOneIssues, schema.CodePublishedEpochAdded), "got %v", versionOneIssues)
		assert.True(t, hasCompatibilityCode(versionOneIssues, schema.CodeEpochStrideChanged), "got %v", versionOneIssues)
	})

	t.Run("P090_existing_epoch_stride_changed_or_epoch_removed", func(t *testing.T) {
		t.Parallel()
		originalVersionOne := buildEvolutionEpoch1()

		expanded := buildEvolutionEpoch1()
		expanded.Records[1].Fields = append(expanded.Records[1].Fields, schema.FieldDeclaration{
			Name:  "huge",
			Since: 0,
			Type:  arrayType(16, scalarType(schema.ScalarU64)),
		})
		assert.True(t, hasCompatibilityCode(compatibility.Check(originalVersionOne, expanded), schema.CodeEpochStrideChanged))

		droppedEpoch := buildEvolutionEpoch0()
		assert.True(t, hasCompatibilityCode(compatibility.Check(originalVersionOne, droppedEpoch), schema.CodeEpochStrideChanged))
	})
}

func TestGeneratedFieldNameCollisions(t *testing.T) {
	t.Parallel()
	for _, name := range []string{"display_name", "DisplayNameBytes", "DisplayNamePinned", "__", "_1Field"} {
		candidate := minimalValidSchema()
		candidate.Records[0].Fields = []schema.FieldDeclaration{{Name: "DisplayName", Type: stringType()}, {Name: name, Type: scalarType(schema.ScalarU8)}}
		require.True(t, hasDiagnosticCode(compatibility.Vet(candidate), schema.CodeNameCollision), "%s", name)
	}
	candidate := minimalValidSchema()
	candidate.Records[0].Fields = []schema.FieldDeclaration{{Name: "DisplayName", Type: stringType()}, {Name: "DisplayNameRef", Type: scalarType(schema.ScalarU8)}}
	require.Empty(t, compatibility.Vet(candidate))
}

func TestVectorTargetChanges(t *testing.T) {
	t.Parallel()
	previous := minimalValidSchema()
	previous.Records[0].Fields = []schema.FieldDeclaration{{Name: "Values", Type: sliceType(scalarType(schema.ScalarU32))}}
	current := minimalValidSchema()
	current.Records[0].Fields = []schema.FieldDeclaration{{Name: "Values", Type: sliceType(scalarType(schema.ScalarU32))}}
	require.Empty(t, resolveSchema(t, previous))
	require.Empty(t, resolveSchema(t, current))
	current.Records[0].Fields[0].TargetSectionID++
	require.True(t, hasCompatibilityCode(compatibility.Check(previous, current), schema.CodeFieldChanged))
	current.Records[0].Fields[0].TargetSectionID--
	for index := range current.Sections {
		if current.Sections[index].Kind == schema.SectionKindFixedVector {
			current.Sections[index].Stride++
		}
	}
	require.True(t, hasCompatibilityCode(compatibility.Check(previous, current), schema.CodeFieldChanged))
}

func TestCompatibilityDiagnosticLimit(t *testing.T) {
	t.Parallel()

	previous, current := minimalValidSchema(), minimalValidSchema()
	for index := range 512 {
		previous.Records[0].Fields = append(previous.Records[0].Fields, schema.FieldDeclaration{
			Name: fmt.Sprintf("field%d", index),
			Type: scalarType(schema.ScalarU32),
		})
	}
	require.Empty(t, resolveSchema(t, previous))
	require.Empty(t, resolveSchema(t, current))
	all := compatibility.Check(previous, current)
	require.Len(t, all, schema.DefaultMaxDiagnostics)
	require.Equal(t, "P000", all[len(all)-1].Code)
	current.MaxDiagnostics = 3
	issues, err := compatibility.CheckContext(t.Context(), previous, current)
	require.NoError(t, err)
	require.Len(t, issues, 3)
	require.Equal(t, all[:2], issues[:2])
	require.Equal(t, "P000", issues[2].Code)
	require.Contains(t, issues[2].Message, "limit 3")
	current.MaxDiagnostics = 1
	require.Empty(t, compatibility.Check(current, current))
	current.Package = "another_pwk"
	identical := *current
	identical.Package = "other_pwk"
	issues = compatibility.Check(current, &identical)
	require.Len(t, issues, 1)
	require.Equal(t, schema.CodeIdentityChanged, issues[0].Code)
}

func TestCheckRejectsZeroValuesOtherRevisionsCannotRead(t *testing.T) {
	t.Parallel()
	const declarations = "package sample\n\nschema sample\n\n" +
		"type Closed enum uint8 {\n\tA = 1\n}\n\n" +
		"type WithZero enum uint8 {\n\tNone = 0\n}\n\n" +
		"@open\ntype Open enum uint8 {\n\tA = 1\n}\n\n" +
		"type Inline struct {\n\tValue Closed\n}\n\n" +
		"type Kid record {\n\tX uint32\n}\n\n" +
		"type Choice union {\n\tNumber uint32 = 1\n}\n\n" +
		"@root\ntype Root record {\n\tA uint32\n"
	evolve := func(field, oldType, newType string) []compatibility.CompatibilityError {
		t.Helper()
		published, err := parser.Parse("old.pwk", []byte(declarations+"\t"+field+" "+oldType+"\n}\n"))
		require.NoError(t, err)
		proposed, err := parser.Parse("new.pwk", []byte(declarations+"\t"+field+" "+newType+"\n}\n"))
		require.NoError(t, err)
		return compatibility.Check(published, proposed)
	}
	for _, kind := range []string{"Kid", "Choice", "Closed", "Inline", "[2]Closed"} {
		issues := evolve("F", kind, kind+" @deprecated")
		require.True(t, hasCompatibilityCode(issues, schema.CodeFieldZeroUnreadable), "deprecating %s: %v", kind, issues)
	}
	for _, kind := range []string{"?Kid", "[]Kid", "?Choice", "WithZero", "Open", "string", "[]byte", "map[string]Kid", "[2]uint8"} {
		require.Empty(t, evolve("F", kind, kind+" @deprecated"), "deprecating %s", kind)
	}

	published, err := parser.Parse("old.pwk", []byte(declarations+"}\n"))
	require.NoError(t, err)
	for kind, rejected := range map[string]bool{"Kid": true, "?Kid": false, "[]Kid": false, "Choice": false, "Closed": false} {
		proposed, parseErr := parser.Parse("new.pwk", []byte(declarations+"\tF "+kind+" @since(1)\n}\n"))
		require.NoError(t, parseErr)
		issues := compatibility.Check(published, proposed)
		require.Equal(t, rejected, hasCompatibilityCode(issues, schema.CodeFieldZeroUnreadable), "adding %s: %v", kind, issues)
	}
}

func TestCheckRejectsChangesToTheClaimOrder(t *testing.T) {
	t.Parallel()
	check := func(published, proposed string) []compatibility.CompatibilityError {
		t.Helper()
		previous, err := parser.Parse("old.pwk", []byte("package sample\n\nschema sample\n\n"+published))
		require.NoError(t, err)
		current, err := parser.Parse("new.pwk", []byte("package sample\n\nschema sample\n\n"+proposed))
		require.NoError(t, err)
		return compatibility.Check(previous, current)
	}
	const owners = "@root\ntype Doc record {\n\tXs []X\n\tYs []Y\n}\n\n" +
		"type C record {\n\tV int32\n}\n\n"

	shared := owners + "type X record {\n\tCs []C\n}\n\n"
	issues := check(shared+"type Y record {\n\tCs []C\n}\n", shared+"type Y record {\n\tCs []C\n\tMore []X @since(1)\n}\n")
	require.True(t, hasCompatibilityCode(issues, schema.CodeClaimOrderChanged), "two owners of C swap places: %v", issues)

	apart := owners + "type D record {\n\tV int32\n}\n\ntype X record {\n\tCs []C\n}\n\n"
	require.Empty(t, check(apart+"type Y record {\n\tDs []D\n}\n", apart+"type Y record {\n\tDs []D\n\tMore []X @since(1)\n}\n"),
		"X and Y own no table in common, so their order does not matter")

	const tree = "@tree\ntype Node record {\n\tKids []Node\n}\n\n" +
		"@root\ntype Doc record {\n\tTree ?Node\n}\n\n" +
		"type Holder record {\n\tNode ?Node\n}\n"
	issues = check(tree, strings.Replace(tree, "\tKids []Node\n", "\tKids []Node\n\tHolder ?Holder @since(1)\n", 1))
	require.True(t, hasCompatibilityCode(issues, schema.CodeClaimOrderChanged), "Holder joins the tree: %v", issues)

	const mapTree = "@tree\ntype Node record {\n\tKids map[string]Node\n\tNext ?Node\n}\n\n" +
		"@root\ntype Doc record {\n\tTree ?Node\n}\n"
	require.Empty(t, check(mapTree, strings.Replace(mapTree, "Kids map[string]Node", "Kids map[string]Node @deprecated", 1)),
		"a deprecated field keeps its records in the tree")
}

func TestCheckContextStopsAtEveryCancellationPoint(t *testing.T) {
	t.Parallel()
	cause := errors.New("check abandoned")
	counter := &countingContext{Context: context.Background(), remaining: math.MaxInt}
	_, err := compatibility.CheckContext(counter, buildEvolutionEpoch0(), buildEvolutionEpoch0())
	require.NoError(t, err)
	require.Greater(t, counter.calls, 5)
	for budget := range counter.calls {
		_, err := compatibility.CheckContext(&countingContext{Context: context.Background(), remaining: budget, cause: cause}, buildEvolutionEpoch0(), buildEvolutionEpoch0())
		require.ErrorIs(t, err, cause, "cancelled after %d checks", budget)
	}
}

func resolveSchema(tb testing.TB, definition *schema.Schema) []schema.Diagnostic {
	tb.Helper()
	diagnostics, err := schema.ResolveContext(tb.Context(), definition)
	require.NoError(tb, err)
	return diagnostics
}

func TestCheckContextStopsAfterResolutionFailure(t *testing.T) {
	t.Parallel()
	var declarations strings.Builder
	const levels = 40
	for index := range levels {
		next := fmt.Sprintf("S%d", index+1)
		if index == levels-1 {
			next = "uint32"
		}
		fmt.Fprintf(&declarations, "type S%d struct {\n\tLeft %s\n\tRight %s\n}\n\n", index, next, next)
	}
	source := func(attribute string) string {
		return "package sample\n\nschema sample\n\n" + declarations.String() + "@root\ntype Root record {\n\tF S0" + attribute + "\n}\n"
	}
	published, err := parser.Parse("old.pwk", []byte(source("")))
	require.NoError(t, err)
	proposed, err := parser.Parse("new.pwk", []byte(source(" @deprecated")))
	require.NoError(t, err)

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()
	issues, err := compatibility.CheckContext(ctx, published, proposed)
	require.NoError(t, err, "an exponential layout must be rejected before any comparison")
	require.Len(t, issues, 2)
	for _, issue := range issues {
		require.Equal(t, schema.CodeLimit, issue.Code)
		require.Contains(t, issue.Message, "unresolved wire layout")
	}

	evolved := buildEvolutionEpoch0()
	evolved.Structs = nil
	issues = compatibility.Check(buildEvolutionEpoch0(), evolved)
	require.Len(t, issues, 1, "a struct the proposed schema still references must not cascade: %v", issues)
	require.Equal(t, evolved.Name, issues[0].Subject)
	require.Contains(t, issues[0].Message, "unresolved wire layout")
}

func parseAndVetSource(t *testing.T, source string) *schema.Schema {
	t.Helper()
	definition, err := parser.Parse("inline.pwk", []byte(source))
	require.NoError(t, err)
	require.Empty(t, compatibility.Vet(definition))
	return definition
}

func TestCheckRejectsChangedStructSortedBy(t *testing.T) {
	t.Parallel()
	const template = `package posting_pwk

schema posting

@sorted_by(%s)
type Posting struct {
	DocID uint32
	Freq  uint16
	Flags uint16
}

@root
type Index record {
	Term     string
	Postings []Posting
}
`
	published := parseAndVetSource(t, fmt.Sprintf(template, "DocID"))
	proposed := parseAndVetSource(t, fmt.Sprintf(template, "Freq"))
	issues := compatibility.Check(published, proposed)
	require.True(t, hasCompatibilityCode(issues, schema.CodeStructChanged), "issues: %v", issues)
}

func TestCheckAllowsValueFieldInLaterEpoch(t *testing.T) {
	t.Parallel()
	published := parseAndVetSource(t, `package evolve_pwk

schema evolve

@root
type Event record {
	ID uint64
}
`)
	proposed := parseAndVetSource(t, `package evolve_pwk

schema evolve

@root
type Event record {
	ID   uint64
	Meta value @since(1)
}
`)
	assert.Equal(t, published.CompatibilityID, proposed.CompatibilityID)
	assert.Empty(t, compatibility.Check(published, proposed))
}
