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

package codegen

import (
	"fmt"
	"go/ast"
	"math"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

const (
	jsonPayloadSchema = `package payload_pwk

schema payload

type Colour enum uint8 {
	RED  = 0
	BLUE = 1
}

type Leaf record {
	Name string
}

type Choice union {
	Shade Colour = 1
	Child Leaf   = 2
}

@root
type Holder record {
	ID     uint64
	Choice Choice
	Extra  uint32 @since(1)
}
`
)

func TestJSONIndex(t *testing.T) {
	t.Parallel()
	index, err := jsonIndex(math.MaxUint16, "types")
	require.NoError(t, err)
	assert.Equal(t, uint16(math.MaxUint16), index)

	_, err = jsonIndex(math.MaxUint16+1, "types")
	require.ErrorIs(t, err, errJSONSchemaTooLarge)
}

func TestJSONCycle(t *testing.T) {
	t.Parallel()
	for _, component := range []int{-1, 0, math.MaxInt16} {
		cycle, err := jsonCycle(component)
		require.NoError(t, err)
		assert.Equal(t, int16(component), cycle)
	}
	for _, component := range []int{-2, math.MaxInt16 + 1} {
		_, err := jsonCycle(component)
		require.ErrorIs(t, err, errJSONSchemaTooLarge, "component %d", component)
	}
}

func TestBuildJSONSchemaRejectsTooManyNestedTypes(t *testing.T) {
	t.Parallel()
	element := "uint8"
	for range schema.MaximumArrayNesting {
		element = "[1]" + element
	}
	var source strings.Builder
	source.WriteString("package nested_pwk\n\nschema nested\n\n")
	const fieldsPerRecord = 200
	const recordCount = 21
	for recordIndex := range recordCount {
		if recordIndex == 0 {
			source.WriteString("@root\n")
		}
		fmt.Fprintf(&source, "type R%d record {\n", recordIndex)
		for fieldIndex := range fieldsPerRecord {
			fmt.Fprintf(&source, "\tF%d %s\n", fieldIndex, element)
		}
		source.WriteString("}\n\n")
	}
	definition := parseAndVetInline(t, source.String())

	_, _, err := BuildJSONSchema(definition, "")
	require.ErrorIs(t, err, errJSONSchemaTooLarge)
}

func TestBuildJSONSchemaReportsMissingUnionPayloads(t *testing.T) {
	t.Parallel()
	for _, variantName := range []string{"Shade", "Child"} {
		definition := parseAndVetInline(t, jsonPayloadSchema)
		_, _, err := BuildJSONSchema(definition, "")
		require.NoError(t, err)

		union, ok := definition.UnionByName("Choice")
		require.True(t, ok)
		for index := range union.Variants {
			if union.Variants[index].Name == variantName {
				union.Variants[index].Payload = &schema.TypeExpression{Kind: schema.TypeNamed, Name: "Missing"}
			}
		}
		_, _, err = BuildJSONSchema(definition, "")
		require.ErrorIs(t, err, errUnresolvedSchema, "variant %s", variantName)
	}
}

func TestBuildJSONSchemaRejectsFieldEpochOutsideRecord(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, jsonPayloadSchema)
	holder, ok := definition.RecordByName("Holder")
	require.True(t, ok)
	for index := range holder.Fields {
		if holder.Fields[index].Name == "Extra" {
			holder.Fields[index].Since = uint32(len(holder.Epochs))
		}
	}
	_, _, err := BuildJSONSchema(definition, "")
	require.ErrorIs(t, err, errUnresolvedSchema)
}

func TestBuildTypeSpecRejectsInlineCollections(t *testing.T) {
	t.Parallel()
	builder, err := newRuntimeJSONBuilder(parseAndVetInline(t, jsonPayloadSchema), "")
	require.NoError(t, err)
	element := schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU8}
	for _, kind := range []schema.TypeKind{schema.TypeSlice, schema.TypeMap} {
		_, err := builder.buildTypeSpec(&schema.TypeExpression{Kind: kind, Element: &element, Key: &element, Value: &element}, 0, "")
		require.ErrorIs(t, err, errJSONUnsupportedType)
	}
	_, err = builder.buildTypeSpec(nil, 0, "")
	require.ErrorIs(t, err, errUnresolvedSchema)
}

func TestSchemaInlineWireSizeRejectsOverflow(t *testing.T) {
	t.Parallel()
	element := schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU64}
	_, err := schemaInlineWireSize(&schema.Schema{}, &schema.TypeExpression{Kind: schema.TypeArray, ArrayLength: math.MaxUint32, Element: &element})
	require.ErrorIs(t, err, errJSONSchemaTooLarge)

	size, err := schemaInlineWireSize(&schema.Schema{}, &schema.TypeExpression{Kind: schema.TypeArray, ArrayLength: 4, Element: &element})
	require.NoError(t, err)
	assert.Equal(t, uint32(32), size)
}

func TestJSONKindExprNamesEveryKind(t *testing.T) {
	t.Parallel()
	seen := make(map[string]bool)
	for kind := wire.JSONKindUnit; kind <= wire.JSONKindValue; kind++ {
		expression, ok := jsonKindExpr(kind).(*ast.SelectorExpr)
		require.True(t, ok)
		require.True(t, strings.HasPrefix(expression.Sel.Name, "JSONKind"))
		require.False(t, seen[expression.Sel.Name], "kind %d repeats %s", kind, expression.Sel.Name)
		seen[expression.Sel.Name] = true
	}
	fallback, ok := jsonKindExpr(wire.JSONKindValue + 1).(*ast.SelectorExpr)
	require.True(t, ok)
	assert.Equal(t, "JSONKindUnit", fallback.Sel.Name)
}

func TestEmitSingleSchemaJSONFileReportsSchemaErrors(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, jsonPayloadSchema)
	root, ok := definition.RootRecord()
	require.True(t, ok)
	generator := newEmitter(definition, root, definition.Package, defaultSingleScope())
	definition.Resolved = false

	source, err := emitSingleSchemaJSONFile(generator)
	require.ErrorIs(t, err, errUnresolvedSchema)
	assert.Nil(t, source)
}
