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
	"slices"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func requireRecord(t *testing.T, definition *schema.Schema, name string) *schema.RecordDeclaration {
	t.Helper()
	record, ok := definition.RecordByName(name)
	require.True(t, ok, "unknown record %q", name)
	return record
}

func sectionPosition(t *testing.T, order []uint16, sectionID uint16) int {
	t.Helper()
	position := slices.Index(order, sectionID)
	require.GreaterOrEqual(t, position, 0, "section %d is missing from the verification order", sectionID)
	return position
}

func TestDirectTreeTemplateNodeAndCompiledFunction(t *testing.T) {
	t.Parallel()

	definition := &schema.Schema{
		Name:    "direct_trees",
		Package: "trees_pwk",
		Records: []schema.RecordDeclaration{
			{
				Name:   "TemplateNode",
				IsRoot: true,
				Graph:  schema.GraphTree,
				Fields: []schema.FieldDeclaration{
					{Name: "tag", Type: stringType()},
					{Name: "children", Type: sliceType(namedType("TemplateNode"))},
					{Name: "fn", Type: optionalNamedType("CompiledFunction")},
				},
			},
			{
				Name:  "CompiledFunction",
				Graph: schema.GraphTree,
				Fields: []schema.FieldDeclaration{
					{Name: "name", Type: stringType()},
					{Name: "body", Type: sliceType(scalarType(schema.ScalarU32))},
					{Name: "functions", Type: sliceType(namedType("CompiledFunction"))},
					{Name: "variable_init_function", Type: optionalNamedType("CompiledFunction")},
				},
			},
		},
	}

	diagnostics := resolveSchema(t, definition)
	require.Empty(t, diagnostics)

	templateNode := requireRecord(t, definition, "TemplateNode")
	compiledFunction := requireRecord(t, definition, "CompiledFunction")
	assert.True(t, templateNode.InCyclicSCC)
	assert.True(t, templateNode.IsSCCAnchor)
	assert.False(t, templateNode.IsSCCIntermediate)
	assert.True(t, compiledFunction.InCyclicSCC)
	assert.True(t, compiledFunction.IsSCCAnchor)
	assert.False(t, compiledFunction.IsSCCIntermediate)

	bodyVectorID := compiledFunction.Fields[1].TargetSectionID
	assert.Less(t, sectionPosition(t, definition.TopologicalVerifyOrder, templateNode.SectionID), sectionPosition(t, definition.TopologicalVerifyOrder, compiledFunction.SectionID))
	assert.Less(t, sectionPosition(t, definition.TopologicalVerifyOrder, compiledFunction.SectionID), sectionPosition(t, definition.TopologicalVerifyOrder, bodyVectorID))
}

func TestMutualTreeExpressionNodeAndBinaryExpression(t *testing.T) {
	t.Parallel()

	binaryReference := namedType("BinaryExpr")
	objectReference := namedType("ObjectLiteral")
	definition := &schema.Schema{
		Name:    "mutual_tree",
		Package: "expr_pwk",
		Unions: []schema.UnionDeclaration{
			{
				Name: "ExpressionPayload",
				Variants: []schema.UnionVariant{
					{Name: "NilLiteral", Tag: 1},
					{Name: "Binary", Tag: 2, Payload: &binaryReference},
					{Name: "Object", Tag: 3, Payload: &objectReference},
				},
			},
		},
		Records: []schema.RecordDeclaration{
			{
				Name: "BinaryExpr",
				Fields: []schema.FieldDeclaration{
					{Name: "left", Type: namedType("ExpressionNode")},
					{Name: "right", Type: namedType("ExpressionNode")},
				},
			},
			{
				Name: "ObjectPair",
				Fields: []schema.FieldDeclaration{
					{Name: "key", Type: stringType()},
					{Name: "value", Type: namedType("ExpressionNode")},
				},
			},
			{
				Name: "ObjectLiteral",
				Fields: []schema.FieldDeclaration{
					{Name: "pairs", Type: sliceType(namedType("ObjectPair"))},
				},
			},
			{
				Name:   "ExpressionNode",
				IsRoot: true,
				Graph:  schema.GraphTree,
				Fields: []schema.FieldDeclaration{
					{Name: "payload", Type: namedType("ExpressionPayload")},
				},
			},
		},
	}

	diagnostics := resolveSchema(t, definition)
	require.Empty(t, diagnostics)

	expression := requireRecord(t, definition, "ExpressionNode")
	binaryExpression := requireRecord(t, definition, "BinaryExpr")
	objectLiteral := requireRecord(t, definition, "ObjectLiteral")
	pair := requireRecord(t, definition, "ObjectPair")

	assert.Equal(t, expression.SCCIndex, binaryExpression.SCCIndex)
	assert.Equal(t, expression.SCCIndex, objectLiteral.SCCIndex)
	assert.Equal(t, expression.SCCIndex, pair.SCCIndex)
	assert.True(t, expression.IsSCCAnchor)
	assert.True(t, binaryExpression.IsSCCIntermediate)
	assert.True(t, objectLiteral.IsSCCIntermediate)
	assert.True(t, pair.IsSCCIntermediate)

	component := definition.SCCs[expression.SCCIndex]
	assert.True(t, component.IsCyclic)
	assert.Equal(t, schema.GraphTree, component.AnchorGraph)
	assert.Len(t, component.Members, 4)
	assert.Len(t, component.Intermediates, 3)

	anchorPosition := sectionPosition(t, definition.TopologicalVerifyOrder, expression.SectionID)
	assert.Less(t, anchorPosition, sectionPosition(t, definition.TopologicalVerifyOrder, binaryExpression.SectionID))
	assert.Less(t, anchorPosition, sectionPosition(t, definition.TopologicalVerifyOrder, objectLiteral.SectionID))
	assert.Less(t, anchorPosition, sectionPosition(t, definition.TopologicalVerifyOrder, pair.SectionID))
}

func TestForbiddenSharedInTreeCycleProducesP040(t *testing.T) {
	t.Parallel()

	buildSchema := func(expressionGraph schema.GraphKind) *schema.Schema {
		return &schema.Schema{
			Name:    "template_ast",
			Package: "ast_pwk",
			Records: []schema.RecordDeclaration{
				{
					Name:   "TemplateNode",
					IsRoot: true,
					Graph:  schema.GraphTree,
					Fields: []schema.FieldDeclaration{
						{Name: "children", Type: sliceType(namedType("TemplateNode"))},
						{Name: "expr", Type: optionalNamedType("ExpressionNode")},
						{Name: "go_annotation", Type: optionalNamedType("GoGeneratorAnnotation")},
					},
				},
				{
					Name:  "ExpressionNode",
					Graph: expressionGraph,
					Fields: []schema.FieldDeclaration{
						{Name: "annotation", Type: optionalNamedType("GoGeneratorAnnotation")},
					},
				},
				{
					Name:  "GoGeneratorAnnotation",
					Graph: schema.GraphShared,
					Fields: []schema.FieldDeclaration{
						{Name: "effective_key_expr", Type: optionalNamedType("ExpressionNode")},
					},
				},
			},
		}
	}

	bad := buildSchema(schema.GraphTree)
	invalidDiagnostics := resolveSchema(t, bad)
	assert.True(t, hasDiagnosticCode(invalidDiagnostics, "P040"), "expected P040 for @shared in @tree cycle, got %v", invalidDiagnostics)

	good := buildSchema(schema.GraphDAG)
	validDiagnostics := resolveSchema(t, good)
	require.Empty(t, validDiagnostics)

	templateNode := requireRecord(t, good, "TemplateNode")
	expression := requireRecord(t, good, "ExpressionNode")
	annotation := requireRecord(t, good, "GoGeneratorAnnotation")

	assert.Equal(t, expression.SCCIndex, annotation.SCCIndex)
	assert.True(t, expression.IsSCCAnchor)
	assert.True(t, annotation.IsSCCIntermediate)
	assert.Less(t, sectionPosition(t, good.TopologicalVerifyOrder, templateNode.SectionID), sectionPosition(t, good.TopologicalVerifyOrder, expression.SectionID))
	assert.Less(t, sectionPosition(t, good.TopologicalVerifyOrder, expression.SectionID), sectionPosition(t, good.TopologicalVerifyOrder, annotation.SectionID))
}

func TestMutualDAGTypeDescriptorAndTypeDescField(t *testing.T) {
	t.Parallel()

	definition := &schema.Schema{
		Name:    "bytecode_dag",
		Package: "dag_pwk",
		Records: []schema.RecordDeclaration{
			{
				Name:   "CompiledFileSet",
				IsRoot: true,
				Fields: []schema.FieldDeclaration{
					{Name: "entrypoints", Type: mapType(stringType(), scalarType(schema.ScalarU32))},
					{Name: "type_descriptors", Type: sliceType(namedType("TypeDescriptor"))},
				},
			},
			{
				Name:  "TypeDescriptor",
				Graph: schema.GraphDAG,
				Fields: []schema.FieldDeclaration{
					{Name: "fields", Type: sliceType(namedType("TypeDescField"))},
					{Name: "params", Type: sliceType(namedType("TypeDescriptor"))},
				},
			},
			{
				Name: "TypeDescField",
				Fields: []schema.FieldDeclaration{
					{Name: "name", Type: stringType()},
					{Name: "type_descriptor", Type: namedType("TypeDescriptor")},
				},
			},
		},
	}

	diagnostics := resolveSchema(t, definition)
	require.Empty(t, diagnostics)

	root := requireRecord(t, definition, "CompiledFileSet")
	descriptor := requireRecord(t, definition, "TypeDescriptor")
	descriptorField := requireRecord(t, definition, "TypeDescField")
	mapRecord := requireRecord(t, definition, "_Map_CompiledFileSet_entrypoints")

	assert.Equal(t, descriptor.SCCIndex, descriptorField.SCCIndex)
	assert.True(t, descriptor.IsSCCAnchor)
	assert.True(t, descriptorField.IsSCCIntermediate)

	rootVectorID := root.Fields[1].TargetSectionID
	parameterVectorID := descriptor.Fields[1].TargetSectionID

	assert.Equal(t, root.SectionID, definition.TopologicalVerifyOrder[0])
	assert.Equal(t, rootVectorID, definition.TopologicalVerifyOrder[1])
	assert.Less(t, sectionPosition(t, definition.TopologicalVerifyOrder, root.SectionID), sectionPosition(t, definition.TopologicalVerifyOrder, mapRecord.SectionID))
	assert.Less(t, sectionPosition(t, definition.TopologicalVerifyOrder, rootVectorID), sectionPosition(t, definition.TopologicalVerifyOrder, descriptor.SectionID))
	assert.Less(t, sectionPosition(t, definition.TopologicalVerifyOrder, descriptor.SectionID), sectionPosition(t, definition.TopologicalVerifyOrder, parameterVectorID))
	assert.Less(t, sectionPosition(t, definition.TopologicalVerifyOrder, parameterVectorID), sectionPosition(t, definition.TopologicalVerifyOrder, descriptorField.SectionID))

	expectedCount := 0
	for _, section := range definition.Sections {
		if section.Kind == schema.SectionKindRecordTable || section.Kind == schema.SectionKindFixedVector {
			expectedCount++
		}
	}
	assert.Len(t, definition.TopologicalVerifyOrder, expectedCount)
}

func TestSCCIntermediatesListOwnersFirst(t *testing.T) {
	t.Parallel()

	definition := &schema.Schema{
		Name:    "owners_first",
		Package: "owners_pwk",
		Records: []schema.RecordDeclaration{
			{
				Name:   "Doc",
				IsRoot: true,
				Fields: []schema.FieldDeclaration{{Name: "top", Type: optionalNamedType("Node")}},
			},
			{
				Name:  "Node",
				Graph: schema.GraphDAG,
				Fields: []schema.FieldDeclaration{
					{Name: "a", Type: optionalNamedType("One")},
					{Name: "b", Type: optionalNamedType("Two")},
					{Name: "s", Type: optionalNamedType("Shared")},
				},
			},
			{
				Name:   "One",
				Fields: []schema.FieldDeclaration{{Name: "back", Type: optionalNamedType("Node")}},
			},
			{
				Name: "Two",
				Fields: []schema.FieldDeclaration{
					{Name: "one", Type: optionalNamedType("One")},
					{Name: "back", Type: optionalNamedType("Node")},
				},
			},
			{
				Name:   "Shared",
				Graph:  schema.GraphShared,
				Fields: []schema.FieldDeclaration{{Name: "back", Type: optionalNamedType("Node")}},
			},
		},
	}

	require.Empty(t, resolveSchema(t, definition))

	one := requireRecord(t, definition, "One")
	two := requireRecord(t, definition, "Two")
	shared := requireRecord(t, definition, "Shared")
	order := definition.TopologicalVerifyOrder
	assert.Less(t, sectionPosition(t, order, two.SectionID), sectionPosition(t, order, one.SectionID), "Two owns One, so it is verified first")
	assert.Less(t, sectionPosition(t, order, two.SectionID), sectionPosition(t, order, shared.SectionID), "a @shared vertex keeps its breadth-first place")
}

func TestSCCErrorRulesP041P042P043P045(t *testing.T) {
	t.Parallel()

	t.Run("P041_unannotated_cycle", func(t *testing.T) {
		t.Parallel()
		definition := &schema.Schema{
			Name:    "unannotated",
			Package: "u_pwk",
			Records: []schema.RecordDeclaration{
				{
					Name:   "A",
					IsRoot: true,
					Fields: []schema.FieldDeclaration{{Name: "b", Type: namedType("B")}},
				},
				{
					Name:   "B",
					Fields: []schema.FieldDeclaration{{Name: "a", Type: namedType("A")}},
				},
			},
		}
		diagnostics := resolveSchema(t, definition)
		assert.True(t, hasDiagnosticCode(diagnostics, "P041"), "expected P041, got %v", diagnostics)
	})

	t.Run("P042_multiple_anchors", func(t *testing.T) {
		t.Parallel()
		definition := &schema.Schema{
			Name:    "multi_anchor",
			Package: "m_pwk",
			Records: []schema.RecordDeclaration{
				{
					Name:   "A",
					IsRoot: true,
					Graph:  schema.GraphTree,
					Fields: []schema.FieldDeclaration{{Name: "b", Type: namedType("B")}},
				},
				{
					Name:   "B",
					Graph:  schema.GraphDAG,
					Fields: []schema.FieldDeclaration{{Name: "a", Type: namedType("A")}},
				},
			},
		}
		diagnostics := resolveSchema(t, definition)
		assert.True(t, hasDiagnosticCode(diagnostics, "P042"), "expected P042, got %v", diagnostics)
	})

	t.Run("P043_external_bypass_into_owned_intermediate", func(t *testing.T) {
		t.Parallel()
		definition := &schema.Schema{
			Name:    "bypass",
			Package: "b_pwk",
			Records: []schema.RecordDeclaration{
				{
					Name:   "Root",
					IsRoot: true,
					Fields: []schema.FieldDeclaration{
						{Name: "anchor", Type: namedType("Node")},
						{Name: "illegal_bypass", Type: namedType("Edge")},
					},
				},
				{
					Name:  "Node",
					Graph: schema.GraphDAG,
					Fields: []schema.FieldDeclaration{
						{Name: "edges", Type: sliceType(namedType("Edge"))},
					},
				},
				{
					Name: "Edge",
					Fields: []schema.FieldDeclaration{
						{Name: "target", Type: namedType("Node")},
					},
				},
			},
		}
		diagnostics := resolveSchema(t, definition)
		assert.True(t, hasDiagnosticCode(diagnostics, "P043"), "expected P043, got %v", diagnostics)
	})

	t.Run("P045_non_recursive_tree_or_dag", func(t *testing.T) {
		t.Parallel()
		definition := &schema.Schema{
			Name:    "non_recursive",
			Package: "nr_pwk",
			Records: []schema.RecordDeclaration{
				{
					Name:   "Flat",
					IsRoot: true,
					Graph:  schema.GraphTree,
					Fields: []schema.FieldDeclaration{{Name: "id", Type: scalarType(schema.ScalarU32)}},
				},
			},
		}
		diagnostics := resolveSchema(t, definition)
		assert.True(t, hasDiagnosticCode(diagnostics, "P045"), "expected P045, got %v", diagnostics)
	})
}

func TestExternalReferencesRespectDiagnosticLimit(t *testing.T) {
	const count = 128
	definition := &schema.Schema{
		Records: []schema.RecordDeclaration{
			{Name: "Root", IsRoot: true},
			{Name: "Anchor", Graph: schema.GraphDAG},
		},
	}
	for index := range count {
		name := fmt.Sprintf("Child%d", index)
		field := schema.FieldDeclaration{Name: name, Type: namedType(name)}
		for _, owner := range []int{0, 1} {
			record := &definition.Records[owner]
			record.Fields = append(record.Fields, field)
		}
		definition.Records = append(definition.Records, schema.RecordDeclaration{
			Name: name, Fields: []schema.FieldDeclaration{{Name: "Parent", Type: namedType("Anchor")}},
		})
	}
	definition.MaxDiagnostics = count
	all := testing.AllocsPerRun(3, func() { resolveSchema(t, definition) })
	require.Len(t, definition.ResolutionDiagnostics, count)
	first := definition.ResolutionDiagnostics[0]
	require.Equal(t, "P043", first.Code)
	definition.MaxDiagnostics = 2
	limited := testing.AllocsPerRun(3, func() { resolveSchema(t, definition) })
	require.Len(t, definition.ResolutionDiagnostics, 2)
	require.Equal(t, first, definition.ResolutionDiagnostics[0])
	require.Equal(t, "P000", definition.ResolutionDiagnostics[1].Code)
	require.Less(t, limited, all)
}

func TestDeprecatedFieldsKeepTheirRecordsInTheirGroup(t *testing.T) {
	t.Parallel()

	definition := &schema.Schema{
		Name:    "deprecated_tree",
		Package: "deprecated_pwk",
		Records: []schema.RecordDeclaration{
			{
				Name:   "Doc",
				IsRoot: true,
				Fields: []schema.FieldDeclaration{{Name: "top", Type: optionalNamedType("Node")}},
			},
			{
				Name:  "Node",
				Graph: schema.GraphTree,
				Fields: []schema.FieldDeclaration{
					{Name: "entry", Type: optionalNamedType("Entry"), Deprecated: true},
				},
			},
			{
				Name:   "Entry",
				Fields: []schema.FieldDeclaration{{Name: "back", Type: optionalNamedType("Node")}},
			},
		},
	}

	require.Empty(t, resolveSchema(t, definition))

	node := requireRecord(t, definition, "Node")
	entry := requireRecord(t, definition, "Entry")
	assert.True(t, node.InCyclicSCC, "the deprecated field still closes the cycle")
	assert.True(t, entry.IsSCCIntermediate, "the record stays in the group a published revision gave it")
	assert.Equal(t, node.SCCIndex, entry.SCCIndex)
}
