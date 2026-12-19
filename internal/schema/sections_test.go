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
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func TestMapAndFixedVectorDesugaringAndSectionOrdering(t *testing.T) {
	t.Parallel()

	definition := &schema.Schema{
		Name:    "desugar_test",
		Package: "desugar_pwk",
		Enums: []schema.EnumDeclaration{
			{
				Name:       "TagKind",
				Underlying: schema.ScalarU16,
				Values:     []schema.EnumValue{{Name: "A", Value: 0}},
			},
		},
		Structs: []schema.StructDeclaration{
			{
				Name: "Pair",
				Fields: []schema.StructField{
					{Name: "x", Type: scalarType(schema.ScalarU32)},
					{Name: "y", Type: scalarType(schema.ScalarU32)},
				},
			},
		},
		Records: []schema.RecordDeclaration{
			{
				Name:          "SharedTarget",
				Graph:         schema.GraphShared,
				HasExplicitID: true,
				ExplicitID:    10,
				Fields:        []schema.FieldDeclaration{{Name: "id", Type: scalarType(schema.ScalarU32)}},
			},
			{
				Name:  "DagNode",
				Graph: schema.GraphDAG,
				Fields: []schema.FieldDeclaration{
					{Name: "children", Type: sliceType(namedType("DagNode"))},
				},
			},
			{
				Name:   "Root",
				IsRoot: true,
				Fields: []schema.FieldDeclaration{
					{Name: "entrypoints", Type: mapType(stringType(), scalarType(schema.ScalarU32))},
					{Name: "shared_refs", Type: sliceType(namedType("SharedTarget"))},
					{Name: "dag_refs", Type: sliceType(namedType("DagNode"))},
					{Name: "floats", Type: sliceType(scalarType(schema.ScalarF64)), RawIEEE754: true},
					{Name: "tags", Type: sliceType(namedType("TagKind"))},
					{Name: "pairs", Type: sliceType(namedType("Pair"))},
					{Name: "names", Type: sliceType(stringType())},
					{Name: "blobs", Type: sliceType(bytesType())},
				},
			},
		},
	}

	diagnostics := resolveSchema(t, definition)
	require.Empty(t, diagnostics)

	firstFingerprint := definition.Fingerprint
	firstCompatibilityID := definition.CompatibilityID
	firstSectionCount := len(definition.Sections)
	require.Empty(t, resolveSchema(t, definition))
	assert.Equal(t, firstFingerprint, definition.Fingerprint)
	assert.Equal(t, firstCompatibilityID, definition.CompatibilityID)
	assert.Equal(t, firstSectionCount, len(definition.Sections))

	assert.True(t, definition.UsesStrings)
	assert.True(t, definition.UsesBlobs)
	stringSection, ok := definition.SectionByID(schema.SectionIDStringSlab)
	require.True(t, ok)
	assert.Equal(t, schema.SectionKindStringSlab, stringSection.Kind)
	blobSection, ok := definition.SectionByID(schema.SectionIDBlobSlab)
	require.True(t, ok)
	assert.Equal(t, schema.SectionKindBlobSlab, blobSection.Kind)

	sharedRecord, ok := definition.RecordByName("SharedTarget")
	require.True(t, ok)
	assert.Equal(t, uint16(10), sharedRecord.SectionID)

	mapRecord, ok := definition.RecordByName("_Map_Root_entrypoints")
	require.True(t, ok)
	assert.True(t, mapRecord.Synthetic)
	assert.Equal(t, schema.GraphOwned, mapRecord.Graph)
	assert.Equal(t, "key", mapRecord.SortedBy)
	assert.Equal(t, 0, mapRecord.SortedByFieldIndex)
	require.Len(t, mapRecord.Fields, 2)
	assert.Equal(t, "key", mapRecord.Fields[0].Name)
	assert.Equal(t, "value", mapRecord.Fields[1].Name)

	rootRecord, ok := definition.RootRecord()
	require.True(t, ok)
	assert.Equal(t, rootRecord.SectionID, definition.RootSectionID)
	assert.Equal(t, mapRecord.SectionID, rootRecord.Fields[0].TargetSectionID)

	sharedVectorSection, ok := definition.SectionByID(rootRecord.Fields[1].TargetSectionID)
	require.True(t, ok)
	assert.Equal(t, schema.SectionKindFixedVector, sharedVectorSection.Kind)
	assert.True(t, sharedVectorSection.IsReferenceVector)
	assert.Equal(t, uint32(4), sharedVectorSection.Stride)
	assert.Equal(t, uint16(10), sharedVectorSection.ReferenceTargetSectionID)

	graphRecord, ok := definition.RecordByName("DagNode")
	require.True(t, ok)
	graphVectorSection, ok := definition.SectionByID(rootRecord.Fields[2].TargetSectionID)
	require.True(t, ok)
	assert.Equal(t, schema.SectionKindFixedVector, graphVectorSection.Kind)
	assert.True(t, graphVectorSection.IsReferenceVector)
	assert.Equal(t, uint32(4), graphVectorSection.Stride)
	assert.Equal(t, graphRecord.SectionID, graphVectorSection.ReferenceTargetSectionID)

	floatVectorSection, ok := definition.SectionByID(rootRecord.Fields[3].TargetSectionID)
	require.True(t, ok)
	assert.Equal(t, uint32(8), floatVectorSection.Stride)
	assert.True(t, floatVectorSection.ElementRawIEEE754)
	assert.False(t, floatVectorSection.IsReferenceVector)

	for index := range definition.Sections {
		assert.Equal(t, uint16(index), definition.Sections[index].Slot)
		bySectionID, found := definition.SectionByID(definition.Sections[index].SectionID)
		require.True(t, found)
		assert.Same(t, &definition.Sections[index], bySectionID)
		if index > 0 {
			assert.Less(t, definition.Sections[index-1].SectionID, definition.Sections[index].SectionID)
		}
	}
}

func TestSyntheticMapNameCollisionNamesBothFields(t *testing.T) {
	t.Parallel()
	stringMap := mapType(stringType(), scalarType(schema.ScalarU8))
	definition := &schema.Schema{Records: []schema.RecordDeclaration{
		{Name: "A_b", IsRoot: true, Fields: []schema.FieldDeclaration{{Name: "c", Type: stringMap}, {Name: "Other", Type: namedType("A")}}},
		{Name: "A", Fields: []schema.FieldDeclaration{{Name: "b_c", Type: stringMap}}},
	}}
	diagnostics := resolveSchema(t, definition)
	require.Len(t, diagnostics, 1)
	require.Equal(t, schema.CodeReservedPrefix, diagnostics[0].Code)
	require.Equal(t, `map fields A_b.c and A.b_c both need synthetic record "_Map_A_b_c"; rename one of them`, diagnostics[0].Message)

	declared := &schema.Schema{Records: []schema.RecordDeclaration{
		{Name: "A", IsRoot: true, Fields: []schema.FieldDeclaration{{Name: "b", Type: stringMap}}},
		{Name: "_Map_A_b"},
	}}
	diagnostics = resolveSchema(t, declared)
	require.NotEmpty(t, diagnostics)
	require.Equal(t, `synthetic record "_Map_A_b" for map field A.b collides with an existing declaration`, diagnostics[0].Message)
}

func TestValueSectionsFollowTheEarliestValueEpoch(t *testing.T) {
	t.Parallel()
	valueType := schema.TypeExpression{Kind: schema.TypeValue}
	definition := &schema.Schema{
		Name:    "value_test",
		Package: "value_pwk",
		Structs: []schema.StructDeclaration{{
			Name:     "Pair",
			SortedBy: "B",
			Fields: []schema.StructField{
				{Name: "A", Type: scalarType(schema.ScalarU32)},
				{Name: "B", Type: scalarType(schema.ScalarU32)},
			},
		}},
		Unions: []schema.UnionDeclaration{{
			Name:     "Choice",
			Variants: []schema.UnionVariant{{Name: "Dynamic", Tag: 1, Payload: &valueType}},
		}},
		Records: []schema.RecordDeclaration{{
			Name:   "Root",
			IsRoot: true,
			Fields: []schema.FieldDeclaration{
				{Name: "id", Type: scalarType(schema.ScalarU32)},
				{Name: "pairs", Type: schema.TypeExpression{Kind: schema.TypeSlice, Element: &schema.TypeExpression{Kind: schema.TypeNamed, Name: "Pair"}}},
				{Name: "pick", Type: schema.TypeExpression{Kind: schema.TypeNamed, Name: "Choice"}, Since: 1},
				{Name: "data", Type: valueType, Since: 2},
			},
		}},
		RootRecordIndex: -1,
	}

	require.Empty(t, resolveSchema(t, definition))
	assert.True(t, definition.UsesValue)
	assert.True(t, definition.UsesStrings)
	assert.True(t, definition.UsesBlobs)
	assert.Equal(t, uint32(1), definition.ValueIntroducedEpoch)
	assert.Equal(t, 1, definition.Structs[0].SortedByFieldIndex)

	nodes, ok := definition.SectionByID(definition.ValueNodeSectionID)
	require.True(t, ok)
	assert.Equal(t, "_Value", nodes.Name)
	assert.Equal(t, schema.ValueNodeStride, nodes.Stride)
	assert.Equal(t, uint32(1), nodes.IntroducedEpoch)
	assert.Equal(t, definition.ValueNodeSlot, nodes.Slot)

	entries, ok := definition.SectionByID(definition.ValueMapSectionID)
	require.True(t, ok)
	assert.Equal(t, "_ValueMapEntry", entries.Name)
	assert.Equal(t, schema.ValueMapEntryStride, entries.Stride)
	assert.Equal(t, definition.ValueMapSlot, entries.Slot)
}
