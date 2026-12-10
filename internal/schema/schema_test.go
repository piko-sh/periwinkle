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
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func TestLimitDiagnosticsClearsDiscardedFindings(t *testing.T) {
	t.Parallel()
	findings := []schema.Diagnostic{{Message: "first"}, {Message: "second"}, {Message: "third"}}
	retained := schema.LimitDiagnostics(findings, 2)
	require.Len(t, retained, 2)
	require.Equal(t, "first", retained[0].Message)
	require.Equal(t, "P000", retained[1].Code)
	require.Zero(t, findings[2])
}

func TestRootRecordWithoutIndex(t *testing.T) {
	t.Parallel()
	definition := &schema.Schema{Records: []schema.RecordDeclaration{{Name: "Helper"}, {Name: "Root", IsRoot: true}}}
	record, found := definition.RootRecord()
	require.True(t, found)
	require.Same(t, &definition.Records[1], record)
	definition.Records[1].IsRoot = false
	record, found = definition.RootRecord()
	require.False(t, found)
	require.Nil(t, record)
}

func newSeveralRootsSchema() *schema.Schema {
	idField := schema.FieldDeclaration{Name: "id", Type: scalarType(schema.ScalarU32)}
	return &schema.Schema{
		Name:    "several",
		Package: "several_pwk",
		Records: []schema.RecordDeclaration{
			{Name: "Shared", Fields: []schema.FieldDeclaration{idField}},
			{Name: "Request", IsRoot: true, Fields: []schema.FieldDeclaration{idField, {Name: "shared", Type: optionalNamedType("Shared")}}},
			{Name: "Detail", Fields: []schema.FieldDeclaration{idField}},
			{Name: "Reply", IsRoot: true, Since: 2, Fields: []schema.FieldDeclaration{
				{Name: "details", Type: sliceType(namedType("Detail"))},
				{Name: "shared", Type: optionalNamedType("Shared")},
			}},
		},
	}
}

func TestRootRecordsBeforeAndAfterResolve(t *testing.T) {
	t.Parallel()

	var missing *schema.Schema
	require.Empty(t, missing.RootRecords())

	definition := newSeveralRootsSchema()
	roots := definition.RootRecords()
	require.Len(t, roots, 2)
	require.Same(t, &definition.Records[1], roots[0])
	require.Same(t, &definition.Records[3], roots[1])

	require.Empty(t, resolveSchema(t, definition))
	require.Equal(t, []int{1, 3}, definition.RootRecordIndices)
	roots = definition.RootRecords()
	require.Len(t, roots, 2)
	require.Equal(t, "Request", roots[0].Name)
	require.Equal(t, "Reply", roots[1].Name)

	definition.RootRecordIndices = append(definition.RootRecordIndices, -1, len(definition.Records), 0)
	require.Len(t, definition.RootRecords(), 2)
}

func TestSecondaryRootIntroducesItsRecordsAtItsEpoch(t *testing.T) {
	t.Parallel()

	definition := newSeveralRootsSchema()
	require.Empty(t, resolveSchema(t, definition))
	require.Equal(t, uint32(0), requireRecord(t, definition, "Request").IntroducedEpoch)
	require.Equal(t, uint32(0), requireRecord(t, definition, "Shared").IntroducedEpoch)
	require.Equal(t, uint32(2), requireRecord(t, definition, "Reply").IntroducedEpoch)
	require.Equal(t, uint32(2), requireRecord(t, definition, "Detail").IntroducedEpoch)

	request := requireRecord(t, definition, "Request")
	reply := requireRecord(t, definition, "Reply")
	firstOrder := slices.Index(definition.TopologicalRecordOrder, 1)
	secondOrder := slices.Index(definition.TopologicalRecordOrder, 3)
	require.Less(t, max(firstOrder, secondOrder), 2, "roots verify before the records they reference")
	require.NotEqual(t, request.SectionID, reply.SectionID)
}

func TestFieldTargetRecords(t *testing.T) {
	t.Parallel()

	var missing *schema.Schema
	require.Empty(t, slices.Collect(missing.FieldTargetRecords(nil)))

	definition := newSeveralRootsSchema()
	require.Empty(t, resolveSchema(t, definition))
	require.Empty(t, slices.Collect(definition.FieldTargetRecords(nil)))

	request := requireRecord(t, definition, "Request")
	reply := requireRecord(t, definition, "Reply")

	require.Equal(t, []int{2}, slices.Collect(definition.FieldTargetRecords(&reply.Fields[0])))
	require.Equal(t, []int{0}, slices.Collect(definition.FieldTargetRecords(&reply.Fields[1])))
	require.Empty(t, slices.Collect(definition.FieldTargetRecords(&request.Fields[0])))
}

func newUnionTargetsSchema() *schema.Schema {
	idField := schema.FieldDeclaration{Name: "id", Type: scalarType(schema.ScalarU32)}
	first := namedType("First")
	second := namedType("Second")
	return &schema.Schema{
		Name:    "targets",
		Package: "targets_pwk",
		Unions: []schema.UnionDeclaration{{Name: "Choice", Variants: []schema.UnionVariant{
			{Name: "Empty", Tag: 1},
			{Name: "One", Tag: 2, Payload: &first},
			{Name: "Two", Tag: 3, Payload: &second},
		}}},
		Records: []schema.RecordDeclaration{
			{Name: "First", Fields: []schema.FieldDeclaration{idField}},
			{Name: "Second", Fields: []schema.FieldDeclaration{idField}},
			{Name: "Holder", IsRoot: true, Fields: []schema.FieldDeclaration{
				{Name: "choice", Type: namedType("Choice")},
				{Name: "choices", Type: sliceType(namedType("Choice"))},
			}},
		},
	}
}

func TestFieldTargetRecordsFollowsUnionPayloads(t *testing.T) {
	t.Parallel()

	definition := newUnionTargetsSchema()
	require.Empty(t, resolveSchema(t, definition))
	holder := requireRecord(t, definition, "Holder")

	require.Equal(t, []int{0, 1}, slices.Collect(definition.FieldTargetRecords(&holder.Fields[0])))
	require.Equal(t, []int{0, 1}, slices.Collect(definition.FieldTargetRecords(&holder.Fields[1])))

	var visited []int
	for target := range definition.FieldTargetRecords(&holder.Fields[0]) {
		visited = append(visited, target)
		break
	}
	require.Equal(t, []int{0}, visited)
}

func TestFieldTargetRecordsDoesNotAllocate(t *testing.T) {
	definition := newUnionTargetsSchema()
	require.Empty(t, resolveSchema(t, definition))
	holder := requireRecord(t, definition, "Holder")
	reply := newSeveralRootsSchema()
	require.Empty(t, resolveSchema(t, reply))
	replyRecord := requireRecord(t, reply, "Reply")

	total := 0
	allocations := testing.AllocsPerRun(100, func() {
		for fieldIndex := range holder.Fields {
			for target := range definition.FieldTargetRecords(&holder.Fields[fieldIndex]) {
				total += target
			}
		}
		for fieldIndex := range replyRecord.Fields {
			for target := range reply.FieldTargetRecords(&replyRecord.Fields[fieldIndex]) {
				total += target
			}
		}
	})
	require.Zero(t, allocations)
	require.Positive(t, total)
}

func resolveSchema(tb testing.TB, definition *schema.Schema) []schema.Diagnostic {
	tb.Helper()
	diagnostics, err := schema.ResolveContext(tb.Context(), definition)
	require.NoError(tb, err)
	return diagnostics
}

func TestSyntheticMapRecordName(t *testing.T) {
	t.Parallel()
	require.Equal(t, "_Map_Order_Lines", schema.SyntheticMapRecordName("Order", "Lines"))
	require.True(t, strings.HasPrefix(schema.SyntheticMapRecordName("A", "b"), schema.SyntheticMapRecordPrefix))
}

func TestQuotedPreviewCountsCodePoints(t *testing.T) {
	t.Parallel()
	require.Equal(t, `""`, schema.QuotedPreview(""))
	exact := strings.Repeat("é", 128)
	require.Equal(t, strconv.Quote(exact), schema.QuotedPreview(exact))
	require.Equal(t, strconv.Quote(exact)+" (truncated)", schema.QuotedPreview(exact+"🌷"))
	require.Equal(t, `"a\nb"`, schema.QuotedPreview("a\nb"))
}
