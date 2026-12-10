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
	"context"
	"errors"
	"fmt"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func TestGraphWalkBoundaries(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name          string
		code          string
		count         int
		shared, cycle bool
	}{
		{name: "thirteen-record ring fits the path depth", count: 13},
		{name: "fourteen-record ring exceeds the path depth", count: 14, code: schema.CodeLimit},
		{name: "extra back edge without shared is an unannotated cycle", count: 3, cycle: true, code: schema.CodeUnannotatedCycle},
		{name: "extra back edge with shared is allowed", count: 3, shared: true, cycle: true},
		{name: "shared ring at the walk budget", count: 256, shared: true},
		{name: "shared ring above the walk budget", count: 257, shared: true, code: schema.CodeLimit},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			candidate := &schema.Schema{Records: make([]schema.RecordDeclaration, testCase.count)}
			for index := range candidate.Records {
				record := &candidate.Records[index]
				record.Name = fmt.Sprintf("Node%d", index)
				record.Fields = []schema.FieldDeclaration{{Name: "Next", Type: namedType(fmt.Sprintf("Node%d", (index+1)%testCase.count))}}
				if testCase.shared {
					record.Graph = schema.GraphShared
				}
			}
			candidate.Records[0].Graph = schema.GraphDAG
			candidate.Records[0].IsRoot = true
			if testCase.cycle {
				field := schema.FieldDeclaration{Name: "Back", Type: namedType("Node1")}
				candidate.Records[2].Fields = append(candidate.Records[2].Fields, field)
			}
			diagnostics := resolveSchema(t, candidate)
			if testCase.code == "" {
				require.Empty(t, diagnostics)
			} else {
				require.True(t, hasDiagnosticCode(diagnostics, testCase.code), "%v", diagnostics)
			}
		})
	}
}

func TestInlineTypeExpansionBoundaries(t *testing.T) {
	t.Parallel()
	for _, forward := range []bool{true, false} {
		candidate := &schema.Schema{Structs: make([]schema.StructDeclaration, 40)}
		for index := range candidate.Structs {
			declaration := &candidate.Structs[index]
			declaration.Name = fmt.Sprintf("Struct%d", index)
			target := index + 1
			if !forward {
				target = index - 1
			}
			if target < 0 || target >= len(candidate.Structs) {
				continue
			}
			declaration.Fields = []schema.StructField{{Name: "Child", Type: namedType(fmt.Sprintf("Struct%d", target))}}
		}
		require.True(t, hasDiagnosticCode(resolveSchema(t, candidate), schema.CodeLimit))
	}
}

func TestWorkLimitsNormalisedAppliesDefaultsAndCaps(t *testing.T) {
	t.Parallel()
	defaults := schema.WorkLimits{}.Normalised()
	require.Equal(t, schema.WorkLimits{
		MaxTypeDepth:      schema.DefaultMaxTypeDepth,
		MaxTypeExpansion:  schema.DefaultMaxTypeExpansion,
		MaxGraphWalkSteps: schema.DefaultMaxGraphWalkSteps,
		MaxGraphPathDepth: schema.DefaultMaxGraphPathDepth,
	}, defaults)
	require.Equal(t, defaults, schema.WorkLimits{MaxTypeDepth: -1, MaxTypeExpansion: -1, MaxGraphWalkSteps: -1, MaxGraphPathDepth: -1}.Normalised())

	atCap := schema.WorkLimits{MaxTypeDepth: schema.MaximumTypeDepth, MaxTypeExpansion: 1 << 30, MaxGraphWalkSteps: 1 << 30, MaxGraphPathDepth: schema.MaximumTypeDepth}
	require.Equal(t, atCap, atCap.Normalised())
	aboveCap := schema.WorkLimits{MaxTypeDepth: schema.MaximumTypeDepth + 1, MaxTypeExpansion: 1<<30 + 1, MaxGraphWalkSteps: 1<<30 + 1, MaxGraphPathDepth: schema.MaximumTypeDepth + 1}
	require.Equal(t, atCap, aboveCap.Normalised())
	belowCap := schema.WorkLimits{MaxTypeDepth: 1, MaxTypeExpansion: 1, MaxGraphWalkSteps: 1, MaxGraphPathDepth: 1}
	require.Equal(t, belowCap, belowCap.Normalised())
}

func TestStructNestingHonoursTheConfiguredTypeDepth(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name       string
		configured int
		allowed    int
	}{
		{name: "unset uses the default depth", configured: 0, allowed: schema.DefaultMaxTypeDepth},
		{name: "shallow configured depth", configured: 8, allowed: 8},
		{name: "deep configured depth", configured: 64, allowed: 64},
		{name: "configured depth at the maximum", configured: schema.MaximumTypeDepth, allowed: schema.MaximumTypeDepth},
		{name: "configured depth above the maximum is capped", configured: schema.MaximumTypeDepth * 4, allowed: schema.MaximumTypeDepth},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			for _, count := range []int{testCase.allowed - 1, testCase.allowed, testCase.allowed + 1} {
				candidate := nestedStructSchema(count, schema.WorkLimits{MaxTypeDepth: testCase.configured})
				diagnostics := resolveSchema(t, candidate)
				if count <= testCase.allowed {
					require.Empty(t, diagnostics, "%d nested structs", count)
					require.NotZero(t, candidate.Fingerprint)
					continue
				}
				require.True(t, hasDiagnosticCode(diagnostics, schema.CodeLimit), "%d nested structs: %v", count, diagnostics)
				require.Zero(t, candidate.Fingerprint)
			}
		})
	}
}

func TestTypeExpansionBudgetIsConfigurable(t *testing.T) {
	t.Parallel()
	candidate := nestedStructSchema(4, schema.WorkLimits{MaxTypeExpansion: 64})
	require.Empty(t, resolveSchema(t, candidate))
	candidate = nestedStructSchema(4, schema.WorkLimits{MaxTypeExpansion: 4})
	require.True(t, hasDiagnosticCode(resolveSchema(t, candidate), schema.CodeLimit))
}

func TestGraphWalkBudgetsAreConfigurable(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name   string
		limits schema.WorkLimits
		count  int
		fails  bool
	}{
		{name: "ring at the default path depth", count: schema.DefaultMaxGraphPathDepth + 1},
		{name: "ring above the default path depth", count: schema.DefaultMaxGraphPathDepth + 2, fails: true},
		{name: "ring at a configured path depth", count: 20, limits: schema.WorkLimits{MaxGraphPathDepth: 19}},
		{name: "ring above a configured path depth", count: 21, limits: schema.WorkLimits{MaxGraphPathDepth: 19}, fails: true},
		{name: "path depth above the maximum is capped", count: schema.MaximumTypeDepth + 1, limits: schema.WorkLimits{MaxGraphPathDepth: schema.MaximumTypeDepth * 2}},
		{name: "ring above the capped path depth", count: schema.MaximumTypeDepth + 2, limits: schema.WorkLimits{MaxGraphPathDepth: schema.MaximumTypeDepth * 2}, fails: true},
		{name: "ring within a configured walk budget", count: 8, limits: schema.WorkLimits{MaxGraphWalkSteps: 8}},
		{name: "ring above a configured walk budget", count: 8, limits: schema.WorkLimits{MaxGraphWalkSteps: 6}, fails: true},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			candidate := &schema.Schema{Records: make([]schema.RecordDeclaration, testCase.count), Limits: testCase.limits}
			for index := range candidate.Records {
				record := &candidate.Records[index]
				record.Name = fmt.Sprintf("Node%d", index)
				record.Fields = []schema.FieldDeclaration{{Name: "Next", Type: namedType(fmt.Sprintf("Node%d", (index+1)%testCase.count))}}
			}
			candidate.Records[0].Graph = schema.GraphDAG
			candidate.Records[0].IsRoot = true
			diagnostics := resolveSchema(t, candidate)
			if testCase.fails {
				require.True(t, hasDiagnosticCode(diagnostics, schema.CodeLimit), "%v", diagnostics)
			} else {
				require.Empty(t, diagnostics)
			}
		})
	}
}

func TestGraphWalkBudgetIsSharedAcrossRecursiveGroups(t *testing.T) {
	t.Parallel()
	limits := schema.WorkLimits{MaxGraphWalkSteps: 8}
	require.Empty(t, resolveSchema(t, recursiveGroupsSchema(16, 8, limits)))
	diagnostics := resolveSchema(t, recursiveGroupsSchema(17, 8, limits))
	require.True(t, hasDiagnosticCode(diagnostics, schema.CodeLimit), "%v", diagnostics)
	require.Contains(t, diagnostics[0].Message, "across the schema")

	limits = schema.WorkLimits{MaxGraphWalkSteps: 9}
	require.Empty(t, resolveSchema(t, recursiveGroupsSchema(17, 8, limits)), "the shared budget scales with the per-group budget")
}

func TestGraphWalkChecksForCancellation(t *testing.T) {
	t.Parallel()
	narrow := countResolveCancellationChecks(t, fanOutCycleSchema(2))
	wide := countResolveCancellationChecks(t, fanOutCycleSchema(64))
	require.GreaterOrEqual(t, wide-narrow, 16, "a walk over 8,256 fields checks for cancellation every 256 fields")

	cause := errors.New("resolution abandoned")
	for budget := range wide {
		ctx := &countingContext{Context: context.Background(), remaining: budget, cause: cause}
		_, err := schema.ResolveContext(ctx, fanOutCycleSchema(64))
		require.ErrorIs(t, err, cause, "cancelled after %d checks", budget)
	}
}

func recursiveGroupsSchema(groups, length int, limits schema.WorkLimits) *schema.Schema {
	candidate := &schema.Schema{Name: "groups", Package: "groups", Limits: limits}
	root := schema.RecordDeclaration{Name: "Root", IsRoot: true}
	for group := range groups {
		for index := range length {
			record := schema.RecordDeclaration{
				Name:   fmt.Sprintf("Group%dNode%d", group, index),
				Fields: []schema.FieldDeclaration{{Name: "Next", Type: namedType(fmt.Sprintf("Group%dNode%d", group, (index+1)%length))}},
			}
			if index == 0 {
				record.Graph = schema.GraphDAG
				root.Fields = append(root.Fields, schema.FieldDeclaration{Name: fmt.Sprintf("Group%d", group), Type: namedType(record.Name)})
			}
			candidate.Records = append(candidate.Records, record)
		}
	}
	candidate.Records = append(candidate.Records, root)
	return candidate
}

func fanOutCycleSchema(width int) *schema.Schema {
	fields := func(target string, count int) []schema.FieldDeclaration {
		declarations := make([]schema.FieldDeclaration, count)
		for index := range declarations {
			declarations[index] = schema.FieldDeclaration{Name: fmt.Sprintf("Field%d", index), Type: namedType(target)}
		}
		return declarations
	}
	return &schema.Schema{
		Name:    "fan",
		Package: "fan",
		Records: []schema.RecordDeclaration{
			{Name: "A", IsRoot: true, Graph: schema.GraphDAG, Fields: fields("B", width)},
			{Name: "B", Fields: fields("C", width)},
			{Name: "C", Fields: fields("A", 1)},
		},
	}
}

func countResolveCancellationChecks(t *testing.T, definition *schema.Schema) int {
	t.Helper()
	ctx := &countingContext{Context: context.Background(), remaining: 1 << 30, cause: nil}
	diagnostics, err := schema.ResolveContext(ctx, definition)
	require.NoError(t, err)
	require.Empty(t, diagnostics)
	return ctx.calls
}

type countingContext struct {
	context.Context
	cause     error
	remaining int
	calls     int
}

func (c *countingContext) Err() error {
	c.calls++
	if c.remaining <= 0 {
		return c.cause
	}
	c.remaining--
	return nil
}

func nestedStructSchema(count int, limits schema.WorkLimits) *schema.Schema {
	candidate := &schema.Schema{Structs: make([]schema.StructDeclaration, count), Limits: limits}
	for index := range candidate.Structs {
		declaration := &candidate.Structs[index]
		declaration.Name = fmt.Sprintf("Struct%d", index)
		declaration.Fields = []schema.StructField{{Name: "Leaf", Type: scalarType(schema.ScalarU8)}}
		if index+1 < count {
			declaration.Fields = []schema.StructField{{Name: "Child", Type: namedType(fmt.Sprintf("Struct%d", index+1))}}
		}
	}
	candidate.Records = []schema.RecordDeclaration{{Name: "Root", IsRoot: true, Fields: []schema.FieldDeclaration{{Name: "Value", Type: namedType("Struct0")}}}}
	return candidate
}
