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
	"slices"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	"piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

func parseLineageSchema(t *testing.T, filename, source string) *schema.Schema {
	t.Helper()
	parsed, err := parser.Parse(filename, []byte(source))
	require.NoError(t, err, "parse failed for %s", filename)
	resolveSchema(t, parsed)
	return parsed
}

func hasDiagnosticCode(diagnostics []schema.Diagnostic, code string) bool {
	return slices.ContainsFunc(diagnostics, func(diagnostic schema.Diagnostic) bool {
		return diagnostic.Code == code
	})
}

func hasErrorDiagnostic(diagnostics []schema.Diagnostic) bool {
	return slices.ContainsFunc(diagnostics, func(diagnostic schema.Diagnostic) bool {
		return diagnostic.Severity == schema.SeverityError
	})
}

func findDiagnosticsByCode(diagnostics []schema.Diagnostic, code string) []schema.Diagnostic {
	var matching []schema.Diagnostic
	for _, diagnostic := range diagnostics {
		if diagnostic.Code == code {
			matching = append(matching, diagnostic)
		}
	}
	return matching
}

func TestVetLineageValidBreakingEvolution(t *testing.T) {
	t.Parallel()

	versionOne := parseLineageSchema(t, "v1.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID     uint64
	Amount int32
}
`)
	versionTwo := parseLineageSchema(t, "v2.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID       uint64
	Amount   int64
	Currency string
}
`)

	diagnostics := compatibility.VetLineage([]schema.LineageRevision{
		{Version: 1, Schema: versionOne},
		{Version: 2, Schema: versionTwo},
	})
	assert.Empty(t, diagnostics, "genuine breaking evolution should produce zero diagnostics")
}

func TestVetLineageRetiredPrefixValid(t *testing.T) {
	t.Parallel()

	versionTwo := parseLineageSchema(t, "v2.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID     uint64
	Amount int64
}
`)
	versionThree := parseLineageSchema(t, "v3.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID          uint64
	AmountMinor uint64
}
`)

	diagnostics := compatibility.VetLineage([]schema.LineageRevision{
		{Version: 2, Schema: versionTwo},
		{Version: 3, Schema: versionThree},
	})
	assert.Empty(t, diagnostics, "contiguous retired prefix v2..v3 must be valid")
}

func TestVetLineageRuleP060InvalidAndCaps(t *testing.T) {
	t.Parallel()

	t.Run("empty_lineage", func(t *testing.T) {
		t.Parallel()
		diagnostics := compatibility.VetLineage(nil)
		require.Len(t, diagnostics, 1)
		assert.Equal(t, schema.CodeLineageInvalid, diagnostics[0].Code)
		assert.Equal(t, schema.SeverityError, diagnostics[0].Severity)
	})

	t.Run("nil_schema_and_version_zero", func(t *testing.T) {
		t.Parallel()
		versionOne := parseLineageSchema(t, "v1.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID uint64
}
`)
		diagnostics := compatibility.VetLineage([]schema.LineageRevision{
			{Version: 0, Schema: versionOne},
			{Version: 1, Schema: nil},
		})
		require.Len(t, findDiagnosticsByCode(diagnostics, schema.CodeLineageInvalid), 1)
		require.Len(t, findDiagnosticsByCode(diagnostics, schema.CodeNilSchema), 1)
	})

	t.Run("max_revisions_cap", func(t *testing.T) {
		t.Parallel()
		revisions := make([]schema.LineageRevision, 4)
		for index := range revisions {
			source := fmt.Sprintf("package order_pwk\n\nschema order\n\n@root\ntype ChargeOrder record {\n\tField%d uint64\n}\n", index)
			revisions[index] = schema.LineageRevision{
				Version: uint32(index + 1),
				Schema:  parseLineageSchema(t, fmt.Sprintf("v%d.pwk", index+1), source),
			}
		}
		diagnostics := compatibility.VetLineage(revisions, compatibility.WithMaxLineageRevisions(3))
		require.Len(t, diagnostics, 1)
		assert.Equal(t, schema.CodeLineageInvalid, diagnostics[0].Code)
	})
}

func TestVetLineageRuleP061OrderingDuplicatesAndGaps(t *testing.T) {
	t.Parallel()

	versionOne := parseLineageSchema(t, "v1.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID uint32
}
`)
	versionTwo := parseLineageSchema(t, "v2.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID uint64
}
`)
	versionThree := parseLineageSchema(t, "v3.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID string
}
`)

	t.Run("duplicate_version", func(t *testing.T) {
		t.Parallel()
		diagnostics := compatibility.VetLineage([]schema.LineageRevision{
			{Version: 1, Schema: versionOne},
			{Version: 1, Schema: versionTwo},
		})
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeLineageRevisionOrder))
	})

	t.Run("unsorted_versions", func(t *testing.T) {
		t.Parallel()
		diagnostics := compatibility.VetLineage([]schema.LineageRevision{
			{Version: 2, Schema: versionTwo},
			{Version: 1, Schema: versionOne},
		})
		assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeLineageRevisionOrder))
	})

	t.Run("internal_gap", func(t *testing.T) {
		t.Parallel()
		diagnostics := compatibility.VetLineage([]schema.LineageRevision{
			{Version: 1, Schema: versionOne},
			{Version: 3, Schema: versionThree},
		})
		orderIssues := findDiagnosticsByCode(diagnostics, schema.CodeLineageRevisionOrder)
		require.Len(t, orderIssues, 1)
		assert.Contains(t, orderIssues[0].Message, "missing V2")
	})
}

func TestVetLineageRuleP062IdentityMismatch(t *testing.T) {
	t.Parallel()

	versionOne := parseLineageSchema(t, "v1.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID uint32
}
`)
	changedIdentity := parseLineageSchema(t, "v2.pwk", `package billing_pwk

schema billing

@root
type Invoice record {
	ID uint64
}
`)

	diagnostics := compatibility.VetLineage([]schema.LineageRevision{
		{Version: 1, Schema: versionOne},
		{Version: 2, Schema: changedIdentity},
	})
	identityIssues := findDiagnosticsByCode(diagnostics, schema.CodeLineageIdentityMismatch)
	require.Len(t, identityIssues, 3)

	t.Run("package_override_skips_package_mismatch", func(t *testing.T) {
		t.Parallel()
		changedPackage := parseLineageSchema(t, "v2.pwk", `package order_v2_pwk

schema order

@root
type ChargeOrder record {
	ID uint64
}
`)
		withoutOverride := compatibility.VetLineage([]schema.LineageRevision{
			{Version: 1, Schema: versionOne},
			{Version: 2, Schema: changedPackage},
		})
		assert.True(t, hasDiagnosticCode(withoutOverride, schema.CodeLineageIdentityMismatch))

		withOverride := compatibility.VetLineage(
			[]schema.LineageRevision{
				{Version: 1, Schema: versionOne},
				{Version: 2, Schema: changedPackage},
			},
			compatibility.WithLineagePackageOverride("order_pwk"),
		)
		assert.Empty(t, withOverride)
	})
}

func TestVetLineageRuleP063CompatibilityIDCollisions(t *testing.T) {
	t.Parallel()

	t.Run("adjacent_identical_schemas", func(t *testing.T) {
		t.Parallel()
		source := `package order_pwk

schema order

@root
type ChargeOrder record {
	ID uint64
}
`
		diagnostics := compatibility.VetLineage([]schema.LineageRevision{
			{Version: 1, Schema: parseLineageSchema(t, "v1.pwk", source)},
			{Version: 2, Schema: parseLineageSchema(t, "v2.pwk", source)},
		})
		identifierCollisions := findDiagnosticsByCode(diagnostics, schema.CodeLineageCompatibilityIDCollision)
		require.NotEmpty(t, identifierCollisions)
		assert.Contains(t, identifierCollisions[0].Message, "LineageASTBytes")
	})

	t.Run("non_adjacent_rollback_collision", func(t *testing.T) {
		t.Parallel()
		versionOneSource := `package order_pwk

schema order

@root
type ChargeOrder record {
	ID uint32
}
`
		versionTwoSource := `package order_pwk

schema order

@root
type ChargeOrder record {
	ID uint64
}
`
		diagnostics := compatibility.VetLineage([]schema.LineageRevision{
			{Version: 1, Schema: parseLineageSchema(t, "v1.pwk", versionOneSource)},
			{Version: 2, Schema: parseLineageSchema(t, "v2.pwk", versionTwoSource)},
			{Version: 3, Schema: parseLineageSchema(t, "v3.pwk", versionOneSource)},
		})
		identifierCollisions := findDiagnosticsByCode(diagnostics, schema.CodeLineageCompatibilityIDCollision)
		require.NotEmpty(t, identifierCollisions)
	})

	t.Run("epoch_1_only_breaking_edit_collision", func(t *testing.T) {
		t.Parallel()
		versionOne := parseLineageSchema(t, "v1.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID             uint64
	Note string @since(1)
}
`)
		versionTwo := parseLineageSchema(t, "v2.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID             uint64
	Note uint64 @since(1)
}
`)
		diagnostics := compatibility.VetLineage([]schema.LineageRevision{
			{Version: 1, Schema: versionOne},
			{Version: 2, Schema: versionTwo},
		})
		identifierCollisions := findDiagnosticsByCode(diagnostics, schema.CodeLineageCompatibilityIDCollision)
		require.Len(t, identifierCollisions, 1)
		assert.Contains(t, identifierCollisions[0].Message, "SchemaCompatibilityID")
		assert.Contains(t, identifierCollisions[0].Message, "LineageASTBytes")
	})
}

func TestVetLineageRuleP064RedundantAdditiveWarning(t *testing.T) {
	t.Parallel()

	t.Run("epoch0_flattened_additive_emits_warning_only", func(t *testing.T) {
		t.Parallel()
		versionOne := parseLineageSchema(t, "v1.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID     uint64
	Amount int64
}
`)
		versionTwo := parseLineageSchema(t, "v2.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID     uint64
	Amount int64
	Memo   string
}
`)
		diagnostics := compatibility.VetLineage([]schema.LineageRevision{
			{Version: 1, Schema: versionOne},
			{Version: 2, Schema: versionTwo},
		})
		redundantRevisions := findDiagnosticsByCode(diagnostics, schema.CodeLineageRedundantRevision)
		require.Len(t, redundantRevisions, 1)
		assert.Equal(t, schema.SeverityWarning, redundantRevisions[0].Severity)
		assert.False(t, hasDiagnosticCode(diagnostics, schema.CodeLineageCompatibilityIDCollision))
	})

	t.Run("wire_compatible_since_evolution_emits_warning", func(t *testing.T) {
		t.Parallel()
		versionOne := parseLineageSchema(t, "v1.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID uint64
}
`)
		versionTwo := parseLineageSchema(t, "v2.pwk", `package order_pwk

schema order

@root
type ChargeOrder record {
	ID             uint64
	Memo string @since(1)
}
`)
		diagnostics := compatibility.VetLineage([]schema.LineageRevision{
			{Version: 1, Schema: versionOne},
			{Version: 2, Schema: versionTwo},
		})
		redundantRevisions := findDiagnosticsByCode(diagnostics, schema.CodeLineageRedundantRevision)
		require.Len(t, redundantRevisions, 1)
		assert.Equal(t, schema.SeverityWarning, redundantRevisions[0].Severity)
	})

	t.Run("closed_enum_addition_is_breaking_no_P064", func(t *testing.T) {
		t.Parallel()
		versionOne := parseLineageSchema(t, "v1.pwk", `package order_pwk

schema order

type Status enum uint8 {
	Pending = 0
}

@root
type ChargeOrder record {
	Status Status
}
`)
		versionTwo := parseLineageSchema(t, "v2.pwk", `package order_pwk

schema order

type Status enum uint8 {
	Pending = 0
	Paid    = 1
}

@root
type ChargeOrder record {
	Status Status
}
`)
		diagnostics := compatibility.VetLineage([]schema.LineageRevision{
			{Version: 1, Schema: versionOne},
			{Version: 2, Schema: versionTwo},
		})
		assert.Empty(t, diagnostics)
	})
}

func TestVetLineageRuleP065SymbolCollisions(t *testing.T) {
	t.Parallel()

	t.Run("v2_declaring_rootV1_collides_with_v1", func(t *testing.T) {
		t.Parallel()
		versionOne := parseLineageSchema(t, "v1.pwk", `package order_pwk

schema order

@root
type Order record {
	ID uint32
}
`)
		versionTwo := parseLineageSchema(t, "v2.pwk", `package order_pwk

schema order

type OrderV1 record {
	Legacy uint32
}

@root
type Order record {
	ID     uint64
	Legacy ?OrderV1
}
`)
		diagnostics := compatibility.VetLineage([]schema.LineageRevision{
			{Version: 1, Schema: versionOne},
			{Version: 2, Schema: versionTwo},
		})
		symbolCollisions := findDiagnosticsByCode(diagnostics, schema.CodeLineageSymbolCollision)
		require.NotEmpty(t, symbolCollisions)
		assert.Contains(t, symbolCollisions[0].Message, "OrderV1")
	})

	t.Run("v2_declaring_upcaster_or_matcher_collides", func(t *testing.T) {
		t.Parallel()
		versionOne := parseLineageSchema(t, "v1.pwk", `package order_pwk

schema order

@root
type Order record {
	ID uint32
}
`)
		versionTwo := parseLineageSchema(t, "v2.pwk", `package order_pwk

schema order

type OrderUpcaster struct {
	Code uint32
}

@root
type Order record {
	ID   uint64
	Info OrderUpcaster
}
`)
		diagnostics := compatibility.VetLineage([]schema.LineageRevision{
			{Version: 1, Schema: versionOne},
			{Version: 2, Schema: versionTwo},
		})
		symbolCollisions := findDiagnosticsByCode(diagnostics, schema.CodeLineageSymbolCollision)
		require.NotEmpty(t, symbolCollisions)
		assert.Contains(t, symbolCollisions[0].Message, "OrderUpcaster")
	})
}

func TestVetLineageReservesTheLatestAliases(t *testing.T) {
	t.Parallel()

	for _, alias := range []string{"OrderBuilder", "OrderDecoder", "OrderIdentity"} {
		t.Run(alias, func(t *testing.T) {
			t.Parallel()
			versionOne := parseLineageSchema(t, "v1.pwk", `package order_pwk

schema order

@root
type Order record {
	ID uint32
}
`)
			versionTwo := parseLineageSchema(t, "v2.pwk", fmt.Sprintf(`package order_pwk

schema order

type %s struct {
	Code uint32
}

@root
type Order record {
	ID   uint64
	Info %s
}
`, alias, alias))
			diagnostics := compatibility.VetLineage([]schema.LineageRevision{
				{Version: 1, Schema: versionOne},
				{Version: 2, Schema: versionTwo},
			})
			symbolCollisions := findDiagnosticsByCode(diagnostics, schema.CodeLineageSymbolCollision)
			require.NotEmpty(t, symbolCollisions, "the latest %s alias must be reserved", alias)
			assert.Contains(t, symbolCollisions[0].Message, alias)
		})
	}
}

func TestVetLineagePropagatesSingleSchemaVetErrors(t *testing.T) {
	t.Parallel()

	versionOne := parseLineageSchema(t, "v1.pwk", `package order_pwk

schema order

type MissingRoot record {
	ID uint32
}
`)
	diagnostics := compatibility.VetLineage([]schema.LineageRevision{
		{Version: 1, Schema: versionOne},
	})
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeMissingRoot))
}

func TestVetLineageContextReportsCancellationCause(t *testing.T) {
	t.Parallel()

	revisions := []schema.LineageRevision{
		{Version: 1, Schema: parseLineageSchema(t, "v1.pwk", "package order_pwk\n\nschema order\n\n@root\ntype ChargeOrder record {\n\tID uint64\n}\n")},
		{Version: 2, Schema: parseLineageSchema(t, "v2.pwk", "package order_pwk\n\nschema order\n\n@root\ntype ChargeOrder record {\n\tID uint32\n}\n")},
	}
	cause := errors.New("lineage check abandoned")
	ctx, cancel := context.WithCancelCause(t.Context())
	cancel(cause)

	diagnostics, err := compatibility.VetLineageContext(ctx, revisions)
	require.ErrorIs(t, err, cause)
	assert.Nil(t, diagnostics)

	diagnostics, err = compatibility.VetLineageContext(t.Context(), revisions)
	require.NoError(t, err)
	assert.False(t, hasDiagnosticCode(diagnostics, schema.CodeLineageRedundantRevision))
}

func TestVetReservesThePwkPrefix(t *testing.T) {
	t.Parallel()
	for name, declarations := range map[string]string{
		"type alias":    "type x struct {\n\tA uint8\n}\n\ntype pwkType_x struct {\n\tB uint8\n}\n",
		"internal name": "type pwkSlotCount struct {\n\tA uint8\n}\n",
		"enum constant": "type pw enum uint8 {\n\tkSlotCount = 0\n}\n",
		"union variant": "type p union {\n\twkValue uint32 = 1\n}\n",
	} {
		diagnostics := vetSource(t, "package sample\n\nschema sample\n\n"+declarations+"\n@root\ntype R record {\n\tA uint32\n}\n")
		require.True(t, hasDiagnosticCode(diagnostics, schema.CodeReservedPrefix), "%s: %v", name, diagnostics)
	}
}

func TestVetLineageMultiRootKeepsEveryRoot(t *testing.T) {
	t.Parallel()
	const twoRoots = "package p\n\nschema s\n\n@root\ntype A record {\n\tX uint32\n}\n\n@root\ntype B record {\n\tY uint32\n}\n"
	testCases := []struct {
		name    string
		later   string
		dropped []string
	}{
		{
			name:    "every root renamed",
			later:   "package p\n\nschema s\n\n@root\ntype C record {\n\tX uint32\n}\n\n@root\ntype D record {\n\tY uint32\n}\n",
			dropped: []string{"A", "B"},
		},
		{
			name:    "one root removed",
			later:   "package p\n\nschema s\n\n@root\ntype A record {\n\tX uint32\n}\n\n@root\ntype C record {\n\tY uint32\n}\n",
			dropped: []string{"B"},
		},
		{
			name:    "a root added",
			later:   "package p\n\nschema s\n\n@root\ntype A record {\n\tX uint32\n}\n\n@root\ntype B record {\n\tY uint32\n}\n\n@root\ntype C record {\n\tZ uint32\n}\n",
			dropped: nil,
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			diagnostics := compatibility.VetLineage([]schema.LineageRevision{
				{Schema: parseLineageSchema(t, "v1.pwk", twoRoots), Version: 1},
				{Schema: parseLineageSchema(t, "v2.pwk", testCase.later), Version: 2},
			})
			mismatches := findDiagnosticsByCode(diagnostics, schema.CodeLineageIdentityMismatch)
			require.Len(t, mismatches, len(testCase.dropped), "%v", diagnostics)
			for index, name := range testCase.dropped {
				assert.Contains(t, mismatches[index].Message, fmt.Sprintf("root record %q", name))
				assert.Equal(t, schema.SeverityError, mismatches[index].Severity)
			}
			assert.False(t, hasDiagnosticCode(diagnostics, schema.CodeLineageRootsAdded), "%v", diagnostics)
		})
	}
}

func TestVetLineageWarnsWhenRootsAreAdded(t *testing.T) {
	t.Parallel()
	single := parseLineageSchema(t, "v1.pwk", "package p\n\nschema s\n\n@root\ntype A record {\n\tX uint32\n}\n")
	multiple := parseLineageSchema(t, "v2.pwk", "package p\n\nschema s\n\n@root\ntype A record {\n\tX uint32\n}\n\n@root\ntype B record {\n\tY uint32\n}\n")
	diagnostics := compatibility.VetLineage([]schema.LineageRevision{
		{Schema: single, Version: 1},
		{Schema: multiple, Version: 2},
	})
	warnings := findDiagnosticsByCode(diagnostics, schema.CodeLineageRootsAdded)
	require.Len(t, warnings, 1, "%v", diagnostics)
	assert.Equal(t, schema.SeverityWarning, warnings[0].Severity)
	assert.Contains(t, warnings[0].Message, `"ARevision"`)
	assert.Contains(t, warnings[0].Message, `"SRevision"`)
	assert.False(t, hasDiagnosticCode(diagnostics, schema.CodeLineageIdentityMismatch), "%v", diagnostics)
}
