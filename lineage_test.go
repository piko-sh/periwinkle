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

package periwinkle_test

import (
	"errors"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle"
)

const (
	lineageFixtureV1 = `package invoice_pwk

schema invoice

type Currency enum uint8 {
	GBP = 0
	EUR = 1
}

@root
type Invoice record {
	InvoiceID   string
	AmountPence uint32
	Currency    Currency
	Reference   string @since(1)
}
`
	lineageFixtureV2 = `package invoice_pwk

schema invoice

type Currency enum uint8 {
	GBP = 0
	EUR = 1
	USD = 2
}

type Money struct {
	MinorUnits int64
	Currency   Currency
}

@root
type Invoice record {
	InvoiceID string
	Total     Money
	Reference string
}
`
	lineageFixtureV3 = `package invoice_pwk

schema invoice

type Currency enum uint8 {
	GBP = 0
	EUR = 1
	USD = 2
}

type Money struct {
	MinorUnits int64
	Currency   Currency
}

@root
type Invoice record {
	InvoiceID   string
	Total       Money
	CustomerKey string
	Note        ?string @nullable @since(1)
}
`
)

func parseTestSchema(t *testing.T, name, source string) *periwinkle.Schema {
	t.Helper()
	parsed, err := periwinkle.ParseNamed(name, []byte(source))
	require.NoError(t, err)
	return parsed
}

func TestNewLineageValidationAndImmutability(t *testing.T) {
	t.Parallel()

	firstRevision := parseTestSchema(t, "v1.pwk", lineageFixtureV1)
	secondRevision := parseTestSchema(t, "v2.pwk", lineageFixtureV2)
	thirdRevision := parseTestSchema(t, "v3.pwk", lineageFixtureV3)

	var nilLineage *periwinkle.Lineage
	assert.Empty(t, nilLineage.Name())
	assert.Empty(t, nilLineage.Package())
	_, ok := nilLineage.Latest()
	assert.False(t, ok)
	assert.Nil(t, nilLineage.Revisions())

	input := []periwinkle.LineageRevision{
		{Version: 3, Schema: thirdRevision},
		{Version: 1, Schema: firstRevision},
		{Version: 2, Schema: secondRevision},
	}
	lineage, err := periwinkle.NewLineage(input, nil, periwinkle.WithMaxRevisions(0))
	require.NoError(t, err)

	input[0].Version = 99
	assert.Equal(t, "invoice", lineage.Name())
	assert.Equal(t, "invoice_pwk", lineage.Package())

	latest, ok := lineage.Latest()
	require.True(t, ok)
	assert.Equal(t, uint32(3), latest.Version)
	assert.Equal(t, thirdRevision, latest.Schema)

	revisions := lineage.Revisions()
	require.Len(t, revisions, 3)
	assert.Equal(t, uint32(1), revisions[0].Version)
	assert.Equal(t, uint32(2), revisions[1].Version)
	assert.Equal(t, uint32(3), revisions[2].Version)

	revisions[0].Version = 77
	assert.Equal(t, uint32(1), lineage.Revisions()[0].Version)

	retired, err := periwinkle.NewLineage([]periwinkle.LineageRevision{
		{Version: 2, Schema: secondRevision},
		{Version: 3, Schema: thirdRevision},
	})
	require.NoError(t, err)
	require.Len(t, retired.Revisions(), 2)
	assert.Equal(t, uint32(2), retired.Revisions()[0].Version)

	_, err = periwinkle.NewLineage(nil)
	require.ErrorIs(t, err, periwinkle.ErrEmptyLineage)

	_, err = periwinkle.NewLineage(
		[]periwinkle.LineageRevision{{Version: 1, Schema: firstRevision}, {Version: 2, Schema: secondRevision}},
		periwinkle.WithMaxRevisions(1),
	)
	require.ErrorIs(t, err, periwinkle.ErrTooManyRevisions)

	_, err = periwinkle.NewLineage([]periwinkle.LineageRevision{{Version: 1, Schema: nil}})
	require.ErrorIs(t, err, periwinkle.ErrNilSchema)

	_, err = periwinkle.NewLineage([]periwinkle.LineageRevision{{Version: 1, Schema: &periwinkle.Schema{}}})
	require.ErrorIs(t, err, periwinkle.ErrNilSchema)

	_, err = periwinkle.NewLineage([]periwinkle.LineageRevision{{Version: 0, Schema: firstRevision}})
	require.ErrorIs(t, err, periwinkle.ErrInvalidRevisionVersion)

	_, err = periwinkle.NewLineage([]periwinkle.LineageRevision{
		{Version: 1, Schema: firstRevision},
		{Version: 1, Schema: secondRevision},
	})
	require.ErrorIs(t, err, periwinkle.ErrDuplicateRevisionVersion)

	_, err = periwinkle.NewLineage([]periwinkle.LineageRevision{
		{Version: 1, Schema: firstRevision},
		{Version: 3, Schema: thirdRevision},
	})
	require.ErrorIs(t, err, periwinkle.ErrNonContiguousRevision)
}

func TestVetLineageAndGenerateLineage(t *testing.T) {
	t.Parallel()

	firstRevision := parseTestSchema(t, "v1.pwk", lineageFixtureV1)
	secondRevision := parseTestSchema(t, "v2.pwk", lineageFixtureV2)
	thirdRevision := parseTestSchema(t, "v3.pwk", lineageFixtureV3)

	nilDiagnostics := periwinkle.VetLineage(nil)
	require.Len(t, nilDiagnostics, 1)
	assert.Equal(t, "P060", nilDiagnostics[0].Code)
	assert.Equal(t, periwinkle.SeverityError, nilDiagnostics[0].Severity)

	emptyDiagnostics := periwinkle.VetLineage(&periwinkle.Lineage{})
	require.Len(t, emptyDiagnostics, 1)
	assert.Equal(t, "P060", emptyDiagnostics[0].Code)
	_, err := periwinkle.VetLineageContext(t.Context(), &periwinkle.Lineage{})
	require.ErrorIs(t, err, periwinkle.ErrEmptyLineage)
	_, err = periwinkle.GenerateLineage(&periwinkle.Lineage{})
	require.ErrorIs(t, err, periwinkle.ErrEmptyLineage)

	_, err = periwinkle.GenerateLineage(nil)
	require.ErrorIs(t, err, periwinkle.ErrNilLineage)

	lineage, err := periwinkle.NewLineage([]periwinkle.LineageRevision{
		{Version: 1, Schema: firstRevision},
		{Version: 2, Schema: secondRevision},
		{Version: 3, Schema: thirdRevision},
	})
	require.NoError(t, err)
	assert.Empty(t, periwinkle.VetLineage(lineage))

	defaultFiles, err := periwinkle.GenerateLineage(lineage)
	require.NoError(t, err)
	require.Len(t, defaultFiles, 4)
	assert.Equal(t, "invoice_v1_pwk.go", defaultFiles[0].Name)
	assert.Equal(t, "invoice_v2_pwk.go", defaultFiles[1].Name)
	assert.Equal(t, "invoice_v3_pwk.go", defaultFiles[2].Name)
	assert.Equal(t, "invoice_lineage_pwk.go", defaultFiles[3].Name)
	for _, generated := range defaultFiles {
		assert.NotContains(t, string(generated.Content), `"encoding/json"`)
	}

	fullFiles, err := periwinkle.GenerateLineage(
		lineage,
		periwinkle.WithPackageOverride("billing_pwk"),
		periwinkle.WithFilePrefix("billing"),
		periwinkle.WithEmitJSONInspect(true),
		periwinkle.WithEmitTests(true),
	)
	require.NoError(t, err)
	require.Len(t, fullFiles, 6)
	assert.Equal(t, "billing_v1_pwk.go", fullFiles[0].Name)
	assert.Equal(t, "billing_v2_pwk.go", fullFiles[1].Name)
	assert.Equal(t, "billing_v3_pwk.go", fullFiles[2].Name)
	assert.Equal(t, "billing_lineage_pwk.go", fullFiles[3].Name)
	assert.Equal(t, "billing_json_pwk.go", fullFiles[4].Name)
	assert.Equal(t, "billing_pwk_test.go", fullFiles[5].Name)
	assert.Contains(t, string(fullFiles[3].Content), "package billing_pwk")
	assert.Contains(t, string(fullFiles[4].Content), "InspectInvoiceJSON")
	assert.NotContains(t, string(fullFiles[4].Content), `"encoding/json"`)

	outputDirectory := t.TempDir()
	root, err := os.OpenRoot(outputDirectory)
	require.NoError(t, err)
	t.Cleanup(func() {
		require.NoError(t, root.Close())
	})
	require.NoError(t, periwinkle.WriteFiles(root, fullFiles))
	for _, generated := range fullFiles {
		diskBytes, readErr := os.ReadFile(filepath.Join(outputDirectory, generated.Name))
		require.NoError(t, readErr)
		assert.Equal(t, generated.Content, diskBytes)
	}
}

func TestGenerateLineagePackageOverrideAndVetRefusals(t *testing.T) {
	t.Parallel()

	firstRevision := parseTestSchema(t, "v1.pwk", lineageFixtureV1)
	revisionInOtherPackage := parseTestSchema(t, "v2.pwk", `package different_pkg

schema invoice

@root
type Invoice record {
	InvoiceID string
	Total     int64
}
`)

	lineage, err := periwinkle.NewLineage([]periwinkle.LineageRevision{
		{Version: 1, Schema: firstRevision},
		{Version: 2, Schema: revisionInOtherPackage},
	})
	require.NoError(t, err)

	diagnostics := periwinkle.VetLineage(lineage)
	require.NotEmpty(t, diagnostics)
	assert.Equal(t, "P062", diagnostics[0].Code)

	_, err = periwinkle.GenerateLineage(lineage)
	require.ErrorIs(t, err, periwinkle.ErrVetFailed)

	assert.Empty(t, periwinkle.VetLineage(lineage, periwinkle.WithPackageOverride("unified_pwk")))
	overrideDiagnostics, err := periwinkle.VetLineageContext(t.Context(), lineage, periwinkle.WithPackageOverride("unified_pwk"))
	require.NoError(t, err)
	assert.Empty(t, overrideDiagnostics)

	files, err := periwinkle.GenerateLineage(lineage, periwinkle.WithPackageOverride("unified_pwk"))
	require.NoError(t, err)
	require.Len(t, files, 3)
	assert.Contains(t, string(files[2].Content), "package unified_pwk")

	initialRevision := parseTestSchema(t, "v1.pwk", `package additive_pwk
schema additive
@root
type Event record {
	ID uint64
}
`)
	additiveRevision := parseTestSchema(t, "v2.pwk", `package additive_pwk
schema additive
@root
type Event record {
	ID   uint64
	Name string
}
`)
	additiveLineage, err := periwinkle.NewLineage([]periwinkle.LineageRevision{
		{Version: 1, Schema: initialRevision},
		{Version: 2, Schema: additiveRevision},
	})
	require.NoError(t, err)
	additiveDiagnostics := periwinkle.VetLineage(additiveLineage)
	require.Len(t, additiveDiagnostics, 1)
	assert.Equal(t, "P064", additiveDiagnostics[0].Code)
	assert.Equal(t, periwinkle.SeverityWarning, additiveDiagnostics[0].Severity)
	assert.Equal(t, additiveDiagnostics, periwinkle.VetLineage(additiveLineage, periwinkle.WithPackageOverride("renamed_pwk")))

	additiveFiles, err := periwinkle.GenerateLineage(additiveLineage)
	require.NoError(t, err)
	require.Len(t, additiveFiles, 3)
}

func TestSingleSchemaWithEmitJSONInspect(t *testing.T) {
	t.Parallel()

	parsed := parseTestSchema(t, "invoice.pwk", lineageFixtureV1)
	files, err := periwinkle.Generate(parsed, periwinkle.WithEmitJSONInspect(true))
	require.NoError(t, err)
	require.Len(t, files, 2)
	assert.Equal(t, "invoice_pwk.go", files[0].Name)
	assert.Equal(t, "invoice_json_pwk.go", files[1].Name)
	assert.Contains(t, string(files[1].Content), "InspectInvoiceJSON")
	assert.NotContains(t, string(files[1].Content), `"encoding/json"`)
}

func TestLineageSnapshotsSchemaHandles(t *testing.T) {
	t.Parallel()
	original := parseTestSchema(t, "invoice.pwk", lineageFixtureV1)
	expected := original.Fingerprint()
	lineage, err := periwinkle.NewLineage([]periwinkle.LineageRevision{{Version: 1, Schema: original}})
	require.NoError(t, err)
	*original = periwinkle.Schema{}
	latest, ok := lineage.Latest()
	require.True(t, ok)
	require.Equal(t, expected, latest.Schema.Fingerprint())
	*latest.Schema = periwinkle.Schema{}
	revisions := lineage.Revisions()
	require.Equal(t, expected, revisions[0].Schema.Fingerprint())
	*revisions[0].Schema = periwinkle.Schema{}
	require.Equal(t, expected, lineage.Revisions()[0].Schema.Fingerprint())
	require.Empty(t, periwinkle.VetLineage(lineage))
}

func TestVetLineageWithDigestReportsReusedFieldIDs(t *testing.T) {
	t.Parallel()
	directory := filepath.Join("internal", "codegen", "testdata", "lineages", "billing_event")
	files := [...]string{"v1_init.pwk", "v2_money_retype.pwk", "v3_account_rename.pwk"}
	revisions := make([]periwinkle.LineageRevision, len(files))
	for version, name := range files {
		source, err := os.ReadFile(filepath.Join(directory, name))
		require.NoError(t, err)
		parsed, err := periwinkle.ParseNamed(name, source)
		require.NoError(t, err)
		revisions[version] = periwinkle.LineageRevision{Version: uint32(version + 1), Schema: parsed}
	}
	lineage, err := periwinkle.NewLineage(revisions)
	require.NoError(t, err)
	for _, diagnostic := range periwinkle.VetLineage(lineage) {
		require.NotEqual(t, "P095", diagnostic.Code)
	}
	found := false
	for _, diagnostic := range periwinkle.VetLineage(lineage, periwinkle.WithEmitDigest(true)) {
		found = found || diagnostic.Code == "P095"
	}
	require.True(t, found, "a lineage that reuses field IDs needs @field_id before digests")
	_, err = periwinkle.GenerateLineage(lineage, periwinkle.WithEmitDigest(true))
	_, ok := errors.AsType[*periwinkle.VetError](err)
	require.True(t, ok, "%v", err)
}

func TestGenerateLineageWithDiagnostics(t *testing.T) {
	t.Parallel()

	parsed, err := periwinkle.Parse([]byte(paddedWarningFixture))
	require.NoError(t, err)
	lineage, err := periwinkle.NewLineage([]periwinkle.LineageRevision{{Version: 1, Schema: parsed}})
	require.NoError(t, err)

	result, err := periwinkle.GenerateLineageWithDiagnostics(lineage)
	require.NoError(t, err)
	require.NotEmpty(t, result.Files)
	require.NotEmpty(t, result.Diagnostics)
	assert.Equal(t, "P050", result.Diagnostics[0].Code)

	_, err = periwinkle.GenerateLineageWithDiagnostics(nil)
	require.ErrorIs(t, err, periwinkle.ErrNilLineage)
}

func TestGenerateLineageWithDiagnosticsContext(t *testing.T) {
	t.Parallel()

	parsed, err := periwinkle.Parse([]byte(paddedWarningFixture))
	require.NoError(t, err)
	lineage, err := periwinkle.NewLineage([]periwinkle.LineageRevision{{Version: 1, Schema: parsed}})
	require.NoError(t, err)

	result, err := periwinkle.GenerateLineageWithDiagnosticsContext(t.Context(), lineage)
	require.NoError(t, err)
	require.NotEmpty(t, result.Files)
	require.NotEmpty(t, result.Diagnostics)
	assert.Equal(t, "P050", result.Diagnostics[0].Code)

	_, err = periwinkle.GenerateLineageWithDiagnosticsContext(t.Context(), nil)
	require.ErrorIs(t, err, periwinkle.ErrNilLineage)
}
