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
	"context"
	"errors"
	"fmt"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle"
	"piko.sh/periwinkle/internal/archtest"
)

const (
	paddedWarningFixture = `package warn_pwk

schema warn

type Padded struct {
	First  bool
	Middle int64
	Last   bool
}

@root
type Metric record {
	ID   uint64
	Item Padded
}
`
)

func TestParseVetFormatCompatibilityGenerateLifecycle(t *testing.T) {
	t.Parallel()

	originalSource := []byte(`package demo_pwk

schema demo

@open
type Status enum uint8 {
	Unknown = 0
	Ready   = 1
}

@root
type Item record {
	ID     uint64
	Name   string
	Status Status
}
`)

	compatibleSource := []byte(`package demo_pwk

schema demo

@open
type Status enum uint8 {
	Unknown  = 0
	Ready    = 1
	Archived = 2
}

@root
type Item record {
	ID     uint64
	Name   string
	Status Status
	Score  ?float64 @since(1)
}
`)

	breakingSource := []byte(`package demo_pwk

schema demo

@open
type Status enum uint8 {
	Unknown = 0
	Ready   = 1
}

@root
type Item record {
	ID     uint32
	Name   string
	Status Status
}
`)

	original, err := periwinkle.Parse(
		originalSource,
		nil,
		periwinkle.WithMaxSchemaBytes(1<<20),
		periwinkle.WithMaxTokens(10_000),
		periwinkle.WithMaxTypeDepth(16),
		periwinkle.WithMaxDeclarations(128),
		periwinkle.WithMaxFields(512),
	)
	require.NoError(t, err)
	assert.Equal(t, "demo", original.Name())
	assert.Equal(t, "demo_pwk", original.Package())
	assert.Equal(t, "Item", original.RootRecord())
	assert.Equal(t, []string{"Item"}, original.Roots())
	assert.GreaterOrEqual(t, original.RootSectionID(), uint16(2))
	assert.NotEqual(t, [16]byte{}, original.Fingerprint())
	assert.NotZero(t, original.CompatibilityID())
	sections := original.Sections()
	require.NotEmpty(t, sections)
	sections[0].Name = "mutated"
	assert.NotEqual(t, "mutated", original.Sections()[0].Name)

	assert.Empty(t, periwinkle.Vet(original))

	compatible, err := periwinkle.ParseNamed("demo_v1.pwk", compatibleSource)
	require.NoError(t, err)
	assert.Equal(t, original.CompatibilityID(), compatible.CompatibilityID())
	assert.NotEqual(t, original.Fingerprint(), compatible.Fingerprint())
	assert.Empty(t, periwinkle.CheckCompatibility(original, compatible))

	breaking, err := periwinkle.ParseNamed("demo_break.pwk", breakingSource)
	require.NoError(t, err)
	issues := periwinkle.CheckCompatibility(original, breaking)
	require.NotEmpty(t, issues)
	assert.Contains(t, issues[0].String(), "[P08")

	formatted, err := periwinkle.Format([]byte("package demo_pwk\nschema demo\n@root type Item record {\nID uint64\n}\n"), periwinkle.WithMaxSchemaBytes(4096))
	require.NoError(t, err)
	formattedAgain, err := periwinkle.Format(formatted)
	require.NoError(t, err)
	assert.Equal(t, string(formatted), string(formattedAgain))

	files, err := periwinkle.Generate(
		compatible,
		nil,
		periwinkle.WithEmitTests(true),
		periwinkle.WithPackageOverride("custom_pkg"),
		periwinkle.WithFilePrefix("custom_prefix"),
	)
	require.NoError(t, err)
	require.Len(t, files, 2)
	assert.Equal(t, "custom_prefix_pwk.go", files[0].Name)
	assert.Equal(t, "custom_prefix_pwk_test.go", files[1].Name)
	assert.Contains(t, string(files[0].Content), "package custom_pkg")
	assert.NotContains(t, string(files[0].Content), "//rocq:")

	rocqFiles, err := periwinkle.Generate(
		compatible,
		periwinkle.WithEmitJSONInspect(true),
		periwinkle.WithEmitRocqDirectives(true),
	)
	require.NoError(t, err)
	require.Len(t, rocqFiles, 2)
	assert.Contains(t, string(rocqFiles[0].Content), "//rocq:noimport encoding/json,reflect,unsafe scope=direct")
	assert.Contains(t, string(rocqFiles[0].Content), "//rocq:no-narrowing package")
	assert.Contains(t, string(rocqFiles[1].Content), "claim=P-LINEAGE-CANONICAL")

	suppressedFiles, err := periwinkle.Generate(
		compatible,
		periwinkle.WithEmitRocqDirectives(true),
		periwinkle.WithEmitRocqDirectives(false),
	)
	require.NoError(t, err)
	require.Len(t, suppressedFiles, 1)
	assert.NotContains(t, string(suppressedFiles[0].Content), "//rocq:")
}

func TestSchemaSeveralRoots(t *testing.T) {
	t.Parallel()

	source := "package two_pwk\n\nschema two\n\n@root\ntype Request record {\n\tID uint32\n}\n\n@root\ntype Reply record {\n\tOK bool\n}\n"
	parsed, err := periwinkle.Parse([]byte(source))
	require.NoError(t, err)
	assert.Equal(t, "Request", parsed.RootRecord())
	assert.Equal(t, []string{"Request", "Reply"}, parsed.Roots())
	assert.Empty(t, periwinkle.Vet(parsed))
	roots := 0
	for _, section := range parsed.Sections() {
		if section.IsRoot {
			roots++
		}
	}
	assert.Equal(t, 2, roots)
	files, err := periwinkle.Generate(parsed)
	require.NoError(t, err)
	require.NotEmpty(t, files)
	assert.Contains(t, string(files[0].Content), "func PeekTwoRoot(buffer []byte) (uint16, error) {")
}

func TestFacadeErrorPathsAndFormatting(t *testing.T) {
	t.Parallel()

	var nilSchema *periwinkle.Schema
	assert.Empty(t, nilSchema.Name())
	assert.Empty(t, nilSchema.Package())
	assert.Empty(t, nilSchema.RootRecord())
	assert.Nil(t, nilSchema.Roots())
	assert.Zero(t, nilSchema.RootSectionID())
	assert.Equal(t, [16]byte{}, nilSchema.Fingerprint())
	assert.Zero(t, nilSchema.CompatibilityID())
	assert.Nil(t, nilSchema.Sections())

	assert.NotEmpty(t, periwinkle.Vet(nilSchema))
	assert.NotEmpty(t, periwinkle.CheckCompatibility(nilSchema, nilSchema))
	_, err := periwinkle.Generate(nilSchema)
	assert.ErrorIs(t, err, periwinkle.ErrNilSchema)

	_, err = periwinkle.Parse([]byte("package b\nschema a\n@root\ntype R record {\n\tX uint32\n}\n"), periwinkle.WithMaxSchemaBytes(4))
	require.Error(t, err)
	_, err = periwinkle.Format([]byte("not valid syntax"))
	require.Error(t, err)

	noRoot, err := periwinkle.ParseNamed("noroot.pwk", []byte("package b\n\nschema a\n\ntype R record {\n\tX uint32 @since(99999)\n}\n"))
	require.NoError(t, err)
	assert.Empty(t, noRoot.RootRecord())
	assert.Nil(t, noRoot.Roots())
	diagnostics := periwinkle.Vet(noRoot)
	require.NotEmpty(t, diagnostics)

	_, generateErr := periwinkle.Generate(noRoot)
	require.ErrorIs(t, generateErr, periwinkle.ErrVetFailed)
	var vetErr *periwinkle.VetError
	require.ErrorAs(t, generateErr, &vetErr)
	assert.NotEmpty(t, vetErr.Error())
	assert.Equal(t, periwinkle.ErrVetFailed.Error(), (&periwinkle.VetError{}).Error())

	assert.Equal(t, "error", periwinkle.SeverityError.String())
	assert.Equal(t, "warning", periwinkle.SeverityWarning.String())
	assert.Equal(t, "unknown", periwinkle.Severity(99).String())

	assert.Equal(t, "a.pwk:3:5: [P001] msg", periwinkle.Diagnostic{File: "a.pwk", Line: 3, Column: 5, Code: "P001", Message: "msg"}.String())
	assert.Equal(t, "a.pwk: [P001] msg", periwinkle.Diagnostic{File: "a.pwk", Code: "P001", Message: "msg"}.String())
	assert.Equal(t, "3:5: [P001] msg", periwinkle.Diagnostic{Line: 3, Column: 5, Code: "P001", Message: "msg"}.String())
	assert.Equal(t, "[P001] msg", periwinkle.Diagnostic{Code: "P001", Message: "msg"}.String())
	assert.Equal(t, "[P080] root: changed", periwinkle.CompatibilityError{Code: "P080", Subject: "root", Message: "changed"}.String())
	assert.Equal(t, "[P080] changed", periwinkle.CompatibilityError{Code: "P080", Message: "changed"}.String())
}

func TestParseErrorsAreStructured(t *testing.T) {
	t.Parallel()
	for _, test := range []struct {
		sentinel error
		code     string
		source   []byte
		options  []periwinkle.ParseOption
	}{
		{source: []byte("schema ???"), sentinel: periwinkle.ErrSchemaSyntax, code: "P015"},
		{source: []byte("package p\nschema s\n@root\ntype R record {\n\tX int8 = 010\n}\n"), sentinel: periwinkle.ErrSchemaSyntax, code: "P017"},
		{source: []byte{'p', 0xFF, 0xFE}, sentinel: periwinkle.ErrSchemaEncoding, code: "P016"},
		{source: []byte("package p\nschema s\n"), options: []periwinkle.ParseOption{periwinkle.WithMaxSchemaBytes(4)}, sentinel: periwinkle.ErrSchemaLimit, code: "P000"},
	} {
		_, parseErr := periwinkle.ParseNamed("broken.pwk", test.source, test.options...)
		_, formatErr := periwinkle.Format(test.source, test.options...)
		for _, err := range []error{parseErr, formatErr} {
			require.ErrorIs(t, err, test.sentinel)
			var parseError *periwinkle.ParseError
			require.ErrorAs(t, err, &parseError)
			require.NotEmpty(t, parseError.Diagnostics)
			assert.Equal(t, test.code, parseError.Diagnostics[0].Code)
			assert.Equal(t, periwinkle.SeverityError, parseError.Diagnostics[0].Severity)
			assert.Positive(t, parseError.Diagnostics[0].Line)
			assert.Contains(t, err.Error(), "["+test.code+"]")
		}
	}

	var nilError *periwinkle.ParseError
	assert.ErrorIs(t, nilError, periwinkle.ErrSchemaSyntax)
	assert.Equal(t, periwinkle.ErrSchemaSyntax.Error(), nilError.Error())
	empty := &periwinkle.ParseError{}
	assert.ErrorIs(t, empty, periwinkle.ErrSchemaSyntax)
	assert.Equal(t, periwinkle.ErrSchemaSyntax.Error(), empty.Error())

	cause := errors.New("parse abandoned")
	ctx, cancel := context.WithCancelCause(t.Context())
	cancel(cause)
	_, err := periwinkle.ParseContext(ctx, []byte("package p\nschema s\n"))
	require.ErrorIs(t, err, cause)
	var parseError *periwinkle.ParseError
	assert.NotErrorAs(t, err, &parseError)
}

func TestNilInputsHaveOneBehaviour(t *testing.T) {
	t.Parallel()
	parsed, err := periwinkle.Parse([]byte("package p\nschema s\n@root\ntype R record {\n\tX uint8\n}\n"))
	require.NoError(t, err)
	for _, missing := range []*periwinkle.Schema{nil, {}} {
		_, err = periwinkle.VetContext(t.Context(), missing)
		require.ErrorIs(t, err, periwinkle.ErrNilSchema)
		_, err = periwinkle.CheckCompatibilityContext(t.Context(), missing, parsed)
		require.ErrorIs(t, err, periwinkle.ErrNilSchema)
		_, err = periwinkle.CheckCompatibilityContext(t.Context(), parsed, missing)
		require.ErrorIs(t, err, periwinkle.ErrNilSchema)
		_, err = periwinkle.GenerateContext(t.Context(), missing)
		require.ErrorIs(t, err, periwinkle.ErrNilSchema)

		diagnostics := periwinkle.Vet(missing)
		require.Len(t, diagnostics, 1)
		assert.Equal(t, "P002", diagnostics[0].Code)
		assert.Equal(t, periwinkle.SeverityError, diagnostics[0].Severity)
		assert.Equal(t, periwinkle.ErrNilSchema.Error(), diagnostics[0].Message)
		issues := periwinkle.CheckCompatibility(missing, parsed)
		require.Len(t, issues, 1)
		assert.Equal(t, "P002", issues[0].Code)
	}
	_, err = periwinkle.VetLineageContext(t.Context(), nil)
	require.ErrorIs(t, err, periwinkle.ErrNilLineage)
	_, err = periwinkle.GenerateLineageContext(t.Context(), nil)
	require.ErrorIs(t, err, periwinkle.ErrNilLineage)
	_, err = periwinkle.NewLineage(nil)
	require.ErrorIs(t, err, periwinkle.ErrEmptyLineage)
	_, err = periwinkle.Generate(parsed, periwinkle.WithPackageOverride("not-a-package"))
	require.ErrorIs(t, err, periwinkle.ErrInvalidPackageName)
}

func TestTypeDepthOptionReachesEveryCheck(t *testing.T) {
	t.Parallel()
	nested := func(count int) []byte {
		var builder strings.Builder
		builder.WriteString("package nested_pwk\n\nschema nested\n\n@root\ntype Root record {\n\tValue Struct0\n}\n")
		for index := range count {
			if index+1 < count {
				fmt.Fprintf(&builder, "\ntype Struct%d struct {\n\tChild Struct%d\n}\n", index, index+1)
				continue
			}
			fmt.Fprintf(&builder, "\ntype Struct%d struct {\n\tLeaf uint8\n}\n", index)
		}
		return []byte(builder.String())
	}
	for _, test := range []struct {
		options []periwinkle.ParseOption
		count   int
		fails   bool
	}{
		{count: periwinkle.DefaultMaxTypeDepth},
		{count: periwinkle.DefaultMaxTypeDepth + 1, fails: true},
		{count: 64, options: []periwinkle.ParseOption{periwinkle.WithMaxTypeDepth(64)}},
		{count: 65, options: []periwinkle.ParseOption{periwinkle.WithMaxTypeDepth(64)}, fails: true},
		{count: periwinkle.MaximumTypeDepth, options: []periwinkle.ParseOption{periwinkle.WithMaxTypeDepth(periwinkle.MaximumTypeDepth * 2)}},
		{count: periwinkle.MaximumTypeDepth + 1, options: []periwinkle.ParseOption{periwinkle.WithMaxTypeDepth(periwinkle.MaximumTypeDepth * 2)}, fails: true},
	} {
		parsed, err := periwinkle.Parse(nested(test.count), test.options...)
		require.NoError(t, err)
		diagnostics := periwinkle.Vet(parsed)
		if test.fails {
			require.NotEmpty(t, diagnostics, "%d nested structs", test.count)
			assert.Equal(t, "P000", diagnostics[0].Code)
			assert.Zero(t, parsed.Fingerprint())
			continue
		}
		require.Empty(t, diagnostics, "%d nested structs", test.count)
		assert.NotZero(t, parsed.Fingerprint())
		assert.Empty(t, periwinkle.CheckCompatibility(parsed, parsed))
		files, err := periwinkle.Generate(parsed)
		require.NoError(t, err, "%d nested structs", test.count)
		assert.NotEmpty(t, files)
	}
}

func TestWorkBudgetOptions(t *testing.T) {
	t.Parallel()
	source := []byte(`package tree_pwk

schema tree

@root
@tree
type Node record {
	Child ?Middle
}

type Middle record {
	Next ?Inner
	Items []uint32
}

type Inner record {
	Back ?Node
}
`)
	parsed, err := periwinkle.Parse(source)
	require.NoError(t, err)
	require.Empty(t, periwinkle.Vet(parsed))
	for _, option := range []periwinkle.ParseOption{
		periwinkle.WithMaxTypeExpansion(1),
		periwinkle.WithMaxGraphWalkSteps(1),
		periwinkle.WithMaxGraphPathDepth(1),
	} {
		limited, err := periwinkle.Parse(source, option)
		require.NoError(t, err)
		diagnostics := periwinkle.Vet(limited)
		require.NotEmpty(t, diagnostics)
		assert.Equal(t, "P000", diagnostics[0].Code, "%v", diagnostics)
	}
	for _, option := range []periwinkle.ParseOption{
		periwinkle.WithMaxTypeExpansion(0),
		periwinkle.WithMaxGraphWalkSteps(-1),
		periwinkle.WithMaxGraphPathDepth(0),
	} {
		restored, err := periwinkle.Parse(source, option)
		require.NoError(t, err)
		assert.Empty(t, periwinkle.Vet(restored))
	}
}

func TestVetP050WarningDoesNotBlockGenerate(t *testing.T) {
	t.Parallel()

	source := []byte(`package padded_pwk

schema padded

type Padded struct {
	First  bool
	Middle int64
	Last   bool
}

@root
type Doc record {
	Item Padded
}
`)
	parsed, err := periwinkle.ParseNamed("padded.pwk", source)
	require.NoError(t, err)

	diagnostics := periwinkle.Vet(parsed)
	require.Len(t, diagnostics, 1)
	assert.Equal(t, "P050", diagnostics[0].Code)
	assert.Equal(t, periwinkle.SeverityWarning, diagnostics[0].Severity)
	assert.Equal(
		t,
		`struct "Padded" has 8 bytes of avoidable wire padding (size 24 bytes; reordering fields reduces it to 16 bytes)`,
		diagnostics[0].Message,
	)

	files, generateErr := periwinkle.Generate(parsed)
	require.NoError(t, generateErr)
	require.NotEmpty(t, files)
}

func TestContextOperationsPreserveCancellationCause(t *testing.T) {
	t.Parallel()
	source := []byte(lineageFixtureV1)
	parsed, err := periwinkle.Parse(source)
	require.NoError(t, err)
	lineage, err := periwinkle.NewLineage([]periwinkle.LineageRevision{{Schema: parsed, Version: 1}})
	require.NoError(t, err)
	ctx, cancel := context.WithCancelCause(t.Context())
	cause := errors.New("cancel compile")
	cancel(cause)
	_, err = periwinkle.ParseContext(ctx, source)
	require.ErrorIs(t, err, cause)
	_, err = periwinkle.ParseNamedContext(ctx, "invoice.pwk", source)
	require.ErrorIs(t, err, cause)
	_, err = periwinkle.FormatContext(ctx, source)
	require.ErrorIs(t, err, cause)
	_, err = periwinkle.VetContext(ctx, parsed)
	require.ErrorIs(t, err, cause)
	_, err = periwinkle.CheckCompatibilityContext(ctx, parsed, parsed)
	require.ErrorIs(t, err, cause)
	_, err = periwinkle.GenerateContext(ctx, parsed)
	require.ErrorIs(t, err, cause)
	_, err = periwinkle.VetLineageContext(ctx, lineage)
	require.ErrorIs(t, err, cause)
	_, err = periwinkle.GenerateLineageContext(ctx, lineage)
	require.ErrorIs(t, err, cause)
}

func TestConcurrentReadsOfRejectedLayout(t *testing.T) {
	t.Parallel()
	source := []byte(strings.Replace(lineageFixtureV1, "@since(1)", "@since(4294967295)", 1))
	parsed, err := periwinkle.Parse(source)
	require.NoError(t, err)
	require.Zero(t, parsed.Fingerprint())
	var workers sync.WaitGroup
	for range 8 {
		workers.Go(func() {
			diagnostics := periwinkle.Vet(parsed)
			if assert.NotEmpty(t, diagnostics) {
				assert.Equal(t, "P025", diagnostics[0].Code)
			}
			assert.NotEmpty(t, periwinkle.CheckCompatibility(parsed, parsed))
			_, generateErr := periwinkle.Generate(parsed)
			assert.ErrorIs(t, generateErr, periwinkle.ErrVetFailed)
		})
	}
	workers.Wait()
}

func FuzzFormatPreservesMeaning(f *testing.F) {
	paths, err := filepath.Glob(filepath.Join("internal", "parser", "testdata", "schemas", "*.pwk"))
	require.NoError(f, err)
	for _, path := range paths {
		source, readErr := os.ReadFile(path)
		require.NoError(f, readErr)
		f.Add(source)
	}
	f.Add([]byte("package b\n\nschema a\n\n// c\n@root // x\n// y\ntype R record { // z\n\t// a\n\tX uint8 = 1 // b\n\t// d\n} // e\n// f\n"))
	f.Add([]byte("package b\n\nschema a\n\n@sorted_by( // c\nK // d\n) // e\ntype S record {\n\tK string\n}\n\n@root\ntype R record {\n\tX []S\n\tY ?string @nullable @since(1) // c\n}\n"))
	f.Add([]byte("package b\n\nschema a\n\ntype E enum uint8 { // c\n\tA = 0 // d\n}\n\ntype U union {\n\tA E = 1 // x\n\tB string = 2\n}\n\n@root\ntype R record {\n\tU U\n\tE E = A\n\tF float64 = -0.0\n}\n"))

	options := []periwinkle.ParseOption{
		periwinkle.WithMaxSchemaBytes(64 << 10),
		periwinkle.WithMaxTokens(16_384),
		periwinkle.WithMaxTypeDepth(16),
		periwinkle.WithMaxDeclarations(512),
		periwinkle.WithMaxFields(2048),
	}
	f.Fuzz(func(t *testing.T, data []byte) {
		original, err := periwinkle.Parse(data, options...)
		if err != nil {
			return
		}
		formatted, err := periwinkle.Format(data, options...)
		require.NoError(t, err)
		reparsed, err := periwinkle.Parse(formatted, options...)
		require.NoError(t, err, "formatted output does not parse:\n%s", formatted)
		require.Equal(t, original.Fingerprint(), reparsed.Fingerprint(), "fingerprint changed:\n%s\n---\n%s", data, formatted)
		require.Equal(t, original.CompatibilityID(), reparsed.CompatibilityID())
		require.Equal(t, original.Roots(), reparsed.Roots())
		require.Equal(t, original.Sections(), reparsed.Sections())
		before := periwinkle.Vet(original)
		after := periwinkle.Vet(reparsed)
		require.Equal(t, len(before), len(after), "vet outcome changed:\n%v\n%v\n%s\n---\n%s", before, after, data, formatted)
		for index := range before {
			require.Equal(t, before[index].Code, after[index].Code, "vet outcome changed:\n%v\n%v\n%s\n---\n%s", before, after, data, formatted)
			require.Equal(t, before[index].Message, after[index].Message, "vet outcome changed:\n%s\n---\n%s", data, formatted)
		}
	})
}

func TestGeneratedDependencies(t *testing.T) {
	t.Parallel()
	readSchema := func(directory, name string) *periwinkle.Schema {
		t.Helper()
		source, err := os.ReadFile(filepath.Join(directory, name))
		require.NoError(t, err)
		parsed, err := periwinkle.ParseNamedContext(t.Context(), name, source)
		require.NoError(t, err)
		return parsed
	}

	options := []periwinkle.GenerateOption{periwinkle.WithEmitTests(true), periwinkle.WithEmitJSONInspect(true), periwinkle.WithEmitDigest(true)}
	schema := readSchema(filepath.Join("internal", "parser", "testdata", "schemas"), "search_index.pwk")
	generated, err := periwinkle.GenerateContext(t.Context(), schema, options...)
	require.NoError(t, err)
	require.Len(t, generated, 5)

	directory := filepath.Join("internal", "codegen", "testdata", "lineages", "charge_order")
	lineage, err := periwinkle.NewLineage([]periwinkle.LineageRevision{
		{Version: 1, Schema: readSchema(directory, "v1.pwk")},
		{Version: 2, Schema: readSchema(directory, "v2.pwk")},
	})
	require.NoError(t, err)
	revisions, err := periwinkle.GenerateLineageContext(t.Context(), lineage, options[:2]...)
	require.NoError(t, err)
	require.NotEmpty(t, revisions)

	digestDirectory := filepath.Join("internal", "codegen", "testdata", "digest", "lineage")
	digestLineage, err := periwinkle.NewLineage([]periwinkle.LineageRevision{
		{Version: 1, Schema: readSchema(digestDirectory, "v1.pwk")},
		{Version: 2, Schema: readSchema(digestDirectory, "v2.pwk")},
	})
	require.NoError(t, err)
	digestRevisions, err := periwinkle.GenerateLineageContext(t.Context(), digestLineage, options...)
	require.NoError(t, err)
	revisions = append(revisions, digestRevisions...)

	fileSet := token.NewFileSet()
	for _, output := range append(generated, revisions...) {
		file, err := parser.ParseFile(fileSet, output.Name, output.Content, parser.ImportsOnly|parser.SkipObjectResolution)
		require.NoError(t, err)
		for _, specification := range file.Imports {
			dependency, err := strconv.Unquote(specification.Path.Value)
			require.NoError(t, err)
			assert.Truef(t, archtest.AllowsGeneratedImport(dependency), "%s cannot import %s", output.Name, dependency)
			if dependency == archtest.DigestPath {
				assert.Truef(t, strings.Contains(output.Name, "_digest_pwk"), "only the digest files may import %s, not %s", dependency, output.Name)
			}
		}
	}
}

func TestGenerateWithDiagnostics(t *testing.T) {
	t.Parallel()

	parsed, err := periwinkle.Parse([]byte(paddedWarningFixture))
	require.NoError(t, err)

	result, err := periwinkle.GenerateWithDiagnostics(parsed)
	require.NoError(t, err)
	require.NotEmpty(t, result.Files)
	require.NotEmpty(t, result.Diagnostics)
	assert.Equal(t, "P050", result.Diagnostics[0].Code)

	_, err = periwinkle.GenerateWithDiagnostics(nil)
	require.ErrorIs(t, err, periwinkle.ErrNilSchema)
}

func TestGenerateWithDiagnosticsContext(t *testing.T) {
	t.Parallel()

	t.Run("returns warnings with the generated files", func(t *testing.T) {
		t.Parallel()
		parsed, err := periwinkle.Parse([]byte(paddedWarningFixture))
		require.NoError(t, err)

		result, err := periwinkle.GenerateWithDiagnosticsContext(t.Context(), parsed)
		require.NoError(t, err)
		require.NotEmpty(t, result.Files)
		require.NotEmpty(t, result.Diagnostics)
		assert.Equal(t, periwinkle.SeverityWarning, result.Diagnostics[0].Severity)
		assert.Equal(t, "P050", result.Diagnostics[0].Code)
	})

	t.Run("reports semantic errors as a VetError", func(t *testing.T) {
		t.Parallel()
		parsed, err := periwinkle.Parse([]byte("package bad_pwk\n\nschema bad\n\ntype NoRoot record {\n\tID uint64\n}\n"))
		require.NoError(t, err)

		_, err = periwinkle.GenerateWithDiagnosticsContext(t.Context(), parsed)
		_, isVetError := errors.AsType[*periwinkle.VetError](err)
		assert.True(t, isVetError, "error: %v", err)
	})

	t.Run("reports a nil schema", func(t *testing.T) {
		t.Parallel()
		_, err := periwinkle.GenerateWithDiagnosticsContext(t.Context(), nil)
		require.ErrorIs(t, err, periwinkle.ErrNilSchema)
	})
}
