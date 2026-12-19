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
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle"
)

func TestFilePrefix(t *testing.T) {
	t.Parallel()
	parsed, err := periwinkle.Parse([]byte(lineageFixtureV1))
	require.NoError(t, err)
	lineage, err := periwinkle.NewLineage([]periwinkle.LineageRevision{{Version: 1, Schema: parsed}})
	require.NoError(t, err)
	for _, prefix := range []string{"_hidden", "path/.hidden", "@response", "path/-flag", "../outside", "name\r"} {
		option := periwinkle.WithFilePrefix(prefix)
		files, generateErr := periwinkle.Generate(parsed, option)
		require.ErrorIs(t, generateErr, periwinkle.ErrInvalidPath, prefix)
		require.Nil(t, files)
		files, generateErr = periwinkle.GenerateLineage(lineage, option)
		require.ErrorIs(t, generateErr, periwinkle.ErrInvalidPath, prefix)
		require.Nil(t, files)
	}
	for _, prefix := range []string{"2items", "nested/item_list", "étiquette"} {
		files, err := periwinkle.Generate(parsed, periwinkle.WithFilePrefix(prefix))
		require.NoError(t, err)
		require.Equal(t, prefix+"_pwk.go", files[0].Name)
	}
}

func TestDefaultFilePrefix(t *testing.T) {
	t.Parallel()
	source := strings.Replace(lineageFixtureV1, "schema invoice", "schema _invoice", 1)
	parsed, err := periwinkle.Parse([]byte(source))
	require.NoError(t, err)
	_, err = periwinkle.Generate(parsed)
	require.ErrorIs(t, err, periwinkle.ErrInvalidPath)
	files, err := periwinkle.Generate(parsed, periwinkle.WithFilePrefix("invoice"))
	require.NoError(t, err)
	require.Equal(t, "invoice_pwk.go", files[0].Name)
}

func TestOptionPrecedence(t *testing.T) {
	t.Parallel()
	source := []byte(lineageFixtureV1)
	reset := []periwinkle.ParseOption{periwinkle.WithMaxSchemaBytes(1), nil, periwinkle.WithMaxSchemaBytes(0)}
	parsed, err := periwinkle.ParseContext(t.Context(), source, reset...)
	require.NoError(t, err)
	_, err = periwinkle.FormatContext(t.Context(), source, reset...)
	require.NoError(t, err)
	_, err = periwinkle.Parse(source, nil, periwinkle.WithMaxSchemaBytes(1))
	require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)
	files, err := periwinkle.Generate(parsed, periwinkle.WithEmitTests(true), nil,
		periwinkle.WithEmitTests(false), periwinkle.WithMaxGeneratedFileBytes(1),
		periwinkle.WithMaxGeneratedFileBytes(-1))
	require.NoError(t, err)
	require.Len(t, files, 1)
}

func TestWithMaxRoots(t *testing.T) {
	t.Parallel()
	source := []byte("package roots_pwk\nschema roots\n@root\ntype Request record {\n\tID uint32\n}\n@root @since(1)\ntype Reply record {\n\tOK bool\n}\n")
	parsed, err := periwinkle.Parse(source, periwinkle.WithMaxRoots(2))
	require.NoError(t, err)
	require.Equal(t, []string{"Request", "Reply"}, parsed.Roots())
	_, err = periwinkle.Parse(source, periwinkle.WithMaxRoots(1))
	require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)
	require.ErrorContains(t, err, "root record count exceeds limit 1")
	_, err = periwinkle.Parse(source, periwinkle.WithMaxRoots(1), periwinkle.WithMaxRoots(0))
	require.NoError(t, err)
}

func TestCompilationBudgets(t *testing.T) {
	t.Parallel()
	source := []byte(lineageFixtureV1)
	_, err := periwinkle.Parse(source, periwinkle.WithMaxIdentifierBytes(7))
	require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)
	_, err = periwinkle.Parse([]byte(strings.Repeat("!", 10000)), periwinkle.WithMaxDiagnostics(2))
	require.ErrorIs(t, err, periwinkle.ErrSchemaSyntax)
	require.NotErrorIs(t, err, periwinkle.ErrSchemaLimit)
	require.ErrorContains(t, err, "further diagnostics omitted")
	formatted, err := periwinkle.Format(source)
	require.NoError(t, err)
	exact, err := periwinkle.Format(source, periwinkle.WithMaxFormattedBytes(len(formatted)))
	require.NoError(t, err)
	require.Equal(t, formatted, exact)
	partial, err := periwinkle.Format(source, periwinkle.WithMaxFormattedBytes(len(formatted)-1))
	require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)
	require.Nil(t, partial)
	parsed, err := periwinkle.Parse(source)
	require.NoError(t, err)
	for _, option := range []periwinkle.GenerateOption{periwinkle.WithMaxGeneratedFileBytes(1), periwinkle.WithMaxGeneratedTotalBytes(1)} {
		files, generateErr := periwinkle.Generate(parsed, option)
		require.ErrorIs(t, generateErr, periwinkle.ErrGeneratedOutputLimit)
		require.Nil(t, files)
	}
}

func TestParseDefaultsMatchTheirDocumentation(t *testing.T) {
	t.Parallel()
	assert.Equal(t, 16<<20, periwinkle.DefaultMaxSchemaBytes)
	assert.Equal(t, 1_000_000, periwinkle.DefaultMaxTokens)
	assert.Equal(t, 32, periwinkle.DefaultMaxTypeDepth)
	assert.Equal(t, 256, periwinkle.MaximumTypeDepth)
	assert.Equal(t, 16_384, periwinkle.DefaultMaxDeclarations)
	assert.Equal(t, 1_024, periwinkle.DefaultMaxRoots)
	assert.Equal(t, 65_536, periwinkle.DefaultMaxFields)
	assert.Equal(t, 4_096, periwinkle.DefaultMaxIdentifierBytes)
	assert.Equal(t, 64, periwinkle.DefaultMaxDiagnostics)
	assert.Equal(t, 64<<20, periwinkle.DefaultMaxFormattedBytes)
	assert.Equal(t, 1_048_576, periwinkle.DefaultMaxTypeExpansion)
	assert.Equal(t, 65_536, periwinkle.DefaultMaxGraphWalkSteps)
	assert.Equal(t, 12, periwinkle.DefaultMaxGraphPathDepth)
}

func TestEmitBlockAndGenerateOptionOverrides(t *testing.T) {
	t.Parallel()

	source := `package sample_pwk

schema sample

emit {
	encoder          true
	builder          false
	views            true
	decode           none
	partial          false
	trusted          true
	accessors        pinned, bytes
	identity         false
	verify_on_encode false
}

type Child record {
	Name string
}

@root
type Sample record {
	Title    string
	Children []Child
}
`
	parsed, err := periwinkle.Parse([]byte(source))
	require.NoError(t, err)

	plain, err := periwinkle.Parse([]byte(strings.Replace(source, source[strings.Index(source, "emit {"):strings.Index(source, "type Child")], "", 1)))
	require.NoError(t, err)
	assert.Equal(t, plain.Fingerprint(), parsed.Fingerprint(), "emit block must not change fingerprint")
	assert.Equal(t, plain.CompatibilityID(), parsed.CompatibilityID(), "emit block must not change compatibility ID")

	files, err := periwinkle.Generate(parsed)
	require.NoError(t, err)
	defaultSrc := string(files[0].Content)
	assert.Contains(t, defaultSrc, "SampleEncoder struct")
	assert.NotContains(t, defaultSrc, "SampleBuilder struct")
	assert.Contains(t, defaultSrc, "SampleTrustedView struct")
	assert.NotContains(t, defaultSrc, "SampleSectionView struct")
	assert.NotContains(t, defaultSrc, "DecodeInto(")
	assert.NotContains(t, defaultSrc, "SampleIdentity")
	assert.NotContains(t, defaultSrc, "pwkCheckEncoded")

	overridden, err := periwinkle.Generate(
		parsed,
		periwinkle.WithEmitBuilder(true),
		periwinkle.WithEmitTrustedView(false),
		periwinkle.WithEmitSaltedIdentity(true),
		periwinkle.WithEmitVerifyOnEncode(true),
		periwinkle.WithDecodeMode(periwinkle.DecodeModeRoot),
	)
	require.NoError(t, err)
	overriddenSrc := string(overridden[0].Content)
	assert.Contains(t, overriddenSrc, "SampleBuilder struct")
	assert.NotContains(t, overriddenSrc, "SampleTrustedView struct")
	assert.Contains(t, overriddenSrc, "SampleIdentity struct")
	assert.Contains(t, overriddenSrc, "pwkCheckEncodedSample")
	assert.Contains(t, overriddenSrc, "func (v *SampleView) DecodeInto(")
	assert.NotContains(t, overriddenSrc, "func (v ChildView) Decode()")

	for _, testCase := range []struct {
		name    string
		options []periwinkle.GenerateOption
		root    bool
		child   bool
	}{
		{name: "emit decode keeps root mode", options: []periwinkle.GenerateOption{periwinkle.WithDecodeMode(periwinkle.DecodeModeRoot), periwinkle.WithEmitDecode(true)}, root: true},
		{name: "emit decode selects full", options: []periwinkle.GenerateOption{periwinkle.WithEmitDecode(true)}, root: true, child: true},
		{name: "emit decode replaces none", options: []periwinkle.GenerateOption{periwinkle.WithDecodeMode(periwinkle.DecodeModeNone), periwinkle.WithEmitDecode(true)}, root: true, child: true},
		{name: "decode mode replaces emit decode", options: []periwinkle.GenerateOption{periwinkle.WithEmitDecode(true), periwinkle.WithDecodeMode(periwinkle.DecodeModeRoot)}, root: true},
		{name: "default restores the emit block", options: []periwinkle.GenerateOption{periwinkle.WithEmitDecode(true), periwinkle.WithDecodeMode(periwinkle.DecodeModeDefault)}},
		{name: "zero value restores the emit block", options: []periwinkle.GenerateOption{periwinkle.WithDecodeMode(periwinkle.DecodeModeFull), periwinkle.WithDecodeMode(0)}},
	} {
		generated, err := periwinkle.Generate(parsed, testCase.options...)
		require.NoError(t, err, testCase.name)
		source := string(generated[0].Content)
		assert.Equal(t, testCase.root, strings.Contains(source, "func (v *SampleView) DecodeInto("), testCase.name)
		assert.Equal(t, testCase.child, strings.Contains(source, "func (v ChildView) Decode()"), testCase.name)
	}
}

func TestGenerateWithDigestReportsDeprecatedDefault(t *testing.T) {
	t.Parallel()
	source := "package p\n\nschema s\n\n@root\ntype R record {\n\tA uint32 = 5 @deprecated\n\tB string\n}\n"
	parsed, err := periwinkle.Parse([]byte(source))
	require.NoError(t, err)
	_, err = periwinkle.Generate(parsed)
	require.NoError(t, err, "P096 applies only when digests are generated")
	_, err = periwinkle.Generate(parsed, periwinkle.WithEmitDigest(true))
	vetError, ok := errors.AsType[*periwinkle.VetError](err)
	require.True(t, ok, "%v", err)
	require.Equal(t, "P096", vetError.Diagnostics[0].Code)
}

func TestGenerateWithDigestAddsOneFile(t *testing.T) {
	t.Parallel()
	parsed, err := periwinkle.Parse([]byte("package p\n\nschema s\n\n@root\ntype R record {\n\tA string\n}\n"))
	require.NoError(t, err)
	without, err := periwinkle.Generate(parsed)
	require.NoError(t, err)
	with, err := periwinkle.Generate(parsed, periwinkle.WithEmitDigest(true))
	require.NoError(t, err)
	require.Len(t, with, len(without)+1)
	require.Equal(t, without[0], with[0])
	require.True(t, strings.HasSuffix(with[1].Name, "_digest_pwk.go"))
}

func TestGenerateSurfaceOptionsShrinkOutput(t *testing.T) {
	t.Parallel()

	parsed, err := periwinkle.Parse([]byte(lineageFixtureV1))
	require.NoError(t, err)
	baseline := generatedSourceLength(t, parsed)

	testCases := []struct {
		option periwinkle.GenerateOption
		name   string
	}{
		{name: "without partial views", option: periwinkle.WithEmitPartialViews(false)},
		{name: "without encoder", option: periwinkle.WithEmitEncoder(false)},
		{name: "without views", option: periwinkle.WithEmitViews(false)},
		{name: "with only reference accessors", option: periwinkle.WithAccessors(periwinkle.AccessorReference)},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			assert.Less(t, generatedSourceLength(t, parsed, testCase.option), baseline)
		})
	}
}

func generatedSourceLength(t *testing.T, parsed *periwinkle.Schema, options ...periwinkle.GenerateOption) int {
	t.Helper()
	files, err := periwinkle.Generate(parsed, options...)
	require.NoError(t, err)
	total := 0
	for _, file := range files {
		total += len(file.Content)
	}
	return total
}
