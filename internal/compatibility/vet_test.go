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
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	"piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

func TestVetRuleP050StructPaddingAdvisory(t *testing.T) {
	t.Parallel()

	t.Run("padded_struct_emits_P050_warning", func(t *testing.T) {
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
		parsed, err := parser.Parse("padded.pwk", source)
		require.NoError(t, err)

		diagnostics := compatibility.Vet(parsed)
		require.Len(t, diagnostics, 1)
		assert.Equal(t, schema.CodeStructPadding, diagnostics[0].Code)
		assert.Equal(t, schema.SeverityWarning, diagnostics[0].Severity)
		assert.Equal(
			t,
			`struct "Padded" has 8 bytes of avoidable wire padding (size 24 bytes; reordering fields reduces it to 16 bytes)`,
			diagnostics[0].Message,
		)
	})

	t.Run("optimal_struct_with_unavoidable_trailing_padding_emits_no_warning", func(t *testing.T) {
		t.Parallel()

		source := []byte(`package tight_pwk

schema tight

type Tight struct {
	Whole  int32
	Half   uint16
	Active bool
}

@root
type Doc record {
	Item Tight
}
`)
		parsed, err := parser.Parse("tight.pwk", source)
		require.NoError(t, err)

		diagnostics := compatibility.Vet(parsed)
		assert.Empty(t, diagnostics)
	})

	t.Run("synthetic_non_multiple_field_sizes_use_stable_sort_fallback", func(t *testing.T) {
		t.Parallel()

		synthetic := &schema.Schema{
			Name:    "synthetic_pad",
			Package: "synthetic_pad_pwk",
			Structs: []schema.StructDeclaration{
				{
					Name:      "OddPad",
					Size:      24,
					Alignment: 8,
					Fields: []schema.StructField{
						{Name: "a", Type: scalarType(schema.ScalarBool), Size: 1, Alignment: 1},
						{Name: "b", Type: scalarType(schema.ScalarI64), Size: 9, Alignment: 8},
						{Name: "c", Type: scalarType(schema.ScalarBool), Size: 1, Alignment: 1},
					},
				},
			},
			Records: []schema.RecordDeclaration{
				{
					Name:   "Root",
					IsRoot: true,
					Fields: []schema.FieldDeclaration{
						{Name: "id", Type: scalarType(schema.ScalarU32)},
					},
				},
			},
			Resolved: true,
		}

		diagnostics := compatibility.Vet(synthetic)
		require.Equal(t, uint32(9), synthetic.Structs[0].Fields[1].Size)
		require.Len(t, diagnostics, 1)
		assert.Equal(t, schema.CodeStructPadding, diagnostics[0].Code)
		assert.Equal(t, schema.SeverityWarning, diagnostics[0].Severity)
		assert.Contains(t, diagnostics[0].Message, "size 24 bytes; reordering fields reduces it to 16 bytes")
	})
}

func TestVetSchemaFixtures(t *testing.T) {
	t.Parallel()

	paths, err := filepath.Glob(filepath.Join("..", "parser", "testdata", "schemas", "*.pwk"))
	require.NoError(t, err)
	require.NotEmpty(t, paths)
	for _, path := range paths {
		t.Run(filepath.Base(path), func(t *testing.T) {
			t.Parallel()
			source, err := os.ReadFile(path)
			require.NoError(t, err)
			parsed, err := parser.Parse(path, source)
			require.NoError(t, err)
			assert.Empty(t, compatibility.Vet(parsed))
		})
	}
}

func FuzzVetSchema(f *testing.F) {
	paths, err := filepath.Glob(filepath.Join("..", "parser", "testdata", "schemas", "*.pwk"))
	require.NoError(f, err)
	for _, path := range paths {
		source, err := os.ReadFile(path)
		require.NoError(f, err)
		f.Add(source)
	}
	f.Add([]byte("package b\n\nschema a\n\n@root\ntype R record {\n\tX uint8\n}\n"))
	f.Add([]byte("package b\n\nschema a\n\n@root\ntype R record {\n\tX uint8\n}\n\n@root @since(2)\ntype S record {\n\tY ?R\n}\n"))
	f.Add([]byte("package b\n\nschema a\n\n@since(9999)\ntype R record {\n\tX map[string]R @since(1)\n}\n"))
	f.Add([]byte("package b\n\nschema a\n\ntype U union {\n\tA R = 1\n}\n\n@root @dag\ntype R record {\n\tU []U\n}\n"))

	options := parser.ParseOptions{
		MaxSchemaBytes:  64 << 10,
		MaxTokens:       16_384,
		MaxTypeDepth:    16,
		MaxDeclarations: 512,
		MaxFields:       2048,
	}

	f.Fuzz(func(t *testing.T, data []byte) {
		previous, err := parser.ParseContext(t.Context(), "previous.pwk", data, options)
		if err != nil {
			return
		}
		diagnostics := compatibility.Vet(previous)
		if slices.ContainsFunc(diagnostics, func(diagnostic schema.Diagnostic) bool {
			return diagnostic.Severity == schema.SeverityError
		}) {
			return
		}
		current, err := parser.ParseContext(t.Context(), "current.pwk", data, options)
		require.NoError(t, err)
		assert.Empty(t, compatibility.Check(previous, current), "a vetted schema must be compatible with itself")
	})
}

func TestVetReportsEveryRecursiveGroupRuleOnce(t *testing.T) {
	t.Parallel()
	source := []byte(`package p

schema s

type Flags enum uint8 {
	A = 1
	B = 1
}

@root
type Root record {
	Left  ?Left1
	Right ?Right1
	Flag  Flags
}

type Left1 record {
	Next ?Left2
}

type Left2 record {
	Next ?Left1
}

type Right1 record {
	Next ?Right2
}

type Right2 record {
	Next ?Right1
}
`)
	definition, err := parser.Parse("cycles.pwk", source)
	require.NoError(t, err)
	diagnostics := compatibility.Vet(definition)
	assert.Len(t, findDiagnosticsByCode(diagnostics, schema.CodeUnannotatedCycle), 2, "%v", diagnostics)
	assert.True(t, hasDiagnosticCode(diagnostics, schema.CodeDuplicateEnum), "%v", diagnostics)
	seen := make(map[string]bool, len(diagnostics))
	for _, diagnostic := range diagnostics {
		key := diagnostic.Code + diagnostic.Message
		assert.False(t, seen[key], "reported twice: %v", diagnostic)
		seen[key] = true
	}
}

func TestVetContextStopsAtEveryCancellationPoint(t *testing.T) {
	t.Parallel()
	paths, err := filepath.Glob(filepath.Join("..", "parser", "testdata", "schemas", "*.pwk"))
	require.NoError(t, err)
	require.NotEmpty(t, paths)
	source, err := os.ReadFile(paths[0])
	require.NoError(t, err)
	cause := errors.New("vet abandoned")
	parse := func() *schema.Schema {
		definition, parseErr := parser.Parse(paths[0], source)
		require.NoError(t, parseErr)
		return definition
	}

	counter := &countingContext{Context: context.Background(), remaining: math.MaxInt}
	_, err = compatibility.VetContext(counter, parse())
	require.NoError(t, err)
	require.Greater(t, counter.calls, 10)
	for budget := range counter.calls {
		_, err := compatibility.VetContext(&countingContext{Context: context.Background(), remaining: budget, cause: cause}, parse())
		require.ErrorIs(t, err, cause, "cancelled after %d checks", budget)
	}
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

func TestVetRejectsEnumConstantsThatShadowGoNames(t *testing.T) {
	t.Parallel()
	for name, enum := range map[string]string{
		"builtin": "type le enum uint8 {\n\tq = 0\n\tn = 1\n}\n",
		"keyword": "type fun enum uint8 {\n\tc = 0\n}\n",
		"import":  "type wir enum uint8 {\n\te = 0\n}\n",
	} {
		diagnostics := vetSource(t, "package sample\n\nschema sample\n\n"+enum+"\n@root\ntype R record {\n\tA uint32\n}\n")
		require.True(t, hasDiagnosticCode(diagnostics, schema.CodeNameCollision), "%s: %v", name, diagnostics)
	}
	require.Empty(t, vetSource(t, "package sample\n\nschema sample\n\ntype outpu enum uint8 {\n\tt = 0\n}\n\n@root\ntype R record {\n\tO outpu\n}\n"))
}

func TestVetRejectsRootsWithTheSameExportedName(t *testing.T) {
	t.Parallel()
	diagnostics := vetSource(t, "package sample\n\nschema sample\n\n@root\ntype rec record {\n\tA uint32\n}\n\n@root\ntype Rec record {\n\tB uint32\n}\n")
	require.True(t, hasDiagnosticCode(diagnostics, schema.CodeNameCollision), "%v", diagnostics)
	require.Contains(t, fmt.Sprint(diagnostics), "exported Go name")
}

func TestVetTruncatesLongTypeExpressions(t *testing.T) {
	t.Parallel()
	longName := "T" + strings.Repeat("x", 300)
	source := fmt.Sprintf("package sample\n\nschema sample\n\ntype %s struct {\n\tValue uint32\n}\n\n@root\ntype Root record {\n\tItems [][]%s\n}\n", longName, longName)
	parsed, err := parser.Parse("long.pwk", []byte(source))
	require.NoError(t, err)

	diagnostics := compatibility.Vet(parsed)
	require.NotEmpty(t, diagnostics)
	found := false
	for _, diagnostic := range diagnostics {
		if strings.Contains(diagnostic.Message, "nested slice") {
			found = true
			assert.Contains(t, diagnostic.Message, "(truncated)")
			assert.NotContains(t, diagnostic.Message, longName)
		}
	}
	require.True(t, found, "expected a nested slice diagnostic: %v", diagnostics)
}

func TestVetRejectsTheBuiltinValueTypeName(t *testing.T) {
	t.Parallel()
	diagnostics := vetSource(t, "package sample\n\nschema sample\n\ntype value record {\n\tA uint32\n}\n\n@root\ntype R record {\n\tV value\n}\n")
	require.True(t, hasDiagnosticCode(diagnostics, schema.CodeNameCollision), "%v", diagnostics)
	require.Contains(t, fmt.Sprint(diagnostics), "built-in dynamic value type")
}

func TestVetChecksStructSortedByField(t *testing.T) {
	t.Parallel()
	unknown := vetSource(t, "package sample\n\nschema sample\n\n@sorted_by(Missing)\ntype Pair struct {\n\tA uint32\n}\n\n@root\ntype R record {\n\tP []Pair\n}\n")
	require.True(t, hasDiagnosticCode(unknown, schema.CodeInvalidSortedBy), "%v", unknown)
	require.Contains(t, fmt.Sprint(unknown), "unknown field")

	valid := vetSource(t, "package sample\n\nschema sample\n\n@sorted_by(A)\ntype Pair struct {\n\tA uint32\n\tB uint32\n}\n\n@root\ntype R record {\n\tP []Pair\n}\n")
	require.False(t, hasDiagnosticCode(valid, schema.CodeInvalidSortedBy), "%v", valid)
}
