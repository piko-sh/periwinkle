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

package parser_test

import (
	"context"
	"errors"
	"fmt"
	"io/fs"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

type memoryLoader struct {
	files map[string]string
	err   error
	loads map[string]int
}

func newMemoryLoader(files map[string]string) *memoryLoader {
	return &memoryLoader{files: files, err: nil, loads: make(map[string]int)}
}

func (l *memoryLoader) LoadSchema(_ context.Context, path string) ([]byte, error) {
	l.loads[path]++
	if l.err != nil {
		return nil, l.err
	}
	content, ok := l.files[path]
	if !ok {
		return nil, fmt.Errorf("%q: %w", path, fs.ErrNotExist)
	}
	return []byte(content), nil
}

type budgetLoader struct {
	memoryLoader
	budgets []int
}

func (l *budgetLoader) LoadSchemaWithLimit(ctx context.Context, path string, maxBytes int) ([]byte, error) {
	l.budgets = append(l.budgets, maxBytes)
	content, err := l.LoadSchema(ctx, path)
	if err != nil {
		return nil, err
	}
	if len(content) > maxBytes {
		return nil, fmt.Errorf("%w: %q has %d bytes", parser.ErrLimitExceeded, path, len(content))
	}
	return content, nil
}

type cancellingLoader struct {
	cancel context.CancelCauseFunc
	cause  error
}

func (l *cancellingLoader) LoadSchema(_ context.Context, _ string) ([]byte, error) {
	l.cancel(l.cause)
	return nil, l.cause
}

func schemaSource(name, body string) string {
	return "package p\n\nschema " + name + "\n\n" + body
}

func parseWithImports(t *testing.T, filename, entry string, loader parser.SchemaLoader, options parser.ParseOptions) (*schema.Schema, error) {
	t.Helper()
	options.ImportLoader = loader
	return parser.ParseContext(t.Context(), filename, []byte(entry), options)
}

func requireDiagnosticCodes(t *testing.T, err error, codes ...string) []schema.Diagnostic {
	t.Helper()
	require.Error(t, err)
	parseError, ok := errors.AsType[*parser.ParseError](err)
	require.True(t, ok, "expected *parser.ParseError, got %T: %v", err, err)
	got := make([]string, 0, len(parseError.Diagnostics))
	for _, diagnostic := range parseError.Diagnostics {
		got = append(got, diagnostic.Code)
	}
	for _, code := range codes {
		assert.Contains(t, got, code, "diagnostics: %v", parseError.Diagnostics)
	}
	return parseError.Diagnostics
}

func declarationFiles(parsed *schema.Schema) map[string]string {
	files := make(map[string]string)
	for index := range parsed.Structs {
		files[parsed.Structs[index].Name] = parsed.Structs[index].Position.File
	}
	for index := range parsed.Records {
		files[parsed.Records[index].Name] = parsed.Records[index].Position.File
	}
	for index := range parsed.Enums {
		files[parsed.Enums[index].Name] = parsed.Enums[index].Position.File
	}
	for index := range parsed.Unions {
		files[parsed.Unions[index].Name] = parsed.Unions[index].Position.File
	}
	return files
}

func recordField(t *testing.T, parsed *schema.Schema, recordName, fieldName string) schema.TypeExpression {
	t.Helper()
	record, ok := parsed.RecordByName(recordName)
	require.True(t, ok, "record %s", recordName)
	for index := range record.Fields {
		if record.Fields[index].Name == fieldName {
			return record.Fields[index].Type
		}
	}
	require.Failf(t, "missing field", "%s.%s", recordName, fieldName)
	return schema.TypeExpression{}
}

func TestValidateImportPath(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name  string
		input string
		valid bool
	}{
		{name: "simple file", input: "common.pwk", valid: true},
		{name: "nested file", input: "shared/common/span.pwk", valid: true},
		{name: "non-ASCII letters", input: "gemeinsam/größe.pwk", valid: true},
		{name: "empty", input: "", valid: false},
		{name: "absolute", input: "/etc/passwd", valid: false},
		{name: "parent segment", input: "../secret.pwk", valid: false},
		{name: "inner parent segment", input: "a/../b.pwk", valid: false},
		{name: "current segment", input: "./a.pwk", valid: false},
		{name: "empty segment", input: "a//b.pwk", valid: false},
		{name: "trailing slash", input: "a/", valid: false},
		{name: "backslash", input: "a\\b.pwk", valid: false},
		{name: "drive colon", input: "c:a.pwk", valid: false},
		{name: "angle brackets", input: "<entry>", valid: false},
		{name: "double quote", input: "a\".pwk", valid: false},
		{name: "pipe", input: "a|b.pwk", valid: false},
		{name: "question mark", input: "a?.pwk", valid: false},
		{name: "star", input: "*.pwk", valid: false},
		{name: "control character", input: "a\tb.pwk", valid: false},
		{name: "delete character", input: "a\x7fb.pwk", valid: false},
		{name: "invalid UTF-8", input: "a\xffb.pwk", valid: false},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			cleaned, ok := parser.ValidateImportPath(testCase.input)
			assert.Equal(t, testCase.valid, ok)
			if testCase.valid {
				assert.Equal(t, testCase.input, cleaned)
			} else {
				assert.Empty(t, cleaned)
			}
		})
	}
}

func TestImportsFlattenDiamondAndAliases(t *testing.T) {
	t.Parallel()
	loader := newMemoryLoader(map[string]string{
		"common/span.pwk": schemaSource("span", "type Span struct {\n\tStart uint32\n\tEnd   uint32\n}\n\ntype Level enum uint8 {\n\tLow  = 1\n\tHigh = 2\n}\n"),
		"common/diag.pwk": schemaSource("diag", "import \"common/span.pwk\"\n\n@root\ntype Diagnostic record {\n\tRange Span\n\tLevel Level\n\tMore  []Span\n}\n"),
		"common/meta.pwk": schemaSource("meta", "import \"common/span.pwk\"\n\ntype Entry record {\n\tRange Span\n}\n\ntype Choice union {\n\tNone      = 1\n\tSome Span = 2\n}\n"),
	})
	entry := schemaSource("main", "import \"common/diag.pwk\"\nimport meta \"common/meta.pwk\"\n\ntype Entry record {\n\tLabel string\n}\n\n@root\ntype Module record {\n\tDiagnostics []Diagnostic\n\tLocal       Entry\n\tMeta        meta.Entry\n\tPick        meta.Choice\n\tByName      map[string]meta.Entry\n}\n")

	parsed, err := parseWithImports(t, "main.pwk", entry, loader, parser.ParseOptions{})
	require.NoError(t, err)

	files := declarationFiles(parsed)
	assert.Equal(t, map[string]string{
		"Module":     "main.pwk",
		"Entry":      "main.pwk",
		"Diagnostic": "common/diag.pwk",
		"Span":       "common/span.pwk",
		"Level":      "common/span.pwk",
		"Meta_Entry": "common/meta.pwk",
		"Choice":     "common/meta.pwk",
	}, files)
	assert.Equal(t, 1, loader.loads["common/span.pwk"], "a diamond import loads the shared file once")

	assert.Equal(t, "Meta_Entry", recordField(t, parsed, "Module", "Meta").Name)
	assert.Empty(t, recordField(t, parsed, "Module", "Meta").Qualifier)
	assert.Equal(t, "Choice", recordField(t, parsed, "Module", "Pick").Name)
	assert.Equal(t, "Meta_Entry", recordField(t, parsed, "Module", "ByName").Value.Name)

	diagnostic, ok := parsed.RecordByName("Diagnostic")
	require.True(t, ok)
	assert.False(t, diagnostic.IsRoot, "imported @root markers are removed")
	module, ok := parsed.RecordByName("Module")
	require.True(t, ok)
	assert.True(t, module.IsRoot)
}

func TestImportsRejectUnresolvedBareNames(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name  string
		entry string
		files map[string]string
	}{
		{
			name:  "imported schema uses a type only the importer declares",
			entry: schemaSource("main", "import lib \"lib.pwk\"\n\ntype Foo record {\n\tA uint32\n}\n\n@root\ntype R record {\n\tX lib.Bar\n}\n"),
			files: map[string]string{"lib.pwk": schemaSource("lib", "type Bar record {\n\tF Foo\n}\n")},
		},
		{
			name:  "entry uses an aliased type without its qualifier",
			entry: schemaSource("main", "import lib \"lib.pwk\"\n\n@root\ntype R record {\n\tX Bar\n}\n"),
			files: map[string]string{"lib.pwk": schemaSource("lib", "type Bar record {\n\tA uint32\n}\n")},
		},
		{
			name:  "imported union payload names an unknown type",
			entry: schemaSource("main", "import \"lib.pwk\"\n\n@root\ntype R record {\n\tX Choice\n}\n"),
			files: map[string]string{"lib.pwk": schemaSource("lib", "type Choice union {\n\tSome Missing = 1\n}\n")},
		},
		{
			name:  "imported struct field names an unknown type",
			entry: schemaSource("main", "import \"lib.pwk\"\n\n@root\ntype R record {\n\tX Pair\n}\n"),
			files: map[string]string{"lib.pwk": schemaSource("lib", "type Pair struct {\n\tLeft Missing\n}\n")},
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			_, err := parseWithImports(t, "main.pwk", testCase.entry, newMemoryLoader(testCase.files), parser.ParseOptions{})
			requireDiagnosticCodes(t, err, schema.CodeUnresolvedImport)
			assert.ErrorIs(t, err, parser.ErrSyntax)
		})
	}
}

func TestImportsRejectAmbiguousBareNames(t *testing.T) {
	t.Parallel()
	files := func(first, second string) map[string]string {
		return map[string]string{
			"x.pwk": schemaSource("x", "import \""+first+"\"\nimport \""+second+"\"\n\ntype Holder record {\n\tV T\n}\n"),
			"y.pwk": schemaSource("y", "type T record {\n\tA uint32\n}\n"),
			"z.pwk": schemaSource("z", "type T record {\n\tB string\n}\n"),
		}
	}
	entry := schemaSource("main", "import x \"x.pwk\"\n\n@root\ntype R record {\n\tX x.Holder\n}\n")
	for _, order := range [][2]string{{"y.pwk", "z.pwk"}, {"z.pwk", "y.pwk"}} {
		t.Run(order[0]+" first", func(t *testing.T) {
			t.Parallel()
			_, err := parseWithImports(t, "main.pwk", entry, newMemoryLoader(files(order[0], order[1])), parser.ParseOptions{})
			diagnostics := requireDiagnosticCodes(t, err, schema.CodeImportNameCollision)
			assert.Contains(t, diagnostics[0].Message, "ambiguous")
		})
	}
}

func TestImportsNearerDeclarationWins(t *testing.T) {
	t.Parallel()
	loader := newMemoryLoader(map[string]string{
		"x.pwk":    schemaSource("x", "import \"near.pwk\"\n\ntype Holder record {\n\tV T\n}\n"),
		"near.pwk": schemaSource("near", "import \"far.pwk\"\n\ntype T record {\n\tA uint32\n}\n"),
		"far.pwk":  schemaSource("far", "type T record {\n\tB string\n}\n"),
	})
	entry := schemaSource("main", "import x \"x.pwk\"\n\n@root\ntype R record {\n\tX x.Holder\n}\n")
	parsed, err := parseWithImports(t, "main.pwk", entry, loader, parser.ParseOptions{})
	require.NoError(t, err)
	files := declarationFiles(parsed)
	holderType := recordField(t, parsed, "Holder", "V").Name
	assert.Equal(t, "near.pwk", files[holderType])
}

func TestImportsAreIndependentOfImportOrder(t *testing.T) {
	t.Parallel()
	build := func(t *testing.T, imports []string) *schema.Schema {
		t.Helper()
		loader := newMemoryLoader(map[string]string{
			"lib.pwk":   schemaSource("lib", "type T record {\n\tA uint32\n}\n\ntype Shared record {\n\tA uint32\n}\n"),
			"other.pwk": schemaSource("other", "type Shared record {\n\tB string\n}\n\ntype Solo record {\n\tC uint32\n}\n"),
		})
		entry := schemaSource("main", strings.Join(imports, "\n")+"\n\ntype T record {\n\tL uint32\n}\n\n@root\ntype R record {\n\tA b.T\n\tB a.T\n\tC b.Shared\n\tD o.Shared\n\tE o.Solo\n}\n")
		parsed, err := parseWithImports(t, "main.pwk", entry, loader, parser.ParseOptions{})
		require.NoError(t, err)
		return parsed
	}
	imports := []string{"import b \"lib.pwk\"", "import a \"lib.pwk\"", "import o \"other.pwk\""}
	forward := build(t, imports)
	reversedImports := slices.Clone(imports)
	slices.Reverse(reversedImports)
	reversed := build(t, reversedImports)

	names := func(parsed *schema.Schema) []string {
		result := make([]string, 0, len(parsed.Records))
		for index := range parsed.Records {
			result = append(result, parsed.Records[index].Name)
		}
		return result
	}
	assert.Equal(t, names(forward), names(reversed), "declaration names and order must not depend on import order")
	assert.Equal(t, []string{"T", "R", "A_T", "A_Shared", "O_Shared", "Solo"}, names(forward))
	for _, field := range []string{"A", "B", "C", "D", "E"} {
		assert.Equal(t, recordField(t, forward, "R", field).Name, recordField(t, reversed, "R", field).Name, field)
	}
	assert.Equal(t, "A_T", recordField(t, forward, "R", "A").Name, "the smallest alias names the prefix")
}

func TestImportsUsePathPrefixWithoutAlias(t *testing.T) {
	t.Parallel()
	loader := newMemoryLoader(map[string]string{
		"x.pwk":               schemaSource("x", "import \"y.pwk\"\nimport \"shared/2nd-list.pwk\"\nimport \"9.pwk\"\n\ntype Holder record {\n\tV T\n\tW List\n\tN Nine\n}\n"),
		"9.pwk":               schemaSource("nine", "type Nine record {\n\tB string\n}\n"),
		"y.pwk":               schemaSource("y", "type T record {\n\tB string\n}\n"),
		"shared/2nd-list.pwk": schemaSource("list", "type List record {\n\tB string\n}\n"),
	})
	entry := schemaSource("main", "import x \"x.pwk\"\n\ntype Nine record {\n\tA uint32\n}\n\ntype List record {\n\tA uint32\n}\n\ntype T record {\n\tA uint32\n}\n\n@root\ntype R record {\n\tX x.Holder\n\tL T\n}\n")
	parsed, err := parseWithImports(t, "main.pwk", entry, loader, parser.ParseOptions{})
	require.NoError(t, err)
	assert.Equal(t, "Y_T", recordField(t, parsed, "Holder", "V").Name)
	assert.Equal(t, "T", recordField(t, parsed, "R", "L").Name)
	assert.Equal(t, "Shared2ndList_List", recordField(t, parsed, "Holder", "W").Name)
	assert.Equal(t, "Import9_Nine", recordField(t, parsed, "Holder", "N").Name)
}

func TestImportsReportCollisions(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name  string
		entry string
		files map[string]string
	}{
		{
			name:  "unaliased import redeclares an entry type",
			entry: schemaSource("main", "import \"lib.pwk\"\n\ntype T record {\n\tA uint32\n}\n"),
			files: map[string]string{"lib.pwk": schemaSource("lib", "type T record {\n\tB uint32\n}\n")},
		},
		{
			name:  "duplicate alias",
			entry: schemaSource("main", "import a \"one.pwk\"\nimport a \"two.pwk\"\n\ntype T record {\n\tA uint32\n}\n"),
			files: map[string]string{
				"one.pwk": schemaSource("one", "type One record {\n\tA uint32\n}\n"),
				"two.pwk": schemaSource("two", "type Two record {\n\tA uint32\n}\n"),
			},
		},
		{
			name:  "prefixed names collide",
			entry: schemaSource("main", "import a \"one.pwk\"\nimport A \"two.pwk\"\n\ntype T record {\n\tA uint32\n}\n"),
			files: map[string]string{
				"one.pwk": schemaSource("one", "type T record {\n\tA uint32\n}\n"),
				"two.pwk": schemaSource("two", "type T record {\n\tA uint32\n}\n"),
			},
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			_, err := parseWithImports(t, "main.pwk", testCase.entry, newMemoryLoader(testCase.files), parser.ParseOptions{})
			requireDiagnosticCodes(t, err, schema.CodeImportNameCollision)
		})
	}
}

func TestImportsReportInvalidReferences(t *testing.T) {
	t.Parallel()
	files := map[string]string{"lib.pwk": schemaSource("lib", "type Bar record {\n\tA uint32\n}\n")}
	testCases := []struct {
		name  string
		entry string
		code  string
	}{
		{
			name:  "unknown alias without any import",
			entry: schemaSource("main", "@root\ntype R record {\n\tX lib.Bar\n}\n"),
			code:  schema.CodeUnresolvedImport,
		},
		{
			name:  "qualified type missing from the imported schema",
			entry: schemaSource("main", "import lib \"lib.pwk\"\n\n@root\ntype R record {\n\tX lib.Missing\n}\n"),
			code:  schema.CodeUnresolvedImport,
		},
		{
			name:  "invalid import path",
			entry: schemaSource("main", "import \"../lib.pwk\"\n\n@root\ntype R record {\n\tA uint32\n}\n"),
			code:  schema.CodeInvalidImportPath,
		},
		{
			name:  "missing imported file",
			entry: schemaSource("main", "import \"missing.pwk\"\n\n@root\ntype R record {\n\tA uint32\n}\n"),
			code:  schema.CodeUnresolvedImport,
		},
		{
			name:  "entry marker is not an import path",
			entry: schemaSource("main", "import \"<entry>\"\n\n@root\ntype R record {\n\tA uint32\n}\n"),
			code:  schema.CodeInvalidImportPath,
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			_, err := parseWithImports(t, "/absolute/main.pwk", testCase.entry, newMemoryLoader(files), parser.ParseOptions{})
			requireDiagnosticCodes(t, err, testCase.code)
		})
	}
}

func TestImportsWithoutLoader(t *testing.T) {
	t.Parallel()
	entry := schemaSource("main", "import \"lib.pwk\"\n\n@root\ntype R record {\n\tA uint32\n}\n")
	_, err := parser.ParseContext(t.Context(), "main.pwk", []byte(entry), parser.ParseOptions{})
	diagnostics := requireDiagnosticCodes(t, err, schema.CodeInvalidImportPath)
	assert.Contains(t, diagnostics[0].Message, "without an import loader")
}

func TestImportsReportCycles(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name     string
		filename string
		entry    string
		files    map[string]string
		message  string
	}{
		{
			name:     "self import",
			filename: "main.pwk",
			entry:    schemaSource("main", "import \"main.pwk\"\n"),
			files:    nil,
			message:  "main.pwk -> main.pwk",
		},
		{
			name:     "entry named with a current directory prefix",
			filename: "././main.pwk",
			entry:    schemaSource("main", "import \"lib.pwk\"\n"),
			files:    map[string]string{"lib.pwk": schemaSource("lib", "import \"main.pwk\"\n")},
			message:  "main.pwk -> lib.pwk -> main.pwk",
		},
		{
			name:     "cycle between imported schemas",
			filename: "main.pwk",
			entry:    schemaSource("main", "import \"a.pwk\"\n"),
			files: map[string]string{
				"a.pwk": schemaSource("a", "import \"b.pwk\"\n"),
				"b.pwk": schemaSource("b", "import \"a.pwk\"\n"),
			},
			message: "a.pwk -> b.pwk -> a.pwk",
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			_, err := parseWithImports(t, testCase.filename, testCase.entry, newMemoryLoader(testCase.files), parser.ParseOptions{})
			diagnostics := requireDiagnosticCodes(t, err, schema.CodeImportCycle)
			assert.Contains(t, diagnostics[0].Message, testCase.message)
		})
	}
}

func TestImportsReportFailedFileOnce(t *testing.T) {
	t.Parallel()
	loader := newMemoryLoader(map[string]string{
		"a.pwk":      schemaSource("a", "import \"broken.pwk\"\nimport \"missing.pwk\"\n"),
		"b.pwk":      schemaSource("b", "import \"broken.pwk\"\nimport \"missing.pwk\"\n"),
		"broken.pwk": schemaSource("broken", "type {\n"),
	})
	entry := schemaSource("main", "import \"a.pwk\"\nimport \"b.pwk\"\n")
	_, err := parseWithImports(t, "main.pwk", entry, loader, parser.ParseOptions{})
	diagnostics := requireDiagnosticCodes(t, err, schema.CodeUnresolvedImport, schema.CodeSyntax)
	assert.Equal(t, 1, loader.loads["missing.pwk"])
	assert.Equal(t, 1, loader.loads["broken.pwk"])
	unresolved := 0
	for _, diagnostic := range diagnostics {
		if diagnostic.Code == schema.CodeUnresolvedImport {
			unresolved++
		}
		if diagnostic.Code == schema.CodeSyntax {
			assert.Equal(t, "broken.pwk", diagnostic.Position.File, "imported syntax errors keep their own file")
		}
	}
	assert.Equal(t, 1, unresolved)
}

func TestImportsRejectEmitBlockInImportedSchema(t *testing.T) {
	t.Parallel()
	loader := newMemoryLoader(map[string]string{
		"lib.pwk": schemaSource("lib", "emit {\n\tverify_on_encode true\n}\n\ntype L record {\n\tA uint32\n}\n"),
	})
	entry := schemaSource("main", "import \"lib.pwk\"\n\n@root\ntype R record {\n\tL L\n}\n")
	_, err := parseWithImports(t, "main.pwk", entry, loader, parser.ParseOptions{})
	diagnostics := requireDiagnosticCodes(t, err, schema.CodeImportedEmitBlock)
	assert.Equal(t, "lib.pwk", diagnostics[0].Position.File)
}

func TestImportsEnforceLimits(t *testing.T) {
	t.Parallel()
	chain := map[string]string{
		"a.pwk": schemaSource("a", "import \"b.pwk\"\n\ntype A record {\n\tX uint32\n}\n"),
		"b.pwk": schemaSource("b", "import \"c.pwk\"\n\ntype B record {\n\tX uint32\n}\n"),
		"c.pwk": schemaSource("c", "type C record {\n\tX uint32\n\tY uint32\n}\n"),
	}
	entry := schemaSource("main", "import \"a.pwk\"\n\ntype M record {\n\tX uint32\n}\n")
	testCases := []struct {
		name    string
		options parser.ParseOptions
		message string
	}{
		{name: "import depth", options: parser.ParseOptions{MaxImportDepth: 2}, message: "import depth"},
		{name: "imported file count", options: parser.ParseOptions{MaxImportedFiles: 2}, message: "file count"},
		{name: "total bytes", options: parser.ParseOptions{MaxTotalSchemaBytes: len(entry) + 10}, message: "bytes"},
		{name: "total declarations", options: parser.ParseOptions{MaxDeclarations: 3}, message: "declaration count"},
		{name: "total fields", options: parser.ParseOptions{MaxFields: 4}, message: "field and variant count"},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			_, err := parseWithImports(t, "main.pwk", entry, newMemoryLoader(chain), testCase.options)
			diagnostics := requireDiagnosticCodes(t, err, schema.CodeLimit)
			assert.ErrorIs(t, err, parser.ErrLimitExceeded)
			assert.Contains(t, diagnostics[0].Message, testCase.message)
		})
	}
}

func TestImportsPassRemainingBudgetToLoader(t *testing.T) {
	t.Parallel()
	library := schemaSource("lib", "type L record {\n\tA uint32\n}\n")
	entry := schemaSource("main", "import \"lib.pwk\"\n\n@root\ntype R record {\n\tL L\n}\n")

	t.Run("within budget", func(t *testing.T) {
		t.Parallel()
		loader := &budgetLoader{memoryLoader: *newMemoryLoader(map[string]string{"lib.pwk": library}), budgets: nil}
		_, err := parseWithImports(t, "main.pwk", entry, loader, parser.ParseOptions{MaxTotalSchemaBytes: 4096})
		require.NoError(t, err)
		assert.Equal(t, []int{4096 - len(entry)}, loader.budgets)
	})

	t.Run("over budget keeps the limit sentinel", func(t *testing.T) {
		t.Parallel()
		loader := &budgetLoader{memoryLoader: *newMemoryLoader(map[string]string{"lib.pwk": library}), budgets: nil}
		_, err := parseWithImports(t, "main.pwk", entry, loader, parser.ParseOptions{MaxTotalSchemaBytes: len(entry) + 4})
		requireDiagnosticCodes(t, err, schema.CodeLimit)
		assert.ErrorIs(t, err, parser.ErrLimitExceeded)
	})

	t.Run("plain loader limit error keeps the limit sentinel", func(t *testing.T) {
		t.Parallel()
		loader := newMemoryLoader(nil)
		loader.err = fmt.Errorf("%w: too big", parser.ErrLimitExceeded)
		_, err := parseWithImports(t, "main.pwk", entry, loader, parser.ParseOptions{})
		requireDiagnosticCodes(t, err, schema.CodeLimit)
		assert.ErrorIs(t, err, parser.ErrLimitExceeded)
	})
}

func TestImportsStopOnCancellation(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancelCause(t.Context())
	defer cancel(nil)
	cause := errors.New("stop loading")
	entry := schemaSource("main", "import \"lib.pwk\"\n")
	_, err := parser.ParseContext(ctx, "main.pwk", []byte(entry), parser.ParseOptions{
		ImportLoader: &cancellingLoader{cancel: cancel, cause: cause},
	})
	require.ErrorIs(t, err, cause)
}

func TestImportsCapDiagnostics(t *testing.T) {
	t.Parallel()
	var imports strings.Builder
	for index := range 10 {
		fmt.Fprintf(&imports, "import \"../bad%d.pwk\"\n", index)
	}
	entry := schemaSource("main", imports.String())
	_, err := parseWithImports(t, "main.pwk", entry, newMemoryLoader(nil), parser.ParseOptions{MaxDiagnostics: 3})
	diagnostics := requireDiagnosticCodes(t, err, schema.CodeInvalidImportPath)
	assert.LessOrEqual(t, len(diagnostics), 3)
}

func TestImportSyntaxErrors(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name   string
		source string
		text   string
	}{
		{
			name:   "missing quoted path",
			source: schemaSource("main", "import lib 42\n\ntype R record {\n\tA uint32\n}\n"),
			text:   "expected quoted import path",
		},
		{
			name:   "import after a declaration",
			source: schemaSource("main", "type R record {\n\tA uint32\n}\n\nimport \"lib.pwk\"\n"),
			text:   "import statement must appear before",
		},
		{
			name:   "qualified type without a name",
			source: schemaSource("main", "type R record {\n\tA lib.\n}\n"),
			text:   "imported type name",
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			_, err := parser.ParseContext(t.Context(), "main.pwk", []byte(testCase.source), parser.ParseOptions{})
			diagnostics := requireDiagnosticCodes(t, err, schema.CodeSyntax)
			assert.Contains(t, diagnostics[0].Message, testCase.text)
		})
	}
}

func BenchmarkImportsResolveManyReferences(b *testing.B) {
	files := make(map[string]string, parser.DefaultMaxImportedFiles)
	var imports strings.Builder
	for index := range parser.DefaultMaxImportedFiles {
		path := fmt.Sprintf("m%d.pwk", index)
		files[path] = schemaSource(fmt.Sprintf("m%d", index), fmt.Sprintf("type M%d record {\n\tA uint32\n}\n", index))
		fmt.Fprintf(&imports, "import %q\n", path)
	}
	var fields strings.Builder
	for index := range 20_000 {
		fmt.Fprintf(&fields, "\tF%d M%d\n", index, index%parser.DefaultMaxImportedFiles)
	}
	entry := []byte(schemaSource("main", imports.String()+"\n@root\ntype R record {\n"+fields.String()+"}\n"))
	loader := newMemoryLoader(files)
	b.ReportAllocs()
	for b.Loop() {
		_, err := parser.ParseContext(b.Context(), "main.pwk", entry, parser.ParseOptions{ImportLoader: loader})
		if err != nil {
			b.Fatal(err)
		}
	}
}
