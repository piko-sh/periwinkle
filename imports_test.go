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
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle"
)

func TestSchemaImportsUnaliasedAliasedDiamondAndSymbols(t *testing.T) {
	t.Parallel()

	const commonSpan = `package common

schema span

type Span struct {
	Start uint32
	End   uint32
}
`
	const commonDiag = `package common

schema diagnostics

import "common/span.pwk"

@root
type Diagnostic record {
	Code    string
	Message string
	Range   Span
}
`
	const commonMeta = `package common

schema meta

import "common/span.pwk"

type Entry record {
	Key   string
	Range Span
}
`
	const entrySchema = `package ast

schema template_ast

import "common/diagnostics.pwk"
import meta "common/meta.pwk"

type Entry record {
	Label string
}

@root
type Module record {
	Diagnostics []Diagnostic
	Local       Entry
	Meta        meta.Entry
}
`

	loader := newMapLoader(t, map[string][]byte{
		"common/span.pwk":        []byte(commonSpan),
		"common/diagnostics.pwk": []byte(commonDiag),
		"common/meta.pwk":        []byte(commonMeta),
	})

	parsed, err := periwinkle.ParseNamed("module.pwk", []byte(entrySchema), periwinkle.WithImportLoader(loader))
	require.NoError(t, err)
	assert.Empty(t, periwinkle.Vet(parsed))
	assert.Equal(t, []string{"Module"}, parsed.Roots())

	declarations := parsed.Declarations()
	fileByName := make(map[string]string, len(declarations))
	for _, declaration := range declarations {
		fileByName[declaration.Name] = declaration.Position.File
	}
	assert.Equal(t, "module.pwk", fileByName["Module"])
	assert.Equal(t, "module.pwk", fileByName["Entry"])
	assert.Equal(t, "common/diagnostics.pwk", fileByName["Diagnostic"])
	assert.Equal(t, "common/span.pwk", fileByName["Span"])
	assert.Equal(t, "common/meta.pwk", fileByName["Meta_Entry"])

	resultA, err := periwinkle.GenerateWithDiagnosticsContext(t.Context(), parsed, periwinkle.WithEmitDigest(true), periwinkle.WithEmitJSONInspect(true))
	require.NoError(t, err)
	assert.Empty(t, resultA.Diagnostics)
	require.NotEmpty(t, resultA.Files)

	resultB, err := periwinkle.GenerateWithDiagnosticsContext(t.Context(), parsed, periwinkle.WithEmitDigest(true), periwinkle.WithEmitJSONInspect(true))
	require.NoError(t, err)
	assert.Equal(t, resultA.Files, resultB.Files)
}

func TestSchemaImportFormattingCanonicalOrder(t *testing.T) {
	t.Parallel()

	const unformatted = `package app

schema app

import z "z/types.pwk"
import "a/common.pwk"

@root
type Root record {
	A Common
	Z z.Item
}
`
	formatted, err := periwinkle.Format([]byte(unformatted))
	require.NoError(t, err)
	expected := `package app

schema app

import "a/common.pwk"
import z "z/types.pwk"

@root
type Root record {
	A Common
	Z z.Item
}
`
	assert.Equal(t, expected, string(formatted))
	formattedAgain, err := periwinkle.Format(formatted)
	require.NoError(t, err)
	assert.Equal(t, string(formatted), string(formattedAgain))
}

func TestSchemaImportDiagnostics(t *testing.T) {
	t.Parallel()

	extractCodes := func(t *testing.T, err error) []string {
		t.Helper()
		var parseErr *periwinkle.ParseError
		require.ErrorAs(t, err, &parseErr)
		codes := make([]string, 0, len(parseErr.Diagnostics))
		for _, diagnostic := range parseErr.Diagnostics {
			codes = append(codes, diagnostic.Code)
		}
		return codes
	}

	t.Run("P070 cyclic import", func(t *testing.T) {
		t.Parallel()
		loader := newMapLoader(t, map[string][]byte{
			"a.pwk": []byte("package p\nschema a\nimport \"b.pwk\"\ntype A record { X uint32 }\n"),
			"b.pwk": []byte("package p\nschema b\nimport \"a.pwk\"\ntype B record { Y uint32 }\n"),
		})
		_, err := periwinkle.ParseNamed("a.pwk", []byte("package p\nschema a\nimport \"b.pwk\"\n@root\ntype Root record { B B }\n"), periwinkle.WithImportLoader(loader))
		assert.Contains(t, extractCodes(t, err), "P070")
	})

	t.Run("P071 invalid paths and missing loader", func(t *testing.T) {
		t.Parallel()
		for _, badPath := range []string{"../escape.pwk", "/abs.pwk", `a\\b.pwk`, ""} {
			source := "package p\nschema s\nimport \"" + badPath + "\"\n@root\ntype Root record { X uint32 }\n"
			_, err := periwinkle.Parse([]byte(source), periwinkle.WithImportLoader(newMapLoader(t, nil)))
			assert.Contains(t, extractCodes(t, err), "P071", "path=%q", badPath)
		}
		_, err := periwinkle.Parse([]byte("package p\nschema s\nimport \"common.pwk\"\n@root\ntype Root record { X uint32 }\n"))
		assert.Contains(t, extractCodes(t, err), "P071")
	})

	t.Run("P072 unresolved file and unknown alias or symbol", func(t *testing.T) {
		t.Parallel()
		loader := newMapLoader(t, map[string][]byte{
			"common.pwk": []byte("package p\nschema c\ntype Known struct { X uint32 }\n"),
		})
		_, err := periwinkle.Parse([]byte("package p\nschema s\nimport \"missing.pwk\"\n@root\ntype Root record { X uint32 }\n"), periwinkle.WithImportLoader(loader))
		assert.Contains(t, extractCodes(t, err), "P072")

		_, err = periwinkle.Parse([]byte("package p\nschema s\nimport c \"common.pwk\"\n@root\ntype Root record { X c.Unknown }\n"), periwinkle.WithImportLoader(loader))
		assert.Contains(t, extractCodes(t, err), "P072")

		_, err = periwinkle.Parse([]byte("package p\nschema s\n@root\ntype Root record { X nope.Known }\n"), periwinkle.WithImportLoader(loader))
		assert.Contains(t, extractCodes(t, err), "P072")
	})

	t.Run("P073 bare collision and duplicate alias", func(t *testing.T) {
		t.Parallel()
		loader := newMapLoader(t, map[string][]byte{
			"a.pwk": []byte("package p\nschema a\ntype Shared struct { X uint32 }\n"),
			"b.pwk": []byte("package p\nschema b\ntype Shared struct { Y uint32 }\n"),
		})
		_, err := periwinkle.Parse([]byte("package p\nschema s\nimport \"a.pwk\"\nimport \"b.pwk\"\n@root\ntype Root record { S Shared }\n"), periwinkle.WithImportLoader(loader))
		assert.Contains(t, extractCodes(t, err), "P073")

		_, err = periwinkle.Parse([]byte("package p\nschema s\nimport dup \"a.pwk\"\nimport dup \"b.pwk\"\n@root\ntype Root record { S dup.Shared }\n"), periwinkle.WithImportLoader(loader))
		assert.Contains(t, extractCodes(t, err), "P073")
	})
}

func TestSchemaImportLimitsAndRootLoader(t *testing.T) {
	t.Parallel()

	t.Run("depth and file and byte caps", func(t *testing.T) {
		t.Parallel()
		loader := newMapLoader(t, map[string][]byte{
			"b.pwk": []byte("package p\nschema b\nimport \"c.pwk\"\ntype B struct { C C }\n"),
			"c.pwk": []byte("package p\nschema c\ntype C struct { X uint32 }\n"),
		})
		source := []byte("package p\nschema a\nimport \"b.pwk\"\n@root\ntype Root record { B B }\n")

		_, err := periwinkle.Parse(source, periwinkle.WithImportLoader(loader), periwinkle.WithMaxImportDepth(1))
		require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)

		_, err = periwinkle.Parse(source, periwinkle.WithImportLoader(loader), periwinkle.WithMaxImportedFiles(1))
		require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)

		_, err = periwinkle.Parse(source, periwinkle.WithImportLoader(loader), periwinkle.WithMaxTotalSchemaBytes(len(source)+10))
		require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)
	})

	t.Run("NewRootLoader confines to os.Root", func(t *testing.T) {
		t.Parallel()
		base := t.TempDir()
		rootDirectory := filepath.Join(base, "schemas")
		require.NoError(t, os.MkdirAll(filepath.Join(rootDirectory, "common"), 0o750))
		require.NoError(t, os.WriteFile(filepath.Join(rootDirectory, "common", "id.pwk"), []byte("package common\nschema id\ntype ID struct { Raw uint64 }\n"), 0o600))
		outside := filepath.Join(base, "secret.pwk")
		require.NoError(t, os.WriteFile(outside, []byte("package s\nschema s\ntype Secret struct { X uint32 }\n"), 0o600))
		require.NoError(t, os.Symlink(outside, filepath.Join(rootDirectory, "escape.pwk")))

		root, err := os.OpenRoot(rootDirectory)
		require.NoError(t, err)
		t.Cleanup(func() { _ = root.Close() })

		loader := periwinkle.NewRootLoader(root)
		parsed, err := periwinkle.Parse([]byte("package app\nschema app\nimport \"common/id.pwk\"\n@root\ntype Root record { ID ID }\n"), periwinkle.WithImportLoader(loader))
		require.NoError(t, err)
		assert.Empty(t, periwinkle.Vet(parsed))

		_, err = periwinkle.Parse([]byte("package app\nschema app\nimport \"escape.pwk\"\n@root\ntype Root record { S Secret }\n"), periwinkle.WithImportLoader(loader))
		var parseErr *periwinkle.ParseError
		require.ErrorAs(t, err, &parseErr)
		assert.Equal(t, "P072", parseErr.Diagnostics[0].Code)
	})
}

func FuzzParseWithImports(f *testing.F) {
	f.Add("common/a.pwk", "package p\nschema a\ntype A struct { X uint32 }\n", "package p\nschema r\nimport \"common/a.pwk\"\n@root\ntype Root record { A A }\n")
	f.Add("../bad.pwk", "", "package p\nschema r\nimport \"../bad.pwk\"\n@root\ntype Root record { X uint32 }\n")
	f.Fuzz(func(t *testing.T, importPath, importedSource, entrySource string) {
		loader, err := periwinkle.NewMapLoader(map[string][]byte{importPath: []byte(importedSource)})
		if err != nil {
			return
		}
		parsed, err := periwinkle.Parse([]byte(entrySource),
			periwinkle.WithImportLoader(loader),
			periwinkle.WithMaxImportDepth(4),
			periwinkle.WithMaxImportedFiles(4),
			periwinkle.WithMaxTotalSchemaBytes(64<<10),
		)
		if err == nil && parsed != nil {
			_ = periwinkle.Vet(parsed)
		}
	})
}

func TestNewMapLoader(t *testing.T) {
	t.Parallel()

	t.Run("rejects keys that are not clean relative paths", func(t *testing.T) {
		t.Parallel()
		for _, key := range []string{"./a.pwk", "a//b.pwk", "../a.pwk", "/a.pwk", `a\b.pwk`, "c:a.pwk", "a/../b.pwk", ""} {
			loader, err := periwinkle.NewMapLoader(map[string][]byte{key: []byte("x")})
			require.Error(t, err, "key=%q", key)
			assert.Nil(t, loader)
			assert.Contains(t, err.Error(), "invalid import path")
		}
	})

	t.Run("copies the source bytes", func(t *testing.T) {
		t.Parallel()
		source := []byte("package p\nschema a\n")
		loader := newMapLoader(t, map[string][]byte{"a.pwk": source})
		source[0] = 'X'
		loaded, err := loader.LoadSchema(t.Context(), "a.pwk")
		require.NoError(t, err)
		assert.Equal(t, "package p\nschema a\n", string(loaded))
		loaded[0] = 'Y'
		again, err := loader.LoadSchema(t.Context(), "a.pwk")
		require.NoError(t, err)
		assert.Equal(t, byte('p'), again[0])
	})

	t.Run("honours the byte limit", func(t *testing.T) {
		t.Parallel()
		loader := limitedLoader(t, newMapLoader(t, map[string][]byte{"a.pwk": []byte("123456")}))
		loaded, err := loader.LoadSchemaWithLimit(t.Context(), "a.pwk", 6)
		require.NoError(t, err)
		assert.Equal(t, "123456", string(loaded))
		_, err = loader.LoadSchemaWithLimit(t.Context(), "a.pwk", 5)
		require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)
	})

	t.Run("reports missing entries, bad paths and cancellation", func(t *testing.T) {
		t.Parallel()
		loader := newMapLoader(t, nil)
		_, err := loader.LoadSchema(t.Context(), "missing.pwk")
		require.ErrorIs(t, err, fs.ErrNotExist)
		_, err = loader.LoadSchema(t.Context(), "../escape.pwk")
		require.Error(t, err)
		cancelled, cancel := context.WithCancel(t.Context())
		cancel()
		_, err = loader.LoadSchema(cancelled, "missing.pwk")
		require.ErrorIs(t, err, context.Canceled)
	})
}

func TestNewRootLoader(t *testing.T) {
	t.Parallel()

	rootDirectory := t.TempDir()
	require.NoError(t, os.Mkdir(filepath.Join(rootDirectory, "folder.pwk"), 0o750))
	require.NoError(t, os.WriteFile(filepath.Join(rootDirectory, "small.pwk"), []byte("12345"), 0o600))
	require.NoError(t, os.WriteFile(filepath.Join(rootDirectory, "large.pwk"), []byte(strings.Repeat("x", 256)), 0o600))
	root, err := os.OpenRoot(rootDirectory)
	require.NoError(t, err)
	t.Cleanup(func() { _ = root.Close() })

	t.Run("reads a file at the limit", func(t *testing.T) {
		t.Parallel()
		loaded, err := limitedLoader(t, periwinkle.NewRootLoader(root)).LoadSchemaWithLimit(t.Context(), "small.pwk", 5)
		require.NoError(t, err)
		assert.Equal(t, "12345", string(loaded))
	})

	t.Run("reports a file over the limit as a schema limit", func(t *testing.T) {
		t.Parallel()
		_, err := limitedLoader(t, periwinkle.NewRootLoader(root)).LoadSchemaWithLimit(t.Context(), "large.pwk", 32)
		require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)
		assert.Contains(t, err.Error(), "limit 32")
	})

	t.Run("parse reports an oversized import as a schema limit", func(t *testing.T) {
		t.Parallel()
		source := []byte("package p\nschema s\nimport \"large.pwk\"\n@root\ntype Root record { X uint32 }\n")
		_, err := periwinkle.Parse(source, periwinkle.WithImportLoader(periwinkle.NewRootLoader(root)), periwinkle.WithMaxSchemaBytes(len(source)+16))
		require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)
	})

	t.Run("rejects a directory", func(t *testing.T) {
		t.Parallel()
		_, err := periwinkle.NewRootLoader(root).LoadSchema(t.Context(), "folder.pwk")
		require.Error(t, err)
		assert.Contains(t, err.Error(), "not a regular file")
	})

	t.Run("rejects escaping and malformed paths", func(t *testing.T) {
		t.Parallel()
		loader := periwinkle.NewRootLoader(root)
		for _, importPath := range []string{"../small.pwk", "/small.pwk", `folder\\small.pwk`, "./small.pwk", ""} {
			_, err := loader.LoadSchema(t.Context(), importPath)
			require.Error(t, err, "path=%q", importPath)
		}
	})

	t.Run("reports a missing root and cancellation", func(t *testing.T) {
		t.Parallel()
		_, err := periwinkle.NewRootLoader(nil).LoadSchema(t.Context(), "small.pwk")
		require.Error(t, err)
		cancelled, cancel := context.WithCancel(t.Context())
		cancel()
		_, err = periwinkle.NewRootLoader(root).LoadSchema(cancelled, "small.pwk")
		require.ErrorIs(t, err, context.Canceled)
	})
}

func BenchmarkParseWithImports(b *testing.B) {
	files := make(map[string][]byte, 16)
	files["leaf.pwk"] = []byte("package shared\nschema leaf\ntype Leaf struct {\n\tA uint64\n\tB uint32\n}\n")
	for index := range 14 {
		var builder strings.Builder
		fmt.Fprintf(&builder, "package shared\nschema m%d\nimport \"leaf.pwk\"\n", index)
		fmt.Fprintf(&builder, "type Rec%d record {\n\tID uint64\n\tL Leaf\n}\n", index)
		files[fmt.Sprintf("m%d.pwk", index)] = []byte(builder.String())
	}
	var root strings.Builder
	root.WriteString("package main_pwk\nschema main\n")
	for index := range 14 {
		fmt.Fprintf(&root, "import m%d \"m%d.pwk\"\n", index, index)
	}
	root.WriteString("@root\ntype Root record {\n\tID uint64\n")
	for index := range 14 {
		fmt.Fprintf(&root, "\tR%d ?m%d.Rec%d\n", index, index, index)
	}
	root.WriteString("}\n")
	rootBytes := []byte(root.String())
	loader := newMapLoader(b, files)

	b.ReportAllocs()
	for b.Loop() {
		if _, err := periwinkle.Parse(rootBytes, periwinkle.WithImportLoader(loader)); err != nil {
			b.Fatal(err)
		}
	}
}

type limitedSchemaLoader interface {
	LoadSchemaWithLimit(ctx context.Context, importPath string, maxBytes int) ([]byte, error)
}

func limitedLoader(tb testing.TB, loader periwinkle.SchemaLoader) limitedSchemaLoader {
	tb.Helper()
	limited, ok := loader.(limitedSchemaLoader)
	require.True(tb, ok, "loader has no LoadSchemaWithLimit method")
	return limited
}

func newMapLoader(tb testing.TB, files map[string][]byte) periwinkle.SchemaLoader {
	tb.Helper()
	loader, err := periwinkle.NewMapLoader(files)
	require.NoError(tb, err)
	return loader
}
