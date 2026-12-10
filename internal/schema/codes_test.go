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
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

var (
	diagnosticCodePattern = regexp.MustCompile(`^P\d{3}$`)
	documentedCodeRow     = regexp.MustCompile("(?m)^\\| `(P\\d{3})` \\| ([^|]+) \\|$")
)

type diagnosticCode struct {
	name    string
	value   string
	summary string
}

func TestDiagnosticCodesAreUniqueAndWellFormed(t *testing.T) {
	t.Parallel()
	codes := readDiagnosticCodes(t)
	require.NotEmpty(t, codes)

	values := make(map[string]string, len(codes))
	summaries := make(map[string]string, len(codes))
	for _, code := range codes {
		assert.Regexp(t, diagnosticCodePattern, code.value, code.name)
		if owner, seen := values[code.value]; seen {
			assert.Failf(t, "duplicate diagnostic code", "%s and %s both use %s", owner, code.name, code.value)
		}
		values[code.value] = code.name
		require.NotEmpty(t, code.summary, "%s needs a doc comment", code.name)
		if owner, seen := summaries[code.summary]; seen {
			assert.Failf(t, "duplicate diagnostic meaning", "%s and %s share %q", owner, code.name, code.summary)
		}
		summaries[code.summary] = code.name
	}
}

func TestDiagnosticCodesAreDefinedOnlyInTheCodeTable(t *testing.T) {
	t.Parallel()
	moduleRoot := filepath.Join("..", "..")
	codeTable, err := filepath.Abs("codes.go")
	require.NoError(t, err)

	used := make(map[string]bool)
	for _, path := range libraryGoFiles(t, moduleRoot) {
		absolute, err := filepath.Abs(path)
		require.NoError(t, err)
		if absolute == codeTable {
			continue
		}
		file := parseGoFile(t, path)
		ast.Inspect(file, func(node ast.Node) bool {
			switch typed := node.(type) {
			case *ast.BasicLit:
				if typed.Kind == token.STRING {
					value, unquoteErr := strconv.Unquote(typed.Value)
					require.NoError(t, unquoteErr)
					assert.NotRegexp(t, diagnosticCodePattern, value, "%s defines a diagnostic code outside the code table", path)
				}
			case *ast.Ident:
				if strings.HasPrefix(typed.Name, "Code") {
					used[typed.Name] = true
				}
			}
			return true
		})
	}
	for _, code := range readDiagnosticCodes(t) {
		assert.True(t, used[code.name], "%s is never reported", code.name)
	}
}

func TestDiagnosticCodeTableMatchesTheDocumentation(t *testing.T) {
	t.Parallel()
	const documentPath = "docs/reference/diagnostics.md"
	documentation, err := os.ReadFile(filepath.Join("..", "..", filepath.FromSlash(documentPath)))
	require.NoError(t, err)

	documented := make(map[string]string)
	problems := make(map[string]string)
	for _, match := range documentedCodeRow.FindAllStringSubmatch(string(documentation), -1) {
		code, problem := match[1], strings.TrimSpace(match[2])
		_, seen := documented[code]
		assert.False(t, seen, "%s lists %s twice", documentPath, code)
		documented[code] = problem
		if owner, seen := problems[problem]; seen {
			assert.Failf(t, "duplicate documented meaning", "%s and %s share %q", owner, code, problem)
		}
		problems[problem] = code
	}

	defined := make(map[string]bool)
	for _, code := range readDiagnosticCodes(t) {
		defined[code.value] = true
		assert.Contains(t, documented, code.value, "%s does not list %s (%s)", documentPath, code.value, code.name)
	}
	for code := range documented {
		assert.True(t, defined[code], "%s lists %s, which no constant defines", documentPath, code)
	}
}

func readDiagnosticCodes(t *testing.T) []diagnosticCode {
	t.Helper()
	file := parseGoFile(t, "codes.go")
	var codes []diagnosticCode
	for _, declaration := range file.Decls {
		general, ok := declaration.(*ast.GenDecl)
		if !ok || general.Tok != token.CONST {
			continue
		}
		for _, specification := range general.Specs {
			value, ok := specification.(*ast.ValueSpec)
			require.True(t, ok)
			for index, name := range value.Names {
				if !strings.HasPrefix(name.Name, "Code") {
					continue
				}
				literal, ok := value.Values[index].(*ast.BasicLit)
				require.True(t, ok, "%s must be a string literal", name.Name)
				text, err := strconv.Unquote(literal.Value)
				require.NoError(t, err)
				summary := ""
				if value.Doc != nil {
					summary = strings.TrimPrefix(strings.TrimSpace(value.Doc.Text()), name.Name+" ")
				}
				codes = append(codes, diagnosticCode{name: name.Name, value: text, summary: summary})
			}
		}
	}
	return codes
}

func libraryGoFiles(t *testing.T, moduleRoot string) []string {
	t.Helper()
	var paths []string
	err := filepath.WalkDir(moduleRoot, func(path string, entry fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if entry.IsDir() {
			name := entry.Name()
			if path != moduleRoot && (name == "cmd" || name == "hack" || name == "testdata" || strings.HasPrefix(name, ".")) {
				return filepath.SkipDir
			}
			return nil
		}
		if strings.HasSuffix(path, ".go") && !strings.HasSuffix(path, "_test.go") {
			paths = append(paths, path)
		}
		return nil
	})
	require.NoError(t, err)
	require.NotEmpty(t, paths)
	return paths
}

func parseGoFile(t *testing.T, path string) *ast.File {
	t.Helper()
	file, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.ParseComments|parser.SkipObjectResolution)
	require.NoError(t, err)
	return file
}
