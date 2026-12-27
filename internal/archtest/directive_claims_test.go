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

package archtest_test

import (
	"bytes"
	"fmt"
	"go/scanner"
	"go/token"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func checkDirectiveClaims(file string, data []byte, claims map[string]bool) error {
	if !bytes.Contains(data, []byte("claim=")) {
		return nil
	}
	source := token.NewFileSet().AddFile(file, -1, len(data))
	var lex scanner.Scanner
	var first error
	lex.Init(source, data, func(pos token.Position, message string) {
		if first == nil {
			first = fmt.Errorf("%w: %s: %s", errMalformedCatalogue, pos, message)
		}
	}, scanner.ScanComments)
	generator := strings.HasPrefix(file, "internal/codegen/") && !strings.HasSuffix(file, "_test.go")
	for {
		p, kind, raw := lex.Scan()
		if kind == token.EOF {
			return first
		}
		if !strings.Contains(raw, "claim=") {
			continue
		}
		switch {
		case kind == token.COMMENT && strings.HasPrefix(raw, "//rocq:"):
		case kind == token.STRING && generator:
			unquoted, err := strconv.Unquote(raw)
			if err != nil {
				return err
			}
			raw = unquoted
		default:
			continue
		}
		for field := range strings.FieldsSeq(raw) {
			values, found := strings.CutPrefix(field, "claim=")
			if !found {
				continue
			}
			for id := range strings.SplitSeq(values, ",") {
				if !claims[id] {
					return fmt.Errorf("%w: %s refers to unknown claim %q", errMissingEvidence, source.PositionFor(p, false), id)
				}
			}
		}
	}
}

func TestDirectiveClaims(t *testing.T) {
	t.Parallel()
	data, err := os.ReadFile(filepath.Join(repositoryRoot, filepath.FromSlash(catalogueFile)))
	require.NoError(t, err)
	c, err := decodeCatalogue(data)
	require.NoError(t, err)
	claims := make(map[string]bool)
	for _, section := range c.Sections {
		for _, entry := range section.Claims {
			claims[entry.ID] = true
		}
	}
	for _, file := range repositoryFiles(t, repositoryRoot) {
		if !strings.HasSuffix(file, ".go") {
			continue
		}
		source, err := os.ReadFile(filepath.Join(repositoryRoot, filepath.FromSlash(file)))
		require.NoError(t, err)
		assert.NoError(t, checkDirectiveClaims(file, source, claims), "every directive must cite a known claim")
	}
}

func TestDirectiveClaimControls(t *testing.T) {
	t.Parallel()
	names := map[string]bool{"P-WIRE-HEADER": true, "P-WIRE-DIR": true}
	good := []byte("package sample\n//rocq:ensures result claim=P-WIRE-HEADER,P-WIRE-DIR\nfunc a()bool{return true}\n")
	require.NoError(t, checkDirectiveClaims("a.go", good, names))
	for _, bad := range []string{"", "P-WIRE", "P-WIRE-HEADER,", "P-WIRE-HEADER,P-MISSING"} {
		invalid := bytes.Replace(good, []byte("P-WIRE-HEADER,P-WIRE-DIR"), []byte(bad), 1)
		require.ErrorIs(t, checkDirectiveClaims("a_test.go", invalid, names), errMissingEvidence)
	}
	literal := []byte("package sample\nconst sample = \"//rocq:inline claim=P-MISSING\"\n")
	for _, file := range []string{"a.go", "a_test.go", "internal/codegen/emit_test.go"} {
		require.NoError(t, checkDirectiveClaims(file, literal, names))
	}
	require.ErrorIs(t, checkDirectiveClaims("internal/codegen/emit.go", literal, names), errMissingEvidence)
}

func leadingGrades(c *catalogue) map[string]int {
	counts := make(map[string]int)
	for i := range c.Sections {
		for _, entry := range c.Sections[i].Claims {
			for _, g := range c.Grades {
				if slices.Contains(entry.Grades, g.ID) {
					counts[g.ID]++
					break
				}
			}
		}
	}
	return counts
}

func TestDirectiveGradeSummary(t *testing.T) {
	t.Parallel()
	data, err := os.ReadFile(filepath.Join(repositoryRoot, filepath.FromSlash(catalogueFile)))
	require.NoError(t, err)
	c, err := decodeCatalogue(data)
	require.NoError(t, err)
	doc, err := os.ReadFile(filepath.Join(repositoryRoot, "docs", "reference", "verification-evidence.md"))
	require.NoError(t, err)
	counts := leadingGrades(c)
	observed := make(map[string]int)
	for row := range strings.Lines(string(doc)) {
		fields := strings.Split(row, "|")
		if len(fields) != 5 {
			continue
		}
		mark := strings.TrimSpace(fields[1])
		if len(mark) != 1 {
			continue
		}
		_, duplicate := observed[mark]
		require.False(t, duplicate, "duplicate evidence row %s", mark)
		n, err := strconv.Atoi(strings.TrimSpace(fields[3]))
		require.NoError(t, err)
		observed[mark] = n
	}
	require.Equal(t, counts, observed)
	total := 0
	for _, s := range c.Sections {
		total += len(s.Claims)
	}
	require.Contains(t, string(doc), fmt.Sprintf("%d of the %d claims", counts["S"]+counts["K"], total))
}

func TestDirectiveGradeOrder(t *testing.T) {
	t.Parallel()
	c := &catalogue{Grades: []grade{{ID: "K"}, {ID: "C"}, {ID: "N"}, {ID: "T"}}, Sections: []section{
		{Claims: []claim{{Grades: []string{"T", "N", "C"}}, {Grades: []string{"T"}}}},
		{Claims: []claim{{Grades: []string{"K", "C", "T"}}, {Grades: []string{"T", "C"}}}},
	}}
	require.Equal(t, map[string]int{"K": 1, "C": 2, "T": 1}, leadingGrades(c))
}
