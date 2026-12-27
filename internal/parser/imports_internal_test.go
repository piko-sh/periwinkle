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

package parser

import (
	"context"
	"errors"
	"fmt"
	"io"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

type importBudgetFixture struct {
	files   map[string][]byte
	trace   []string
	budgets []int
	cancel  context.CancelCauseFunc
	cause   error
	err     error
}

func (l *importBudgetFixture) LoadSchema(ctx context.Context, path string) ([]byte, error) {
	return l.LoadSchemaWithLimit(ctx, path, -1)
}

func (l *importBudgetFixture) LoadSchemaWithLimit(_ context.Context, path string, budget int) ([]byte, error) {
	l.trace = append(l.trace, path)
	l.budgets = append(l.budgets, budget)
	if l.cancel != nil {
		l.cancel(l.cause)
	}
	return l.files[path], l.err
}

func TestImportRootBudget(t *testing.T) {
	t.Parallel()
	valid := []byte("package p\nschema main\n")
	for _, sample := range []struct {
		source []byte
		one    int
		total  int
		limit  int
	}{
		{valid, len(valid), len(valid), 0},
		{valid, len(valid), len(valid) - 1, len(valid) - 1},
		{[]byte{0xff, 0xff}, 10, 1, 1},
		{valid, 5, 2, 5},
	} {
		config := ParseOptions{MaxSchemaBytes: sample.one, MaxTotalSchemaBytes: sample.total}
		got, err := ParseContext(t.Context(), "main.pwk", sample.source, config)
		if sample.limit == 0 {
			assert.NoError(t, err, "the exact limit must be accepted")
			assert.NotNil(t, got)
			continue
		}
		want := fmt.Sprintf("limit %d bytes", sample.limit)
		assert.Nil(t, got, "source %q", sample.source)
		assert.ErrorIs(t, err, ErrLimitExceeded, "source %q", sample.source)
		assert.ErrorContains(t, err, want, "source %q", sample.source)
	}
}

func TestImportExhaustedBudget(t *testing.T) {
	t.Parallel()
	const child = "package p\nschema child\n"
	const root = "package p\nschema root\nimport \"a\"\nimport \"b\"\n"
	for _, sample := range []struct {
		extra   int
		trace   []string
		budgets []int
		fail    bool
	}{
		{0, nil, nil, true},
		{len(child) - 1, []string{"a"}, []int{len(child) - 1}, true},
		{len(child), []string{"a"}, []int{len(child)}, true},
		{2*len(child) - 1, []string{"a", "b"}, []int{len(root), len(child) - 1}, true},
		{2 * len(child), []string{"a", "b"}, []int{len(root), len(child)}, false},
	} {
		loader := &importBudgetFixture{files: map[string][]byte{"a": []byte(child), "b": []byte(child)}}
		options := ParseOptions{ImportLoader: loader, MaxSchemaBytes: len(root), MaxTotalSchemaBytes: len(root) + sample.extra}
		got, err := ParseContext(t.Context(), "main.pwk", []byte(root), options)
		assert.Equal(t, sample.fail, errors.Is(err, ErrLimitExceeded), "extra=%d error=%v", sample.extra, err)
		assert.Equal(t, sample.fail, got == nil, "extra=%d error=%v", sample.extra, err)
		assert.Equal(t, sample.trace, loader.trace, "loaded files for extra=%d", sample.extra)
		assert.Equal(t, sample.budgets, loader.budgets, "byte budgets for extra=%d", sample.extra)
	}
}

func TestImportDepthThroughCachedModule(t *testing.T) {
	t.Parallel()
	for _, path := range []string{"shared", "sibling"} {
		for _, order := range []string{"import \"shared\"\nimport \"sibling\"\n", "import \"sibling\"\nimport \"shared\"\n"} {
			for _, nested := range []bool{false, true} {
				files := map[string][]byte{
					"shared":  []byte("package p\nschema shared\n"),
					"sibling": []byte("package p\nschema sibling\n"),
					"leaf":    []byte("package p\nschema leaf\n"),
				}
				other := "sibling"
				if path == other {
					other = "shared"
				}
				files[other] = append(files[other], []byte("import scoped \""+path+"\"\n")...)
				depth := 2
				if nested {
					files[path] = append(files[path], []byte("import \"leaf\"\n")...)
					depth++
				}
				root := []byte("package p\nschema root\n" + order)
				for _, limit := range []int{depth - 1, depth} {
					loader := &importBudgetFixture{files: files}
					options := ParseOptions{ImportLoader: loader, MaxImportDepth: limit}
					got, err := ParseContext(t.Context(), "entry", root, options)
					reject := limit < depth
					label := fmt.Sprintf("first=%q order=%q depth=%d limit=%d error=%v", path, order, depth, limit, err)
					assert.Equal(t, reject, got == nil, label)
					assert.Equal(t, reject, errors.Is(err, ErrLimitExceeded), label)
					if !reject {
						assert.Len(t, loader.trace, depth, label)
					}
				}
			}
		}
	}
}

func TestImportLoaderFailureAndCancellation(t *testing.T) {
	t.Parallel()
	const child = "package p\nschema child\n"
	const root = "package p\nschema root\nimport \"a\"\n"
	cause := errors.New("stop after read")
	for _, sample := range []struct {
		failure error
		cancel  bool
		want    error
	}{
		{nil, true, cause},
		{io.ErrUnexpectedEOF, true, cause},
		{io.ErrUnexpectedEOF, false, ErrSyntax},
		{fmt.Errorf("read: %w", ErrLimitExceeded), false, ErrLimitExceeded},
		{nil, false, ErrLimitExceeded},
	} {
		ctx, cancel := context.WithCancelCause(t.Context())
		loader := &importBudgetFixture{files: map[string][]byte{"a": []byte(child)}, cause: cause, err: sample.failure}
		if sample.cancel {
			loader.cancel = cancel
		}
		options := ParseOptions{ImportLoader: loader, MaxTotalSchemaBytes: len(root) + len(child) - 1}
		got, err := ParseContext(ctx, "entry", []byte(root), options)
		cancel(nil)
		assert.Nil(t, got, "cancel=%t failure=%v", sample.cancel, sample.failure)
		assert.ErrorIs(t, err, sample.want, "cancel=%t failure=%v", sample.cancel, sample.failure)
		assert.Equal(t, []string{"a"}, loader.trace, "cancel=%t failure=%v", sample.cancel, sample.failure)
		if failure, ok := errors.AsType[*ParseError](err); ok && assert.Len(t, failure.Diagnostics, 1) {
			assert.Equal(t, "entry", failure.Diagnostics[0].Position.File)
		}
	}
}

func TestImportPathControls(t *testing.T) {
	t.Parallel()
	for character := rune(0); character <= 0x9f; character++ {
		if character >= 0x20 && character < 0x7f {
			continue
		}
		clean, ok := ValidateImportPath("a/" + string(character) + "b")
		require.False(t, ok, "accepted control %U", character)
		require.Empty(t, clean, "path with control %U", character)
	}
	for _, path := range []string{"valid/\u00a0", "valid/\ufffd", "tål/ß.pwk"} {
		clean, ok := ValidateImportPath(path)
		assert.True(t, ok, "rejected %q", path)
		assert.Equal(t, path, clean)
	}
}

//rocq:ensures result claim=P-SCHEMA-IMPORTS
func probeCanceledImport(payload []byte, readFailure bool) bool {
	ctx, cancel := context.WithCancelCause(context.Background())
	defer cancel(nil)
	cause := errors.New("stop before charging the import")
	loader := &importBudgetFixture{files: map[string][]byte{"child": payload}, cancel: cancel, cause: cause}
	if readFailure {
		loader.err = io.ErrUnexpectedEOF
	}
	entry := newParsedModule("root", &schema.Schema{})
	resolver := newImportResolver(entry, 1, ParseOptions{ImportLoader: loader, MaxTotalSchemaBytes: 2}.normalised())
	err := resolver.fetchAndParse(ctx, "child", schema.Position{}, 1)
	return errors.Is(err, cause) && slices.Equal(loader.budgets, []int{1}) &&
		resolver.totalBytes == 1 && resolver.importedFiles == 1 && len(resolver.failed) == 0 &&
		len(resolver.diagnostics) == 0 && !resolver.limitExceeded && len(resolver.modules) == 1
}

func TestImportCancellationBeforeCharging(t *testing.T) {
	t.Parallel()
	for _, data := range [][]byte{nil, {}, []byte("x"), []byte("package p\nschema child\n")} {
		for _, failed := range []bool{false, true} {
			require.True(t, probeCanceledImport(data, failed), "bytes=%d failed=%t", len(data), failed)
		}
	}
}

//rocq:ensures result claim=P-PARSER-LIMITS,P-SCHEMA-IMPORTS
func probeImportRootBudget(one, total uint8, malformed, cancelled bool) bool {
	source := []byte("package doc\nschema doc\n")
	if malformed {
		source[0] = 0xff
	}
	ctx, cancel := context.WithCancelCause(context.Background())
	defer cancel(nil)
	if cancelled {
		cancel(io.ErrClosedPipe)
	}
	options := ParseOptions{MaxSchemaBytes: int(one), MaxTotalSchemaBytes: int(total)}
	parsed, err := ParseContext(ctx, "entry.pwk", source, options)
	if cancelled {
		return parsed == nil && errors.Is(err, io.ErrClosedPipe)
	}
	exceeded := 0
	switch {
	case one > 0 && int(one) < len(source):
		exceeded = int(one)
	case total > 0 && int(total) < len(source):
		exceeded = int(total)
	case malformed:
		return parsed == nil && errors.Is(err, ErrInvalidUTF8)
	default:
		return err == nil && parsed != nil && parsed.Name == "doc"
	}
	return parsed == nil && errors.Is(err, ErrLimitExceeded) && strings.Contains(err.Error(), fmt.Sprintf("limit %d bytes", exceeded))
}

func TestImportRootBudgetProbe(t *testing.T) {
	t.Parallel()
	for one := range uint8(26) {
		for total := range uint8(26) {
			for _, malformed := range []bool{false, true} {
				for _, cancelled := range []bool{false, true} {
					if !probeImportRootBudget(one, total, malformed, cancelled) {
						require.Failf(t, "the root budget differs", "per file %d total %d malformed=%v cancelled=%v", one, total, malformed, cancelled)
					}
				}
			}
		}
	}
}

type staticMapLoader map[string][]byte

func (m staticMapLoader) LoadSchema(_ context.Context, path string) ([]byte, error) {
	data, ok := m[path]
	if !ok {
		return nil, errors.New("not found")
	}
	return data, nil
}

func TestImportResolverEnforcesCumulativeTokenLimit(t *testing.T) {
	t.Parallel()
	loader := staticMapLoader{
		"a.pwk": []byte("package p\nschema a\ntype A struct {\n\tX uint32\n\tY uint32\n\tZ uint32\n}\n"),
		"b.pwk": []byte("package p\nschema b\ntype B struct {\n\tX uint32\n\tY uint32\n\tZ uint32\n}\n"),
	}
	entry := []byte("package p\nschema entry\nimport \"a.pwk\"\nimport \"b.pwk\"\n@root\ntype R record {\n\tA A\n\tB B\n}\n")
	_, err := ParseContext(t.Context(), "entry.pwk", entry, ParseOptions{
		ImportLoader: loader,
		MaxTokens:    40,
	})
	require.ErrorIs(t, err, ErrLimitExceeded)
}

func TestRewriteNamedTypeIgnoresFailedAliasScope(t *testing.T) {
	t.Parallel()
	entry := &parsedModule{
		key:     "entry.pwk",
		aliases: map[string]string{"bad": "missing.pwk"},
		schema:  &schema.Schema{},
	}
	resolver := newImportResolver(entry, 0, ParseOptions{}.normalised())
	expr := &schema.TypeExpression{Kind: schema.TypeNamed, Qualifier: "bad", Name: "T"}
	require.NotPanics(t, func() {
		resolver.rewriteNamedType(entry, expr)
	})
}
