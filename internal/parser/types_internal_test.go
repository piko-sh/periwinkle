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

//rocq:generator *[]commentTrivia generateLeadingComments inputs=all
package parser

import (
	"context"
	"errors"
	"math"
	"strconv"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func typeInput(text string) *parser {
	options := ParseOptions{MaxTokens: 64, MaxDiagnostics: 4, MaxTypeDepth: 8}.normalised()
	lex := newLexer("input.pwk", []byte(text), options)
	ctx := context.Background()
	return &parser{lexer: lex, current: lex.nextToken(ctx), peek: lex.nextToken(ctx), options: options}
}

func generateTypeInput(mode uint8) *parser {
	examples := [...]string{"uint64", "string", "value", "Alias.Type", "Alias.", ".Type", ".Widget", ".", "[]uint64", "[8]string", "[-1]string", "[]byte", "?[]byte", "?[]int", "?map[string]T", "map[string]T", "map[", "[", "]byte", "]uint16", "// comment\nWidget", "??int", ""}
	return typeInput(examples[int(mode)%len(examples)])
}

func generateDefaultInput(mode uint8) *parser {
	examples := [...]string{"0", "1", "9223372036854775808", "0xffffffffffffffff", "18446744073709551616", "-1", "-1e4", "-9223372036854775809", "-", "-\n1", "-Word", "1.5", "3e999", "true", "false", "Variant", "\"text\"", ""}
	return typeInput(examples[int(mode)%len(examples)])
}

func generateLeadingComments(empty bool) *[]commentTrivia {
	var comments []commentTrivia
	if !empty {
		comments = []commentTrivia{{text: "// leading"}}
	}
	return &comments
}

//rocq:ensures result claim=P-PARSER-LIMITS
func probeQualifiedType(mode uint8, valid bool) bool {
	forms := [...]string{"source.", "?source.", "[]source.", "[3]source.", "map[string]source.", "map[source.", "[]map[string]source."}
	text := forms[int(mode)%len(forms)]
	if valid {
		text += "Widget"
	}
	if text == "map[source." || text == "map[source.Widget" {
		text += "]string"
	}
	p := typeInput(text)
	var leading []commentTrivia
	expression, line, ok := p.parseTypeExpression(context.Background(), 0, &leading)
	if valid {
		return ok && line == 1 && len(p.lexer.diagnostics) == 0 && p.current.kind == tokenEOF
	}
	return !ok && expression == (schema.TypeExpression{}) && len(p.lexer.diagnostics) == 1 && p.lexer.diagnostics[0].Code == schema.CodeSyntax
}

func TestQualifiedTypeFailure(t *testing.T) {
	t.Parallel()
	for mode := range uint8(7) {
		for _, valid := range []bool{false, true} {
			assert.True(t, probeQualifiedType(mode, valid), "mode=%d valid=%t", mode, valid)
		}
	}
}

//rocq:ensures result claim=P-PARSER-LIMITS
func probePositiveDefault(n uint64, hexadecimal bool) bool {
	raw := strconv.FormatUint(n, 10)
	if hexadecimal {
		raw = "0X" + strconv.FormatUint(n, 16)
	}
	p := typeInput(raw)
	value, line, ok := p.parseDefaultLiteral(context.Background())
	if !ok || line != 1 || p.current.kind != tokenEOF || len(p.lexer.diagnostics) != 0 {
		return false
	}
	if n <= math.MaxInt64 {
		return value.Kind == schema.DefaultInt && value.IntValue == int64(n) && value.UintValue == 0
	}
	return value.Kind == schema.DefaultUint && value.UintValue == n && value.IntValue == 0
}

func TestIntegerDefaultRange(t *testing.T) {
	t.Parallel()
	for _, n := range []uint64{0, 1, 7, 255, 1 << 32, math.MaxInt64 - 1, math.MaxInt64, 1 << 63, math.MaxUint64 - 1, math.MaxUint64} {
		for _, hexadecimal := range []bool{false, true} {
			assert.True(t, probePositiveDefault(n, hexadecimal), "n=%d hexadecimal=%t", n, hexadecimal)
		}
	}
	for _, raw := range []string{"18446744073709551616", "0x10000000000000000", "-9223372036854775809", "-0x8000000000000001", strings.Repeat("7", 1024)} {
		p := typeInput(raw)
		value, _, ok := p.parseDefaultLiteral(t.Context())
		assert.False(t, ok, "literal=%q", raw)
		assert.Equal(t, schema.DefaultNone, value.Kind, "literal=%q", raw)
		if assert.Len(t, p.lexer.diagnostics, 1, "literal=%q", raw) {
			assert.Equal(t, schema.CodeInvalidNumericLiteral, p.lexer.diagnostics[0].Code, "literal=%q", raw)
		}
	}
}

//rocq:ensures result claim=P-PARSER-LIMITS
func probeTypeBudget(layers uint8, mode uint8) bool {
	depth := int(layers % 13)
	text := "uint64"
	for range depth {
		switch mode % 3 {
		case 0:
			text = "[]" + text
		case 1:
			text = "[3]" + text
		case 2:
			text = "map[string]" + text
		}
	}
	p := typeInput(text)
	var leading []commentTrivia
	got, line, ok := p.parseTypeExpression(context.Background(), 0, &leading)
	if depth > p.options.MaxTypeDepth {
		return !ok && got == (schema.TypeExpression{}) && p.limitExceeded && len(p.lexer.diagnostics) == 1 && p.lexer.diagnostics[0].Code == schema.CodeLimit
	}
	if !ok || line != 1 || p.current.kind != tokenEOF || len(p.lexer.diagnostics) != 0 {
		return false
	}
	for range depth {
		switch mode % 3 {
		case 0:
			if got.Kind != schema.TypeSlice || got.Element == nil {
				return false
			}
			got = *got.Element
		case 1:
			if got.Kind != schema.TypeArray || got.ArrayLength != 3 || got.Element == nil {
				return false
			}
			got = *got.Element
		case 2:
			if got.Kind != schema.TypeMap || got.Key == nil || got.Key.Kind != schema.TypeString || got.Value == nil {
				return false
			}
			got = *got.Value
		}
	}
	return got.Kind == schema.TypeScalar && got.Scalar == schema.ScalarU64
}

func TestTypeBudgetReceipts(t *testing.T) {
	t.Parallel()
	for depth := range uint8(13) {
		for mode := range uint8(3) {
			require.True(t, probeTypeBudget(depth, mode), "depth=%d mode=%d", depth, mode)
		}
	}
}

//rocq:ensures result claim=P-PARSER-LIMITS
func probeSignedDefault(n int64, hexadecimal bool) bool {
	literal := strconv.FormatInt(n, 10)
	if hexadecimal {
		digits := strconv.FormatInt(n, 16)
		literal = "0X" + digits
		if rest, ok := strings.CutPrefix(digits, "-"); ok {
			literal = "-0x" + rest
		}
	}
	p := typeInput(literal)
	value, end, ok := p.parseSignedInt64(context.Background(), "test number")
	if !ok || end != 1 || n != value || p.current.kind != tokenEOF || len(p.lexer.diagnostics) != 0 {
		return false
	}
	p = typeInput(literal)
	def, end, ok := p.parseDefaultLiteral(context.Background())
	return ok && end == 1 && def.Kind == schema.DefaultInt && def.IntValue == n && p.current.kind == tokenEOF && len(p.lexer.diagnostics) == 0
}

func TestSignedIntegerReceipts(t *testing.T) {
	t.Parallel()
	for _, n := range []int64{math.MinInt64, math.MinInt64 + 1, -1, 0, 1, math.MaxInt64 - 1, math.MaxInt64} {
		for _, hexadecimal := range []bool{false, true} {
			require.True(t, probeSignedDefault(n, hexadecimal), "n=%d hexadecimal=%t", n, hexadecimal)
		}
	}
	for _, raw := range []string{"-", "-// note\n1", "-\n1", "-true", "-1.0", "-9223372036854775809", "9223372036854775808", "0x8000000000000000"} {
		p := typeInput(raw)
		got, _, ok := p.parseSignedInt64(t.Context(), "signed number")
		assert.False(t, ok, "literal=%q", raw)
		assert.Zero(t, got, "literal=%q", raw)
		assert.Len(t, p.lexer.diagnostics, 1, "literal=%q", raw)
	}
}

func TestPositiveIntegerAllocations(t *testing.T) {
	options := ParseOptions{MaxDiagnostics: 4}.normalised()
	p := &parser{options: options, lexer: newLexer("input", nil, options)}
	ctx := t.Context()
	position := schema.Position{Line: 1, Column: 1}
	for _, raw := range []string{"0", "9223372036854775807", "9223372036854775808", "18446744073709551615", "0xffffffffffffffff"} {
		var got schema.DefaultLiteral
		var ok bool
		allocations := testing.AllocsPerRun(30, func() {
			p.current = token{kind: tokenInteger, literal: raw, position: position}
			got, _, ok = p.parsePositiveIntegerDefault(ctx, position)
		})
		assert.True(t, ok, "literal=%q", raw)
		assert.NotEqual(t, schema.DefaultNone, got.Kind, "literal=%q", raw)
		assert.Zero(t, allocations, "allocations for literal=%q", raw)
	}
}

func generateLiteralPosition(line uint8) schema.Position {
	return schema.Position{File: "input.pwk", Line: 1 + int(line%3), Column: 1}
}

func TestMalformedQualifiedDiagnostic(t *testing.T) {
	t.Parallel()
	for _, prefix := range []string{"source.", "?source.", "[]source.", "[3]source.", "map[string]source.", "[]map[string]source."} {
		for _, tail := range []string{" = ", ".Widget", " @root", " ?"} {
			body := prefix + tail
			source := []byte("package b\n\nschema a\n\n@root\ntype R record {\n\tX " + body + "\n}\n")
			out, err := ParseContext(t.Context(), "x.pwk", source, ParseOptions{})
			failure, ok := errors.AsType[*ParseError](err)
			assert.Nil(t, out, "type=%q", body)
			assert.ErrorIs(t, err, ErrSyntax, "type=%q", body)
			if !assert.True(t, ok, "type=%q error=%v", body, err) || !assert.Len(t, failure.Diagnostics, 1, "type=%q", body) {
				continue
			}
			diagnostic := failure.Diagnostics[0]
			assert.Equal(t, schema.CodeSyntax, diagnostic.Code, "type=%q", body)
			assert.Equal(t, "x.pwk", diagnostic.Position.File, "type=%q", body)
			assert.Equal(t, 7, diagnostic.Position.Line, "type=%q", body)
			assert.True(t, strings.HasPrefix(diagnostic.Message, "expected imported type name"), "type=%q message=%q", body, diagnostic.Message)
		}
	}
}

func TestContainerSeparators(t *testing.T) {
	t.Parallel()
	for _, text := range []string{"[8:Widget", "map:Widget", "map[string:Widget", "[]map[string:Widget"} {
		p := typeInput(text)
		var comments []commentTrivia
		got, _, ok := p.parseTypeExpression(t.Context(), 0, &comments)
		assert.False(t, ok, "type=%q", text)
		assert.Equal(t, schema.TypeExpression{}, got, "type=%q", text)
		if !assert.Len(t, p.lexer.diagnostics, 1, "type=%q", text) {
			continue
		}
		diagnostic := p.lexer.diagnostics[0]
		assert.Equal(t, schema.CodeSyntax, diagnostic.Code, "type=%q", text)
		assert.Equal(t, strings.IndexByte(text, ':'), diagnostic.Position.Offset, "type=%q", text)
		assert.Contains(t, diagnostic.Message, "':'", "type=%q", text)
	}
}

func generateTypePair(mode uint8) (*parser, context.Context) {
	return generateTypeInput(mode), context.Background()
}

func generateDefaultPair(mode uint8) (*parser, context.Context) {
	return generateDefaultInput(mode), context.Background()
}
