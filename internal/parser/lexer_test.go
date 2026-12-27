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
	"bytes"
	"context"
	"fmt"
	"strconv"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func TestUnsupportedStringEscape(t *testing.T) {
	t.Parallel()
	for _, character := range []string{"é", "界", "🌷"} {
		scanner := newLexer("demo.pwk", []byte("\"\\"+character+" next"), ParseOptions{}.normalised())
		require.Equal(t, tokenIllegal, scanner.nextToken(t.Context()).kind)
		require.Len(t, scanner.diagnostics, 1)
		require.Contains(t, scanner.diagnostics[0].Message, "\\"+character)
		next := scanner.nextToken(t.Context())
		require.Equal(t, "next", next.literal)
		require.Equal(t, 5, next.position.Column)
		require.Equal(t, 3+len(character), next.position.Offset)
	}

	scanner := newLexer("demo.pwk", []byte("\"\\\nnext"), ParseOptions{}.normalised())
	require.Equal(t, tokenIllegal, scanner.nextToken(t.Context()).kind)
	require.Len(t, scanner.diagnostics, 1)
	next := scanner.nextToken(t.Context())
	require.Equal(t, 2, next.position.Line)
	require.Equal(t, 1, next.position.Column)
}

func referencePosition(name string, source []byte, offset int) schema.Position {
	prefix := source[:offset]
	start := bytes.LastIndexByte(prefix, '\n') + 1
	return schema.Position{File: name, Offset: offset, Line: bytes.Count(prefix, []byte{'\n'}) + 1, Column: utf8.RuneCount(prefix[start:]) + 1}
}

//rocq:ensures result claim=P-PARSER-LIMITS
func probeLexicalPosition(raw string, index uint16) bool {
	source := []byte(strings.ToValidUTF8(raw, "\uFFFD"))
	offset := min(len(source), int(index))
	return sourcePosition("input", source, offset) == referencePosition("input", source, offset)
}

//rocq:ensures result claim=P-PARSER-LIMITS
func probeLexicalEndings(raw string) bool {
	source := []byte(strings.ToValidUTF8(raw, "\uFFFD"))
	offset := -1
	if bytes.HasPrefix(source, []byte{0xef, 0xbb, 0xbf}) {
		offset = 0
	} else {
		for i, symbol := range source {
			if symbol == '\r' && (i+1 == len(source) || source[i+1] != '\n') {
				offset = i
				break
			}
		}
	}
	diagnostic, ok := checkLineEndings("input", source)
	if offset == -1 {
		return ok && diagnostic == (schema.Diagnostic{})
	}
	return !ok && diagnostic.Code == schema.CodeSyntax && diagnostic.Severity == schema.SeverityError && diagnostic.Position == referencePosition("input", source, offset)
}

//rocq:ensures result claim=P-PARSER-LIMITS
func probeLexicalBase(raw string) bool {
	digits, base := integerLiteralBase(raw)
	if len(raw) > 2 && (strings.HasPrefix(raw, "0x") || strings.HasPrefix(raw, "0X")) {
		return digits == raw[2:] && base == 16
	}
	return base == 10 && digits == raw
}

func TestLexicalPositionAndEndings(t *testing.T) {
	t.Parallel()
	symbols := [...]string{"a", "\r", "\n", "\uFEFF", "é", "界", "🙂"}
	for mask := range 16807 {
		selector := mask
		text := ""
		for range 5 {
			text += symbols[selector%len(symbols)]
			selector /= len(symbols)
		}
		if !probeLexicalEndings(text) {
			require.Failf(t, "line ending check differs", "text=%q", text)
		}
		for index := 0; index <= len(text); index++ {
			if !probeLexicalPosition(text, uint16(index)) {
				require.Failf(t, "source position differs", "text=%q offset=%d", text, index)
			}
		}
	}
}

func TestLexicalBase(t *testing.T) {
	t.Parallel()
	for first := range 256 {
		for second := range 256 {
			for _, suffix := range []string{"", "1", "0X"} {
				raw := string([]byte{byte(first), byte(second)}) + suffix
				if !probeLexicalBase(raw) {
					require.Failf(t, "integer base differs", "literal %q", raw)
				}
			}
		}
	}
	for _, raw := range []string{"", "0", "x", "X", "0x0", "0x0X0", "0Xabcd", "0x+", "0X-"} {
		require.True(t, probeLexicalBase(raw), "literal %q", raw)
	}
}

func TestLexicalPositionAllocations(t *testing.T) {
	for _, repeats := range []int{1, 16, 17, 64, 1024, 32768} {
		source := append(bytes.Repeat([]byte("é"), repeats), '\r')
		var diagnostic schema.Diagnostic
		allocations := testing.AllocsPerRun(30, func() { diagnostic, _ = checkLineEndings("input", source) })
		assert.Zero(t, allocations, "allocations for %d bytes", len(source))
		assert.Equal(t, repeats+1, diagnostic.Position.Column, "column in %d bytes", len(source))
	}
}

func generateLexerInput(mode, limit uint8, offset bool, suffix []byte) *lexer {
	examples := [...]string{"", " ", "0", "0x", "0X123", "identifier", ".2e-3", ".e", ".3E", "e+7", "E-", "// comment \r\nname", "\n\n@a", "1abc", "_2", "012", "0xABg", "?", "\xff", "\"text\""}
	prefix := ""
	if offset {
		prefix = "x "
	}
	text := examples[int(mode)%len(examples)]
	data := append([]byte(prefix+text), suffix[:min(len(suffix), 64)]...)
	options := ParseOptions{MaxTokens: 1 + int(limit%8), MaxDiagnostics: 1 + int(limit%4), MaxIdentifierBytes: 1 + int(limit)}.normalised()
	l := newLexer("input.pwk", data, options)
	l.offset, l.column = len(prefix), len(prefix)+1
	if limit%3 == 0 {
		l.diagnostics = make([]schema.Diagnostic, l.maximumDiagnostics)
	}
	return l
}

func generateLexerOptions(tokens, diagnostics, width int) ParseOptions {
	return ParseOptions{MaxTokens: tokens, MaxDiagnostics: diagnostics, MaxIdentifierBytes: width}
}

func generateIntegerRaw(mode uint8, suffix string) string {
	examples := [...]string{"", "-", "+", "0", "0x", "0X", "0xA", "0Xb", "-0x7", "00", "1", "9223372036854775807", "9223372036854775808", "18446744073709551615", "18446744073709551616"}
	prefix := examples[int(mode)%len(examples)]
	if mode%2 == 0 {
		return prefix
	}
	return prefix + suffix
}

//rocq:ensures result claim=P-PARSER-LIMITS
func probeLexicalBudget(count uint8, cancel bool) bool {
	ctx, stop := context.WithCancel(context.Background())
	defer stop()
	if cancel {
		stop()
	}
	lines := int(count%16) + 1
	raw := strings.Repeat("// comment  \r\n", lines) + "value"
	lex := newLexer("input", []byte(raw), ParseOptions{MaxTokens: lines, MaxDiagnostics: 1, MaxIdentifierBytes: 5})
	got := lex.nextToken(ctx)
	if got.kind != tokenEOF || got.literal != "" {
		return false
	}
	if cancel {
		return lex.offset == 0 && len(got.leading) == 0 && lex.tokenCount == 0 && !lex.halted && len(lex.diagnostics) == 0
	}
	if !lex.halted || !lex.limitExceeded || len(lex.diagnostics) != 1 || lex.diagnostics[0].Code != schema.CodeLimit || lex.tokenCount != lines || len(got.leading) != lines {
		return false
	}
	clear(lex.source)
	for i, comment := range got.leading {
		if comment.text != "// comment" || comment.position.Line != i+1 || comment.blankLineBefore {
			return false
		}
	}
	return got.position.Line == lines+1 && got.position.Column == 1
}

//rocq:ensures result claim=P-PARSER-LIMITS
func probeNumberSuffix(length uint8, hex bool) bool {
	literal := "123"
	if hex {
		literal = "0XfF"
	}
	literal += "g" + strings.Repeat("_", int(length))
	lex := newLexer("input", []byte(literal+";"), ParseOptions{MaxTokens: 2, MaxDiagnostics: 1})
	got := lex.nextToken(context.Background())
	clear(lex.source)
	return got.kind == tokenIllegal && got.literal == literal && got.position.Offset == 0 &&
		lex.offset == len(literal) && lex.column == len(literal)+1 && len(lex.diagnostics) == 1 && lex.diagnostics[0].Code == schema.CodeSyntax
}

func TestLexicalTokenReceipts(t *testing.T) {
	t.Parallel()
	for n := range 256 {
		for _, mode := range []bool{false, true} {
			require.True(t, probeLexicalBudget(uint8(n), mode), "token budget n=%d cancel=%t", n, mode)
			require.True(t, probeNumberSuffix(uint8(n), mode), "number suffix n=%d hexadecimal=%t", n, mode)
		}
	}
	for maximum := 1; maximum <= 6; maximum++ {
		lex := newLexer("input", []byte("value"), ParseOptions{MaxIdentifierBytes: maximum, MaxTokens: 1, MaxDiagnostics: 1})
		got := lex.nextToken(t.Context())
		if maximum < 5 {
			require.Equal(t, tokenEOF, got.kind, "maximum=%d", maximum)
			require.Empty(t, got.literal, "maximum=%d", maximum)
			require.True(t, lex.halted, "maximum=%d", maximum)
			require.True(t, lex.limitExceeded, "maximum=%d", maximum)
			require.Len(t, lex.diagnostics, 1, "maximum=%d", maximum)
			continue
		}
		require.Equal(t, tokenIdentifier, got.kind, "maximum=%d", maximum)
		require.Equal(t, "value", got.literal, "maximum=%d", maximum)
		require.False(t, lex.halted, "maximum=%d", maximum)
		require.Empty(t, lex.diagnostics, "maximum=%d", maximum)
	}
}

//rocq:ensures result claim=P-PARSER-LIMITS
func probeHexadecimalPrefix(first, second byte, prefix bool) bool {
	start := 0
	if prefix {
		start = 1
	}
	source := []byte{'.', first, second}
	if !prefix {
		source = source[1:]
	}
	l := newLexer("input", source, ParseOptions{})
	l.offset = start
	expected := bytes.HasPrefix(source[start:], []byte("0x")) || bytes.HasPrefix(source[start:], []byte("0X"))
	return l.hasHexadecimalPrefix() == expected && l.offset == start
}

func TestHexadecimalPrefixOffsets(t *testing.T) {
	t.Parallel()
	for first := range 256 {
		for second := range 256 {
			for _, prefix := range []bool{false, true} {
				if !probeHexadecimalPrefix(byte(first), byte(second), prefix) {
					require.Failf(t, "hexadecimal prefix differs", "first=%d second=%d prefix=%t", first, second, prefix)
				}
			}
		}
	}
	for _, input := range []string{"", "0", "x", "0x", "0X"} {
		l := newLexer("input", []byte(input), ParseOptions{})
		for _, offset := range []int{len(l.source), max(0, len(l.source)-1)} {
			l.offset = offset
			assert.False(t, l.hasHexadecimalPrefix(), "input=%q offset=%d", input, offset)
		}
	}
}

func TestLexicalAttributeBudget(t *testing.T) {
	t.Parallel()
	for kind := range 256 {
		label := tokenKind(kind).String()
		require.NotEmpty(t, label, "kind=%d", kind)
		require.Equal(t, kind >= len(tokenKindNames), label == labelUnknown, "kind=%d label=%q", kind, label)
	}
	for maximum := 1; maximum <= 32; maximum++ {
		for size := 0; size <= 33; size++ {
			lexeme := "@" + strings.Repeat("a", size)
			l := newLexer("input", []byte(lexeme+"."), ParseOptions{MaxIdentifierBytes: maximum, MaxTokens: 2, MaxDiagnostics: 1})
			got := l.nextToken(t.Context())
			label := fmt.Sprintf("limit=%d size=%d", maximum, size)
			require.Equal(t, len(lexeme), l.offset, label)
			require.Zero(t, got.position.Offset, label)
			switch {
			case size == 0:
				require.Equal(t, tokenIllegal, got.kind, label)
				require.Equal(t, "@", got.literal, label)
				require.False(t, l.halted, label)
				require.Len(t, l.diagnostics, 1, label)
				require.Equal(t, schema.CodeSyntax, l.diagnostics[0].Code, label)
			case size > maximum:
				require.Equal(t, tokenEOF, got.kind, label)
				require.Empty(t, got.literal, label)
				require.True(t, l.limitExceeded, label)
				require.True(t, l.halted, label)
				require.Len(t, l.diagnostics, 1, label)
				require.Equal(t, schema.CodeLimit, l.diagnostics[0].Code, label)
			default:
				require.Equal(t, tokenAttribute, got.kind, label)
				require.Equal(t, lexeme, got.literal, label)
				require.Empty(t, l.diagnostics, label)
				require.False(t, l.halted, label)
			}
		}
	}
}

//rocq:ensures result claim=P-PARSER-LIMITS
func probeHexadecimalStream(prefix uint8, value uint64, upper, malformed bool) bool {
	raw := "0x" + strconv.FormatUint(value, 16)
	if upper {
		raw = strings.ToUpper(raw)
	}
	want := tokenInteger
	if malformed {
		raw += "g9_name"
		want = tokenIllegal
	}
	text := strings.Repeat(" ", int(prefix)) + raw + ","
	l := newLexer("input", []byte(text), ParseOptions{MaxTokens: 2, MaxDiagnostics: 1})
	got := l.nextToken(context.Background())
	if got.kind != want || got.literal != raw || got.position.Offset != int(prefix) || l.offset != len(text)-1 {
		return false
	}
	if malformed {
		if len(l.diagnostics) != 1 || l.diagnostics[0].Code != schema.CodeSyntax || l.diagnostics[0].Position != got.position {
			return false
		}
	} else if len(l.diagnostics) != 0 {
		return false
	}
	next := l.nextToken(context.Background())
	return next.kind == tokenComma && next.position.Offset == len(text)-1 && l.offset == len(text)
}

func TestHexadecimalStream(t *testing.T) {
	t.Parallel()
	for _, prefix := range []uint8{0, 1, 5, 255} {
		for _, value := range []uint64{0, 1, 0xface, 1 << 63, ^uint64(0)} {
			for mask := range 4 {
				require.True(t, probeHexadecimalStream(prefix, value, mask&1 != 0, mask&2 != 0), "prefix=%d value=%#x mask=%d", prefix, value, mask)
			}
		}
	}
}
