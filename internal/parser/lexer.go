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
	"strings"
	"unicode/utf8"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// byteOrderMark encodes U+FEFF, which some editors write at the start of a file.
	byteOrderMark = "\uFEFF"

	// labelEOF names the end of input in diagnostics.
	labelEOF = "end of file"

	// labelUnknown labels an unrecognised token kind.
	labelUnknown = "unknown token"
)

// tokenKind classifies a lexical token produced by the .pwk lexer.
type tokenKind uint8

const (
	// tokenEOF marks the end of input or a halted scan.
	tokenEOF tokenKind = iota

	// tokenIdentifier identifies an ASCII name or keyword.
	tokenIdentifier

	// tokenAttribute identifies an attribute including its leading @.
	tokenAttribute

	// tokenInteger identifies a decimal or hexadecimal integer.
	tokenInteger

	// tokenFloat identifies a floating-point number.
	tokenFloat

	// tokenString identifies a quoted string.
	tokenString

	// tokenLeftBrace opens a declaration body.
	tokenLeftBrace

	// tokenRightBrace closes a declaration body.
	tokenRightBrace

	// tokenLeftParenthesis opens an argument list.
	tokenLeftParenthesis

	// tokenRightParenthesis closes an argument list.
	tokenRightParenthesis

	// tokenLeftBracket opens an array length, slice prefix or map key.
	tokenLeftBracket

	// tokenRightBracket closes an array length, slice prefix or map key.
	tokenRightBracket

	// tokenColon identifies a colon.
	tokenColon

	// tokenSemicolon identifies a semicolon.
	tokenSemicolon

	// tokenComma identifies a comma.
	tokenComma

	// tokenEqual introduces an assigned literal.
	tokenEqual

	// tokenQuestion marks an optional type.
	tokenQuestion

	// tokenMinus marks a negative number.
	tokenMinus

	// tokenDot separates an import alias from an imported type name.
	tokenDot

	// tokenIllegal marks invalid input after a lexical diagnostic.
	tokenIllegal
)

var (
	// escapeValues maps the byte after a backslash to its decoded string byte.
	escapeValues = [256]byte{'"': '"', '\\': '\\', 'n': '\n', 'r': '\r', 't': '\t'}

	// escapeCodes maps each escapable byte to its schema escape code.
	escapeCodes = func() [256]byte {
		var codes [256]byte
		for code, value := range escapeValues {
			if value != 0 {
				codes[value] = byte(code)
			}
		}
		return codes
	}()

	// tokenKindNames maps each dense tokenKind to its diagnostic label.
	tokenKindNames = [...]string{
		tokenEOF:              labelEOF,
		tokenIdentifier:       "identifier",
		tokenAttribute:        "attribute",
		tokenInteger:          "integer literal",
		tokenFloat:            "float literal",
		tokenString:           "string literal",
		tokenLeftBrace:        "'{'",
		tokenRightBrace:       "'}'",
		tokenLeftParenthesis:  "'('",
		tokenRightParenthesis: "')'",
		tokenLeftBracket:      "'['",
		tokenRightBracket:     "']'",
		tokenColon:            "':'",
		tokenSemicolon:        "';'",
		tokenComma:            "','",
		tokenEqual:            "'='",
		tokenQuestion:         "'?'",
		tokenMinus:            "'-'",
		tokenDot:              "'.'",
		tokenIllegal:          "illegal token",
	}
)

// String returns a human-readable description of k for diagnostics.
//
// Returns string which names the token kind for diagnostics.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-PARSER-LIMITS
//rocq:ensures len(result) > 0 claim=P-PARSER-LIMITS
func (k tokenKind) String() string {
	if int(k) < len(tokenKindNames) {
		return tokenKindNames[k]
	}
	return labelUnknown
}

// commentTrivia records one captured // line comment and its spacing metadata.
type commentTrivia struct {
	// text preserves the comment text including its delimiter.
	text string

	// position identifies the start of the source item.
	position schema.Position

	// blankLineBefore records a blank line before the item.
	blankLineBefore bool
}

// token represents one lexical token together with its leading comment trivia.
type token struct {
	// leading holds preceding comments in source order.
	leading []commentTrivia

	// literal stores the token text or decoded string contents.
	literal string

	// position identifies the start of the source item.
	position schema.Position

	// kind identifies the token category.
	kind tokenKind

	// blankLineBefore records a blank line before the item.
	blankLineBefore bool
}

// lexer scans UTF-8 .pwk schema source bytes under configured token bounds.
//
//rocq:invariant 0 <= self.offset && self.offset <= len(self.source) claim=P-PARSER-LIMITS
//rocq:invariant 0 <= self.tokenCount claim=P-PARSER-LIMITS
type lexer struct {
	// file names the input in diagnostics.
	file string

	// source holds the original UTF-8 bytes.
	source []byte

	// diagnostics collects lexical and syntax errors.
	diagnostics []schema.Diagnostic

	// maximumIdentifierBytes caps each ASCII identifier in bytes.
	maximumIdentifierBytes int

	// maximumDiagnostics limits retained diagnostics.
	maximumDiagnostics int

	// offset indexes the next unread byte.
	offset int

	// line tracks the current one-based line number.
	line int

	// column tracks the current one-based source column.
	column int

	// previousEndLine records the last line of the preceding token.
	previousEndLine int

	// tokenCount counts scanned tokens and comments.
	tokenCount int

	// maximumTokens caps the number of tokens and comments.
	maximumTokens int

	// limitExceeded records that a resource limit stopped scanning.
	limitExceeded bool

	// halted stops scanning at a resource or diagnostic limit.
	halted bool
}

// newLexer starts scanning the source at line one and column one.
//
// Takes filename (string) which identifies the source in diagnostics.
// Takes source ([]byte) which supplies the UTF-8 schema bytes.
// Takes options (ParseOptions) which configures the parser limits.
//
// Returns *lexer which starts at line one and column one.
//
//rocq:ensures result.line == 1 && result.column == 1 && result.offset == 0 && result.tokenCount == 0 claim=P-PARSER-LIMITS
//rocq:ensures result.maximumTokens == options.MaxTokens && result.maximumDiagnostics == options.MaxDiagnostics && result.maximumIdentifierBytes == options.MaxIdentifierBytes claim=P-PARSER-LIMITS
//rocq:inline claim=P-PERF-INLINE
//rocq:generator ParseOptions generateLexerOptions
//rocq:ensures result != nil && result.file == filename claim=P-PARSER-LIMITS
//rocq:ensures !result.halted && !result.limitExceeded claim=P-PARSER-LIMITS
func newLexer(filename string, source []byte, options ParseOptions) *lexer {
	return &lexer{
		source:                 source,
		diagnostics:            nil,
		file:                   filename,
		offset:                 0,
		line:                   1,
		column:                 1,
		previousEndLine:        0,
		tokenCount:             0,
		maximumTokens:          options.MaxTokens,
		maximumIdentifierBytes: options.MaxIdentifierBytes,
		maximumDiagnostics:     options.MaxDiagnostics,
		limitExceeded:          false,
		halted:                 false,
	}
}

// report stops scanning when another diagnostic would exceed the budget.
//
// Takes diagnostic (schema.Diagnostic) which supplies the diagnostic to report.
//
//rocq:requires self != nil claim=P-PARSER-LIMITS
//rocq:ensures len(self.diagnostics) == old(len(self.diagnostics)) + 1 claim=P-PARSER-LIMITS
//rocq:ensures len(self.diagnostics) > self.maximumDiagnostics ==> self.halted claim=P-PARSER-LIMITS
//rocq:inline claim=P-PERF-INLINE
//rocq:generator *lexer generateLexerInput
func (l *lexer) report(diagnostic schema.Diagnostic) {
	l.diagnostics = append(l.diagnostics, diagnostic)
	if len(l.diagnostics) > l.maximumDiagnostics {
		l.halted = true
	}
}

// nextToken scans and returns the next lexical token with any preceding comments.
//
// Returns token which contains the scanned token and its position.
//
//rocq:requires self != nil && ctx != nil claim=P-PARSER-LIMITS
//rocq:ensures result.kind == tokenEOF ==> result.literal == "" claim=P-PARSER-LIMITS
//rocq:ensures self.tokenCount >= old(self.tokenCount) && self.offset >= old(self.offset) claim=P-PARSER-LIMITS
//rocq:generator *lexer generateLexerInput
//rocq:ensures result.kind != tokenEOF ==> self.tokenCount > old(self.tokenCount) claim=P-PARSER-LIMITS
func (l *lexer) nextToken(ctx context.Context) token {
	var leading []commentTrivia

	for {
		l.skipWhitespace()
		if l.offset >= len(l.source) {
			return token{
				leading:         leading,
				literal:         "",
				position:        l.currentPosition(),
				kind:            tokenEOF,
				blankLineBefore: false,
			}
		}

		if l.source[l.offset] == '/' && l.offset+1 < len(l.source) && l.source[l.offset+1] == '/' {
			if !l.countUnit(ctx) {
				return token{leading: leading, literal: "", position: l.currentPosition(), kind: tokenEOF, blankLineBefore: false}
			}
			leading = append(leading, l.scanLineComment())
			continue
		}

		if !l.countUnit(ctx) {
			return token{leading: leading, literal: "", position: l.currentPosition(), kind: tokenEOF, blankLineBefore: false}
		}

		scanned := l.scanOneToken()
		scanned.leading = leading
		scanned.blankLineBefore = l.previousEndLine > 0 && scanned.position.Line > l.previousEndLine+1
		l.previousEndLine = l.line
		return scanned
	}
}

// currentPosition returns the lexer's current 1-based source Position.
//
// Returns schema.Position which locates the next unread byte.
//
//rocq:requires self != nil claim=P-PARSER-LIMITS
//rocq:ensures result.File == self.file && result.Offset == self.offset && result.Line == self.line && result.Column == self.column claim=P-PARSER-LIMITS
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:generator *lexer generateLexerInput
func (l *lexer) currentPosition() schema.Position {
	return schema.Position{
		File:   l.file,
		Line:   l.line,
		Column: l.column,
		Offset: l.offset,
	}
}

// countUnit increments the scanned unit counter and enforces maximumTokens.
//
// Returns bool which reports whether scanning may continue.
//
//rocq:requires ctx != nil claim=P-PARSER-LIMITS
func (l *lexer) countUnit(ctx context.Context) bool {
	if l.tokenCount%cancellationInterval == 0 && ctx.Err() != nil {
		return false
	}
	if l.halted {
		return false
	}
	if l.tokenCount >= l.maximumTokens {
		l.limitExceeded = true
		l.halted = true
		l.report(newDiagnostic(
			schema.CodeLimit,
			l.currentPosition(),
			fmt.Sprintf("token count exceeds limit %d", l.maximumTokens),
		))
		return false
	}
	//rocq:meter name=lex_token
	l.tokenCount++
	return true
}

// skipWhitespace advances past ASCII spaces, tabs, carriage returns, and newlines.
//
//rocq:terminates claim=P-PARSER-LIMITS
func (l *lexer) skipWhitespace() {
	//rocq:invariant 0 <= l.offset && l.offset <= len(l.source)
	//rocq:decreases len(l.source) - l.offset
	for l.offset < len(l.source) {
		switch l.source[l.offset] {
		case ' ', '\t', '\r':
			l.offset++
			l.column++
		case '\n':
			l.offset++
			l.line++
			l.column = 1
		default:
			return
		}
	}
}

// scanLineComment reads a // comment through the end of the current line.
//
// Returns commentTrivia which preserves the comment and its preceding spacing.
//
//rocq:requires self != nil claim=P-PARSER-LIMITS
//rocq:ensures len(result.text) <= self.offset - old(self.offset) claim=P-PARSER-LIMITS
//rocq:ensures self.offset == len(self.source) || self.source[self.offset] == '\n' claim=P-PARSER-LIMITS
//rocq:generator *lexer generateLexerInput
//rocq:ensures self.previousEndLine == self.line && self.line == old(self.line) claim=P-PARSER-LIMITS
func (l *lexer) scanLineComment() commentTrivia {
	position := l.currentPosition()
	start := l.offset
	blankBefore := l.previousEndLine > 0 && position.Line > l.previousEndLine+1

	for l.offset < len(l.source) && l.source[l.offset] != '\n' {
		_, width := utf8.DecodeRune(l.source[l.offset:])
		l.offset += width
		l.column++
	}

	text := string(bytes.TrimRight(l.source[start:l.offset], " \t\r"))
	l.previousEndLine = position.Line
	return commentTrivia{
		text:            text,
		position:        position,
		blankLineBefore: blankBefore,
	}
}

// scanOneToken reads a single punctuation, attribute, identifier, number, or string.
//
// Returns token which contains the scanned token and its position.
//
//rocq:requires self != nil && self.offset < len(self.source) claim=P-PARSER-LIMITS
//rocq:generator *lexer generateLexerInput
//rocq:ensures self.offset > old(self.offset) claim=P-PARSER-LIMITS
//rocq:ensures result.kind == tokenEOF ==> self.halted && self.limitExceeded claim=P-PARSER-LIMITS
func (l *lexer) scanOneToken() token {
	position := l.currentPosition()
	character := l.source[l.offset]

	if kind, ok := singleCharacterToken(character); ok {
		l.offset++
		l.column++
		return token{leading: nil, literal: string(character), position: position, kind: kind, blankLineBefore: false}
	}

	if character == '@' {
		return l.scanAttribute(position)
	}
	if character == '"' {
		return l.scanString(position)
	}
	if isIdentifierStart(character) {
		return l.scanIdentifier(position)
	}
	if isDigit(character) {
		return l.scanNumber(position)
	}

	decodedRune, width := utf8.DecodeRune(l.source[l.offset:])
	l.offset += width
	l.column++
	l.report(newDiagnostic(
		schema.CodeSyntax,
		position,
		fmt.Sprintf("unexpected character %q", decodedRune),
	))
	return token{leading: nil, literal: string(decodedRune), position: position, kind: tokenIllegal, blankLineBefore: false}
}

// scanAttribute reads an @-prefixed attribute identifier.
//
// Takes position (schema.Position) which locates the input in the source.
//
// Returns token which contains the scanned token and its position.
//
//rocq:requires self != nil && self.offset < len(self.source) claim=P-PARSER-LIMITS
//rocq:generator *lexer generateLexerInput
//rocq:ensures self.offset > old(self.offset) claim=P-PARSER-LIMITS
//rocq:ensures result.kind == tokenAttribute || result.kind == tokenEOF || result.kind == tokenIllegal claim=P-PARSER-LIMITS
//rocq:ensures result.kind == tokenEOF ==> self.halted && self.limitExceeded claim=P-PARSER-LIMITS
func (l *lexer) scanAttribute(position schema.Position) token {
	start := l.offset
	l.offset++
	l.column++

	if l.offset >= len(l.source) || !isIdentifierStart(l.source[l.offset]) {
		l.report(newDiagnostic(schema.CodeSyntax, position, "expected attribute name after '@'"))
		return token{leading: nil, literal: "@", position: position, kind: tokenIllegal, blankLineBefore: false}
	}

	for l.offset < len(l.source) && isIdentifierPart(l.source[l.offset]) {
		l.offset++
		l.column++
	}
	if l.offset-start-1 > l.maximumIdentifierBytes {
		l.report(newDiagnostic(schema.CodeLimit, position, fmt.Sprintf("identifier exceeds limit of %d bytes", l.maximumIdentifierBytes)))
		l.limitExceeded = true
		l.halted = true
		return token{kind: tokenEOF, literal: "", leading: nil, blankLineBefore: false, position: position}
	}
	return token{leading: nil, literal: string(l.source[start:l.offset]), position: position, kind: tokenAttribute, blankLineBefore: false}
}

// scanIdentifier reads an ASCII identifier [A-Za-z_][A-Za-z0-9_]*.
//
// Takes position (schema.Position) which locates the input in the source.
//
// Returns token which contains the scanned token and its position.
//
//rocq:requires self != nil claim=P-PARSER-LIMITS
//rocq:ensures result.kind == tokenEOF || result.kind == tokenIdentifier claim=P-PARSER-LIMITS
//rocq:ensures result.kind == tokenEOF ==> self.halted && self.limitExceeded && result.literal == "" claim=P-PARSER-LIMITS
//rocq:ensures result.kind == tokenIdentifier ==> len(result.literal) == self.offset - old(self.offset) && len(result.literal) <= self.maximumIdentifierBytes claim=P-PARSER-LIMITS
//rocq:generator *lexer generateLexerInput
func (l *lexer) scanIdentifier(position schema.Position) token {
	start := l.offset
	for l.offset < len(l.source) && isIdentifierPart(l.source[l.offset]) {
		l.offset++
		l.column++
	}
	if l.offset-start > l.maximumIdentifierBytes {
		l.report(newDiagnostic(schema.CodeLimit, position, fmt.Sprintf("identifier exceeds limit of %d bytes", l.maximumIdentifierBytes)))
		l.limitExceeded = true
		l.halted = true
		return token{kind: tokenEOF, literal: "", leading: nil, blankLineBefore: false, position: position}
	}
	return token{leading: nil, literal: string(l.source[start:l.offset]), position: position, kind: tokenIdentifier, blankLineBefore: false}
}

// scanNumber reads a decimal integer, hexadecimal integer or floating-point literal.
// Decimal integers with leading zeros are invalid.
//
// Takes position (schema.Position) which locates the input in the source.
//
// Returns token which contains the scanned token and its position.
//
//rocq:requires self.offset < len(self.source)
func (l *lexer) scanNumber(position schema.Position) token {
	if l.hasHexadecimalPrefix() {
		return l.scanHexadecimalInteger(position)
	}

	start := l.offset
	l.scanDigits()
	kind, ok := l.scanFloatTail(position)
	if !ok {
		return token{leading: nil, literal: string(l.source[start:l.offset]), position: position, kind: tokenIllegal, blankLineBefore: false}
	}
	if l.offset < len(l.source) && isIdentifierStart(l.source[l.offset]) {
		return l.failNumberSuffix(position, start)
	}
	literal := string(l.source[start:l.offset])
	if kind == tokenInteger && len(literal) > 1 && literal[0] == '0' {
		l.report(newDiagnostic(
			schema.CodeInvalidNumericLiteral,
			position,
			fmt.Sprintf("integer literal %s has a leading zero; write decimal integers without one", schema.QuotedPreview(literal)),
		))
		return token{leading: nil, literal: literal, position: position, kind: tokenIllegal, blankLineBefore: false}
	}
	return token{leading: nil, literal: literal, position: position, kind: kind, blankLineBefore: false}
}

// hasHexadecimalPrefix reports whether the lexer sits at a 0x or 0X prefix.
//
// Returns bool which reports whether a hexadecimal prefix follows.
//
//rocq:requires self != nil claim=P-PARSER-LIMITS
//rocq:ensures result == (len(self.source) - self.offset >= 2 && self.source[self.offset] == '0' && (self.source[self.offset + 1] == 'x' || self.source[self.offset + 1] == 'X')) claim=P-PARSER-LIMITS
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:generator *lexer generateLexerInput
//rocq:codegen boundschecks == 0 claim=P-PARSER-LIMITS
func (l *lexer) hasHexadecimalPrefix() bool {
	if l.offset < 0 || l.offset >= len(l.source) {
		return false
	}
	rest := l.source[l.offset:]
	return len(rest) >= 2 && rest[0] == '0' && (rest[1] == 'x' || rest[1] == 'X')
}

// scanDigits advances past consecutive ASCII decimal digits.
//
//rocq:terminates claim=P-PARSER-LIMITS
func (l *lexer) scanDigits() {
	//rocq:invariant 0 <= l.offset && l.offset <= len(l.source)
	//rocq:decreases len(l.source) - l.offset
	for l.offset < len(l.source) && isDigit(l.source[l.offset]) {
		l.offset++
		l.column++
	}
}

// scanFloatTail consumes optional fraction and exponent parts of a numeric literal.
//
// Takes position (schema.Position) which locates the input in the source.
//
// Returns tokenKind which distinguishes integer and floating-point syntax.
// Returns bool which reports whether the number is well formed.
//
//rocq:requires self != nil claim=P-PARSER-LIMITS
//rocq:ensures result.1 ==> result.0 == tokenInteger || result.0 == tokenFloat claim=P-PARSER-LIMITS
//rocq:ensures result.0 == tokenInteger ==> self.offset == old(self.offset) claim=P-PARSER-LIMITS
//rocq:generator *lexer generateLexerInput
//rocq:ensures !result.1 ==> result.0 == tokenIllegal claim=P-PARSER-LIMITS
func (l *lexer) scanFloatTail(position schema.Position) (tokenKind, bool) {
	kind := tokenInteger
	if l.offset < len(l.source) && l.source[l.offset] == '.' {
		kind = tokenFloat
		if !l.scanFraction(position) {
			return tokenIllegal, false
		}
	}
	if l.offset < len(l.source) && (l.source[l.offset] == 'e' || l.source[l.offset] == 'E') {
		kind = tokenFloat
		if !l.scanExponent(position) {
			return tokenIllegal, false
		}
	}
	return kind, true
}

// scanHexadecimalInteger reads a 0x-prefixed hexadecimal integer literal.
//
// Takes position (schema.Position) which locates the input in the source.
//
// Returns token which contains the scanned token and its position.
//
//rocq:requires self != nil && self.offset + 2 <= len(self.source) claim=P-PARSER-LIMITS
//rocq:generator *lexer generateLexerInput
//rocq:ensures self.offset >= old(self.offset) + 2 claim=P-PARSER-LIMITS
//rocq:ensures result.kind == tokenInteger || result.kind == tokenIllegal claim=P-PARSER-LIMITS
//rocq:ensures len(result.literal) == self.offset - old(self.offset) claim=P-PARSER-LIMITS
func (l *lexer) scanHexadecimalInteger(position schema.Position) token {
	start := l.offset
	l.offset += 2
	l.column += 2
	digitsStart := l.offset
	for l.offset < len(l.source) && isHexadecimalDigit(l.source[l.offset]) {
		l.offset++
		l.column++
	}
	if l.offset == digitsStart {
		l.report(newDiagnostic(schema.CodeSyntax, position, "invalid hexadecimal literal"))
		return token{leading: nil, literal: string(l.source[start:l.offset]), position: position, kind: tokenIllegal, blankLineBefore: false}
	}
	if l.offset < len(l.source) && isIdentifierPart(l.source[l.offset]) {
		return l.failNumberSuffix(position, start)
	}
	return token{leading: nil, literal: string(l.source[start:l.offset]), position: position, kind: tokenInteger, blankLineBefore: false}
}

// scanFraction consumes the fractional part following a decimal point.
//
// Takes position (schema.Position) which locates the input in the source.
//
// Returns bool which reports whether fractional digits were present.
//
//rocq:requires self.offset < len(self.source)
func (l *lexer) scanFraction(position schema.Position) bool {
	l.offset++
	l.column++
	digitsStart := l.offset
	for l.offset < len(l.source) && isDigit(l.source[l.offset]) {
		l.offset++
		l.column++
	}
	if l.offset == digitsStart {
		l.report(newDiagnostic(schema.CodeSyntax, position, "invalid floating-point literal"))
		return false
	}
	return true
}

// scanExponent consumes an optional-sign scientific exponent part.
//
// Takes position (schema.Position) which locates the input in the source.
//
// Returns bool which reports whether the exponent was complete.
//
//rocq:requires self.offset < len(self.source)
func (l *lexer) scanExponent(position schema.Position) bool {
	l.offset++
	l.column++
	if l.offset < len(l.source) && (l.source[l.offset] == '+' || l.source[l.offset] == '-') {
		l.offset++
		l.column++
	}
	digitsStart := l.offset
	for l.offset < len(l.source) && isDigit(l.source[l.offset]) {
		l.offset++
		l.column++
	}
	if l.offset == digitsStart {
		l.report(newDiagnostic(schema.CodeSyntax, position, "invalid floating-point exponent"))
		return false
	}
	return true
}

// failNumberSuffix rejects identifiers attached to numeric literals.
//
// Takes position (schema.Position) which locates the input in the source.
// Takes start (int) which indexes the first byte of the number.
//
// Returns token which contains the scanned token and its position.
//
//rocq:requires self != nil && 0 <= start && start <= self.offset claim=P-PARSER-LIMITS
//rocq:ensures result.kind == tokenIllegal && len(result.literal) == self.offset - start claim=P-PARSER-LIMITS
//rocq:generator *lexer generateLexerInput
//rocq:ensures self.offset >= old(self.offset) claim=P-PARSER-LIMITS
func (l *lexer) failNumberSuffix(position schema.Position, start int) token {
	for l.offset < len(l.source) && isIdentifierPart(l.source[l.offset]) {
		l.offset++
		l.column++
	}
	literal := string(l.source[start:l.offset])
	l.report(newDiagnostic(
		schema.CodeSyntax,
		position,
		fmt.Sprintf("invalid numeric literal %s", schema.QuotedPreview(literal)),
	))
	return token{leading: nil, literal: literal, position: position, kind: tokenIllegal, blankLineBefore: false}
}

// scanString reads a double-quoted string literal with basic escape sequences.
//
// Takes position (schema.Position) which locates the input in the source.
//
// Returns token which contains the scanned token and its position.
//
//rocq:requires self != nil && self.offset < len(self.source) claim=P-PARSER-LIMITS
//rocq:generator *lexer generateLexerInput
//rocq:ensures self.offset > old(self.offset) claim=P-PARSER-LIMITS
//rocq:ensures result.kind == tokenString || result.kind == tokenIllegal claim=P-PARSER-LIMITS
func (l *lexer) scanString(position schema.Position) token {
	l.offset++
	l.column++
	var builder strings.Builder

	for l.offset < len(l.source) {
		character := l.source[l.offset]
		if character == '"' {
			l.offset++
			l.column++
			return token{leading: nil, literal: builder.String(), position: position, kind: tokenString, blankLineBefore: false}
		}
		if character == '\n' {
			l.report(newDiagnostic(schema.CodeSyntax, position, "unterminated string literal"))
			return token{leading: nil, literal: builder.String(), position: position, kind: tokenIllegal, blankLineBefore: false}
		}
		if character == '\\' {
			if !l.scanEscape(position, &builder) {
				return token{leading: nil, literal: builder.String(), position: position, kind: tokenIllegal, blankLineBefore: false}
			}
			continue
		}
		_, width := utf8.DecodeRune(l.source[l.offset:])
		builder.Write(l.source[l.offset : l.offset+width])
		l.offset += width
		l.column++
	}

	l.report(newDiagnostic(schema.CodeSyntax, position, "unterminated string literal"))
	return token{leading: nil, literal: builder.String(), position: position, kind: tokenIllegal, blankLineBefore: false}
}

// scanEscape decodes one backslash escape sequence inside a string literal.
//
// Takes position (schema.Position) which locates the input in the source.
// Takes builder (*strings.Builder) which receives decoded string contents.
//
// Returns bool which reports whether the escape was valid.
//
//rocq:requires self.offset < len(self.source)
func (l *lexer) scanEscape(position schema.Position, builder *strings.Builder) bool {
	l.offset++
	l.column++
	if l.offset >= len(l.source) || l.source[l.offset] == '\n' {
		l.report(newDiagnostic(schema.CodeSyntax, position, "unterminated escape sequence"))
		return false
	}
	l.column++
	if decoded := escapeValues[l.source[l.offset]]; decoded != 0 {
		builder.WriteByte(decoded)
		l.offset++
		return true
	}
	escape, width := utf8.DecodeRune(l.source[l.offset:])
	l.offset += width
	l.report(newDiagnostic(
		schema.CodeSyntax,
		position,
		fmt.Sprintf("unsupported string escape '\\%c'", escape),
	))
	return false
}

// singleCharacterToken maps single-byte punctuation tokens to their tokenKind.
//
// Takes character (byte) which supplies the byte to classify.
//
// Returns tokenKind which identifies the punctuation token.
// Returns bool which reports whether the byte is recognised.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-PARSER-LIMITS
//rocq:ensures result.1 ==> result.0 != tokenIllegal claim=P-PARSER-LIMITS
//rocq:ensures !result.1 ==> result.0 == tokenIllegal claim=P-PARSER-LIMITS
func singleCharacterToken(character byte) (tokenKind, bool) {
	switch character {
	case '{':
		return tokenLeftBrace, true
	case '}':
		return tokenRightBrace, true
	case '(':
		return tokenLeftParenthesis, true
	case ')':
		return tokenRightParenthesis, true
	case '[':
		return tokenLeftBracket, true
	case ']':
		return tokenRightBracket, true
	case ':':
		return tokenColon, true
	case ';':
		return tokenSemicolon, true
	case ',':
		return tokenComma, true
	case '=':
		return tokenEqual, true
	case '?':
		return tokenQuestion, true
	case '-':
		return tokenMinus, true
	case '.':
		return tokenDot, true
	default:
		return tokenIllegal, false
	}
}

// isIdentifierStart reports whether character can start a .pwk identifier.
//
// Takes character (byte) which supplies the byte to classify.
//
// Returns bool which reports whether the byte can start an identifier.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-PARSER-LIMITS
//rocq:ensures ('a' <= character && character <= 'z') ==> result claim=P-PARSER-LIMITS
//rocq:ensures ('A' <= character && character <= 'Z') ==> result claim=P-PARSER-LIMITS
//rocq:ensures character == '_' ==> result claim=P-PARSER-LIMITS
//rocq:ensures ('0' <= character && character <= '9') ==> !result claim=P-PARSER-LIMITS
func isIdentifierStart(character byte) bool {
	return (character >= 'a' && character <= 'z') || (character >= 'A' && character <= 'Z') || character == '_'
}

// isIdentifierPart reports whether character can appear inside a .pwk identifier.
//
// Takes character (byte) which supplies the byte to classify.
//
// Returns bool which reports whether the byte can occur in an identifier.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-PARSER-LIMITS
//rocq:ensures ('0' <= character && character <= '9') ==> result claim=P-PARSER-LIMITS
//rocq:ensures ('a' <= character && character <= 'z') ==> result claim=P-PARSER-LIMITS
//rocq:ensures ('A' <= character && character <= 'Z') ==> result claim=P-PARSER-LIMITS
//rocq:ensures character == '_' ==> result claim=P-PARSER-LIMITS
//rocq:ensures character < '0' ==> !result claim=P-PARSER-LIMITS
func isIdentifierPart(character byte) bool {
	return isIdentifierStart(character) || isDigit(character)
}

// isDigit reports whether character is an ASCII decimal digit.
//
// Takes character (byte) which supplies the byte to classify.
//
// Returns bool which reports whether the byte is a decimal digit.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-PARSER-LIMITS
//rocq:ensures result == ('0' <= character && character <= '9') claim=P-PARSER-LIMITS
func isDigit(character byte) bool {
	return character >= '0' && character <= '9'
}

// isHexadecimalDigit reports whether character is an ASCII hexadecimal digit.
//
// Takes character (byte) which supplies the byte to classify.
//
// Returns bool which reports whether the byte is a hexadecimal digit.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-PARSER-LIMITS
//rocq:ensures ('0' <= character && character <= '9') ==> result claim=P-PARSER-LIMITS
//rocq:ensures ('a' <= character && character <= 'f') ==> result claim=P-PARSER-LIMITS
//rocq:ensures ('A' <= character && character <= 'F') ==> result claim=P-PARSER-LIMITS
//rocq:ensures character > 'f' ==> !result claim=P-PARSER-LIMITS
func isHexadecimalDigit(character byte) bool {
	return isDigit(character) || (character >= 'a' && character <= 'f') || (character >= 'A' && character <= 'F')
}

// checkLineEndings rejects byte order marks and carriage returns outside CRLF pairs.
//
// Takes filename (string) which identifies the source in diagnostics.
// Takes source ([]byte) which supplies valid UTF-8 schema bytes.
//
// Returns schema.Diagnostic which locates the first offending character.
// Returns bool which is true when the source has neither.
//
//rocq:nopanic claim=P-PARSER-LIMITS
//rocq:ensures result.1 ==> result.0.Code == "" && result.0.Message == "" claim=P-PARSER-LIMITS
//rocq:ensures !result.1 ==> result.0.Code == schema.CodeSyntax && result.0.Severity == schema.SeverityError && len(result.0.Message) != 0 claim=P-PARSER-LIMITS
//rocq:ensures len(source) == 0 ==> result.1 claim=P-PARSER-LIMITS
//rocq:codegen boundschecks == 0 claim=P-PARSER-LIMITS
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func checkLineEndings(filename string, source []byte) (schema.Diagnostic, bool) {
	if bytes.HasPrefix(source, []byte(byteOrderMark)) {
		return newDiagnostic(
			schema.CodeSyntax,
			schema.Position{File: filename, Line: 1, Column: 1, Offset: 0},
			"schema source starts with a UTF-8 byte order mark; save the file without one",
		), false
	}
	for rest := source; ; {
		_, after, found := bytes.Cut(rest, []byte{'\r'})
		if !found {
			return schema.Diagnostic{}, true
		}
		if len(after) == 0 || after[0] != '\n' {
			return newDiagnostic(
				schema.CodeSyntax,
				sourcePosition(filename, source, len(source)-len(after)-1),
				"carriage return must be followed by a line feed; use LF or CRLF line endings",
			), false
		}
		rest = after
	}
}

// sourcePosition converts a byte offset into a one-based line and code point column.
//
// Takes filename (string) which identifies the source in diagnostics.
// Takes source ([]byte) which supplies valid UTF-8 schema bytes.
// Takes offset (int) which indexes a byte of source.
//
// Returns schema.Position which locates offset the way the lexer would.
//
//rocq:requires 0 <= offset && offset <= len(source) claim=P-PARSER-LIMITS
//rocq:nopanic claim=P-PARSER-LIMITS
//rocq:ensures result.File == filename && result.Offset == offset claim=P-PARSER-LIMITS
//rocq:ensures result.Line >= 1 && result.Column >= 1 claim=P-PARSER-LIMITS
//rocq:ensures offset == 0 ==> result.Line == 1 && result.Column == 1 claim=P-PARSER-LIMITS
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func sourcePosition(filename string, source []byte, offset int) schema.Position {
	position := schema.Position{File: filename, Line: 1, Column: 1, Offset: offset}
	runeStart := 0
	for index, character := range source {
		if utf8.RuneStart(character) {
			runeStart = index
		}
		if index >= offset {
			position.Column += max(0, index-runeStart-1)
			break
		}
		if character == '\n' {
			position.Line++
			position.Column = 1
		} else if index == runeStart {
			position.Column++
		}
	}
	return position
}
