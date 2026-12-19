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
	"fmt"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// keywordEmit identifies the optional schema-level emit configuration block.
	keywordEmit = "emit"

	// emitKeyEncoder names the encoder toggle in an emit block.
	emitKeyEncoder = "encoder"

	// emitKeyBuilder names the builder toggle in an emit block.
	emitKeyBuilder = "builder"

	// emitKeyViews names the views toggle in an emit block.
	emitKeyViews = "views"

	// emitKeyDecode names the decode mode option in an emit block.
	emitKeyDecode = "decode"

	// emitKeyPartial names the partial views toggle in an emit block.
	emitKeyPartial = "partial"

	// emitKeyTrusted names the trusted root view toggle in an emit block.
	emitKeyTrusted = "trusted"

	// emitKeyAccessors names the accessor family selection in an emit block.
	emitKeyAccessors = "accessors"

	// emitKeyIdentity names the salted identity toggle in an emit block.
	emitKeyIdentity = "identity"

	// emitKeyVerifyOnEncode names the encoder verification toggle in an emit block.
	emitKeyVerifyOnEncode = "verify_on_encode"

	// emitKeyVerifyOnEncodeDefault names the default encode verification toggle in an emit
	// block.
	emitKeyVerifyOnEncodeDefault = "verify_on_encode_default"

	// emitWordAll selects every accessor family.
	emitWordAll = "all"

	// emitWordNone disables decode or accessors.
	emitWordNone = "none"

	// emitWordRoot selects root-only decoding.
	emitWordRoot = "root"

	// emitWordFull selects full decoding.
	emitWordFull = "full"

	// emitAccessorPinned selects Pinned string accessors.
	emitAccessorPinned = "pinned"

	// emitAccessorBytes selects borrowed Bytes string accessors.
	emitAccessorBytes = "bytes"

	// emitAccessorReference selects raw string and blob reference accessors.
	emitAccessorReference = "reference"

	// emitAccessorIter selects iter.Seq and iter.Seq2 accessors.
	emitAccessorIter = "iter"

	// emitAccessorCounts selects root record and element count accessors.
	emitAccessorCounts = "counts"
)

// emitBlockItem records one formatted key-value entry in an emit block.
type emitBlockItem struct {
	// key names the emit option in source order.
	key string

	// value holds the canonical formatted value text.
	value string
}

// emitBlockTrivia stores comment and spacing trivia for the optional emit block.
type emitBlockTrivia struct {
	// openInline stores the comment after the opening brace.
	openInline string

	// closeInline stores the comment after the closing brace.
	closeInline string

	// leading holds preceding comments in source order.
	leading []commentTrivia

	// entries lists the parsed emit entries in source order.
	entries []emitBlockItem

	// items associates comments and blank lines with each entry.
	items []itemTrivia

	// trailing holds comments before the closing brace.
	trailing []commentTrivia
}

// parseEmitBlock parses an optional header-level "emit { ... }" block.
//
// Takes file (*parsedFile) which receives the parsed EmitConfig and formatting trivia.
func (p *parser) parseEmitBlock(ctx context.Context, file *parsedFile) {
	leading := p.takeLeading()
	startPosition := p.current.position
	p.advance(ctx)

	p.hoistLeading(&leading)
	openLine, ok := p.expectToken(ctx, tokenLeftBrace)
	if !ok {
		p.skipToDeclaration(ctx)
		return
	}
	openInline := p.takeInlineComment(openLine)

	config := &schema.EmitConfig{
		Position:                 startPosition,
		Decode:                   schema.EmitDecodeDefault,
		Accessors:                0,
		Encoder:                  false,
		HasEncoder:               false,
		Builder:                  false,
		HasBuilder:               false,
		Views:                    false,
		HasViews:                 false,
		Partial:                  false,
		HasPartial:               false,
		Trusted:                  false,
		HasTrusted:               false,
		HasAccessors:             false,
		Identity:                 false,
		HasIdentity:              false,
		VerifyOnEncode:           false,
		HasVerifyOnEncode:        false,
		VerifyOnEncodeDefault:    false,
		HasVerifyOnEncodeDefault: false,
	}

	entries, items, trailing := p.parseBlockItems(ctx, func(callCtx context.Context, itemLeading *[]commentTrivia) (emitBlockItem, string, bool) {
		return p.parseEmitEntry(callCtx, config, itemLeading)
	})
	closeInline := p.consumeClosingBrace(ctx)

	file.schema.Emit = config
	file.emitBlock = &emitBlockTrivia{
		openInline:  openInline,
		closeInline: closeInline,
		leading:     leading,
		entries:     entries,
		items:       items,
		trailing:    trailing,
	}
}

// parseEmitEntry parses one "key value" line inside an emit block.
//
// Takes config (*schema.EmitConfig) which records the parsed setting.
// Takes leading (*[]commentTrivia) which collects comments before the item.
//
// Returns emitBlockItem which holds the formatted key and value.
// Returns string which contains the optional trailing comment.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseEmitEntry(
	ctx context.Context,
	config *schema.EmitConfig,
	leading *[]commentTrivia,
) (emitBlockItem, string, bool) {
	keyPosition := p.current.position
	key, ok := p.expectIdentifier(ctx, "emit option name")
	if !ok {
		return emitBlockItem{}, "", false
	}

	p.hoistLeading(leading)
	valueText, endLine, ok := p.parseEmitValue(ctx, key, keyPosition, config, leading)
	if !ok {
		return emitBlockItem{}, "", false
	}

	inline := p.takeInlineComment(endLine)
	p.expectBodyEndOfLine(ctx, endLine)
	return emitBlockItem{key: key, value: valueText}, inline, true
}

// parseEmitValue dispatches value parsing for one emit option key.
//
// Takes key (string) which names the emit option.
// Takes keyPosition (schema.Position) which locates the option key.
// Takes config (*schema.EmitConfig) which receives the parsed value.
// Takes leading (*[]commentTrivia) which collects hoisted comments.
//
// Returns string which holds the canonical formatted value text.
// Returns int which gives the one-based source line of the last value token.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseEmitValue(
	ctx context.Context,
	key string,
	keyPosition schema.Position,
	config *schema.EmitConfig,
	leading *[]commentTrivia,
) (string, int, bool) {
	switch key {
	case emitKeyEncoder:
		return p.parseEmitBoolOption(ctx, key, keyPosition, &config.Encoder, &config.HasEncoder)
	case emitKeyBuilder:
		return p.parseEmitBoolOption(ctx, key, keyPosition, &config.Builder, &config.HasBuilder)
	case emitKeyViews:
		return p.parseEmitBoolOption(ctx, key, keyPosition, &config.Views, &config.HasViews)
	case emitKeyPartial:
		return p.parseEmitBoolOption(ctx, key, keyPosition, &config.Partial, &config.HasPartial)
	case emitKeyTrusted:
		return p.parseEmitBoolOption(ctx, key, keyPosition, &config.Trusted, &config.HasTrusted)
	case emitKeyIdentity:
		return p.parseEmitBoolOption(ctx, key, keyPosition, &config.Identity, &config.HasIdentity)
	case emitKeyVerifyOnEncode:
		return p.parseEmitBoolOption(ctx, key, keyPosition, &config.VerifyOnEncode, &config.HasVerifyOnEncode)
	case emitKeyVerifyOnEncodeDefault:
		return p.parseEmitBoolOption(ctx, key, keyPosition, &config.VerifyOnEncodeDefault, &config.HasVerifyOnEncodeDefault)
	case emitKeyDecode:
		return p.parseEmitDecodeOption(ctx, keyPosition, config)
	case emitKeyAccessors:
		return p.parseEmitAccessorsOption(ctx, keyPosition, config, leading)
	default:
		p.addSyntaxError(keyPosition, fmt.Sprintf("unknown emit option %s", schema.QuotedPreview(key)))
		return "", keyPosition.Line, false
	}
}

// parseEmitBoolOption parses a true or false value for one boolean emit option.
//
// Takes key (string) which names the option in diagnostics.
// Takes keyPosition (schema.Position) which locates the option key.
// Takes target (*bool) which receives the parsed boolean value.
// Takes seen (*bool) which tracks whether the option was already declared.
//
// Returns string which holds "true" or "false".
// Returns int which gives the line of the boolean token.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseEmitBoolOption(
	ctx context.Context,
	key string,
	keyPosition schema.Position,
	target, seen *bool,
) (string, int, bool) {
	if *seen {
		p.addSyntaxError(keyPosition, fmt.Sprintf("duplicate emit option %q", key))
		return "", keyPosition.Line, false
	}
	if p.current.kind != tokenIdentifier || p.current.position.Line != keyPosition.Line {
		p.addSyntaxError(p.current.position, fmt.Sprintf("expected true or false for emit option %q, got %s", key, describeToken(p.current)))
		return "", keyPosition.Line, false
	}
	literal := p.current.literal
	endLine := p.current.position.Line
	switch literal {
	case keywordTrue:
		*target = true
	case keywordFalse:
		*target = false
	default:
		p.addSyntaxError(p.current.position, fmt.Sprintf("invalid value %s for emit option %q; expected true or false", schema.QuotedPreview(literal), key))
		return "", endLine, false
	}
	*seen = true
	p.advance(ctx)
	return literal, endLine, true
}

// parseEmitDecodeOption parses none, root or full for the emit decode option.
//
// Takes keyPosition (schema.Position) which locates the option key.
// Takes config (*schema.EmitConfig) which receives the parsed decode mode.
//
// Returns string which holds the canonical decode mode keyword.
// Returns int which gives the line of the mode token.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseEmitDecodeOption(
	ctx context.Context,
	keyPosition schema.Position,
	config *schema.EmitConfig,
) (string, int, bool) {
	if config.Decode != schema.EmitDecodeDefault {
		p.addSyntaxError(keyPosition, fmt.Sprintf("duplicate emit option %q", emitKeyDecode))
		return "", keyPosition.Line, false
	}
	if p.current.kind != tokenIdentifier || p.current.position.Line != keyPosition.Line {
		p.addSyntaxError(p.current.position, fmt.Sprintf("expected none, root or full for emit option %q, got %s", emitKeyDecode, describeToken(p.current)))
		return "", keyPosition.Line, false
	}
	literal := p.current.literal
	endLine := p.current.position.Line
	switch literal {
	case emitWordNone:
		config.Decode = schema.EmitDecodeNone
	case emitWordRoot:
		config.Decode = schema.EmitDecodeRoot
	case emitWordFull:
		config.Decode = schema.EmitDecodeFull
	default:
		p.addSyntaxError(p.current.position, fmt.Sprintf("invalid value %s for emit option %q; expected none, root or full", schema.QuotedPreview(literal), emitKeyDecode))
		return "", endLine, false
	}
	p.advance(ctx)
	return literal, endLine, true
}

// parseEmitAccessorsOption parses all, none or a comma-separated accessor family list.
//
// Takes keyPosition (schema.Position) which locates the option key.
// Takes config (*schema.EmitConfig) which receives the parsed accessor mask.
// Takes leading (*[]commentTrivia) which collects hoisted comments.
//
// Returns string which holds the canonical formatted accessor list.
// Returns int which gives the line of the final accessor token.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseEmitAccessorsOption(
	ctx context.Context,
	keyPosition schema.Position,
	config *schema.EmitConfig,
	leading *[]commentTrivia,
) (string, int, bool) {
	if config.HasAccessors {
		p.addSyntaxError(keyPosition, fmt.Sprintf("duplicate emit option %q", emitKeyAccessors))
		return "", keyPosition.Line, false
	}
	if p.current.kind != tokenIdentifier || p.current.position.Line != keyPosition.Line {
		p.addSyntaxError(p.current.position, fmt.Sprintf("expected accessor list for emit option %q, got %s", emitKeyAccessors, describeToken(p.current)))
		return "", keyPosition.Line, false
	}

	var selected schema.EmitAccessors
	var endLine int
	if p.current.literal == emitWordAll || p.current.literal == emitWordNone {
		keyword := p.current.literal
		endLine = p.current.position.Line
		if keyword == emitWordAll {
			selected = schema.EmitAccessorsAll
		}
		p.advance(ctx)
		if p.current.kind == tokenComma && p.current.position.Line == endLine {
			p.addSyntaxError(p.current.position, fmt.Sprintf("cannot combine %q with other accessor families", keyword))
			return "", endLine, false
		}
		config.Accessors = selected
		config.HasAccessors = true
		return selected.String(), endLine, true
	}

	var ok bool
	selected, endLine, ok = p.parseEmitAccessorList(ctx, keyPosition.Line, leading)
	if !ok {
		return "", endLine, false
	}
	config.Accessors = selected
	config.HasAccessors = true
	return selected.String(), endLine, true
}

// parseEmitAccessorList parses one or more comma-separated accessor family names on line.
//
// Takes line (int) which restricts the list to one source line.
// Takes leading (*[]commentTrivia) which collects hoisted comments.
//
// Returns schema.EmitAccessors which contains the selected families.
// Returns int which gives the source line of the last token.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseEmitAccessorList(
	ctx context.Context,
	line int,
	leading *[]commentTrivia,
) (schema.EmitAccessors, int, bool) {
	var selected schema.EmitAccessors
	for {
		if p.current.kind != tokenIdentifier || p.current.position.Line != line {
			p.addSyntaxError(p.current.position, fmt.Sprintf("expected accessor family, got %s", describeToken(p.current)))
			return 0, line, false
		}
		family, ok := parseEmitAccessorFamily(p.current.literal)
		if !ok {
			if p.current.literal == emitWordAll || p.current.literal == emitWordNone {
				p.addSyntaxError(p.current.position, fmt.Sprintf("cannot combine %q with other accessor families", p.current.literal))
			} else {
				p.addSyntaxError(p.current.position, fmt.Sprintf(
					"unknown accessor family %s in emit option %q; expected pinned, bytes, reference, iter or counts",
					schema.QuotedPreview(p.current.literal), emitKeyAccessors,
				))
			}
			return 0, line, false
		}
		if selected&family != 0 {
			p.addSyntaxError(p.current.position, fmt.Sprintf("duplicate accessor family %q in emit option %q", p.current.literal, emitKeyAccessors))
			return 0, line, false
		}
		selected |= family
		p.advance(ctx)
		if p.current.kind != tokenComma || p.current.position.Line != line {
			return selected, line, true
		}
		p.advance(ctx)
		p.hoistLeading(leading)
	}
}

// skipEmitBlock consumes a misplaced or duplicate emit block so parsing can recover.
func (p *parser) skipEmitBlock(ctx context.Context) {
	p.advance(ctx)
	if p.current.kind != tokenLeftBrace {
		p.skipToDeclaration(ctx)
		return
	}
	p.advance(ctx)
	for p.current.kind != tokenRightBrace && p.current.kind != tokenEOF && !p.limitExceeded && !p.lexer.halted {
		p.advance(ctx)
	}
	if p.current.kind == tokenRightBrace {
		p.advance(ctx)
	}
}

// writeEmitBlock formats the optional emit block with tab indentation and aligned values.
//
// Takes block (*emitBlockTrivia) which supplies the parsed entries and comments.
func (f *formatter) writeEmitBlock(ctx context.Context, block *emitBlockTrivia) {
	if len(block.leading) > 0 {
		f.writeTopComments(ctx, block.leading, false)
	}
	f.writeString(keywordEmit)
	f.writeString(openBlockSuffix)
	f.writeInline(block.openInline)
	f.writeByte('\n')

	for _, group := range groupBlockItems(block.items) {
		f.writeEmitGroup(ctx, block.entries, block.items, group)
	}

	f.writeIndentedComments(ctx, block.trailing, len(block.items) > 0)
	f.writeByte('}')
	f.writeInline(block.closeInline)
	f.writeByte('\n')
}

// writeEmitGroup formats one contiguous group of emit entries with aligned values.
//
// Takes entries ([]emitBlockItem) which lists the entries in source order.
// Takes items ([]itemTrivia) which supplies comments and spacing for each entry.
// Takes group (itemGroup) which selects the entries to align together.
func (f *formatter) writeEmitGroup(ctx context.Context, entries []emitBlockItem, items []itemTrivia, group itemGroup) {
	keyWidth := maximumEmitKeyWidth(entries, group)
	for index := group.start; index < group.end; index++ {
		if f.cancelled(ctx) {
			return
		}
		entry := &entries[index]
		f.writeItemLeading(ctx, &items[index], index)
		f.writeString(canonicalIndent)
		f.writeString(entry.key)
		f.writeSpaces(keyWidth - len(entry.key) + 1)
		f.writeString(entry.value)
		f.writeInline(items[index].inline)
		f.writeByte('\n')
	}
}

// parseEmitAccessorFamily maps one accessor family name to its bit flag.
//
// Takes name (string) which supplies the identifier to match.
//
// Returns schema.EmitAccessors which holds the matched flag or zero.
// Returns bool which reports whether name matched a known family.
func parseEmitAccessorFamily(name string) (schema.EmitAccessors, bool) {
	switch name {
	case emitAccessorPinned:
		return schema.EmitAccessorPinned, true
	case emitAccessorBytes:
		return schema.EmitAccessorBytes, true
	case emitAccessorReference:
		return schema.EmitAccessorReference, true
	case emitAccessorIter:
		return schema.EmitAccessorIter, true
	case emitAccessorCounts:
		return schema.EmitAccessorCounts, true
	default:
		return 0, false
	}
}

// maximumEmitKeyWidth returns the longest option key length in group.
//
// Takes entries ([]emitBlockItem) which lists the entries in source order.
// Takes group (itemGroup) which selects the items to align together.
//
// Returns int which gives the largest key width in the group.
func maximumEmitKeyWidth(entries []emitBlockItem, group itemGroup) int {
	keyWidth := 0
	for index := group.start; index < group.end; index++ {
		keyWidth = max(keyWidth, len(entries[index].key))
	}
	return keyWidth
}
