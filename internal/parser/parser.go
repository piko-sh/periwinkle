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
	"cmp"
	"context"
	"errors"
	"fmt"
	"math"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// keywordPackage identifies the package keyword.
	keywordPackage = "package"

	// keywordSchema identifies the schema keyword.
	keywordSchema = "schema"

	// keywordImport identifies the import keyword.
	keywordImport = "import"

	// keywordType identifies the type keyword.
	keywordType = "type"

	// keywordEnum identifies the enum keyword.
	keywordEnum = "enum"

	// keywordStruct identifies the struct keyword.
	keywordStruct = "struct"

	// keywordUnion identifies the union keyword.
	keywordUnion = "union"

	// keywordRecord identifies the record keyword.
	keywordRecord = "record"

	// keywordMap identifies the map keyword.
	keywordMap = "map"

	// keywordString identifies the string keyword.
	keywordString = "string"

	// keywordByte identifies the byte keyword.
	keywordByte = "byte"

	// keywordValue identifies the built-in dynamic value keyword.
	keywordValue = "value"

	// keywordTrue identifies the true keyword.
	keywordTrue = "true"

	// keywordFalse identifies the false keyword.
	keywordFalse = "false"

	// attributeRoot identifies the @root attribute.
	attributeRoot = "@root"

	// attributeOpen identifies the @open attribute.
	attributeOpen = "@open"

	// attributeTree identifies the @tree attribute.
	attributeTree = "@tree"

	// attributeDAG identifies the @dag attribute.
	attributeDAG = "@dag"

	// attributeShared identifies the @shared attribute.
	attributeShared = "@shared"

	// attributeSortedBy identifies the @sorted_by attribute.
	attributeSortedBy = "@sorted_by"

	// attributeID identifies the @id attribute.
	attributeID = "@id"

	// attributeSince identifies the @since attribute.
	attributeSince = "@since"

	// attributeDeprecated identifies the @deprecated attribute.
	attributeDeprecated = "@deprecated"

	// attributeNullable identifies the @nullable attribute.
	attributeNullable = "@nullable"

	// attributeRawIEEE754 identifies the @raw_ieee754 attribute.
	attributeRawIEEE754 = "@raw_ieee754"

	// attributeFieldID identifies @field_id, which pins a logical digest ID.
	attributeFieldID = "@field_id"

	// attributeRenamedFrom identifies @renamed_from, which supplies the previous field name.
	attributeRenamedFrom = "@renamed_from"

	// decimalBase selects base 10 for integer literals.
	decimalBase = 10

	// hexadecimalBase selects base 16 for 0x integer literals.
	hexadecimalBase = 16
)

// declarationKind identifies which Schema slice holds a top-level declaration.
type declarationKind uint8

const (
	// declarationEnum selects an enum declaration.
	declarationEnum declarationKind = iota

	// declarationStruct selects an inline struct declaration.
	declarationStruct

	// declarationUnion selects a union declaration.
	declarationUnion

	// declarationRecord selects a record declaration.
	declarationRecord
)

// itemTrivia stores comment and spacing trivia for a single block item.
type itemTrivia struct {
	// inline stores the comment after a body item.
	inline string

	// leading holds preceding comments in source order.
	leading []commentTrivia

	// blankLineBefore records a blank line before the item.
	blankLineBefore bool
}

// declarationTrivia stores declaration order and comment trivia for canonical formatting.
type declarationTrivia struct {
	// openInline stores the comment after the opening brace.
	openInline string

	// closeInline stores the comment after the closing brace.
	closeInline string

	// leading holds preceding comments in source order.
	leading []commentTrivia

	// items associates comments with declaration body items.
	items []itemTrivia

	// trailing holds comments before the closing brace.
	trailing []commentTrivia

	// rawAttributes preserves conflicting attributes for formatting.
	rawAttributes []string

	// index selects the declaration within its kind.
	index int

	// kind selects the declaration category.
	kind declarationKind
}

// importTrivia preserves comments around a single import directive for formatting.
type importTrivia struct {
	// inline stores the comment after the import path.
	inline string

	// leading holds preceding comments in source order.
	leading []commentTrivia

	// index selects the corresponding schema.Imports entry.
	index int
}

// parsedFile pairs the unresolved schema with comments and source order for formatting.
type parsedFile struct {
	// schema stores the parsed declarations.
	schema *schema.Schema

	// emitBlock stores formatting trivia for the optional emit block.
	emitBlock *emitBlockTrivia

	// packageInline stores the comment after the package name.
	packageInline string

	// schemaInline stores the comment after the schema name.
	schemaInline string

	// packageLeading holds comments before the package directive.
	packageLeading []commentTrivia

	// schemaLeading holds comments before the schema directive.
	schemaLeading []commentTrivia

	// imports preserves import comment trivia for canonical formatting.
	imports []importTrivia

	// eofComments holds comments following the last declaration.
	eofComments []commentTrivia

	// declarations preserves declaration order and formatting details.
	declarations []declarationTrivia

	// tokenCount counts scanned tokens in this source file.
	tokenCount int
}

// recordFieldModifiers collects optional same-line trailing modifiers on a record field.
type recordFieldModifiers struct {
	// renamedFrom records the @renamed_from argument.
	renamedFrom string

	// defaultLiteral stores the parsed field default.
	defaultLiteral schema.DefaultLiteral

	// since records the epoch introducing the field.
	since uint32

	// fieldID records the @field_id argument.
	fieldID uint32

	// hasDefault records whether a default appeared.
	hasDefault bool

	// hasSince records whether an epoch was specified.
	hasSince bool

	// deprecated records the @deprecated attribute.
	deprecated bool

	// nullable records the @nullable attribute.
	nullable bool

	// rawIEEE754 records whether the field preserves floating-point bits.
	rawIEEE754 bool

	// hasFieldID records whether @field_id appeared.
	hasFieldID bool
}

// parser implements recursive-descent parsing for Periwinkle v1 .pwk files.
//
//rocq:invariant 0 <= self.declarationCount && 0 <= self.fieldCount claim=P-PARSER-LIMITS
type parser struct {
	// lexer supplies tokens and collects diagnostics.
	lexer *lexer

	// current holds the next token to consume.
	current token

	// peek holds the token following current.
	peek token

	// options stores the effective parser limits.
	options ParseOptions

	// declarationCount counts top-level declarations.
	declarationCount int

	// fieldCount counts body items across declarations.
	fieldCount int

	// limitExceeded stops parsing after a resource limit violation.
	limitExceeded bool
}

// parseFile parses the package and schema header followed by all type declarations.
//
// Returns *parsedFile which contains declarations and formatting details.
func (p *parser) parseFile(ctx context.Context) *parsedFile {
	file := &parsedFile{
		schema:         newEmptySchema(),
		emitBlock:      nil,
		packageInline:  "",
		schemaInline:   "",
		packageLeading: nil,
		schemaLeading:  nil,
		imports:        nil,
		eofComments:    nil,
		declarations:   nil,
		tokenCount:     0,
	}

	p.parseHeader(ctx, file)

	for p.current.kind != tokenEOF && !p.limitExceeded && !p.lexer.halted {
		before := p.current.position.Offset
		p.parseDeclaration(ctx, file)
		if p.current.kind != tokenEOF && p.current.position.Offset == before {
			p.advance(ctx)
		}
	}

	if p.current.kind == tokenEOF {
		file.eofComments = p.takeLeading()
	}
	return file
}

// parseHeader parses the mandatory package and schema directives at file start.
//
// Takes file (*parsedFile) which receives the package and schema directives.
func (p *parser) parseHeader(ctx context.Context, file *parsedFile) {
	file.packageLeading = p.takeLeading()
	file.schema.FileComment = joinComments(file.packageLeading)
	file.schema.Position = p.current.position

	if p.expectKeyword(ctx, keywordPackage) {
		p.hoistLeading(&file.packageLeading)
		if packageName, endLine, ok := p.expectIdentifierWithLine(ctx, "package name"); ok {
			file.schema.Package = packageName
			file.packageInline = p.takeInlineComment(endLine)
			p.expectHeaderEndOfLine(ctx, endLine)
		}
	}

	file.schemaLeading = p.takeLeading()
	if p.expectKeyword(ctx, keywordSchema) {
		p.hoistLeading(&file.schemaLeading)
		if name, endLine, ok := p.expectIdentifierWithLine(ctx, "schema name"); ok {
			file.schema.Name = name
			file.schemaInline = p.takeInlineComment(endLine)
			p.expectHeaderEndOfLine(ctx, endLine)
		}
	}

	p.parseImports(ctx, file)

	if p.current.kind == tokenIdentifier && p.current.literal == keywordEmit {
		p.parseEmitBlock(ctx, file)
	}
}

// parseDeclaration parses optional leading @-attributes and one "type Name kind { ... }".
//
// Takes file (*parsedFile) which receives the parsed declaration and comments.
func (p *parser) parseDeclaration(ctx context.Context, file *parsedFile) {
	leading := p.takeLeading()
	startPosition := p.current.position

	if p.current.kind != tokenAttribute && (p.current.kind != tokenIdentifier || p.current.literal != keywordType) {
		p.handleUnexpectedDeclarationToken(ctx, file)
		return
	}

	if !p.countDeclaration(startPosition) {
		return
	}

	attributes := p.parseLeadingDeclarationAttributes(ctx, &leading)
	if !p.expectKeyword(ctx, keywordType) {
		p.skipToDeclaration(ctx)
		return
	}

	p.hoistLeading(&leading)
	name, ok := p.expectIdentifier(ctx, "type name")
	if !ok {
		p.skipToDeclaration(ctx)
		return
	}

	p.hoistLeading(&leading)
	if p.current.kind != tokenIdentifier {
		p.addSyntaxError(p.current.position, fmt.Sprintf("expected enum, struct, union, or record, got %s", describeToken(p.current)))
		p.skipToDeclaration(ctx)
		return
	}

	switch p.current.literal {
	case keywordEnum:
		p.parseEnumDeclaration(ctx, file, startPosition, name, leading, attributes)
	case keywordStruct:
		p.parseStructDeclaration(ctx, file, startPosition, name, leading, attributes)
	case keywordUnion:
		p.parseUnionDeclaration(ctx, file, startPosition, name, leading, attributes)
	case keywordRecord:
		p.parseRecordDeclaration(ctx, file, startPosition, name, leading, attributes)
	default:
		p.addSyntaxError(p.current.position, fmt.Sprintf("expected enum, struct, union, or record, got %s", schema.QuotedPreview(p.current.literal)))
		p.skipToDeclaration(ctx)
	}
}

// parseEnumDeclaration parses "enum <Underlying> { ... }" and appends it to file.
//
// Takes file (*parsedFile) which receives the parsed declaration and comments.
// Takes startPosition (schema.Position) which locates the beginning of the declaration.
// Takes name (string) which identifies the declaration.
// Takes leading ([]commentTrivia) which supplies the preceding comments.
// Takes attributes ([]parsedDeclarationAttribute) which lists the leading attributes.
func (p *parser) parseEnumDeclaration(
	ctx context.Context,
	file *parsedFile,
	startPosition schema.Position,
	name string,
	leading []commentTrivia,
	attributes []parsedDeclarationAttribute,
) {
	p.advance(ctx)
	p.hoistLeading(&leading)

	underlying := p.parseEnumUnderlying(ctx)
	open := p.applyEnumAttributes(attributes)

	p.hoistLeading(&leading)
	openLine, ok := p.expectToken(ctx, tokenLeftBrace)
	if !ok {
		p.skipToDeclaration(ctx)
		return
	}
	openInline := p.takeInlineComment(openLine)

	values, items, trailing := p.parseBlockItems(ctx, p.parseEnumValue)
	closeInline := p.consumeClosingBrace(ctx)

	declaration := schema.EnumDeclaration{
		Values:     values,
		Name:       name,
		Comment:    joinComments(leading),
		Position:   startPosition,
		Underlying: underlying,
		Open:       open,
	}
	index := len(file.schema.Enums)
	file.schema.Enums = append(file.schema.Enums, declaration)
	file.declarations = append(file.declarations, declarationTrivia{
		openInline:    openInline,
		closeInline:   closeInline,
		leading:       leading,
		items:         items,
		trailing:      trailing,
		rawAttributes: nil,
		index:         index,
		kind:          declarationEnum,
	})
}

// parseEnumUnderlying parses the integer scalar underlying an enum declaration.
//
// Returns schema.ScalarKind which identifies the enum storage type.
func (p *parser) parseEnumUnderlying(ctx context.Context) schema.ScalarKind {
	if p.current.kind == tokenIdentifier {
		if scalar, ok := schema.ParseScalarKind(p.current.literal); ok && scalar.IsInteger() {
			p.advance(ctx)
			return scalar
		}
	}
	p.addSyntaxError(p.current.position, fmt.Sprintf("expected integer underlying type, got %s", describeToken(p.current)))
	if p.current.kind == tokenIdentifier {
		p.advance(ctx)
	}
	return schema.ScalarNone
}

// parseEnumValue parses one "Name = IntLit" enumerator.
//
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns schema.EnumValue which contains the parsed enum member.
// Returns string which contains the optional trailing comment.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseEnumValue(ctx context.Context, leading *[]commentTrivia) (schema.EnumValue, string, bool) {
	itemPosition := p.current.position
	name, ok := p.expectIdentifier(ctx, "enum value name")
	if !ok {
		return schema.EnumValue{}, "", false
	}

	p.hoistLeading(leading)
	if _, ok := p.expectToken(ctx, tokenEqual); !ok {
		return schema.EnumValue{}, "", false
	}

	p.hoistLeading(leading)
	integerValue, endLine, ok := p.parseSignedInt64(ctx, "enum value")
	if !ok {
		return schema.EnumValue{}, "", false
	}

	inline := p.takeInlineComment(endLine)
	p.expectBodyEndOfLine(ctx, endLine)
	return schema.EnumValue{
		Name:     name,
		Comment:  joinComments(*leading),
		Position: itemPosition,
		Value:    integerValue,
	}, inline, true
}

// parseStructDeclaration parses "struct { ... }" and appends it to file.
//
// Takes file (*parsedFile) which receives the parsed declaration and comments.
// Takes startPosition (schema.Position) which locates the beginning of the declaration.
// Takes name (string) which identifies the declaration.
// Takes leading ([]commentTrivia) which supplies the preceding comments.
// Takes attributes ([]parsedDeclarationAttribute) which lists the leading attributes.
func (p *parser) parseStructDeclaration(
	ctx context.Context,
	file *parsedFile,
	startPosition schema.Position,
	name string,
	leading []commentTrivia,
	attributes []parsedDeclarationAttribute,
) {
	p.advance(ctx)

	declaration := schema.StructDeclaration{
		Fields:              nil,
		Pads:                nil,
		DuplicateAttributes: nil,
		Name:                name,
		Comment:             joinComments(leading),
		SortedBy:            "",
		Position:            startPosition,
		SortedByFieldIndex:  -1,
		Size:                0,
		Alignment:           0,
	}
	rawAttributes := p.applyStructAttributes(&declaration, attributes)

	p.hoistLeading(&leading)
	openLine, ok := p.expectToken(ctx, tokenLeftBrace)
	if !ok {
		p.skipToDeclaration(ctx)
		return
	}
	openInline := p.takeInlineComment(openLine)

	fields, items, trailing := p.parseBlockItems(ctx, p.parseStructField)
	closeInline := p.consumeClosingBrace(ctx)

	declaration.Fields = fields
	declaration.Comment = joinComments(leading)
	index := len(file.schema.Structs)
	file.schema.Structs = append(file.schema.Structs, declaration)
	file.declarations = append(file.declarations, declarationTrivia{
		openInline:    openInline,
		closeInline:   closeInline,
		leading:       leading,
		items:         items,
		trailing:      trailing,
		rawAttributes: rawAttributes,
		index:         index,
		kind:          declarationStruct,
	})
}

// parseStructField parses one "Name Type [ @raw_ieee754 ]" field.
//
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns schema.StructField which contains the parsed inline field.
// Returns string which contains the optional trailing comment.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseStructField(ctx context.Context, leading *[]commentTrivia) (schema.StructField, string, bool) {
	fieldPosition := p.current.position
	name, ok := p.expectIdentifier(ctx, "struct field name")
	if !ok {
		return schema.StructField{}, "", false
	}

	p.hoistLeading(leading)
	typeExpression, endLine, ok := p.parseTypeExpression(ctx, 0, leading)
	if !ok {
		return schema.StructField{}, "", false
	}

	rawIEEE754 := false
	for p.current.kind == tokenAttribute && p.current.position.Line == endLine {
		attribute := p.current
		p.advance(ctx)
		if attribute.literal == attributeRawIEEE754 {
			if rawIEEE754 {
				p.addSyntaxError(attribute.position, "duplicate @raw_ieee754 attribute")
			}
			rawIEEE754 = true
			continue
		}
		p.addSyntaxError(attribute.position, fmt.Sprintf("unknown or invalid struct field attribute %s", schema.QuotedPreview(attribute.literal)))
	}

	inline := p.takeInlineComment(endLine)
	p.expectBodyEndOfLine(ctx, endLine)

	return schema.StructField{
		Name:       name,
		Comment:    joinComments(*leading),
		Position:   fieldPosition,
		Type:       typeExpression,
		Offset:     0,
		Size:       0,
		Alignment:  0,
		RawIEEE754: rawIEEE754,
	}, inline, true
}

// parseUnionDeclaration parses "union { ... }" and appends it to file.
//
// Takes file (*parsedFile) which receives the parsed declaration and comments.
// Takes startPosition (schema.Position) which locates the beginning of the declaration.
// Takes name (string) which identifies the declaration.
// Takes leading ([]commentTrivia) which supplies the preceding comments.
// Takes attributes ([]parsedDeclarationAttribute) which lists the leading attributes.
func (p *parser) parseUnionDeclaration(
	ctx context.Context,
	file *parsedFile,
	startPosition schema.Position,
	name string,
	leading []commentTrivia,
	attributes []parsedDeclarationAttribute,
) {
	p.advance(ctx)
	p.rejectDeclarationAttributes(keywordUnion, attributes)

	p.hoistLeading(&leading)
	openLine, ok := p.expectToken(ctx, tokenLeftBrace)
	if !ok {
		p.skipToDeclaration(ctx)
		return
	}
	openInline := p.takeInlineComment(openLine)

	variants, items, trailing := p.parseBlockItems(ctx, p.parseUnionVariant)
	closeInline := p.consumeClosingBrace(ctx)

	declaration := schema.UnionDeclaration{
		Variants: variants,
		Name:     name,
		Comment:  joinComments(leading),
		Position: startPosition,
	}
	index := len(file.schema.Unions)
	file.schema.Unions = append(file.schema.Unions, declaration)
	file.declarations = append(file.declarations, declarationTrivia{
		openInline:    openInline,
		closeInline:   closeInline,
		leading:       leading,
		items:         items,
		trailing:      trailing,
		rawAttributes: nil,
		index:         index,
		kind:          declarationUnion,
	})
}

// parseUnionVariant parses one "Name [ Type ] = Tag" union variant.
//
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns schema.UnionVariant which contains the parsed variant.
// Returns string which contains the optional trailing comment.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseUnionVariant(ctx context.Context, leading *[]commentTrivia) (schema.UnionVariant, string, bool) {
	variantPosition := p.current.position
	name, ok := p.expectIdentifier(ctx, "union variant name")
	if !ok {
		return schema.UnionVariant{}, "", false
	}

	p.hoistLeading(leading)
	var payload *schema.TypeExpression
	if p.current.kind != tokenEqual {
		parsed, _, ok := p.parseTypeExpression(ctx, 0, leading)
		if !ok {
			return schema.UnionVariant{}, "", false
		}
		if parsed.Optional {
			p.addSyntaxError(parsed.Position, "optional modifier '?' is not permitted on union variant payload")
		}
		payload = &parsed
	}

	p.hoistLeading(leading)
	if _, ok := p.expectToken(ctx, tokenEqual); !ok {
		return schema.UnionVariant{}, "", false
	}

	p.hoistLeading(leading)
	tagValue, endLine, ok := p.parseSignedInt64(ctx, "union tag")
	if !ok {
		return schema.UnionVariant{}, "", false
	}
	if tagValue < 0 || tagValue > math.MaxUint8 {
		p.addSyntaxError(variantPosition, fmt.Sprintf("union tag %d must be in range 0..255", tagValue))
		tagValue = 0
	}

	inline := p.takeInlineComment(endLine)
	p.expectBodyEndOfLine(ctx, endLine)
	return schema.UnionVariant{
		Payload:         payload,
		Name:            name,
		Comment:         joinComments(*leading),
		Position:        variantPosition,
		PayloadSize:     0,
		TargetSectionID: 0,
		Tag:             uint8(tagValue),
		PayloadKind:     schema.UnionPayloadUnit,
	}, inline, true
}

// parseRecordDeclaration appends a record with its leading attributes to the file.
//
// Takes file (*parsedFile) which receives the parsed declaration and comments.
// Takes startPosition (schema.Position) which locates the beginning of the declaration.
// Takes name (string) which identifies the declaration.
// Takes leading ([]commentTrivia) which supplies the preceding comments.
// Takes attributes ([]parsedDeclarationAttribute) which lists the leading attributes.
func (p *parser) parseRecordDeclaration(
	ctx context.Context,
	file *parsedFile,
	startPosition schema.Position,
	name string,
	leading []commentTrivia,
	attributes []parsedDeclarationAttribute,
) {
	p.advance(ctx)

	declaration := newRecordDeclaration(name, startPosition, false)
	rawAttributes := p.applyRecordAttributes(&declaration, attributes)

	p.hoistLeading(&leading)
	openLine, ok := p.expectToken(ctx, tokenLeftBrace)
	if !ok {
		p.skipToDeclaration(ctx)
		return
	}
	openInline := p.takeInlineComment(openLine)

	fields, items, trailing := p.parseBlockItems(ctx, p.parseRecordField)
	closeInline := p.consumeClosingBrace(ctx)

	declaration.Fields = fields
	declaration.Comment = joinComments(leading)

	if declaration.IsRoot && !p.countRoot(len(file.schema.RootRecordIndices), startPosition) {
		return
	}
	index := len(file.schema.Records)
	file.schema.Records = append(file.schema.Records, declaration)
	if declaration.IsRoot {
		if file.schema.RootRecordIndex < 0 {
			file.schema.RootRecordIndex = index
		}
		file.schema.RootRecordIndices = append(file.schema.RootRecordIndices, index)
	}
	file.declarations = append(file.declarations, declarationTrivia{
		openInline:    openInline,
		closeInline:   closeInline,
		leading:       leading,
		items:         items,
		trailing:      trailing,
		rawAttributes: rawAttributes,
		index:         index,
		kind:          declarationRecord,
	})
}

// parseRecordField parses a record field and its modifiers.
//
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns schema.FieldDeclaration which contains the parsed record field.
// Returns string which contains the optional trailing comment.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseRecordField(ctx context.Context, leading *[]commentTrivia) (schema.FieldDeclaration, string, bool) {
	fieldPosition := p.current.position
	name, ok := p.expectIdentifier(ctx, "field name")
	if !ok {
		return schema.FieldDeclaration{}, "", false
	}

	p.hoistLeading(leading)
	typeExpression, endLine, ok := p.parseTypeExpression(ctx, 0, leading)
	if !ok {
		return schema.FieldDeclaration{}, "", false
	}

	modifiers, endLine, ok := p.parseRecordFieldModifiers(ctx, endLine, leading)
	if !ok {
		return schema.FieldDeclaration{}, "", false
	}

	inline := p.takeInlineComment(endLine)
	p.expectBodyEndOfLine(ctx, endLine)

	return schema.FieldDeclaration{
		Name:             name,
		Comment:          joinComments(*leading),
		DesugaredRecord:  "",
		Position:         fieldPosition,
		Default:          modifiers.defaultLiteral,
		Type:             typeExpression,
		Layout:           schema.FieldLayout{},
		Since:            modifiers.since,
		TargetSectionID:  0,
		RenamedFrom:      modifiers.renamedFrom,
		FieldID:          modifiers.fieldID,
		Deprecated:       modifiers.deprecated,
		Nullable:         modifiers.nullable,
		RawIEEE754:       modifiers.rawIEEE754,
		HasTargetSection: false,
		HasFieldID:       modifiers.hasFieldID,
	}, inline, true
}

// parseRecordFieldModifiers parses same-line defaults and attributes in any order.
//
// Takes endLine (int) which identifies the last line of the preceding expression.
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns recordFieldModifiers which records the parsed default and attributes.
// Returns int which gives the last source line of the item.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseRecordFieldModifiers(ctx context.Context, endLine int, leading *[]commentTrivia) (recordFieldModifiers, int, bool) {
	var modifiers recordFieldModifiers
	for p.current.position.Line == endLine && (p.current.kind == tokenEqual || p.current.kind == tokenAttribute) {
		var ok bool
		if p.current.kind == tokenEqual {
			endLine, ok = p.parseRecordFieldDefault(ctx, &modifiers, endLine)
		} else {
			endLine, ok = p.parseRecordFieldAttribute(ctx, &modifiers, endLine, leading)
		}
		if !ok {
			return modifiers, endLine, false
		}
	}
	return modifiers, endLine, true
}

// parseRecordFieldDefault parses a same-line "= Literal" clause on a record field.
//
// Takes modifiers (*recordFieldModifiers) which receives the field modifiers.
// Takes endLine (int) which identifies the last line of the preceding expression.
//
// Returns int which gives the last source line of the item.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseRecordFieldDefault(ctx context.Context, modifiers *recordFieldModifiers, endLine int) (int, bool) {
	equalPosition := p.current.position
	p.advance(ctx)
	if modifiers.hasDefault {
		p.addSyntaxError(equalPosition, "duplicate default value")
	}
	if p.current.position.Line != endLine {
		p.addSyntaxError(equalPosition, fmt.Sprintf("expected default literal, got %s", describeToken(p.current)))
		return endLine, false
	}
	defaultLiteral, defaultLine, ok := p.parseDefaultLiteral(ctx)
	if !ok {
		return defaultLine, false
	}
	if !modifiers.hasDefault {
		modifiers.defaultLiteral = defaultLiteral
	}
	modifiers.hasDefault = true
	return defaultLine, true
}

// parseRecordFieldAttribute parses one same-line trailing @-attribute on a record field.
//
// Takes modifiers (*recordFieldModifiers) which receives the field modifiers.
// Takes endLine (int) which identifies the last line of the preceding expression.
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns int which gives the last source line of the item.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseRecordFieldAttribute(
	ctx context.Context,
	modifiers *recordFieldModifiers,
	endLine int,
	leading *[]commentTrivia,
) (int, bool) {
	attribute := p.current
	p.advance(ctx)

	switch attribute.literal {
	case attributeSince:
		if modifiers.hasSince {
			p.addSyntaxError(attribute.position, "duplicate @since attribute")
		}
		value, closeLine, ok := p.parseSinceArgument(ctx, attribute.position, leading)
		if !ok {
			return closeLine, false
		}
		if !modifiers.hasSince {
			modifiers.since = value
		}
		modifiers.hasSince = true
		return closeLine, true
	case attributeDeprecated:
		if modifiers.deprecated {
			p.addSyntaxError(attribute.position, "duplicate @deprecated attribute")
		}
		modifiers.deprecated = true
		return endLine, true
	case attributeNullable:
		if modifiers.nullable {
			p.addSyntaxError(attribute.position, "duplicate @nullable attribute")
		}
		modifiers.nullable = true
		return endLine, true
	case attributeRawIEEE754:
		if modifiers.rawIEEE754 {
			p.addSyntaxError(attribute.position, "duplicate @raw_ieee754 attribute")
		}
		modifiers.rawIEEE754 = true
		return endLine, true
	case attributeFieldID:
		return p.parseFieldIDAttribute(ctx, modifiers, attribute.position, leading)
	case attributeRenamedFrom:
		return p.parseRenamedFromAttribute(ctx, modifiers, attribute.position, leading)
	default:
		p.addSyntaxError(attribute.position, fmt.Sprintf("unknown or invalid field attribute %s", schema.QuotedPreview(attribute.literal)))
		return endLine, true
	}
}

// parseFieldIDAttribute records the first valid unsigned 32-bit @field_id.
//
// A duplicate or out-of-range ID produces a diagnostic and leaves the field ID unchanged.
//
// Takes modifiers (*recordFieldModifiers) which receives the field modifiers.
// Takes position (schema.Position) which locates the attribute in the source.
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns int which gives the last source line of the item.
// Returns bool which reports whether the parser consumed the complete attribute.
func (p *parser) parseFieldIDAttribute(ctx context.Context, modifiers *recordFieldModifiers, position schema.Position, leading *[]commentTrivia) (int, bool) {
	if modifiers.hasFieldID {
		p.addSyntaxError(position, "duplicate @field_id attribute")
	}
	if _, ok := p.expectToken(ctx, tokenLeftParenthesis); !ok {
		return position.Line, false
	}
	p.hoistLeading(leading)
	value, _, ok := p.parseSignedInt64(ctx, "field ID")
	if !ok {
		return p.current.position.Line, false
	}
	p.hoistLeading(leading)
	closeLine, ok := p.expectToken(ctx, tokenRightParenthesis)
	if !ok {
		return closeLine, false
	}
	if value < 0 || value > math.MaxUint32 {
		p.addSyntaxError(position, fmt.Sprintf("@field_id %d must be a non-negative 32-bit integer", value))
		return closeLine, true
	}
	if !modifiers.hasFieldID {
		modifiers.fieldID = uint32(value)
	}
	modifiers.hasFieldID = true
	return closeLine, true
}

// parseRenamedFromAttribute records the first field name supplied by @renamed_from.
//
// Takes modifiers (*recordFieldModifiers) which receives the field modifiers.
// Takes position (schema.Position) which locates the attribute in the source.
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns int which gives the last source line of the item.
// Returns bool which reports whether the parser consumed the complete attribute.
func (p *parser) parseRenamedFromAttribute(ctx context.Context, modifiers *recordFieldModifiers, position schema.Position, leading *[]commentTrivia) (int, bool) {
	if modifiers.renamedFrom != "" {
		p.addSyntaxError(position, "duplicate @renamed_from attribute")
	}
	if _, ok := p.expectToken(ctx, tokenLeftParenthesis); !ok {
		return position.Line, false
	}
	p.hoistLeading(leading)
	name, ok := p.expectIdentifier(ctx, "renamed_from field name")
	if !ok {
		return p.current.position.Line, false
	}
	p.hoistLeading(leading)
	closeLine, ok := p.expectToken(ctx, tokenRightParenthesis)
	if !ok {
		return closeLine, false
	}
	if modifiers.renamedFrom == "" {
		modifiers.renamedFrom = name
	}
	return closeLine, true
}

// parseSinceArgument reads the unsigned 32-bit epoch in @since(...).
//
// Takes position (schema.Position) which locates the input in the source.
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns uint32 which gives the parsed epoch number.
// Returns int which gives the last source line of the item.
// Returns bool which reports whether parsing succeeded.
func (p *parser) parseSinceArgument(ctx context.Context, position schema.Position, leading *[]commentTrivia) (uint32, int, bool) {
	if _, ok := p.expectToken(ctx, tokenLeftParenthesis); !ok {
		return 0, position.Line, false
	}
	p.hoistLeading(leading)
	epochValue, _, ok := p.parseSignedInt64(ctx, "epoch")
	if !ok {
		return 0, p.current.position.Line, false
	}
	p.hoistLeading(leading)
	closeLine, ok := p.expectToken(ctx, tokenRightParenthesis)
	if !ok {
		return 0, closeLine, false
	}
	if epochValue < 0 || epochValue > math.MaxUint32 {
		p.addSyntaxError(position, fmt.Sprintf("@since epoch %d must be a non-negative 32-bit integer", epochValue))
		return 0, closeLine, true
	}
	return uint32(epochValue), closeLine, true
}

// expectHeaderEndOfLine checks that no unexpected tokens trail a header directive.
//
// Takes endLine (int) which identifies the last line of the preceding expression.
func (p *parser) expectHeaderEndOfLine(ctx context.Context, endLine int) {
	if p.current.kind != tokenEOF && p.current.position.Line == endLine {
		p.addSyntaxError(p.current.position, fmt.Sprintf("expected newline, got %s", describeToken(p.current)))
		p.skipToNextLine(ctx, endLine)
	}
}

// expectBodyEndOfLine checks that a block item ends at a newline or '}'.
//
// Takes endLine (int) which identifies the last line of the preceding expression.
func (p *parser) expectBodyEndOfLine(ctx context.Context, endLine int) {
	if p.current.kind != tokenRightBrace && p.current.kind != tokenEOF && p.current.position.Line == endLine {
		p.addSyntaxError(p.current.position, fmt.Sprintf("expected newline or '}', got %s", describeToken(p.current)))
		p.skipToNextLine(ctx, endLine)
	}
}

// consumeClosingBrace consumes '}' and captures any inline comment on the closing line.
//
// Returns string which contains the optional closing comment.
func (p *parser) consumeClosingBrace(ctx context.Context) string {
	if p.current.kind != tokenRightBrace {
		p.addSyntaxError(p.current.position, fmt.Sprintf("expected '}', got %s", describeToken(p.current)))
		return ""
	}
	closeLine := p.current.position.Line
	p.advance(ctx)
	return p.takeInlineComment(closeLine)
}

// advance moves the parser forward by one token.
func (p *parser) advance(ctx context.Context) {
	p.current = p.peek
	p.peek = p.lexer.nextToken(ctx)
}

// takeLeading detaches and returns all leading comments attached to the current token.
//
// Returns []commentTrivia which contains the preceding comments.
func (p *parser) takeLeading() []commentTrivia {
	comments := p.current.leading
	p.current.leading = nil
	return comments
}

// hoistLeading moves any stray mid-production comments from p.current into destination.
//
// Takes destination (*[]commentTrivia) which receives the preceding comments.
func (p *parser) hoistLeading(destination *[]commentTrivia) {
	if len(p.current.leading) == 0 {
		return
	}
	for index := range p.current.leading {
		comment := p.current.leading[index]
		comment.blankLineBefore = false
		*destination = append(*destination, comment)
	}
	p.current.leading = nil
}

// takeInlineComment pops the first leading comment on p.current if it sits on targetLine.
//
// Takes targetLine (int) which selects the line containing the comment.
//
// Returns string which contains the matching comment or is empty.
func (p *parser) takeInlineComment(targetLine int) string {
	if len(p.current.leading) == 0 || p.current.leading[0].position.Line != targetLine {
		return ""
	}
	text := p.current.leading[0].text
	p.current.leading = p.current.leading[1:]
	return text
}

// expectKeyword consumes an identifier matching keyword or records a syntax error.
//
// Takes keyword (string) which specifies the required keyword.
//
// Returns bool which reports whether the required keyword was consumed.
func (p *parser) expectKeyword(ctx context.Context, keyword string) bool {
	if p.current.kind == tokenIdentifier && p.current.literal == keyword {
		p.advance(ctx)
		return true
	}
	p.addSyntaxError(p.current.position, fmt.Sprintf("expected %q, got %s", keyword, describeToken(p.current)))
	return false
}

// expectIdentifier consumes an identifier or records a syntax error.
//
// Takes label (string) which names the expected identifier in diagnostics.
//
// Returns string which contains the parsed name.
// Returns bool which reports whether the expected token was consumed.
func (p *parser) expectIdentifier(ctx context.Context, label string) (string, bool) {
	literal, _, ok := p.expectIdentifierWithLine(ctx, label)
	return literal, ok
}

// expectIdentifierWithLine consumes an identifier and records its source line.
//
// Takes label (string) which names the expected identifier in diagnostics.
//
// Returns string which contains the parsed name.
// Returns int which gives the source line of the token.
// Returns bool which reports whether the expected token was consumed.
func (p *parser) expectIdentifierWithLine(ctx context.Context, label string) (string, int, bool) {
	if p.current.kind == tokenIdentifier {
		literal := p.current.literal
		line := p.current.position.Line
		p.advance(ctx)
		return literal, line, true
	}
	p.addSyntaxError(p.current.position, fmt.Sprintf("expected %s, got %s", label, describeToken(p.current)))
	return "", p.current.position.Line, false
}

// expectToken consumes a token of kind or records a syntax error.
//
// Takes kind (tokenKind) which identifies the token category.
//
// Returns int which gives the source line of the token.
// Returns bool which reports whether the expected token was consumed.
func (p *parser) expectToken(ctx context.Context, kind tokenKind) (int, bool) {
	if p.current.kind == kind {
		line := p.current.position.Line
		p.advance(ctx)
		return line, true
	}
	p.addSyntaxError(p.current.position, fmt.Sprintf("expected %s, got %s", kind.String(), describeToken(p.current)))
	return p.current.position.Line, false
}

// countDeclaration increments declarationCount and enforces MaxDeclarations.
//
// Takes position (schema.Position) which locates the input in the source.
//
// Returns bool which reports whether another declaration fits the limit.
//
//rocq:generator params=self,position generateCountParser
//rocq:ensures result == (old(self.declarationCount) < self.options.MaxDeclarations) claim=P-PARSER-LIMITS
//rocq:ensures result ==> self.declarationCount == old(self.declarationCount) + 1 claim=P-PARSER-LIMITS
//rocq:ensures !result ==> self.limitExceeded && self.declarationCount == old(self.declarationCount) claim=P-PARSER-LIMITS
func (p *parser) countDeclaration(position schema.Position) bool {
	if p.declarationCount >= p.options.MaxDeclarations {
		p.addLimitError(position, fmt.Sprintf("declaration count exceeds limit %d", p.options.MaxDeclarations))
		return false
	}
	//rocq:meter name=parse_decl
	p.declarationCount++
	return true
}

// countRoot enforces MaxRoots before another root record is added.
//
// Takes roots (int) which counts the roots parsed so far.
// Takes position (schema.Position) which locates the record in the source.
//
// Returns bool which reports whether another root fits the limit.
//
//rocq:ensures result == (roots < self.options.MaxRoots) claim=P-PARSER-LIMITS
//rocq:ensures !result ==> self.limitExceeded claim=P-PARSER-LIMITS
func (p *parser) countRoot(roots int, position schema.Position) bool {
	if roots >= p.options.MaxRoots {
		p.addLimitError(position, fmt.Sprintf("root record count exceeds limit %d", p.options.MaxRoots))
		return false
	}
	return true
}

// countField increments fieldCount and enforces MaxFields.
//
// Takes position (schema.Position) which locates the input in the source.
//
// Returns bool which reports whether another item fits the limit.
//
//rocq:generator params=self,position generateCountParser
//rocq:ensures result == (old(self.fieldCount) < self.options.MaxFields) claim=P-PARSER-LIMITS
//rocq:ensures result ==> self.fieldCount == old(self.fieldCount) + 1 claim=P-PARSER-LIMITS
//rocq:ensures !result ==> self.limitExceeded && self.fieldCount == old(self.fieldCount) claim=P-PARSER-LIMITS
func (p *parser) countField(position schema.Position) bool {
	if p.fieldCount >= p.options.MaxFields {
		p.addLimitError(position, fmt.Sprintf("field and variant count exceeds limit %d", p.options.MaxFields))
		return false
	}
	//rocq:meter name=parse_field
	p.fieldCount++
	return true
}

// addSyntaxError records a bounded syntax diagnostic at position. The lexer has already
// reported an illegal token, so a second diagnostic about the same token is dropped.
//
// Takes position (schema.Position) which locates the input in the source.
// Takes message (string) which describes the failure.
func (p *parser) addSyntaxError(position schema.Position, message string) {
	if p.lexer.halted || p.current.kind == tokenIllegal && p.current.position == position {
		return
	}
	p.lexer.report(newDiagnostic(schema.CodeSyntax, position, message))
}

// addIntegerError records why an integer literal could not be read.
//
// Takes position (schema.Position) which locates the literal in the source.
// Takes label (string) which names the literal in the message.
// Takes raw (string) which holds the literal text.
// Takes err (error) which comes from strconv.
func (p *parser) addIntegerError(position schema.Position, label, raw string, err error) {
	message := fmt.Sprintf("%s %s is not a valid integer", label, schema.QuotedPreview(raw))
	if errors.Is(err, strconv.ErrRange) {
		message = fmt.Sprintf("%s %s is outside the 64-bit range", label, schema.QuotedPreview(raw))
	}
	p.addNumericError(position, message)
}

// addNumericError records a numeric literal that has no value in its type's range.
//
// Takes position (schema.Position) which locates the literal in the source.
// Takes message (string) which describes the failure.
func (p *parser) addNumericError(position schema.Position, message string) {
	if p.lexer.halted {
		return
	}
	p.lexer.report(newDiagnostic(schema.CodeInvalidNumericLiteral, position, message))
}

// addLimitError records a resource-limit diagnostic and halts further parsing.
//
// Takes position (schema.Position) which locates the input in the source.
// Takes message (string) which describes the failure.
//
//rocq:generator params=self,position generateLimitParser
//rocq:requires self != nil && self.lexer != nil claim=P-PARSER-LIMITS
//rocq:ensures self.limitExceeded claim=P-PARSER-LIMITS
func (p *parser) addLimitError(position schema.Position, message string) {
	if p.limitExceeded {
		return
	}
	p.limitExceeded = true
	p.lexer.report(newDiagnostic(schema.CodeLimit, position, message))
}

// parseBlockItems parses repeated braced body items while enforcing MaxFields.
//
// Takes parseOne (func(context.Context, *[]commentTrivia) (T, string, bool)) which parses
// a single body item.
//
// Returns []T which lists the parsed items in source order.
// Returns []itemTrivia which holds the comments for each item.
// Returns []commentTrivia which holds comments before the closing brace.
func (p *parser) parseBlockItems[T any](
	ctx context.Context,
	parseOne func(context.Context, *[]commentTrivia) (T, string, bool),
) ([]T, []itemTrivia, []commentTrivia) {
	var parsed []T
	var items []itemTrivia

	for p.current.kind != tokenRightBrace && p.current.kind != tokenEOF && !p.limitExceeded && !p.lexer.halted {
		before := p.current.position.Offset
		itemLine := p.current.position.Line
		itemLeading := p.takeLeading()
		blankBefore := p.current.blankLineBefore
		if !p.countField(p.current.position) {
			break
		}
		entry, inline, ok := parseOne(ctx, &itemLeading)
		if !ok {
			p.skipToNextLine(ctx, itemLine)
			if p.current.kind != tokenRightBrace && p.current.kind != tokenEOF && p.current.position.Offset == before {
				p.advance(ctx)
			}
			continue
		}
		parsed = append(parsed, entry)
		items = append(items, itemTrivia{
			inline:          inline,
			leading:         itemLeading,
			blankLineBefore: blankBefore,
		})
	}

	trailing := p.takeLeading()
	return parsed, items, trailing
}

// skipToDeclaration advances to the next plausible top-level declaration boundary.
func (p *parser) skipToDeclaration(ctx context.Context) {
	for p.current.kind != tokenEOF && !p.limitExceeded && !p.lexer.halted {
		if p.current.kind == tokenAttribute || (p.current.kind == tokenIdentifier && p.current.literal == keywordType) {
			return
		}
		if p.current.kind == tokenRightBrace {
			p.advance(ctx)
			return
		}
		p.advance(ctx)
	}
}

// skipToNextLine skips remaining tokens on line up to the next line, '}', or EOF.
//
// Takes line (int) which identifies the line to skip.
func (p *parser) skipToNextLine(ctx context.Context, line int) {
	for p.current.kind != tokenEOF && p.current.kind != tokenRightBrace && p.current.position.Line == line && !p.limitExceeded && !p.lexer.halted {
		p.advance(ctx)
	}
}

// Parse lexes and parses a Periwinkle v1 .pwk schema file with the default limits.
//
// Takes filename (string) which identifies the source in diagnostics.
// Takes source ([]byte) which supplies the UTF-8 schema bytes.
//
// Returns *schema.Schema which holds the parsed schema before layout resolution.
// Returns error which reports syntax, encoding or resource limit errors.
func Parse(filename string, source []byte) (*schema.Schema, error) {
	return ParseContext(context.Background(), filename, source, ParseOptions{})
}

// ParseContext parses a schema and stops on cancellation.
//
// Takes filename (string) which identifies the source in diagnostics.
// Takes source ([]byte) which supplies the UTF-8 schema bytes.
// Takes options (ParseOptions) which uses defaults for non-positive limits.
//
// Returns *schema.Schema which holds the parsed schema before layout resolution.
// Returns error which reports invalid input, exceeded limits or cancellation.
//
//rocq:requires ctx != nil claim=P-PARSER-LIMITS
//rocq:ensures options.MaxSchemaBytes > 0 && len(source) > options.MaxSchemaBytes ==> result.1 != nil claim=P-PARSER-LIMITS
//rocq:ensures options.MaxTotalSchemaBytes > 0 && len(source) > options.MaxTotalSchemaBytes ==> result.1 != nil claim=P-PARSER-LIMITS,P-SCHEMA-IMPORTS
func ParseContext(ctx context.Context, filename string, source []byte, options ParseOptions) (*schema.Schema, error) {
	configuration := options.normalised()
	if len(source) <= configuration.MaxSchemaBytes && len(source) > configuration.MaxTotalSchemaBytes {
		configuration.MaxSchemaBytes = configuration.MaxTotalSchemaBytes
	}
	file, err := parseInternal(ctx, filename, source, configuration)
	if err != nil {
		return nil, err
	}
	if err := resolveSchemaImports(ctx, filename, file.schema, len(source), file.tokenCount, configuration); err != nil {
		return nil, err
	}
	return file.schema, nil
}

// parseInternal checks the source size before validating UTF-8 and parsing declarations.
//
// Cancellation detected after parsing takes precedence over diagnostics. A resource limit
// violation takes precedence over syntax errors.
//
// Takes filename (string) which identifies the source in diagnostics.
// Takes source ([]byte) which supplies the UTF-8 schema bytes.
// Takes configuration (ParseOptions) which supplies the effective limits and settings.
//
// Returns *parsedFile which contains declarations and formatting details.
// Returns error which reports invalid input, exceeded limits or cancellation.
func parseInternal(ctx context.Context, filename string, source []byte, configuration ParseOptions) (*parsedFile, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	startPosition := schema.Position{File: filename, Line: 1, Column: 1, Offset: 0}

	if len(source) > configuration.MaxSchemaBytes {
		diagnostic := newDiagnostic(
			schema.CodeLimit,
			startPosition,
			fmt.Sprintf("schema size %d bytes exceeds limit %d bytes", len(source), configuration.MaxSchemaBytes),
		)
		return nil, &ParseError{Cause: ErrLimitExceeded, Diagnostics: []schema.Diagnostic{diagnostic}}
	}

	if !utf8.Valid(source) {
		diagnostic := newDiagnostic(schema.CodeInvalidUTF8, startPosition, "schema source contains invalid UTF-8")
		return nil, &ParseError{Cause: ErrInvalidUTF8, Diagnostics: []schema.Diagnostic{diagnostic}}
	}

	if diagnostic, ok := checkLineEndings(filename, source); !ok {
		return nil, &ParseError{Cause: ErrSyntax, Diagnostics: []schema.Diagnostic{diagnostic}}
	}

	schemaLexer := newLexer(filename, source, configuration)
	schemaParser := &parser{
		lexer: schemaLexer,

		current:          schemaLexer.nextToken(ctx),
		peek:             schemaLexer.nextToken(ctx),
		options:          configuration,
		declarationCount: 0,
		fieldCount:       0,
		limitExceeded:    false,
	}

	file := schemaParser.parseFile(ctx)
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	slices.SortStableFunc(schemaLexer.diagnostics, func(left, right schema.Diagnostic) int {
		return cmp.Compare(left.Position.Offset, right.Position.Offset)
	})
	diagnostics := schema.LimitDiagnostics(schemaLexer.diagnostics, configuration.MaxDiagnostics)
	if len(diagnostics) > 0 {
		cause := ErrSyntax
		if schemaLexer.limitExceeded || schemaParser.limitExceeded {
			cause = ErrLimitExceeded
		}
		return nil, &ParseError{Cause: cause, Diagnostics: diagnostics}
	}

	file.schema.MaxDiagnostics = configuration.MaxDiagnostics
	file.schema.Limits = configuration.workLimits()
	file.tokenCount = schemaLexer.tokenCount
	return file, nil
}

// newRecordDeclaration creates a record with unresolved indices.
//
// Takes name (string) which identifies the declaration.
// Takes position (schema.Position) which locates the input in the source.
// Takes isRoot (bool) which marks a root record when true.
//
// Returns schema.RecordDeclaration which holds an empty record with unresolved indices.
func newRecordDeclaration(name string, position schema.Position, isRoot bool) schema.RecordDeclaration {
	return schema.RecordDeclaration{
		Fields:              nil,
		Epochs:              nil,
		DuplicateAttributes: nil,
		Name:                name,
		Comment:             "",
		SortedBy:            "",
		Position:            position,
		SCCIndex:            -1,
		SortedByFieldIndex:  -1,
		GraphAttributeCount: 0,
		KnownStride:         0,
		Epoch0Stride:        0,
		IntroducedEpoch:     0,
		Since:               0,
		SectionID:           0,
		ExplicitID:          0,
		Slot:                0,
		Graph:               schema.GraphOwned,
		IsRoot:              isRoot,
		HasExplicitID:       false,
		Synthetic:           false,
		InCyclicSCC:         false,
		IsSCCAnchor:         false,
		IsSCCIntermediate:   false,
	}
}

// describeToken formats currentToken for syntax error messages.
//
// Takes currentToken (token) which supplies the token to describe.
//
// Returns string which describes the token for syntax errors.
func describeToken(currentToken token) string {
	switch currentToken.kind {
	case tokenEOF:
		return labelEOF
	case tokenIdentifier, tokenAttribute, tokenInteger, tokenFloat, tokenString:
		return schema.QuotedPreview(currentToken.literal)
	default:
		return currentToken.kind.String()
	}
}

// joinComments concatenates captured // comments into a plain doc string for the IR.
//
// Takes comments ([]commentTrivia) which lists the comments in source order.
//
// Returns string which contains the comment text without line delimiters.
func joinComments(comments []commentTrivia) string {
	if len(comments) == 0 {
		return ""
	}
	var builder strings.Builder
	for index := range comments {
		if index > 0 {
			builder.WriteByte('\n')
		}
		text := strings.TrimPrefix(comments[index].text, "//")
		text = strings.TrimPrefix(text, " ")
		builder.WriteString(text)
	}
	return builder.String()
}
