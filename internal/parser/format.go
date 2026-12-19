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
	"fmt"
	"slices"
	"strconv"
	"strings"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// canonicalIndent indents each block item by one tab.
	canonicalIndent = "\t"

	// formatFile labels diagnostics from unnamed format requests.
	formatFile = "<format>"

	// openBlockSuffix opens a type body after its header.
	openBlockSuffix = " {"

	// assignmentOperator separates a name from its assigned literal.
	assignmentOperator = " = "
)

// itemGroup marks a half-open [start, end) contiguous alignment group in a block.
type itemGroup struct {
	// start indexes the first item in the group.
	start int

	// end indexes the first item after the group.
	end int
}

// formatter writes a canonical, idempotent .pwk representation of a parsedFile.
type formatter struct {
	// buffer holds the formatted bytes.
	buffer []byte

	// limit caps the formatted byte count.
	limit int

	// stopped blocks further writes after cancellation or overflow.
	stopped bool
}

// writeFile formats the complete schema file into f.buffer.
//
// Takes file (*parsedFile) which supplies the parsed file.
func (f *formatter) writeFile(ctx context.Context, file *parsedFile) {
	if len(file.packageLeading) > 0 {
		f.writeTopComments(ctx, file.packageLeading, false)
		f.writeByte('\n')
	}

	f.writeString(keywordPackage)
	f.writeByte(' ')
	f.writeString(file.schema.Package)
	f.writeInline(file.packageInline)
	f.writeByte('\n')
	f.writeByte('\n')

	if len(file.schemaLeading) > 0 {
		f.writeTopComments(ctx, file.schemaLeading, false)
	}

	f.writeString(keywordSchema)
	f.writeByte(' ')
	f.writeString(file.schema.Name)
	f.writeInline(file.schemaInline)
	f.writeByte('\n')

	if len(file.imports) > 0 {
		f.writeByte('\n')
		f.writeImports(ctx, file.schema.Imports, file.imports)
	}

	if file.emitBlock != nil {
		f.writeByte('\n')
		f.writeEmitBlock(ctx, file.emitBlock)
	}

	for index := range file.declarations {
		if f.cancelled(ctx) {
			return
		}
		f.writeByte('\n')
		f.writeDeclaration(ctx, file.schema, &file.declarations[index])
	}

	if len(file.eofComments) > 0 {
		f.writeByte('\n')
		f.writeTopComments(ctx, file.eofComments, false)
	}
}

// writeImports formats import statements sorted canonically by path and alias.
//
// Takes declarations ([]schema.ImportDeclaration) which supplies the parsed imports.
// Takes trivia ([]importTrivia) which supplies comment trivia in source order.
func (f *formatter) writeImports(ctx context.Context, declarations []schema.ImportDeclaration, trivia []importTrivia) {
	ordered := slices.Clone(trivia)
	slices.SortStableFunc(ordered, func(left, right importTrivia) int {
		leftImport := declarations[left.index]
		rightImport := declarations[right.index]
		if order := cmp.Compare(leftImport.Path, rightImport.Path); order != 0 {
			return order
		}
		return cmp.Compare(leftImport.Alias, rightImport.Alias)
	})
	for _, item := range ordered {
		if f.cancelled(ctx) {
			return
		}
		if len(item.leading) > 0 {
			f.writeTopComments(ctx, item.leading, false)
		}
		declaration := declarations[item.index]
		f.writeString(keywordImport)
		f.writeByte(' ')
		if declaration.Alias != "" {
			f.writeString(declaration.Alias)
			f.writeByte(' ')
		}
		f.writeStringLiteral(ctx, declaration.Path)
		f.writeInline(item.inline)
		f.writeByte('\n')
	}
}

// writeDeclaration formats a single top-level declaration and its trivia.
//
// Takes parsedSchema (*schema.Schema) which supplies the schema.
// Takes metadata (*declarationTrivia) which supplies the comments and spacing.
func (f *formatter) writeDeclaration(ctx context.Context, parsedSchema *schema.Schema, metadata *declarationTrivia) {
	if len(metadata.leading) > 0 {
		f.writeTopComments(ctx, metadata.leading, false)
	}

	switch metadata.kind {
	case declarationEnum:
		f.writeEnum(ctx, &parsedSchema.Enums[metadata.index], metadata)
	case declarationStruct:
		f.writeStruct(ctx, &parsedSchema.Structs[metadata.index], metadata)
	case declarationUnion:
		f.writeUnion(ctx, &parsedSchema.Unions[metadata.index], metadata)
	case declarationRecord:
		f.writeRecord(ctx, &parsedSchema.Records[metadata.index], metadata)
	}
}

// writeEnum formats an enum declaration with tab indentation and aligned values.
//
// Takes declaration (*schema.EnumDeclaration) which supplies the declaration.
// Takes metadata (*declarationTrivia) which supplies the comments and spacing.
func (f *formatter) writeEnum(ctx context.Context, declaration *schema.EnumDeclaration, metadata *declarationTrivia) {
	if declaration.Open {
		f.writeString(attributeOpen)
		f.writeByte('\n')
	}
	header := keywordEnum + " " + declaration.Underlying.String()
	f.writeTypeBlock(ctx, declaration.Name, header, metadata, func(group itemGroup) {
		f.writeEnumGroup(ctx, declaration.Values, metadata.items, group)
	})
}

// writeEnumGroup formats one contiguous group of enum values with aligned '='.
//
// Takes values ([]schema.EnumValue) which lists the enum members in declaration order.
// Takes items ([]itemTrivia) which lists the body items in source order.
// Takes group (itemGroup) which selects the items to align together.
func (f *formatter) writeEnumGroup(ctx context.Context, values []schema.EnumValue, items []itemTrivia, group itemGroup) {
	nameWidth := maximumEnumNameWidth(values, group)
	for index := group.start; index < group.end; index++ {
		if f.cancelled(ctx) {
			return
		}
		enumValue := &values[index]
		f.writeItemLeading(ctx, &items[index], index)
		f.writeString(canonicalIndent)
		f.writeString(enumValue.Name)
		f.writeSpaces(nameWidth - len(enumValue.Name))
		f.writeString(assignmentOperator)
		f.writeString(strconv.FormatInt(enumValue.Value, 10))
		f.writeInline(items[index].inline)
		f.writeByte('\n')
	}
}

// writeStruct formats a struct declaration with tab indentation and aligned columns.
//
// Takes declaration (*schema.StructDeclaration) which supplies the declaration.
// Takes metadata (*declarationTrivia) which supplies the comments and spacing.
func (f *formatter) writeStruct(ctx context.Context, declaration *schema.StructDeclaration, metadata *declarationTrivia) {
	if len(metadata.rawAttributes) > 0 {
		for _, attribute := range metadata.rawAttributes {
			f.writeString(attribute)
			f.writeByte('\n')
		}
	} else if declaration.SortedBy != "" {
		f.writeString(attributeSortedBy)
		f.writeByte('(')
		f.writeString(declaration.SortedBy)
		f.writeString(")\n")
	}
	f.writeTypeBlock(ctx, declaration.Name, keywordStruct, metadata, func(group itemGroup) {
		f.writeStructGroup(ctx, declaration.Fields, metadata.items, group)
	})
}

// writeStructGroup formats one contiguous group of struct fields with aligned types.
//
// Takes fields ([]schema.StructField) which lists the fields in declaration order.
// Takes items ([]itemTrivia) which lists the body items in source order.
// Takes group (itemGroup) which selects the items to align together.
func (f *formatter) writeStructGroup(ctx context.Context, fields []schema.StructField, items []itemTrivia, group itemGroup) {
	nameWidth, typeWidth := structGroupWidths(fields, group)
	for index := group.start; index < group.end; index++ {
		if f.cancelled(ctx) {
			return
		}
		field := &fields[index]
		typeText := field.Type.String()
		f.writeItemLeading(ctx, &items[index], index)
		f.writeString(canonicalIndent)
		f.writeString(field.Name)
		f.writeSpaces(nameWidth - len(field.Name) + 1)
		f.writeString(typeText)
		if field.RawIEEE754 {
			f.writeSpaces(typeWidth - len(typeText) + 1)
			f.writeString(attributeRawIEEE754)
		}
		f.writeInline(items[index].inline)
		f.writeByte('\n')
	}
}

// writeUnion formats a tagged union declaration with aligned payloads and tags.
//
// Takes declaration (*schema.UnionDeclaration) which supplies the declaration.
// Takes metadata (*declarationTrivia) which supplies the comments and spacing.
func (f *formatter) writeUnion(ctx context.Context, declaration *schema.UnionDeclaration, metadata *declarationTrivia) {
	f.writeTypeBlock(ctx, declaration.Name, keywordUnion, metadata, func(group itemGroup) {
		f.writeUnionGroup(ctx, declaration.Variants, metadata.items, group)
	})
}

// writeUnionGroup formats one contiguous group of union variants.
//
// Takes variants ([]schema.UnionVariant) which lists the variants in declaration order.
// Takes items ([]itemTrivia) which lists the body items in source order.
// Takes group (itemGroup) which selects the items to align together.
func (f *formatter) writeUnionGroup(ctx context.Context, variants []schema.UnionVariant, items []itemTrivia, group itemGroup) {
	nameWidth, payloadWidth := unionGroupWidths(variants, group)
	for index := group.start; index < group.end; index++ {
		if f.cancelled(ctx) {
			return
		}
		variant := &variants[index]
		f.writeItemLeading(ctx, &items[index], index)
		f.writeString(canonicalIndent)
		f.writeString(variant.Name)
		f.writeUnionPayloadAndTag(variant, nameWidth, payloadWidth)
		f.writeInline(items[index].inline)
		f.writeByte('\n')
	}
}

// writeUnionPayloadAndTag writes the aligned optional payload and "= Tag" for variant.
//
// Takes variant (*schema.UnionVariant) which supplies the union variant.
// Takes nameWidth (int) which sets the width of the name column.
// Takes payloadWidth (int) which sets the width of the payload column.
func (f *formatter) writeUnionPayloadAndTag(variant *schema.UnionVariant, nameWidth, payloadWidth int) {
	if payloadWidth == 0 {
		f.writeSpaces(nameWidth - len(variant.Name))
		f.writeString(assignmentOperator)
		f.writeString(strconv.FormatUint(uint64(variant.Tag), 10))
		return
	}
	if variant.Payload != nil {
		payloadText := variant.Payload.String()
		f.writeSpaces(nameWidth - len(variant.Name) + 1)
		f.writeString(payloadText)
		f.writeSpaces(payloadWidth - len(payloadText))
	} else {
		f.writeSpaces(nameWidth - len(variant.Name) + 1 + payloadWidth)
	}
	f.writeString(assignmentOperator)
	f.writeString(strconv.FormatUint(uint64(variant.Tag), 10))
}

// writeRecord formats a record declaration, its leading attributes, and its fields.
//
// Takes declaration (*schema.RecordDeclaration) which supplies the declaration.
// Takes metadata (*declarationTrivia) which supplies the comments and spacing.
func (f *formatter) writeRecord(ctx context.Context, declaration *schema.RecordDeclaration, metadata *declarationTrivia) {
	f.writeRecordAttributes(declaration, metadata.rawAttributes)
	f.writeTypeBlock(ctx, declaration.Name, keywordRecord, metadata, func(group itemGroup) {
		f.writeRecordGroup(ctx, declaration.Fields, metadata.items, group)
	})
}

// writeTypeBlock writes "type <name> <kindHeader> {\n...\n}" with trivia and groups.
//
// Takes name (string) which identifies the declaration.
// Takes kindHeader (string) which supplies the declaration kind and any underlying type.
// Takes metadata (*declarationTrivia) which supplies the comments and spacing.
// Takes writeGroup (func(itemGroup)) which formats a contiguous group of items.
func (f *formatter) writeTypeBlock(
	ctx context.Context,
	name, kindHeader string,
	metadata *declarationTrivia,
	writeGroup func(itemGroup),
) {
	f.writeString(keywordType)
	f.writeByte(' ')
	f.writeString(name)
	f.writeByte(' ')
	f.writeString(kindHeader)
	f.writeString(openBlockSuffix)
	f.writeInline(metadata.openInline)
	f.writeByte('\n')

	for _, group := range groupBlockItems(metadata.items) {
		writeGroup(group)
	}

	f.writeIndentedComments(ctx, metadata.trailing, len(metadata.items) > 0)
	f.writeByte('}')
	f.writeInline(metadata.closeInline)
	f.writeByte('\n')
}

// writeRecordGroup formats one contiguous group of record fields with aligned columns.
//
// Takes fields ([]schema.FieldDeclaration) which lists the fields in declaration order.
// Takes items ([]itemTrivia) which lists the body items in source order.
// Takes group (itemGroup) which selects the items to align together.
func (f *formatter) writeRecordGroup(ctx context.Context, fields []schema.FieldDeclaration, items []itemTrivia, group itemGroup) {
	nameWidth, typeWidth := recordGroupWidths(fields, group)
	for index := group.start; index < group.end; index++ {
		if f.cancelled(ctx) {
			return
		}
		field := &fields[index]
		typeText := field.Type.String()
		f.writeItemLeading(ctx, &items[index], index)
		f.writeString(canonicalIndent)
		f.writeString(field.Name)
		f.writeSpaces(nameWidth - len(field.Name) + 1)
		f.writeString(typeText)
		f.writeRecordFieldSuffix(ctx, field, typeWidth-len(typeText))
		f.writeInline(items[index].inline)
		f.writeByte('\n')
	}
}

// writeRecordFieldSuffix aligns the field default and attributes in canonical order.
//
// Takes field (*schema.FieldDeclaration) which supplies the field to format.
// Takes padding (int) which aligns the suffix with adjacent declarations.
func (f *formatter) writeRecordFieldSuffix(ctx context.Context, field *schema.FieldDeclaration, padding int) {
	if field.Default.Kind == schema.DefaultNone && field.Since == 0 && !field.Deprecated && !field.Nullable && !field.RawIEEE754 &&
		!field.HasFieldID && field.RenamedFrom == "" {
		return
	}
	f.writeSpaces(padding)
	if field.Default.Kind != schema.DefaultNone {
		f.writeString(assignmentOperator)
		f.writeDefaultLiteral(ctx, field.Default)
	}
	if field.Since > 0 {
		f.writeByte(' ')
		f.writeString(attributeSince)
		f.writeByte('(')
		f.writeString(strconv.FormatUint(uint64(field.Since), 10))
		f.writeByte(')')
	}
	if field.Deprecated {
		f.writeByte(' ')
		f.writeString(attributeDeprecated)
	}
	if field.Nullable {
		f.writeByte(' ')
		f.writeString(attributeNullable)
	}
	if field.RawIEEE754 {
		f.writeByte(' ')
		f.writeString(attributeRawIEEE754)
	}
	if field.HasFieldID {
		f.writeByte(' ')
		f.writeString(attributeFieldID)
		f.writeByte('(')
		f.writeString(strconv.FormatUint(uint64(field.FieldID), 10))
		f.writeByte(')')
	}
	if field.RenamedFrom != "" {
		f.writeByte(' ')
		f.writeString(attributeRenamedFrom)
		f.writeByte('(')
		f.writeString(field.RenamedFrom)
		f.writeByte(')')
	}
}

// writeDefaultLiteral writes a field default in canonical schema syntax.
//
// Takes literal (schema.DefaultLiteral) which supplies the field default.
func (f *formatter) writeDefaultLiteral(ctx context.Context, literal schema.DefaultLiteral) {
	switch literal.Kind {
	case schema.DefaultBool:
		f.writeString(strconv.FormatBool(literal.BoolValue))
	case schema.DefaultInt:
		f.writeString(strconv.FormatInt(literal.IntValue, 10))
	case schema.DefaultUint:
		f.writeString(strconv.FormatUint(literal.UintValue, 10))
	case schema.DefaultFloat:
		f.writeString(formatFloatLiteral(literal.FloatValue))
	case schema.DefaultEnum:
		f.writeString(literal.EnumValue)
	case schema.DefaultString:
		f.writeStringLiteral(ctx, literal.StringValue)
	case schema.DefaultNone:
	}
}

// writeStringLiteral quotes text using only escapes accepted by the schema lexer. Other
// UTF-8 characters keep their original bytes.
//
// Takes text (string) which contains the decoded string.
func (f *formatter) writeStringLiteral(ctx context.Context, text string) {
	f.writeByte('"')
	if !f.reserve(len(text)) {
		return
	}
	start := 0
	for index := range len(text) {
		if index%cancellationInterval == 0 && f.cancelled(ctx) {
			return
		}
		if escape := escapeCodes[text[index]]; escape != 0 {
			f.writeString(text[start:index])
			f.writeByte('\\')
			f.writeByte(escape)
			start = index + 1
		}
	}
	f.writeString(text[start:])
	f.writeByte('"')
}

// writeRecordAttributes emits leading record attributes one per line in canonical order.
//
// Takes declaration (*schema.RecordDeclaration) which supplies the declaration.
// Takes rawAttributes ([]string) which preserves conflicting annotations in source order.
func (f *formatter) writeRecordAttributes(declaration *schema.RecordDeclaration, rawAttributes []string) {
	if len(rawAttributes) > 0 {
		for _, attribute := range rawAttributes {
			f.writeString(attribute)
			f.writeByte('\n')
		}
		return
	}

	if declaration.IsRoot {
		f.writeString(attributeRoot)
		f.writeByte('\n')
	}
	if declaration.Since > 0 {
		f.writeString(attributeSince)
		f.writeByte('(')
		f.writeString(strconv.FormatUint(uint64(declaration.Since), 10))
		f.writeByte(')')
		f.writeByte('\n')
	}
	if declaration.Graph != schema.GraphOwned {
		f.writeString(declaration.Graph.String())
		f.writeByte('\n')
	}
	if declaration.SortedBy != "" {
		f.writeString(attributeSortedBy)
		f.writeByte('(')
		f.writeString(declaration.SortedBy)
		f.writeByte(')')
		f.writeByte('\n')
	}
	if declaration.HasExplicitID {
		f.writeString(attributeID)
		f.writeByte('(')
		f.writeString(strconv.FormatUint(uint64(declaration.ExplicitID), 10))
		f.writeByte(')')
		f.writeByte('\n')
	}
}

// writeItemLeading emits an optional separating blank line and indented comments.
//
// Takes item (*itemTrivia) which supplies comment and spacing information.
// Takes index (int) which identifies the current item.
func (f *formatter) writeItemLeading(ctx context.Context, item *itemTrivia, index int) {
	if index > 0 && itemHasBlankBefore(item) {
		f.writeByte('\n')
	}
	f.writeIndentedComments(ctx, item.leading, false)
}

// writeTopComments writes top-level // comments preserving blank lines between groups.
//
// Takes comments ([]commentTrivia) which lists the comments in source order.
// Takes honourFirstBlank (bool) which preserves a blank line before the first comment
// when true.
func (f *formatter) writeTopComments(ctx context.Context, comments []commentTrivia, honourFirstBlank bool) {
	for index := range comments {
		if f.cancelled(ctx) {
			return
		}
		if comments[index].blankLineBefore && (index > 0 || honourFirstBlank) {
			f.writeByte('\n')
		}
		f.writeString(comments[index].text)
		f.writeByte('\n')
	}
}

// writeIndentedComments writes tab-indented // comments inside a declaration body.
//
// Takes comments ([]commentTrivia) which lists the comments in source order.
// Takes honourFirstBlank (bool) which preserves a blank line before the first comment
// when true.
func (f *formatter) writeIndentedComments(ctx context.Context, comments []commentTrivia, honourFirstBlank bool) {
	for index := range comments {
		if f.cancelled(ctx) {
			return
		}
		if comments[index].blankLineBefore && (index > 0 || honourFirstBlank) {
			f.writeByte('\n')
		}
		f.writeString(canonicalIndent)
		f.writeString(comments[index].text)
		f.writeByte('\n')
	}
}

// writeInline writes an optional same-line trailing comment separated by one space.
//
// Takes comment (string) which supplies the trailing comment.
func (f *formatter) writeInline(comment string) {
	if comment == "" {
		return
	}
	f.writeByte(' ')
	f.writeString(comment)
}

// reserve checks the byte budget before an append, including alignment padding.
//
// Takes count (int) which specifies the requested byte count.
//
// Returns bool which reports whether the bytes fit the remaining budget.
//
//rocq:nopanic claim=P-PARSER-LIMITS
//rocq:ensures result ==> count >= 0 && count <= self.limit - len(self.buffer) claim=P-PARSER-LIMITS
func (f *formatter) reserve(count int) bool {
	if f == nil || f.stopped {
		return false
	}
	if count < 0 || len(f.buffer) > f.limit || count > f.limit-len(f.buffer) {
		f.stopped = true
		return false
	}
	return true
}

// writeByte appends a byte within the output budget.
//
// Takes value (byte) which supplies the byte to append.
func (f *formatter) writeByte(value byte) {
	if f.reserve(1) {
		f.buffer = append(f.buffer, value)
	}
}

// writeString appends text within the output budget.
//
// Takes text (string) which supplies the string to append.
func (f *formatter) writeString(text string) {
	if f.reserve(len(text)) {
		f.buffer = append(f.buffer, text...)
	}
}

// writeSpaces appends a run of alignment padding.
//
// Takes count (int) which specifies the requested byte count.
func (f *formatter) writeSpaces(count int) {
	if count == 0 || !f.reserve(count) {
		return
	}
	const spaces = "                                                                "
	for count > len(spaces) {
		f.buffer = append(f.buffer, spaces...)
		count -= len(spaces)
	}
	f.buffer = append(f.buffer, spaces[:count]...)
}

// cancelled stops formatting after a budget failure or cancellation.
//
// Returns bool which reports whether formatting has stopped.
func (f *formatter) cancelled(ctx context.Context) bool {
	if !f.stopped && ctx.Err() != nil {
		f.stopped = true
	}
	return f.stopped
}

// FormatContext formats a schema within the configured byte budget.
//
// Takes source ([]byte) which supplies the UTF-8 schema bytes.
// Takes options (ParseOptions) which uses defaults for non-positive limits.
//
// Returns []byte which contains the formatted schema on success.
// Returns error which reports invalid input, exceeded limits or cancellation.
func FormatContext(ctx context.Context, source []byte, options ParseOptions) ([]byte, error) {
	configuration := options.normalised()
	file, err := parseInternal(ctx, formatFile, source, configuration)
	if err != nil {
		return nil, err
	}
	output := formatter{stopped: false, buffer: make([]byte, 0, min(len(source), configuration.MaxFormattedBytes)), limit: configuration.MaxFormattedBytes}
	output.writeFile(ctx, file)
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if output.stopped {
		return nil, fmt.Errorf("%w: formatted schema exceeds %d bytes", ErrLimitExceeded, configuration.MaxFormattedBytes)
	}
	return output.buffer, nil
}

// groupBlockItems splits items into contiguous alignment groups separated by blank lines
// or leading comment lines.
//
// Takes items ([]itemTrivia) which lists the body items in source order.
//
// Returns []itemGroup which lists alignment groups in source order.
func groupBlockItems(items []itemTrivia) []itemGroup {
	if len(items) == 0 {
		return nil
	}
	groups := make([]itemGroup, 0, 1)
	start := 0
	for index := 1; index < len(items); index++ {
		if items[index].blankLineBefore || len(items[index].leading) > 0 {
			groups = append(groups, itemGroup{start: start, end: index})
			start = index
		}
	}
	groups = append(groups, itemGroup{start: start, end: len(items)})
	return groups
}

// itemHasBlankBefore reports whether item should be preceded by a blank line.
//
// Takes item (*itemTrivia) which supplies comment and spacing information.
//
// Returns bool which reports whether a blank line precedes the item.
func itemHasBlankBefore(item *itemTrivia) bool {
	if item.blankLineBefore {
		return true
	}
	return len(item.leading) > 0 && item.leading[0].blankLineBefore
}

// maximumEnumNameWidth returns the longest enumerator name length in group.
//
// Takes values ([]schema.EnumValue) which lists the enum members in declaration order.
// Takes group (itemGroup) which selects the items to align together.
//
// Returns int which gives the largest name width in the group.
func maximumEnumNameWidth(values []schema.EnumValue, group itemGroup) int {
	nameWidth := 0
	//rocq:invariant nameWidth >= 0
	for index := group.start; index < group.end; index++ {
		nameWidth = max(nameWidth, len(values[index].Name))
	}
	return nameWidth
}

// structGroupWidths returns the longest field name and type lengths in group.
//
// Takes fields ([]schema.StructField) which lists the fields in declaration order.
// Takes group (itemGroup) which selects the items to align together.
//
// Returns int which gives the largest field name width.
// Returns int which gives the largest type width.
func structGroupWidths(fields []schema.StructField, group itemGroup) (nameWidth, typeWidth int) {
	for index := group.start; index < group.end; index++ {
		nameWidth = max(nameWidth, len(fields[index].Name))
		typeWidth = max(typeWidth, len(fields[index].Type.String()))
	}
	return nameWidth, typeWidth
}

// unionGroupWidths returns the longest variant name and payload type lengths in group.
//
// Takes variants ([]schema.UnionVariant) which lists the variants in declaration order.
// Takes group (itemGroup) which selects the items to align together.
//
// Returns int which gives the largest variant name width.
// Returns int which gives the largest payload width.
func unionGroupWidths(variants []schema.UnionVariant, group itemGroup) (nameWidth, payloadWidth int) {
	for index := group.start; index < group.end; index++ {
		nameWidth = max(nameWidth, len(variants[index].Name))
		if variants[index].Payload != nil {
			payloadWidth = max(payloadWidth, len(variants[index].Payload.String()))
		}
	}
	return nameWidth, payloadWidth
}

// recordGroupWidths returns the longest field name and type lengths in group.
//
// Takes fields ([]schema.FieldDeclaration) which lists the fields in declaration order.
// Takes group (itemGroup) which selects the items to align together.
//
// Returns int which gives the largest field name width.
// Returns int which gives the largest type width.
func recordGroupWidths(fields []schema.FieldDeclaration, group itemGroup) (nameWidth, typeWidth int) {
	for index := group.start; index < group.end; index++ {
		nameWidth = max(nameWidth, len(fields[index].Name))
		typeWidth = max(typeWidth, len(fields[index].Type.String()))
	}
	return nameWidth, typeWidth
}

// formatFloatLiteral formats value so it always parses back as a floating-point literal.
//
// Takes value (float64) which supplies the floating-point number.
//
// Returns string which preserves the floating-point literal syntax.
func formatFloatLiteral(value float64) string {
	text := strconv.FormatFloat(value, 'g', -1, 64)
	if !strings.ContainsAny(text, ".eE") {
		text += ".0"
	}
	return text
}
