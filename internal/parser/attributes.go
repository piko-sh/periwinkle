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
	"math"

	"piko.sh/periwinkle/internal/schema"
)

// parsedDeclarationAttribute stores an attribute preceding a type declaration.
type parsedDeclarationAttribute struct {
	// name stores the attribute spelling including the leading @.
	name string

	// argumentIdentifier stores the field selected by @sorted_by.
	argumentIdentifier string

	// rawText preserves the attribute text for formatting.
	rawText string

	// position identifies the start of the source item.
	position schema.Position

	// argumentEpoch stores the epoch of a record-level @since.
	argumentEpoch uint32

	// argumentID stores the explicit section ID.
	argumentID uint16

	// validArgument reports whether the attribute argument parsed successfully.
	validArgument bool
}

// parseLeadingDeclarationAttributes collects attributes preceding a type declaration.
//
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns []parsedDeclarationAttribute which lists attributes in source order.
func (p *parser) parseLeadingDeclarationAttributes(ctx context.Context, leading *[]commentTrivia) []parsedDeclarationAttribute {
	var attributes []parsedDeclarationAttribute
	for p.current.kind == tokenAttribute {
		p.hoistLeading(leading)
		attribute := p.current
		p.advance(ctx)
		p.hoistLeading(leading)

		switch attribute.literal {
		case attributeSortedBy:
			attributes = append(attributes, p.parseSortedByDeclarationAttribute(ctx, attribute.position, leading))
		case attributeID:
			attributes = append(attributes, p.parseIDDeclarationAttribute(ctx, attribute.position, leading))
		case attributeSince:
			attributes = append(attributes, p.parseSinceDeclarationAttribute(ctx, attribute.position, leading))
		default:
			attributes = append(attributes, parsedDeclarationAttribute{
				name:               attribute.literal,
				argumentIdentifier: "",
				rawText:            attribute.literal,
				position:           attribute.position,
				argumentEpoch:      0,
				argumentID:         0,
				validArgument:      true,
			})
		}
	}
	return attributes
}

// parseSortedByDeclarationAttribute parses @sorted_by(FieldName) as a leading attribute.
//
// Takes position (schema.Position) which locates the input in the source.
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns parsedDeclarationAttribute which records the argument and its validity.
func (p *parser) parseSortedByDeclarationAttribute(ctx context.Context, position schema.Position, leading *[]commentTrivia) parsedDeclarationAttribute {
	result := parsedDeclarationAttribute{
		name:               attributeSortedBy,
		argumentIdentifier: "",
		rawText:            "",
		position:           position,
		argumentEpoch:      0,
		argumentID:         0,
		validArgument:      false,
	}
	if _, ok := p.expectToken(ctx, tokenLeftParenthesis); !ok {
		return result
	}
	p.hoistLeading(leading)
	fieldName, ok := p.expectIdentifier(ctx, "sorted_by field name")
	if !ok {
		return result
	}
	p.hoistLeading(leading)
	if _, ok := p.expectToken(ctx, tokenRightParenthesis); !ok {
		return result
	}
	result.argumentIdentifier = fieldName
	result.rawText = attributeSortedBy + "(" + fieldName + ")"
	result.validArgument = true
	return result
}

// parseIDDeclarationAttribute parses @id(N) as a leading declaration attribute.
//
// Takes position (schema.Position) which locates the input in the source.
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns parsedDeclarationAttribute which records the argument and its validity.
func (p *parser) parseIDDeclarationAttribute(ctx context.Context, position schema.Position, leading *[]commentTrivia) parsedDeclarationAttribute {
	result := parsedDeclarationAttribute{
		name:               attributeID,
		argumentIdentifier: "",
		rawText:            "",
		position:           position,
		argumentEpoch:      0,
		argumentID:         0,
		validArgument:      false,
	}
	if _, ok := p.expectToken(ctx, tokenLeftParenthesis); !ok {
		return result
	}
	p.hoistLeading(leading)
	idValue, _, ok := p.parseSignedInt64(ctx, "section ID")
	if !ok {
		return result
	}
	p.hoistLeading(leading)
	if _, ok := p.expectToken(ctx, tokenRightParenthesis); !ok {
		return result
	}
	if idValue < 0 || idValue > math.MaxUint16 {
		p.addSyntaxError(position, fmt.Sprintf("section ID %d overflows uint16", idValue))
		return result
	}
	result.argumentID = uint16(idValue)
	result.rawText = fmt.Sprintf("%s(%d)", attributeID, idValue)
	result.validArgument = true
	return result
}

// parseSinceDeclarationAttribute parses @since(N) as a leading record attribute.
//
// Vet reports uses on records other than secondary roots.
//
// Takes position (schema.Position) which locates the input in the source.
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns parsedDeclarationAttribute which records the epoch and its validity.
func (p *parser) parseSinceDeclarationAttribute(ctx context.Context, position schema.Position, leading *[]commentTrivia) parsedDeclarationAttribute {
	result := parsedDeclarationAttribute{
		name:               attributeSince,
		argumentIdentifier: "",
		rawText:            "",
		position:           position,
		argumentEpoch:      0,
		argumentID:         0,
		validArgument:      false,
	}
	epoch, _, ok := p.parseSinceArgument(ctx, position, leading)
	if !ok {
		return result
	}
	result.argumentEpoch = epoch
	result.rawText = fmt.Sprintf("%s(%d)", attributeSince, epoch)
	result.validArgument = true
	return result
}

// applyEnumAttributes validates leading attributes attached to an enum declaration.
//
// Takes attributes ([]parsedDeclarationAttribute) which lists the leading attributes.
//
// Returns bool which reports whether @open appeared.
func (p *parser) applyEnumAttributes(attributes []parsedDeclarationAttribute) bool {
	open := false
	for index := range attributes {
		attribute := attributes[index]
		if attribute.name == attributeOpen {
			if open {
				p.addSyntaxError(attribute.position, "duplicate @open attribute")
			}
			open = true
			continue
		}
		p.addSyntaxError(attribute.position, fmt.Sprintf("unknown or invalid enum attribute %s", schema.QuotedPreview(attribute.name)))
	}
	return open
}

// applyRecordAttributes validates and applies leading attributes onto declaration.
//
// Takes declaration (*schema.RecordDeclaration) which receives the record attributes.
// Takes attributes ([]parsedDeclarationAttribute) which lists the leading attributes.
//
// Returns []string which preserves the attribute order only for conflicting annotations.
func (p *parser) applyRecordAttributes(declaration *schema.RecordDeclaration, attributes []parsedDeclarationAttribute) []string {
	seen := make(map[string]bool)
	var rawAttributes []string

	for index := range attributes {
		rawAttributes = p.applyOneRecordAttribute(declaration, seen, attributes[index], rawAttributes)
	}

	if declaration.GraphAttributeCount <= 1 && len(declaration.DuplicateAttributes) == 0 {
		return nil
	}
	return rawAttributes
}

// applyOneRecordAttribute handles a single leading attribute on a record declaration.
//
// Takes declaration (*schema.RecordDeclaration) which receives the record attributes.
// Takes seen (map[string]bool) which tracks attributes encountered on the record.
// Takes attribute (parsedDeclarationAttribute) which supplies the parsed attribute.
// Takes rawAttributes ([]string) which preserves conflicting annotations in source order.
//
// Returns []string which lists the updated attribute spellings.
func (p *parser) applyOneRecordAttribute(
	declaration *schema.RecordDeclaration,
	seen map[string]bool,
	attribute parsedDeclarationAttribute,
	rawAttributes []string,
) []string {
	switch attribute.name {
	case attributeRoot:
		if declaration.IsRoot {
			p.addSyntaxError(attribute.position, "duplicate @root attribute")
		}
		declaration.IsRoot = true
		return append(rawAttributes, attributeRoot)
	case attributeTree:
		recordGraphAttribute(declaration, seen, attributeTree, schema.GraphTree)
		return append(rawAttributes, attributeTree)
	case attributeDAG:
		recordGraphAttribute(declaration, seen, attributeDAG, schema.GraphDAG)
		return append(rawAttributes, attributeDAG)
	case attributeShared:
		recordGraphAttribute(declaration, seen, attributeShared, schema.GraphShared)
		return append(rawAttributes, attributeShared)
	case attributeSortedBy:
		return applySortedByRecordAttribute(declaration, seen, attribute, rawAttributes)
	case attributeID:
		return applyIDRecordAttribute(declaration, seen, attribute, rawAttributes)
	case attributeSince:
		return applySinceRecordAttribute(declaration, seen, attribute, rawAttributes)
	default:
		p.addSyntaxError(attribute.position, fmt.Sprintf("unknown or invalid record attribute %s", schema.QuotedPreview(attribute.name)))
		return rawAttributes
	}
}

// rejectDeclarationAttributes reports each unsupported struct or union attribute.
//
// Takes kindLabel (string) which describes the declaration kind in diagnostics.
// Takes attributes ([]parsedDeclarationAttribute) which lists the leading attributes.
func (p *parser) rejectDeclarationAttributes(kindLabel string, attributes []parsedDeclarationAttribute) {
	for index := range attributes {
		p.addSyntaxError(
			attributes[index].position,
			fmt.Sprintf("unknown or invalid %s attribute %s", kindLabel, schema.QuotedPreview(attributes[index].name)),
		)
	}
}

// applyStructAttributes applies supported struct attributes (@sorted_by) and reports
// unsupported ones.
//
// Takes declaration (*schema.StructDeclaration) which receives the parsed attributes.
// Takes attributes ([]parsedDeclarationAttribute) which lists the leading attributes.
//
// Returns []string which preserves raw attribute spellings when duplicates appear.
func (p *parser) applyStructAttributes(
	declaration *schema.StructDeclaration,
	attributes []parsedDeclarationAttribute,
) []string {
	var rawAttributes []string
	seenSortedBy := false
	for index := range attributes {
		attribute := attributes[index]
		if attribute.name != attributeSortedBy {
			p.addSyntaxError(
				attribute.position,
				fmt.Sprintf("unknown or invalid %s attribute %s", keywordStruct, schema.QuotedPreview(attribute.name)),
			)
			continue
		}
		if !attribute.validArgument {
			continue
		}
		if seenSortedBy {
			declaration.DuplicateAttributes = append(declaration.DuplicateAttributes, attributeSortedBy)
		} else {
			declaration.SortedBy = attribute.argumentIdentifier
		}
		seenSortedBy = true
		rawAttributes = append(rawAttributes, attribute.rawText)
	}
	if len(declaration.DuplicateAttributes) > 0 {
		return rawAttributes
	}
	return nil
}

// recordGraphAttribute records a @tree, @dag, or @shared attribute on declaration.
//
// Takes declaration (*schema.RecordDeclaration) which receives the record attributes.
// Takes seen (map[string]bool) which tracks attributes encountered on the record.
// Takes attributeName (string) which identifies the graph annotation.
// Takes kind (schema.GraphKind) which selects the graph policy.
func recordGraphAttribute(
	declaration *schema.RecordDeclaration,
	seen map[string]bool,
	attributeName string,
	kind schema.GraphKind,
) {
	if seen[attributeName] {
		declaration.DuplicateAttributes = append(declaration.DuplicateAttributes, attributeName)
	}
	seen[attributeName] = true
	declaration.GraphAttributeCount++
	if declaration.GraphAttributeCount == 1 {
		declaration.Graph = kind
	}
}

// applySortedByRecordAttribute applies a parsed @sorted_by attribute to declaration.
//
// Takes declaration (*schema.RecordDeclaration) which receives the record attributes.
// Takes seen (map[string]bool) which tracks attributes encountered on the record.
// Takes attribute (parsedDeclarationAttribute) which supplies the parsed attribute.
// Takes rawAttributes ([]string) which preserves conflicting annotations in source order.
//
// Returns []string which lists the updated attribute spellings.
func applySortedByRecordAttribute(
	declaration *schema.RecordDeclaration,
	seen map[string]bool,
	attribute parsedDeclarationAttribute,
	rawAttributes []string,
) []string {
	if !attribute.validArgument {
		return rawAttributes
	}
	if seen[attributeSortedBy] {
		declaration.DuplicateAttributes = append(declaration.DuplicateAttributes, attributeSortedBy)
	} else {
		declaration.SortedBy = attribute.argumentIdentifier
	}
	seen[attributeSortedBy] = true
	return append(rawAttributes, attribute.rawText)
}

// applySinceRecordAttribute stores the first valid @since epoch and records duplicates.
//
// Takes declaration (*schema.RecordDeclaration) which receives the record attributes.
// Takes seen (map[string]bool) which tracks attributes encountered on the record.
// Takes attribute (parsedDeclarationAttribute) which supplies the parsed attribute.
// Takes rawAttributes ([]string) which preserves conflicting annotations in source order.
//
// Returns []string which lists the updated attribute spellings.
func applySinceRecordAttribute(
	declaration *schema.RecordDeclaration,
	seen map[string]bool,
	attribute parsedDeclarationAttribute,
	rawAttributes []string,
) []string {
	if !attribute.validArgument {
		return rawAttributes
	}
	if seen[attributeSince] {
		declaration.DuplicateAttributes = append(declaration.DuplicateAttributes, attributeSince)
	} else {
		declaration.Since = attribute.argumentEpoch
	}
	seen[attributeSince] = true
	return append(rawAttributes, attribute.rawText)
}

// applyIDRecordAttribute applies a parsed @id attribute to declaration.
//
// Takes declaration (*schema.RecordDeclaration) which receives the record attributes.
// Takes seen (map[string]bool) which tracks attributes encountered on the record.
// Takes attribute (parsedDeclarationAttribute) which supplies the parsed attribute.
// Takes rawAttributes ([]string) which preserves conflicting annotations in source order.
//
// Returns []string which lists the updated attribute spellings.
func applyIDRecordAttribute(
	declaration *schema.RecordDeclaration,
	seen map[string]bool,
	attribute parsedDeclarationAttribute,
	rawAttributes []string,
) []string {
	if !attribute.validArgument {
		return rawAttributes
	}
	if seen[attributeID] {
		declaration.DuplicateAttributes = append(declaration.DuplicateAttributes, attributeID)
	} else {
		declaration.ExplicitID = attribute.argumentID
		declaration.HasExplicitID = true
	}
	seen[attributeID] = true
	return append(rawAttributes, attribute.rawText)
}
