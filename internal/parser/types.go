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
	"strconv"

	"piko.sh/periwinkle/internal/schema"
)

// parseTypeExpression parses a type expression up to MaxTypeDepth.
//
// Takes depth (int) which counts enclosing type expressions.
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns schema.TypeExpression which describes the parsed type.
// Returns int which gives the one-based line of the final token on success.
// Returns bool which reports whether parsing succeeded.
//
//rocq:generator *parser generateTypeInput
//rocq:ensures result.2 ==> result.1 > 0 claim=P-PARSER-LIMITS
//rocq:ensures !result.2 ==> result.0.Name == "" && result.0.Qualifier == "" && !result.0.Optional claim=P-PARSER-LIMITS
//rocq:requires ctx != nil && leading != nil claim=P-PARSER-LIMITS
func (p *parser) parseTypeExpression(ctx context.Context, depth int, leading *[]commentTrivia) (schema.TypeExpression, int, bool) {
	position := p.current.position
	if depth > p.options.MaxTypeDepth {
		p.addLimitError(position, fmt.Sprintf("type nesting depth exceeds limit %d", p.options.MaxTypeDepth))
		return schema.TypeExpression{}, position.Line, false
	}

	optional := false
	if p.current.kind == tokenQuestion {
		optional = true
		p.advance(ctx)
		p.hoistLeading(leading)
		if p.current.kind == tokenQuestion {
			p.addSyntaxError(p.current.position, "duplicate optional modifier '?'")
			return schema.TypeExpression{}, p.current.position.Line, false
		}
	}

	if p.current.kind == tokenLeftBracket {
		return p.parseBracketType(ctx, position, optional, depth, leading)
	}
	if p.current.kind != tokenIdentifier {
		p.addSyntaxError(p.current.position, fmt.Sprintf("expected type expression, got %s", describeToken(p.current)))
		return schema.TypeExpression{}, p.current.position.Line, false
	}

	if p.current.literal == keywordMap {
		return p.parseMapType(ctx, position, optional, depth, leading)
	}
	return p.parseLeafType(ctx, position, optional)
}

// parseBracketType parses []byte, ?[]byte, a slice []T, or a fixed array [N]T.
//
// Takes position (schema.Position) which locates the input in the source.
// Takes optional (bool) which marks an optional type when true.
// Takes depth (int) which counts enclosing type expressions.
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns schema.TypeExpression which describes the parsed type.
// Returns int which gives the last source line of the item.
// Returns bool which reports whether parsing succeeded.
//
//rocq:generator *parser generateTypeInput
//rocq:ensures result.2 ==> result.0.Kind == schema.TypeBytes || result.0.Kind == schema.TypeSlice || result.0.Kind == schema.TypeArray claim=P-PARSER-LIMITS
//rocq:ensures result.2 ==> result.0.Optional == optional claim=P-PARSER-LIMITS
//rocq:ensures !result.2 ==> result.0.Name == "" && result.0.Qualifier == "" && !result.0.Optional claim=P-PARSER-LIMITS
//rocq:requires ctx != nil && leading != nil claim=P-PARSER-LIMITS
func (p *parser) parseBracketType(ctx context.Context,
	position schema.Position,
	optional bool,
	depth int,
	leading *[]commentTrivia,
) (schema.TypeExpression, int, bool) {
	p.advance(ctx)
	p.hoistLeading(leading)

	if p.current.kind == tokenRightBracket {
		return p.parseSliceOrBytesType(ctx, position, optional, depth, leading)
	}

	lengthValue, _, ok := p.parseSignedInt64(ctx, "array length")
	if !ok {
		return schema.TypeExpression{}, p.current.position.Line, false
	}
	p.hoistLeading(leading)
	if _, ok := p.expectToken(ctx, tokenRightBracket); !ok {
		return schema.TypeExpression{}, p.current.position.Line, false
	}
	if lengthValue < 0 || lengthValue > math.MaxUint32 {
		p.addSyntaxError(position, fmt.Sprintf("fixed array length %d must be in range 0..%d", lengthValue, uint64(math.MaxUint32)))
		return schema.TypeExpression{}, position.Line, false
	}

	p.hoistLeading(leading)
	element, endLine, ok := p.parseTypeExpression(ctx, depth+1, leading)
	if !ok {
		return schema.TypeExpression{}, endLine, false
	}
	return schema.TypeExpression{
		Element:     &element,
		Key:         nil,
		Value:       nil,
		Qualifier:   "",
		Name:        "",
		Position:    position,
		ArrayLength: uint32(lengthValue),
		Kind:        schema.TypeArray,
		Scalar:      schema.ScalarNone,
		Optional:    optional,
	}, endLine, true
}

// parseSliceOrBytesType parses []byte, ?[]byte, or a non-optional slice []T.
//
// Takes position (schema.Position) which locates the input in the source.
// Takes optional (bool) which marks an optional type when true.
// Takes depth (int) which counts enclosing type expressions.
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns schema.TypeExpression which describes the parsed type.
// Returns int which gives the last source line of the item.
// Returns bool which reports whether parsing succeeded.
//
//rocq:generator *parser generateTypeInput
//rocq:ensures result.2 ==> result.0.Kind == schema.TypeSlice || result.0.Kind == schema.TypeBytes claim=P-PARSER-LIMITS
//rocq:ensures result.2 && optional ==> result.0.Optional && result.0.Kind == schema.TypeBytes claim=P-PARSER-LIMITS
//rocq:ensures !result.2 ==> result.0.Name == "" && result.0.Qualifier == "" && !result.0.Optional claim=P-PARSER-LIMITS
//rocq:requires ctx != nil && leading != nil claim=P-PARSER-LIMITS
func (p *parser) parseSliceOrBytesType(ctx context.Context,
	position schema.Position,
	optional bool,
	depth int,
	leading *[]commentTrivia,
) (schema.TypeExpression, int, bool) {
	p.advance(ctx)
	p.hoistLeading(leading)

	if p.current.kind == tokenIdentifier && p.current.literal == keywordByte {
		endLine := p.current.position.Line
		p.advance(ctx)
		return schema.TypeExpression{
			Element:     nil,
			Key:         nil,
			Value:       nil,
			Qualifier:   "",
			Name:        "",
			Position:    position,
			ArrayLength: 0,
			Kind:        schema.TypeBytes,
			Scalar:      schema.ScalarNone,
			Optional:    optional,
		}, endLine, true
	}

	if optional {
		p.addSyntaxError(position, "optional modifier '?' is not permitted on slice types")
		return schema.TypeExpression{}, position.Line, false
	}

	element, endLine, ok := p.parseTypeExpression(ctx, depth+1, leading)
	if !ok {
		return schema.TypeExpression{}, endLine, false
	}
	return schema.TypeExpression{
		Element:     &element,
		Key:         nil,
		Value:       nil,
		Qualifier:   "",
		Name:        "",
		Position:    position,
		ArrayLength: 0,
		Kind:        schema.TypeSlice,
		Scalar:      schema.ScalarNone,
		Optional:    false,
	}, endLine, true
}

// parseMapType parses a map[Key]Value type expression.
//
// Takes position (schema.Position) which locates the input in the source.
// Takes optional (bool) which marks an optional type when true.
// Takes depth (int) which counts enclosing type expressions.
// Takes leading (*[]commentTrivia) which collects comments before the next item.
//
// Returns schema.TypeExpression which describes the parsed type.
// Returns int which gives the last source line of the item.
// Returns bool which reports whether parsing succeeded.
//
//rocq:generator *parser generateTypeInput
//rocq:ensures optional ==> !result.2 claim=P-PARSER-LIMITS
//rocq:ensures result.2 ==> result.0.Kind == schema.TypeMap && !result.0.Optional claim=P-PARSER-LIMITS
//rocq:ensures !result.2 ==> result.0.Name == "" && result.0.Qualifier == "" && !result.0.Optional claim=P-PARSER-LIMITS
//rocq:requires ctx != nil && leading != nil claim=P-PARSER-LIMITS
func (p *parser) parseMapType(ctx context.Context,
	position schema.Position,
	optional bool,
	depth int,
	leading *[]commentTrivia,
) (schema.TypeExpression, int, bool) {
	if optional {
		p.addSyntaxError(position, "optional modifier '?' is not permitted on map types")
		return schema.TypeExpression{}, position.Line, false
	}
	p.advance(ctx)
	p.hoistLeading(leading)
	if _, ok := p.expectToken(ctx, tokenLeftBracket); !ok {
		return schema.TypeExpression{}, p.current.position.Line, false
	}
	p.hoistLeading(leading)
	keyType, _, ok := p.parseTypeExpression(ctx, depth+1, leading)
	if !ok {
		return schema.TypeExpression{}, p.current.position.Line, false
	}
	p.hoistLeading(leading)
	if _, ok := p.expectToken(ctx, tokenRightBracket); !ok {
		return schema.TypeExpression{}, p.current.position.Line, false
	}
	p.hoistLeading(leading)
	valueType, endLine, ok := p.parseTypeExpression(ctx, depth+1, leading)
	if !ok {
		return schema.TypeExpression{}, endLine, false
	}
	return schema.TypeExpression{
		Element:     nil,
		Key:         &keyType,
		Value:       &valueType,
		Qualifier:   "",
		Name:        "",
		Position:    position,
		ArrayLength: 0,
		Kind:        schema.TypeMap,
		Scalar:      schema.ScalarNone,
		Optional:    false,
	}, endLine, true
}

// parseLeafType parses a built-in scalar, string, or named type reference.
//
// Takes position (schema.Position) which locates the input in the source.
// Takes optional (bool) which marks an optional type when true.
//
// Returns schema.TypeExpression which describes the parsed type.
// Returns int which gives the last source line of the item.
// Returns bool which is false when a qualified name is incomplete.
//
//rocq:generator params=self,ctx generateTypePair
//rocq:requires self != nil && self.lexer != nil && ctx != nil claim=P-PARSER-LIMITS
//rocq:ensures result.2 ==> result.0.Optional == optional && result.0.ArrayLength == 0 claim=P-PARSER-LIMITS
//rocq:ensures result.2 ==> result.0.Kind == schema.TypeScalar || result.0.Kind == schema.TypeString || result.0.Kind == schema.TypeValue || result.0.Kind == schema.TypeNamed claim=P-PARSER-LIMITS
//rocq:ensures !result.2 ==> result.0.Name == "" && result.0.Qualifier == "" && !result.0.Optional claim=P-PARSER-LIMITS
func (p *parser) parseLeafType(ctx context.Context, position schema.Position, optional bool) (schema.TypeExpression, int, bool) {
	literal := p.current.literal
	endLine := p.current.position.Line
	p.advance(ctx)

	if p.current.kind == tokenDot {
		return p.parseQualifiedType(ctx, position, literal, optional)
	}
	if scalar, ok := schema.ParseScalarKind(literal); ok {
		return newLeafTypeExpression(schema.TypeScalar, scalar, "", position, optional), endLine, true
	}
	switch literal {
	case keywordString:
		return newLeafTypeExpression(schema.TypeString, schema.ScalarNone, "", position, optional), endLine, true
	case keywordValue:
		return newLeafTypeExpression(schema.TypeValue, schema.ScalarNone, "", position, optional), endLine, true
	default:
		return newLeafTypeExpression(schema.TypeNamed, schema.ScalarNone, literal, position, optional), endLine, true
	}
}

// newLeafTypeExpression constructs a leaf TypeExpression without compound children.
//
// Takes kind (schema.TypeKind) which selects the leaf type kind.
// Takes scalar (schema.ScalarKind) which supplies the scalar kind for TypeScalar.
// Takes name (string) which supplies the type name for TypeNamed.
// Takes position (schema.Position) which locates the type in the source.
// Takes optional (bool) which marks an optional type when true.
//
// Returns schema.TypeExpression which describes the leaf type.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures result.Kind == kind && result.Scalar == scalar && result.Name == name claim=P-PARSER-LIMITS
//rocq:ensures result.Qualifier == "" && result.ArrayLength == 0 && result.Optional == optional claim=P-PARSER-LIMITS
func newLeafTypeExpression(
	kind schema.TypeKind,
	scalar schema.ScalarKind,
	name string,
	position schema.Position,
	optional bool,
) schema.TypeExpression {
	return schema.TypeExpression{
		Element:     nil,
		Key:         nil,
		Value:       nil,
		Qualifier:   "",
		Name:        name,
		Position:    position,
		ArrayLength: 0,
		Kind:        kind,
		Scalar:      scalar,
		Optional:    optional,
	}
}

// parseQualifiedType finishes parsing an alias.TypeName expression after the alias token.
//
// Takes position (schema.Position) which locates the start of the type expression.
// Takes qualifier (string) which supplies the import alias.
// Takes optional (bool) which marks an optional type when true.
//
// Returns schema.TypeExpression which describes the qualified named type.
// Returns int which gives the last source line of the type.
// Returns bool which reports whether an identifier follows the dot.
//
//rocq:generator params=self,ctx generateTypePair
//rocq:requires self != nil && self.lexer != nil && ctx != nil claim=P-PARSER-LIMITS
//rocq:ensures result.2 ==> result.0.Kind == schema.TypeNamed && result.0.Qualifier == qualifier && result.0.Name != "" claim=P-PARSER-LIMITS
//rocq:ensures result.2 ==> result.0.Optional == optional && result.0.Scalar == schema.ScalarNone claim=P-PARSER-LIMITS
//rocq:ensures !result.2 ==> result.0.Name == "" && result.0.Qualifier == "" && !result.0.Optional claim=P-PARSER-LIMITS
func (p *parser) parseQualifiedType(ctx context.Context, position schema.Position, qualifier string, optional bool) (schema.TypeExpression, int, bool) {
	p.advance(ctx)
	typeName, nameLine, ok := p.expectIdentifierWithLine(ctx, "imported type name")
	if !ok {
		return schema.TypeExpression{}, nameLine, false
	}
	return schema.TypeExpression{
		Element:     nil,
		Key:         nil,
		Value:       nil,
		Qualifier:   qualifier,
		Name:        typeName,
		Position:    position,
		ArrayLength: 0,
		Kind:        schema.TypeNamed,
		Scalar:      schema.ScalarNone,
		Optional:    optional,
	}, nameLine, true
}

// parseDefaultLiteral parses a scalar, boolean, string, or enum default literal.
//
// Returns schema.DefaultLiteral which contains the parsed default.
// Returns int which gives the last source line of the item.
// Returns bool which reports whether parsing succeeded.
//
//rocq:generator params=self,ctx generateDefaultPair
//rocq:requires self != nil && self.lexer != nil && ctx != nil claim=P-PARSER-LIMITS
//rocq:ensures result.2 == (result.0.Kind != schema.DefaultNone) claim=P-PARSER-LIMITS
//rocq:ensures result.2 ==> result.1 > 0 claim=P-PARSER-LIMITS
func (p *parser) parseDefaultLiteral(ctx context.Context) (schema.DefaultLiteral, int, bool) {
	position := p.current.position

	switch p.current.kind {
	case tokenMinus:
		return p.parseNegativeDefault(ctx, position)
	case tokenInteger:
		return p.parsePositiveIntegerDefault(ctx, position)
	case tokenFloat:
		return p.parseFloatDefault(ctx, position, false)
	case tokenString:
		literal := p.current.literal
		endLine := p.current.position.Line
		p.advance(ctx)
		return schema.DefaultLiteral{
			StringValue: literal,
			EnumValue:   "",
			IntValue:    0,
			UintValue:   0,
			FloatValue:  0,
			Kind:        schema.DefaultString,
			BoolValue:   false,
		}, endLine, true
	case tokenIdentifier:
		defaultLiteral, endLine := p.parseIdentifierDefault(ctx)
		return defaultLiteral, endLine, true
	default:
		p.addSyntaxError(position, fmt.Sprintf("expected default literal, got %s", describeToken(p.current)))
		return schema.DefaultLiteral{}, position.Line, false
	}
}

// parseNegativeDefault parses a negative integer or float default literal.
//
// Takes position (schema.Position) which locates the input in the source.
//
// Returns schema.DefaultLiteral which contains the parsed default.
// Returns int which gives the last source line of the item.
// Returns bool which reports whether parsing succeeded.
//
//rocq:generator params=self,ctx generateDefaultPair
//rocq:requires self != nil && self.lexer != nil && ctx != nil claim=P-PARSER-LIMITS
//rocq:ensures result.2 ==> result.0.Kind == schema.DefaultInt || result.0.Kind == schema.DefaultFloat claim=P-PARSER-LIMITS
//rocq:ensures !result.2 ==> result.0.Kind == schema.DefaultNone claim=P-PARSER-LIMITS
//rocq:generator schema.Position generateLiteralPosition
func (p *parser) parseNegativeDefault(ctx context.Context, position schema.Position) (schema.DefaultLiteral, int, bool) {
	p.advance(ctx)
	if !p.numberFollowsMinus(position) {
		return schema.DefaultLiteral{}, p.current.position.Line, false
	}
	switch p.current.kind {
	case tokenInteger:
		raw := "-" + p.current.literal
		endLine := p.current.position.Line
		p.advance(ctx)
		value, err := parseSignedLiteral(raw)
		if err != nil {
			p.addIntegerError(position, "integer literal", raw, err)
			return schema.DefaultLiteral{}, endLine, false
		}
		return schema.DefaultLiteral{
			StringValue: "",
			EnumValue:   "",
			IntValue:    value,
			UintValue:   0,
			FloatValue:  0,
			Kind:        schema.DefaultInt,
			BoolValue:   false,
		}, endLine, true
	case tokenFloat:
		return p.parseFloatDefault(ctx, position, true)
	default:
		p.addSyntaxError(p.current.position, fmt.Sprintf("expected number after '-', got %s", describeToken(p.current)))
		return schema.DefaultLiteral{}, p.current.position.Line, false
	}
}

// parsePositiveIntegerDefault parses a non-negative integer as DefaultInt or DefaultUint.
//
// Takes position (schema.Position) which locates the input in the source.
//
// Returns schema.DefaultLiteral which contains the parsed default.
// Returns int which gives the last source line of the item.
// Returns bool which reports whether parsing succeeded.
//
//rocq:generator params=self,ctx generateDefaultPair
//rocq:requires self != nil && self.lexer != nil && ctx != nil claim=P-PARSER-LIMITS
//rocq:ensures result.2 ==> result.0.Kind == schema.DefaultInt || result.0.Kind == schema.DefaultUint claim=P-PARSER-LIMITS
//rocq:ensures result.0.Kind == schema.DefaultInt ==> result.0.IntValue >= 0 && result.0.UintValue == 0 claim=P-PARSER-LIMITS
//rocq:ensures result.0.Kind == schema.DefaultUint ==> result.0.UintValue > 9223372036854775807 && result.0.IntValue == 0 claim=P-PARSER-LIMITS
//rocq:ensures !result.2 ==> result.0.Kind == schema.DefaultNone claim=P-PARSER-LIMITS
func (p *parser) parsePositiveIntegerDefault(ctx context.Context, position schema.Position) (schema.DefaultLiteral, int, bool) {
	raw := p.current.literal
	endLine := p.current.position.Line
	p.advance(ctx)
	value, err := parseUnsignedLiteral(raw)
	if err != nil {
		p.addIntegerError(position, "integer literal", raw, err)
		return schema.DefaultLiteral{}, endLine, false
	}
	if value <= math.MaxInt64 {
		return schema.DefaultLiteral{StringValue: "", EnumValue: "", IntValue: int64(value), UintValue: 0, FloatValue: 0, Kind: schema.DefaultInt, BoolValue: false}, endLine, true
	}
	return schema.DefaultLiteral{StringValue: "", EnumValue: "", IntValue: 0, UintValue: value, FloatValue: 0, Kind: schema.DefaultUint, BoolValue: false}, endLine, true
}

// parseFloatDefault parses a float64 default literal with optional negative sign.
//
// Takes position (schema.Position) which locates the input in the source.
// Takes negative (bool) which requests a negative literal when true.
//
// Returns schema.DefaultLiteral which contains the parsed default.
// Returns int which gives the last source line of the item.
// Returns bool which reports whether parsing succeeded.
//
//rocq:generator *parser generateDefaultInput
//rocq:requires self != nil && self.lexer != nil && ctx != nil claim=P-PARSER-LIMITS
//rocq:ensures result.2 ==> result.0.Kind == schema.DefaultFloat claim=P-PARSER-LIMITS
//rocq:ensures !result.2 ==> result.0.Kind == schema.DefaultNone claim=P-PARSER-LIMITS
func (p *parser) parseFloatDefault(ctx context.Context, position schema.Position, negative bool) (schema.DefaultLiteral, int, bool) {
	raw := p.current.literal
	endLine := p.current.position.Line
	if negative {
		raw = "-" + raw
	}
	p.advance(ctx)
	value, err := strconv.ParseFloat(raw, 64)
	if err != nil || math.IsInf(value, 0) || math.IsNaN(value) {
		p.addNumericError(position, fmt.Sprintf("float literal %s is outside the float64 range", schema.QuotedPreview(raw)))
		return schema.DefaultLiteral{}, endLine, false
	}
	return schema.DefaultLiteral{
		StringValue: "",
		EnumValue:   "",
		IntValue:    0,
		UintValue:   0,
		FloatValue:  value,
		Kind:        schema.DefaultFloat,
		BoolValue:   false,
	}, endLine, true
}

// parseIdentifierDefault parses true, false, or an enum variant name default literal.
//
// Returns schema.DefaultLiteral which contains the parsed default.
// Returns int which gives the last source line of the item.
//
//rocq:generator *parser generateDefaultInput
//rocq:requires self != nil && self.lexer != nil && ctx != nil claim=P-PARSER-LIMITS
//rocq:ensures result.0.Kind == schema.DefaultBool || result.0.Kind == schema.DefaultEnum claim=P-PARSER-LIMITS
//rocq:ensures result.0.Kind == schema.DefaultBool ==> result.0.EnumValue == "" claim=P-PARSER-LIMITS
//rocq:ensures result.0.Kind == schema.DefaultEnum ==> !result.0.BoolValue claim=P-PARSER-LIMITS
func (p *parser) parseIdentifierDefault(ctx context.Context) (schema.DefaultLiteral, int) {
	literal := p.current.literal
	endLine := p.current.position.Line
	p.advance(ctx)
	if literal == keywordTrue || literal == keywordFalse {
		return schema.DefaultLiteral{
			StringValue: "",
			EnumValue:   "",
			IntValue:    0,
			UintValue:   0,
			FloatValue:  0,
			Kind:        schema.DefaultBool,
			BoolValue:   literal == keywordTrue,
		}, endLine
	}
	return schema.DefaultLiteral{
		StringValue: "",
		EnumValue:   literal,
		IntValue:    0,
		UintValue:   0,
		FloatValue:  0,
		Kind:        schema.DefaultEnum,
		BoolValue:   false,
	}, endLine
}

// parseSignedInt64 parses an optional '-' followed by an integer token into int64.
//
// Takes contextLabel (string) which describes the integer in diagnostics.
//
// Returns int64 which gives the signed integer.
// Returns int which gives the last source line of the item.
// Returns bool which reports whether parsing succeeded.
//
//rocq:generator params=self,ctx generateDefaultPair
//rocq:requires self != nil && self.lexer != nil && ctx != nil claim=P-PARSER-LIMITS
//rocq:ensures !result.2 ==> result.0 == 0 claim=P-PARSER-LIMITS
//rocq:ensures result.2 ==> result.1 > 0 claim=P-PARSER-LIMITS
func (p *parser) parseSignedInt64(ctx context.Context, contextLabel string) (int64, int, bool) {
	position := p.current.position
	negative := false
	if p.current.kind == tokenMinus {
		negative = true
		p.advance(ctx)
		if !p.numberFollowsMinus(position) {
			return 0, p.current.position.Line, false
		}
	}
	if p.current.kind != tokenInteger {
		p.addSyntaxError(p.current.position, fmt.Sprintf("expected %s integer, got %s", contextLabel, describeToken(p.current)))
		return 0, position.Line, false
	}
	raw := p.current.literal
	endLine := p.current.position.Line
	if negative {
		raw = "-" + raw
	}
	p.advance(ctx)
	value, err := parseSignedLiteral(raw)
	if err != nil {
		p.addIntegerError(position, contextLabel, raw, err)
		return 0, endLine, false
	}
	return value, endLine, true
}

// numberFollowsMinus requires the number to start on the same line as its minus sign.
//
// A line comment between them would leave the formatter nowhere to preserve the comment.
//
// Takes minus (schema.Position) which locates the consumed '-'.
//
// Returns bool which reports whether the current token may complete the literal.
//
//rocq:generator *parser generateDefaultInput
//rocq:requires self != nil && self.lexer != nil claim=P-PARSER-LIMITS
//rocq:ensures result == (self.current.kind != tokenEOF && self.current.position.Line == minus.Line && len(self.current.leading) == 0) claim=P-PARSER-LIMITS
//rocq:generator schema.Position generateLiteralPosition
func (p *parser) numberFollowsMinus(minus schema.Position) bool {
	if p.current.kind != tokenEOF && p.current.position.Line == minus.Line && len(p.current.leading) == 0 {
		return true
	}
	p.addSyntaxError(p.current.position, fmt.Sprintf("expected number on the same line as '-', got %s", describeToken(p.current)))
	return false
}

// parseSignedLiteral parses a lexed integer literal with an optional leading minus sign.
// Decimal digits use base 10 and a 0x or 0X prefix selects base 16.
//
// Takes raw (string) which holds the literal text.
//
// Returns int64 which gives the parsed integer, clamped to the signed 64-bit range on
// overflow.
// Returns error which wraps strconv.ErrRange or strconv.ErrSyntax.
//
//rocq:generator string generateIntegerRaw
//rocq:ensures raw == "" ==> result.1 != nil claim=P-PARSER-LIMITS
//rocq:ensures raw == "0" ==> result.1 == nil && result.0 == 0 claim=P-PARSER-LIMITS
//rocq:ensures result.1 == nil && raw[0] == '-' ==> result.0 <= 0 claim=P-PARSER-LIMITS
//rocq:codegen boundschecks == 0 claim=P-PARSER-LIMITS
func parseSignedLiteral(raw string) (int64, error) {
	if raw != "" && raw[0] == '-' {
		digits, base := integerLiteralBase(raw[1:])
		if base == decimalBase {
			return strconv.ParseInt(raw, decimalBase, 64)
		}
		return strconv.ParseInt("-"+digits, hexadecimalBase, 64)
	}
	digits, base := integerLiteralBase(raw)
	return strconv.ParseInt(digits, base, 64)
}

// parseUnsignedLiteral parses a lexed non-negative integer literal.
//
// Takes raw (string) which holds the literal text.
//
// Returns uint64 which gives the parsed integer or math.MaxUint64 on overflow.
// Returns error which wraps strconv.ErrRange or strconv.ErrSyntax.
//
//rocq:generator string generateIntegerRaw
//rocq:ensures raw == "" ==> result.1 != nil claim=P-PARSER-LIMITS
//rocq:ensures raw == "0" ==> result.1 == nil && result.0 == 0 claim=P-PARSER-LIMITS
//rocq:ensures len(raw) != 0 && raw[0] == '-' ==> result.1 != nil claim=P-PARSER-LIMITS
func parseUnsignedLiteral(raw string) (uint64, error) {
	digits, base := integerLiteralBase(raw)
	return strconv.ParseUint(digits, base, 64)
}

// integerLiteralBase strips a hexadecimal prefix and selects the base.
//
// Takes raw (string) which holds the unsigned literal text.
//
// Returns string which holds the digits without a prefix.
// Returns int which gives base 16 for a 0x or 0X prefix and base 10 otherwise.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-PARSER-LIMITS
//rocq:generator string generateIntegerRaw
//rocq:ensures result.1 == decimalBase || result.1 == hexadecimalBase claim=P-PARSER-LIMITS
//rocq:ensures result.1 == decimalBase ==> result.0 == raw claim=P-PARSER-LIMITS
//rocq:ensures result.1 == hexadecimalBase ==> len(result.0) + 2 == len(raw) && len(result.0) > 0 claim=P-PARSER-LIMITS
//rocq:codegen boundschecks == 0 claim=P-PARSER-LIMITS
func integerLiteralBase(raw string) (string, int) {
	if len(raw) > 2 && raw[0] == '0' && (raw[1] == 'x' || raw[1] == 'X') {
		return raw[2:], hexadecimalBase
	}
	return raw, decimalBase
}
