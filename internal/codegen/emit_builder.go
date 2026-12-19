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

package codegen

import (
	"go/ast"
	"go/token"
	"strconv"
	"strings"
	"unicode/utf8"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// builderMembersPerArena counts the New accessor, Make accessor and field of one arena.
	builderMembersPerArena = 3
)

// buildArena describes one element type that a generated builder allocates.
type buildArena struct {
	// elementType names the Go element type the arena holds.
	elementType string

	// name gives the stem of the accessor methods and the arena field.
	name string

	// single enables New<name> for types held by pointer.
	single bool

	// many reports whether DTOs hold the type in a slice, which adds Make<name>s.
	many bool
}

// buildArenaCollector gathers the arenas of a builder without duplicates.
type buildArenaCollector struct {
	// source supplies the resolved schema and revision-specific Go names.
	source *emitter

	// byType indexes arenas by their Go element type.
	byType map[string]int

	// used holds every accessor method and arena field name already assigned.
	used map[string]struct{}

	// arenas lists the arenas in the order they were first seen.
	arenas []buildArena
}

// add reserves unique builder names for a pointer or slice element type.
//
// Different stems can produce the same plural. The first available numeric suffix
// starting at 2 must keep both accessor names and the arena field unique.
//
// Takes elementType (string) which names the Go element type.
// Takes name (string) which gives the preferred method stem.
// Takes single (bool) which requests a New accessor.
// Takes many (bool) which requests a Make accessor.
func (c *buildArenaCollector) add(elementType, name string, single, many bool) {
	if index, ok := c.byType[elementType]; ok {
		c.arenas[index].single = c.arenas[index].single || single
		c.arenas[index].many = c.arenas[index].many || many
		return
	}
	stem := name
	for suffix := 2; c.taken(stem); suffix++ {
		stem = name + strconv.Itoa(suffix)
	}
	for _, used := range builderArenaNames(stem) {
		c.used[used] = struct{}{}
	}
	c.byType[elementType] = len(c.arenas)
	c.arenas = append(c.arenas, buildArena{elementType: elementType, name: stem, single: single, many: many})
}

// taken reports whether any name derived from stem is already assigned.
//
// Takes stem (string) which is a candidate method stem.
//
// Returns bool which is true when the stem would repeat an accessor or field name.
func (c *buildArenaCollector) taken(stem string) bool {
	for _, name := range builderArenaNames(stem) {
		if _, ok := c.used[name]; ok {
			return true
		}
	}
	return false
}

// visit collects arenas for pointer and slice elements in a field or union payload.
//
// Map values can use arenas, but the maps themselves cannot.
//
// Takes expression (*schema.TypeExpression) which describes the DTO field type.
// Takes nullable (bool) which reports whether an optional string is a pointer.
func (c *buildArenaCollector) visit(expression *schema.TypeExpression, nullable bool) {
	e := c.source
	switch expression.Kind {
	case schema.TypeScalar:
		if expression.Optional {
			c.add(expression.Scalar.GoType(), e.buildElementName(expression), true, false)
		}
	case schema.TypeString:
		if expression.Optional && nullable {
			c.add("string", "String", true, false)
		}
	case schema.TypeBytes:
		c.add("byte", "Byte", false, true)
	case schema.TypeValue:
		if expression.Optional {
			c.add("wire.Value", "DynamicValue", true, false)
		}
	case schema.TypeArray:
		if expression.Optional {
			arrayType, _, _, _ := e.dtoTypeForArray(expression)
			c.add(strings.TrimPrefix(arrayType, pointerPrefix), e.buildElementName(expression), true, false)
		}
		c.visit(expression.Element, false)
	case schema.TypeSlice:
		c.visitSliceElement(expression.Element)
	case schema.TypeMap:
		c.visitMapValue(expression.Value)
	case schema.TypeNamed:
		c.visitNamed(expression)
	}
}

// visitRecord records the arenas that the live fields of one record need.
//
// Takes record (*schema.RecordDeclaration) which declares the fields to visit.
func (c *buildArenaCollector) visitRecord(record *schema.RecordDeclaration) {
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		if !field.Deprecated {
			c.visit(&field.Type, field.Nullable)
		}
	}
}

// visitUnion records the arenas that the payloads of one union need.
//
// Takes declaration (*schema.UnionDeclaration) which declares the variants to visit.
func (c *buildArenaCollector) visitUnion(declaration *schema.UnionDeclaration) {
	for variantIndex := range declaration.Variants {
		if payload := declaration.Variants[variantIndex].Payload; payload != nil {
			c.visit(payload, false)
		}
	}
}

// visitSliceElement adds the slice arena of a list field and the arenas its elements
// need.
//
// Takes element (*schema.TypeExpression) which describes the list element.
func (c *buildArenaCollector) visitSliceElement(element *schema.TypeExpression) {
	e := c.source
	elementType, _, _, _ := e.dtoSliceElementType(element)
	name := e.buildElementName(element)
	if strings.HasPrefix(elementType, pointerPrefix) {
		c.add(elementType, name+"Pointer", false, true)
	} else {
		c.add(elementType, name, false, true)
	}
	if element.Kind == schema.TypeNamed {
		if record, ok := e.isRecord(element.Name); ok {
			if strings.HasPrefix(elementType, pointerPrefix) {
				c.add(e.typeReference(record.Name), name, true, false)
			}
			return
		}
	}
	c.visit(element, false)
}

// visitMapValue adds the arenas that the values of a map field need.
//
// Takes value (*schema.TypeExpression) which describes the map value.
func (c *buildArenaCollector) visitMapValue(value *schema.TypeExpression) {
	e := c.source
	if value.Kind == schema.TypeNamed {
		if record, ok := e.isRecord(value.Name); ok {
			if valueType, _, _, _ := e.dtoMapValueType(value); strings.HasPrefix(valueType, pointerPrefix) {
				c.add(e.typeReference(record.Name), e.buildElementName(value), true, false)
			}
			return
		}
	}
	c.visit(value, false)
}

// visitNamed adds the pointer arena of an optional enum or struct, or of a record
// reference.
//
// Takes expression (*schema.TypeExpression) which names the declared type.
func (c *buildArenaCollector) visitNamed(expression *schema.TypeExpression) {
	e := c.source
	_, isRecord := e.isRecord(expression.Name)
	_, isEnum := e.isEnum(expression.Name)
	_, isStruct := e.isStruct(expression.Name)
	if isRecord || (expression.Optional && (isEnum || isStruct)) {
		c.add(e.typeReference(expression.Name), e.buildElementName(expression), true, false)
	}
}

// buildElementName derives a builder method name from a Go element type.
//
// Byte slices use ByteSlice. Arrays, slices and maps append their kind to the element
// name.
//
// Takes expression (*schema.TypeExpression) which describes the element type.
//
// Returns string which gives the stem without any pointer suffix.
func (e *emitter) buildElementName(expression *schema.TypeExpression) string {
	switch expression.Kind {
	case schema.TypeScalar:
		return goName(expression.Scalar.GoType())
	case schema.TypeString:
		return "String"
	case schema.TypeBytes:
		return "ByteSlice"
	case schema.TypeValue:
		return "DynamicValue"
	case schema.TypeArray:
		return e.buildElementName(expression.Element) + "Array"
	case schema.TypeSlice:
		return e.buildElementName(expression.Element) + "Slice"
	case schema.TypeMap:
		return e.buildElementName(expression.Value) + "Map"
	case schema.TypeNamed:
		return goName(expression.Name)
	default:
		return "Value"
	}
}

// buildArenas lists the builder arenas for the selected root.
//
// The root comes first, followed by reachable pointer and slice element types in
// declaration order.
//
// Returns []buildArena which lists each element type once.
func (e *emitter) buildArenas() []buildArena {
	collector := buildArenaCollector{source: e, byType: make(map[string]int), used: make(map[string]struct{}), arenas: nil}
	collector.add(e.typeReference(e.root.Name), goName(e.root.Name), true, false)
	for _, index := range e.scopedRecords() {
		if record := &e.schema.Records[index]; !record.Synthetic {
			collector.visitRecord(record)
		}
	}
	for _, index := range e.scopedStructs() {
		for fieldIndex := range e.schema.Structs[index].Fields {
			collector.visit(&e.schema.Structs[index].Fields[fieldIndex].Type, false)
		}
	}
	for _, index := range e.scopedUnions() {
		collector.visitUnion(&e.schema.Unions[index])
	}
	return collector.arenas
}

// emitBuilder generates a reusable builder that supplies zeroed values for encoding.
//
// Builder values remain valid until the next Encode variant or Reset. Repeated builds of
// the same shape reuse storage except for Go maps and boxed non-record union payloads.
//
// The fixed root's empty encoder comes first to avoid trailing padding. Other encoders
// follow the pointer fields to reduce garbage collector scanning.
func (e *emitter) emitBuilder() {
	builderName := e.rootName + "Builder"
	arenas := e.buildArenas()
	encoderField := parameter(identifier(e.rootName+encoderSuffix), encoderID.Name)
	emptyEncoder := e.fixedRoot()
	e.beginType(builderName, structOf(nil), false)
	if emptyEncoder {
		e.member(encoderField)
	}
	for _, arena := range arenas {
		e.member(parameter(indexed(selector(wireID, "BuildArena"), e.expression(arena.elementType)), "arena"+arena.name))
	}
	if !emptyEncoder {
		e.member(encoderField)
	}
	e.end()

	receiver := parameters(parameter(pointerTo(identifier(builderName)), "b"))
	for _, arena := range arenas {
		field := "b.arena" + arena.name
		if arena.single {
			e.function("New"+arena.name, receiver, signature(nil, parameters(parameter(pointerTo(e.expression(arena.elementType))))),
				blockOf(giveBack(invoke(e.expression(field+".New")))))
		}
		if arena.many {
			e.function("Make"+pluralName(arena.name), receiver,
				signature(parameters(parameter(intID, countID.Name)), parameters(parameter(arrayOf(nil, e.expression(arena.elementType))))),
				blockOf(giveBack(invoke(e.expression(field+".Make"), countID))))
		}
	}

	root := pointerTo(identifier(e.rootName))
	results := parameters(parameter(byteSliceType()), parameter(errorID))
	e.emitBuilderEncode("Encode", receiver, signature(
		parameters(parameterDestination(), parameter(root, rootID.Name), parameter(variadic(selector(wireID, "EncodeOption")), optionsID.Name)), results,
	), spreadCall(e.expression("b.encoder.Encode"), destinationID, rootID, optionsID))
	e.emitBuilderEncode("EncodeWithOptions", receiver, signature(
		parameters(parameterDestination(), parameter(root, rootID.Name), parameter(wireEncodeOptions, optionsID.Name)), results,
	), invoke(e.expression("b.encoder.EncodeWithOptions"), destinationID, rootID, optionsID))
	if e.scope.surface.saltedIdentity() {
		e.emitBuilderEncode("EncodeWithIdentity", receiver, signature(
			parameters(parameterDestination(), parameter(root, rootID.Name), parameter(identifier(e.identityTypeName()), identityID.Name), parameter(wireEncodeOptions, optionsID.Name)),
			results,
		), invoke(e.expression("b.encoder.EncodeWithIdentity"), destinationID, rootID, identityID, optionsID))
	}

	e.beginFunction(symbolReset, receiver, signature(nil, nil))
	e.add(evaluate(invoke(e.expression("b.encoder.Reset"))))
	for _, arena := range arenas {
		e.add(evaluate(invoke(e.expression("b.arena" + arena.name + ".Reset"))))
	}
	e.end()

	if e.scope.surface.verifyOnEncode() {
		e.emitBuilderLimits(builderName, receiver)
	}
}

// emitBuilderLimits emits SetLimits and New<Root>BuilderWithLimits on a generated
// builder.
//
// Takes builderName (string) which names the generated builder struct.
// Takes receiver ([]*ast.Field) which declares the builder receiver.
func (e *emitter) emitBuilderLimits(builderName string, receiver []*ast.Field) {
	e.beginFunction("SetLimits", receiver, signature(parameters(parameterLimits()), nil))
	e.add(evaluate(invoke(e.expression("b.encoder.SetLimits"), limitsID)))
	e.end()

	builderVar := identifier("builder")
	e.beginFunction(
		"New"+builderName+"WithLimits", nil,
		signature(parameters(parameterLimits()), parameters(parameter(pointerTo(identifier(builderName))))),
	)
	e.add(set(builderVar, token.DEFINE, unary(token.AND, composite(identifier(builderName)))))
	e.add(evaluate(invoke(selector(builderVar, "SetLimits"), limitsID)))
	e.add(giveBack(builderVar))
	e.end()
}

// emitBuilderEncode emits one builder method that encodes and then resets the builder.
//
// Takes name (string) which names the generated method.
// Takes receiver ([]*ast.Field) which declares the builder receiver.
// Takes kind (*ast.FuncType) which matches the encoder method of the same name.
// Takes call (ast.Expr) which forwards the arguments to the encoder.
func (e *emitter) emitBuilderEncode(name string, receiver []*ast.Field, kind *ast.FuncType, call ast.Expr) {
	e.beginFunction(name, receiver, kind)
	e.add(multiSet(expressions(outputID, errID), token.DEFINE, call))
	e.add(evaluate(invoke(e.expression("b.Reset"))))
	e.add(giveBack(outputID, errID))
	e.end()
}

// builderArenaNames lists the builder members that one arena stem declares.
//
// Takes stem (string) which is the arena's method stem.
//
// Returns [builderMembersPerArena]string which holds the New and Make accessor names and
// the arena field name.
//
//rocq:requires len(stem) < rocq.pow2(30) claim=P-CODEGEN-NAMES
//rocq:nopanic claim=P-CODEGEN-NAMES
func builderArenaNames(stem string) [builderMembersPerArena]string {
	return [builderMembersPerArena]string{"New" + stem, "Make" + pluralName(stem), "arena" + stem}
}

// pluralName appends an English plural ending to a method stem.
//
// Takes name (string) which gives the singular stem.
//
// Returns string which gives the plural used by a Make accessor.
func pluralName(name string) string {
	switch {
	case strings.HasSuffix(name, "s"), strings.HasSuffix(name, "x"), strings.HasSuffix(name, "z"),
		strings.HasSuffix(name, "ch"), strings.HasSuffix(name, "sh"):
		return name + "es"
	case strings.HasSuffix(name, "y") && len(name) > 1 && !endsWithVowel(name[:len(name)-1]):
		return name[:len(name)-1] + "ies"
	default:
		return name + "s"
	}
}

// endsWithVowel reports whether the last rune of name is an English vowel.
//
// Takes name (string) which gives the word to check.
//
// Returns bool which is true when name ends in a, e, i, o or u in either case.
func endsWithVowel(name string) bool {
	last, _ := utf8.DecodeLastRuneInString(name)
	return strings.ContainsRune("aeiouAEIOU", last)
}
