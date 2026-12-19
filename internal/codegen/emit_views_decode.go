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
	"strings"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

const (
	// symbolFill names the method that decodes one record into a destination.
	symbolFill = "pwkFill"

	// symbolFillMapValues names the method that fills maps of records stored by value after
	// decoding all record tables.
	symbolFillMapValues = "pwkFillMapValues"

	// symbolDecodeInto names the generated reusable decode method on the root view.
	symbolDecodeInto = "DecodeInto"

	// symbolDecodeContext names the generated decode context type before scoping.
	symbolDecodeContext = "DecodeContext"

	// symbolRecordLookup prefixes the record name in the decode context method that returns
	// a decoded record by index.
	symbolRecordLookup = "record_"

	// symbolDetachedLookup prefixes lookups that decode a record outside the arenas.
	symbolDetachedLookup = "detached_"

	// symbolDetachedFill prefixes methods that fill a cyclic record with bounded recursion.
	symbolDetachedFill = "fill_"

	// symbolDetachedMapFill prefixes methods that fill a cyclic map value with bounded
	// recursion.
	symbolDetachedMapFill = "fillMap_"

	// symbolPendingMapFill prefixes the queued fill type for map entries stored by value.
	symbolPendingMapFill = "PendingMapFill_"

	// symbolDrain names the decode context method that runs the queued fills.
	symbolDrain = "drain"

	// detachedDecodeDepth caps recursion before detached decoding queues fills.
	detachedDecodeDepth = 64
)

// decodeArena describes one backing array that section-major decoding fills.
type decodeArena struct {
	// section identifies the arena's record table or vector. Optional values have no
	// section.
	section *schema.ResolvedSection

	// owner identifies the record whose section sizes an optional-value arena.
	owner *schema.RecordDeclaration

	// name names the field in the decode context and the decoder.
	name string

	// elementType names the Go element type of the arena.
	elementType string
}

// decodeArenas lists the record and vector arenas in slot order, followed by optional
// inline values.
//
// Only reachable sections need arenas. Direct roots and synthetic map entries have none.
// Each optional arena uses its owner's record index to avoid per-value allocation.
//
// Returns []decodeArena which lists the record, vector and optional-value arenas.
func (e *emitter) decodeArenas() []decodeArena {
	var arenas []decodeArena
	for _, index := range e.scopedSections() {
		section := &e.schema.Sections[index]
		if arena, ok := e.sectionArena(section); ok {
			arenas = append(arenas, arena)
		}
	}
	return e.appendOptionalArenas(arenas)
}

// sectionArena describes the arena of one record table or fixed vector.
//
// Takes section (*schema.ResolvedSection) which identifies the section.
//
// Returns decodeArena which describes the arena.
// Returns bool which reports whether the section needs an arena.
func (e *emitter) sectionArena(section *schema.ResolvedSection) (decodeArena, bool) {
	switch section.Kind {
	case wire.SectionKindRecordTable:
		if section.RecordIndex < 0 || section.RecordIndex >= len(e.schema.Records) {
			return decodeArena{}, false
		}
		record := &e.schema.Records[section.RecordIndex]
		if record.Synthetic || isDirectRoot(record) {
			return decodeArena{}, false
		}
		return decodeArena{section: section, owner: record, name: arenaFieldName(section), elementType: e.typeReference(record.Name)}, true
	case wire.SectionKindFixedVector:
		if section.ElementType == nil {
			return decodeArena{}, false
		}
		elementType, _, _, _ := e.dtoSliceElementType(section.ElementType)
		return decodeArena{section: section, owner: nil, name: arenaFieldName(section), elementType: elementType}, true
	}
	return decodeArena{}, false
}

// appendOptionalArenas adds the optional-value arenas of every indexed record in scope.
//
// Takes arenas ([]decodeArena) which holds the section arenas found so far.
//
// Returns []decodeArena which holds arenas followed by the optional-value arenas.
func (e *emitter) appendOptionalArenas(arenas []decodeArena) []decodeArena {
	for _, index := range e.scopedRecords() {
		record := &e.schema.Records[index]
		if record.Synthetic || isDirectRoot(record) {
			continue
		}
		for fieldIndex := range record.Fields {
			field := &record.Fields[fieldIndex]
			if elementType, ok := e.optionalArenaElementType(field); ok {
				arenas = append(arenas, decodeArena{section: nil, owner: record, name: optionalArenaFieldName(record, field), elementType: elementType})
			}
		}
	}
	return arenas
}

// optionalArenaElementType selects the element type of an optional inline value arena.
//
// Only live presence-bit fields whose decoded type is a pointer to a scalar, array, enum,
// struct or nullable string qualify.
//
// Takes field (*schema.FieldDeclaration) which declares the field.
//
// Returns string which names the pointed-to Go type.
// Returns bool which reports whether the field decodes through an arena.
func (e *emitter) optionalArenaElementType(field *schema.FieldDeclaration) (string, bool) {
	if field.Deprecated || !field.Layout.HasBitmask {
		return "", false
	}
	switch field.Type.Kind {
	case schema.TypeScalar, schema.TypeArray, schema.TypeString, schema.TypeValue:
	case schema.TypeNamed:
		_, isEnum := e.isEnum(field.Type.Name)
		_, isStruct := e.isStruct(field.Type.Name)
		if !isEnum && !isStruct {
			return "", false
		}
	case schema.TypeBytes, schema.TypeSlice, schema.TypeMap:
		return "", false
	}
	typeName, _, _, _ := e.dtoTypeForExpression(&field.Type, field.Nullable)
	elementType, isPointer := strings.CutPrefix(typeName, pointerPrefix)
	return elementType, isPointer
}

// pointerDecodedRecords lists the records that need a pointer lookup.
//
// DAG and shared records retain their identity. Direct references include union payloads
// and the value fields of synthetic map entries.
//
// Returns []*schema.RecordDeclaration which lists the records in declaration order.
func (e *emitter) pointerDecodedRecords() []*schema.RecordDeclaration {
	referenced := e.singlyReferencedNames()
	var output []*schema.RecordDeclaration
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if record.Synthetic || isDirectRoot(record) {
			continue
		}
		if referenced[record.Name] || record.Graph == schema.GraphDAG || record.Graph == schema.GraphShared {
			output = append(output, record)
		}
	}
	return output
}

// singlyReferencedNames collects types named by live fields, including map values, and
// record payloads of unions.
//
// Returns map[string]bool which holds the referenced type names.
func (e *emitter) singlyReferencedNames() map[string]bool {
	referenced := make(map[string]bool)
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		for fieldIndex := range record.Fields {
			field := &record.Fields[fieldIndex]
			if !field.Deprecated && field.Type.Kind == schema.TypeNamed {
				referenced[field.Type.Name] = true
			}
		}
	}
	for index := range e.schema.Unions {
		for variantIndex := range e.schema.Unions[index].Variants {
			variant := &e.schema.Unions[index].Variants[variantIndex]
			if variant.PayloadKind == schema.UnionPayloadRecord && variant.Payload != nil {
				referenced[variant.Payload.Name] = true
			}
		}
	}
	return referenced
}

// byValueMapFields lists map fields that store records by value.
//
// Decoding copies these entries after filling the record tables so each copy includes
// fields from later tables.
//
// Takes record (*schema.RecordDeclaration) which declares the fields.
//
// Returns []*schema.FieldDeclaration which lists the fields in declaration order.
func (e *emitter) byValueMapFields(record *schema.RecordDeclaration) []*schema.FieldDeclaration {
	var output []*schema.FieldDeclaration
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated || field.Type.Kind != schema.TypeMap || field.Type.Value == nil {
			continue
		}
		if _, ok := e.byValueMapRecord(field.Type.Value); ok {
			output = append(output, field)
		}
	}
	return output
}

// byValueMapRecord reports whether a map value is a record stored by value.
//
// Takes value (*schema.TypeExpression) which describes the map value.
//
// Returns *schema.RecordDeclaration which identifies the record or is nil.
// Returns bool which reports whether the value is a by-value record.
func (e *emitter) byValueMapRecord(value *schema.TypeExpression) (*schema.RecordDeclaration, bool) {
	if value.Kind != schema.TypeNamed || value.Optional {
		return nil, false
	}
	target, ok := e.isRecord(value.Name)
	if !ok || target.Graph == schema.GraphDAG || target.Graph == schema.GraphShared {
		return nil, false
	}
	return target, true
}

// emitDecodeTypes generates a decoder per root and a shared decode context when needed.
//
// Each decoder owns arenas only for reachable sections. Child views decode on demand
// without these arenas.
func (e *emitter) emitDecodeTypes() {
	decodeContext := e.internalSymbol(symbolDecodeContext)
	if e.needsDecodeContext() {
		e.emitDecodeContextType(decodeContext)
	}
	if e.hasLeafStringHelper() {
		e.emitLeafStringDecodeHelpers()
	}
	if !e.multiRoot() {
		e.emitDecoderType(decodeContext, e.decodeArenas())
		return
	}
	e.forEachRoot(func() {
		e.emitDecoderType(decodeContext, e.decodeArenas())
	})
}

// emitDecodeContextType declares the shared decode context and its record helpers.
//
// Takes decodeContext (string) which names the generated type.
func (e *emitter) emitDecodeContextType(decodeContext string) {
	arenas := e.decodeArenas()
	e.beginType(decodeContext, structOf(nil), false)
	if e.hasString {
		e.member(parameter(stringID, symbolStringArena))
	}
	if e.hasBlob {
		e.member(parameter(byteSliceType(), "blobArena"))
	}
	for _, arena := range arenas {
		e.member(parameter(arrayOf(nil, e.expression(arena.elementType)), arena.name))
	}
	if e.scope.surface.childDecode() {
		for _, record := range e.memoRecords {
			e.member(parameter(mapOf(uint32ID, pointerTo(identifier(e.typeReference(record.Name)))), memoFieldName(record)))
		}
		deferred := e.deferredFillRecords()
		e.emitDeferredFillContextFields(deferred)
		e.member(parameter(boolID, "arenas"))
		e.end()

		for _, record := range e.pointerDecodedRecords() {
			e.emitDecodeRecordPointerMethod(decodeContext, record)
		}
		e.emitDeferredFillMethods(decodeContext, deferred)
		if e.hasString {
			e.emitDetachedStringCharge(decodeContext)
		}
		return
	}
	e.end()

	for _, record := range e.pointerDecodedRecords() {
		e.emitDecodeRecordPointerMethod(decodeContext, record)
	}
}

// emitDetachedStringCharge limits how many string bytes a child Decode copies.
//
// Repeated references can name the same string. Once individual copies would exceed the
// slab's data size, the decoder copies the slab data for subsequent reads. Including the
// string that crosses the limit, a decode copies at most three times the data size.
//
// Takes decodeContext (string) which names the generated decode context type.
func (e *emitter) emitDetachedStringCharge(decodeContext string) {
	receiver := parameters(parameter(pointerTo(identifier(decodeContext)), decodeContextReceiverID.Name))
	arguments := parameters(parameter(pointerTo(identifier(e.documentType())), documentID.Name), parameterReference())
	arena := selector(decodeContextReceiverID, symbolStringArena)
	charged := selector(decodeContextReceiverID, symbolDetachedStringBytes)

	e.rocqInlineWithCallers(symbolChargeString)
	e.beginFunction(symbolChargeString, receiver, signature(arguments, parameters(parameter(uint32ID))))
	e.add(ifStatement(
		nil,
		binaryExpression(binaryExpression(arena, token.EQL, quoted("")), token.LAND, unary(token.NOT, selector(decodeContextReceiverID, "arenas"))),
		blockOf(evaluate(invoke(selector(decodeContextReceiverID, symbolDetachString), documentID, referenceID))),
		nil,
	))
	e.add(giveBack(referenceID))
	e.end()

	lengthID := identifier("length")
	e.directive(noInlineDirective)
	e.beginFunction(symbolDetachString, receiver, signature(arguments, nil))
	e.add(set(lengthID, token.DEFINE, asUint64(lengthOf(invoke(selector(documentID, symbolStringBytes), referenceID)))))
	e.begin(ifStatement(nil, binaryExpression(binaryExpression(charged, token.ADD, lengthID), token.LEQ, asUint64(lengthOf(selector(documentID, symbolStringData)))), blockOf(), nil))
	e.add(set(charged, token.ADD_ASSIGN, lengthID))
	e.add(giveBack())
	e.end()
	e.add(set(arena, token.ASSIGN, invoke(stringID, selector(documentID, symbolStringData))))
	e.end()
}

// emitDeferredFillContextFields adds queues for deferred record fills, the detached
// string copy budget and a depth counter, in an order that needs no padding.
//
// Takes deferred ([]*schema.RecordDeclaration) which lists cyclic records or is empty
// when no queues are needed.
func (e *emitter) emitDeferredFillContextFields(deferred []*schema.RecordDeclaration) {
	mapValues := e.byValueMapValueRecords()
	for _, record := range deferred {
		e.member(parameter(arrayOf(nil, indexed(selector(wireID, "PendingFill"), identifier(e.typeReference(record.Name)))), pendingFieldName(record)))
		if mapValues[record.Name] {
			e.member(parameter(arrayOf(nil, identifier(e.internalSymbol(symbolPendingMapFill+record.Name))), pendingMapFieldName(record)))
		}
	}
	if e.hasString {
		e.member(parameter(uint64ID, symbolDetachedStringBytes))
	}
	if len(deferred) > 0 {
		e.member(parameter(uint32ID, depthID.Name))
	}
}

// needsDecodeContext checks whether decoding requires a shared context type.
//
// Returns bool which reports whether any root, child record or union view needs the
// context.
func (e *emitter) needsDecodeContext() bool {
	if e.multiRoot() {
		return e.needsDocumentView()
	}
	if !e.fixedLeafView() {
		return true
	}
	for index := range e.schema.Unions {
		if e.unionFitsSlabs(&e.schema.Unions[index]) {
			return true
		}
	}
	return false
}

// emitDecodeRecordPointerMethod generates a lookup by record index.
//
// Root decoding returns a pointer into the record arena. Detached decoding allocates only
// reachable records and reuses the same pointer for repeated references to a DAG or
// shared node.
//
// Takes decodeContext (string) which names the generated context type.
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
func (e *emitter) emitDecodeRecordPointerMethod(decodeContext string, record *schema.RecordDeclaration) {
	section := &e.schema.Sections[record.Slot]
	scopedRecord := e.typeReference(record.Name)
	arena := selector(decodeContextReceiverID, arenaFieldName(section))
	receiver := parameters(parameter(pointerTo(identifier(decodeContext)), decodeContextReceiverID.Name))
	if !e.scope.surface.childDecode() {
		arguments := parameters(parameter(pointerTo(identifier(e.documentType())), "_"), parameterIndex())
		e.rocqInlineWithCallers(symbolRecordLookup + record.Name)
		e.beginFunction(symbolRecordLookup+record.Name, receiver, signature(arguments, parameters(parameter(pointerTo(identifier(scopedRecord))))))
		e.add(giveBack(unary(token.AND, indexed(arena, indexID))))
		e.end()
		return
	}
	arguments := parameters(parameter(pointerTo(identifier(e.documentType())), documentID.Name), parameterIndex())
	detached := symbolDetachedLookup + record.Name
	e.rocqInlineWithCallers(symbolRecordLookup + record.Name)
	e.beginFunction(symbolRecordLookup+record.Name, receiver, signature(arguments, parameters(parameter(pointerTo(identifier(scopedRecord))))))
	e.add(returnIf(selector(decodeContextReceiverID, "arenas"), unary(token.AND, indexed(arena, indexID))))
	e.add(giveBack(invoke(selector(decodeContextReceiverID, detached), documentID, indexID)))
	e.end()

	e.directive(noInlineDirective)
	e.beginFunction(detached, receiver, signature(arguments, parameters(parameter(pointerTo(identifier(scopedRecord))))))
	if record.Graph == schema.GraphDAG || record.Graph == schema.GraphShared {
		memo := selector(decodeContextReceiverID, memoFieldName(record))
		e.add(ifStatement(multiSet(expressions(outputID, okID), token.DEFINE, indexed(memo, indexID)), okID, blockOf(giveBack(outputID)), nil))
		e.add(ifStatement(nil, binaryExpression(memo, token.EQL, nilID), blockOf(set(memo, token.ASSIGN, invoke(makeID, mapOf(uint32ID, pointerTo(identifier(scopedRecord)))))), nil))
		e.add(set(outputID, token.DEFINE, invoke(newID, identifier(scopedRecord))))
		e.add(set(indexed(memo, indexID), token.ASSIGN, outputID))
	} else {
		e.add(set(outputID, token.DEFINE, invoke(newID, identifier(scopedRecord))))
	}
	e.emitDetachedFill(record, invoke(selector(documentID, symbolRecordGetter+record.Name), indexID), decodeContextReceiverID, outputID)
	e.add(giveBack(outputID))
	e.end()
}

// deferredFillRecords lists records in cycles that need a recursion limit during detached
// decoding.
//
// Returns []*schema.RecordDeclaration which lists the records in declaration order.
func (e *emitter) deferredFillRecords() []*schema.RecordDeclaration {
	var output []*schema.RecordDeclaration
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if record.InCyclicSCC && !record.Synthetic {
			output = append(output, record)
		}
	}
	return output
}

// emitUnionDecodeMethod generates a decoder for the active union variant.
//
// Takes declaration (*schema.UnionDeclaration) which defines the union variants.
// Takes viewName (string) which names the generated view type.
func (e *emitter) emitUnionDecodeMethod(declaration *schema.UnionDeclaration, viewName string) {
	if !e.scope.surface.decode() {
		return
	}
	unionName := e.scopedType(declaration.Name)
	decodeContext := e.internalSymbol(symbolDecodeContext)
	if e.scope.surface.childDecode() {
		e.beginFunction(symbolDecode, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(identifier(unionName)))))
		e.add(local(token.VAR, decodeContextID.Name, identifier(decodeContext)))
		if e.hasDeferredFills {
			e.add(set(outputID, token.DEFINE, invoke(viewDecode, unary(token.AND, decodeContextID))))
			e.emitDetachedDecodeFinish(viewDocument)
			e.add(giveBack(outputID))
		} else {
			e.add(giveBack(invoke(viewDecode, unary(token.AND, decodeContextID))))
		}
		e.end()
	}

	e.beginFunction(
		symbolPeriwinkleDecode, parameters(parameter(identifier(viewName), viewReceiverID.Name)),
		signature(parameters(parameter(pointerTo(identifier(decodeContext)), decodeContextID.Name)), parameters(parameter(identifier(unionName)))),
	)
	e.begin(switchOn(nil, viewTag))
	for index := range declaration.Variants {
		variant := &declaration.Variants[index]
		e.cases(identifier(unionTagConstant(unionName, variant.Name)))
		e.emitUnionVariantDecodeCase(variant, unionVariantStruct(unionName, variant.Name))
	}
	e.cases()
	e.add(giveBack(nilID))
	e.end()
	e.end()
}

// emitUnionVariantDecodeCase generates the return statement for one union variant.
//
// Takes variant (*schema.UnionVariant) which describes the variant and its payload.
// Takes wrapName (string) which names the Go type representing the active variant.
func (e *emitter) emitUnionVariantDecodeCase(variant *schema.UnionVariant, wrapName string) {
	switch variant.PayloadKind {
	case schema.UnionPayloadUnit:
		e.add(giveBack(composite(identifier(wrapName))))
	case schema.UnionPayloadScalar, schema.UnionPayloadEnum:
		e.add(multiSet(expressions(valueID, blankID), token.DEFINE, invoke(selector(viewReceiverID, symbolUnionAccessor+variant.Name))))
		e.add(giveBack(composite(identifier(wrapName), keyed(valueFieldName, valueID))))
	case schema.UnionPayloadString:
		e.add(multiSet(expressions(referenceID, blankID), token.DEFINE, invoke(selector(viewReceiverID, symbolUnionAccessor+variant.Name+"Reference"))))
		e.add(giveBack(composite(identifier(wrapName), keyed(valueFieldName, e.decodeStringCall(viewDocument, referenceID)))))
	case schema.UnionPayloadBytes:
		e.add(multiSet(expressions(referenceID, blankID), token.DEFINE, invoke(selector(viewReceiverID, symbolUnionAccessor+variant.Name+"Reference"))))
		e.add(giveBack(composite(identifier(wrapName), keyed(valueFieldName, decodeBlobCall(viewDocument, contextBlobArena, referenceID)))))
	case schema.UnionPayloadRecord:
		e.add(giveBack(composite(identifier(wrapName),
			keyed(valueFieldName, invoke(selector(decodeContextID, symbolRecordLookup+variant.Payload.Name), viewDocument, binaryExpression(viewPayload, token.SUB, integer(1)))))))
	case schema.UnionPayloadValue:
		e.add(multiSet(expressions(valueID, blankID), token.DEFINE, invoke(selector(viewReceiverID, symbolUnionAccessor+variant.Name))))
		e.add(giveBack(composite(identifier(wrapName), keyed(valueFieldName, invoke(selector(valueID, symbolDecode))))))
	}
}

// emitRecordDecodeMethod generates record decoders and their shared fill methods.
//
// Roots also get DecodeInto. A child view decodes only the records and data it can reach.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes viewName (string) which names the generated view type.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitRecordDecodeMethod(record *schema.RecordDeclaration, viewName string, isRoot bool) {
	if !e.scope.surface.decode() {
		return
	}
	recordName := e.typeReference(record.Name)
	if isRoot && e.fixedLeafView() {
		receiver := viewReceiver(viewName, false)
		e.emitFixedLeafRootDecode(record, receiver, recordName)
		e.emitFixedLeafRootDecodeInto(record, receiver, recordName)
		return
	}
	receiver := viewReceiver(viewName, false)
	var document ast.Expr = viewDocument
	fillReceiver, fillDocument := receiver, document
	if isRoot && record.InCyclicSCC {
		document = parenthesised(unary(token.AND, viewReceiverID))
		fillReceiver, fillDocument = viewReceiver(viewName, true), viewReceiverID
	} else if isRoot {
		receiver = viewReceiver(viewName, true)
		document = e.rootDocumentExpression()
		fillReceiver, fillDocument = receiver, document
	}
	decodeContext := e.internalSymbol(symbolDecodeContext)

	if isRoot {
		e.emitRootDecode(record, receiver, recordName)
		e.emitRootDecodeInto(record, receiver, recordName, document)
	} else if e.scope.surface.childDecode() {
		e.beginFunction(symbolDecode, receiver, signature(nil, parameters(parameter(identifier(recordName)))))
		e.add(local(token.VAR, outputID.Name, identifier(recordName)))
		e.add(local(token.VAR, decodeContextID.Name, identifier(decodeContext)))
		e.add(evaluate(invoke(selector(viewReceiverID, symbolFill), unary(token.AND, outputID), unary(token.AND, decodeContextID))))
		e.emitDetachedDecodeFinish(document)
		e.add(giveBack(outputID))
		e.end()
	}

	owner := record
	if isDirectRoot(record) {
		owner = nil
	}
	e.beginFunction(symbolFill, fillReceiver, signature(
		parameters(parameter(pointerTo(identifier(recordName)), outputID.Name), parameter(pointerTo(identifier(decodeContext)), decodeContextID.Name)), nil,
	))
	e.emitRecordDecodeEpochs(record, fillDocument, isRoot, owner)
	e.end()

	if fields := e.byValueMapFields(record); len(fields) > 0 {
		e.beginFunction(symbolFillMapValues, fillReceiver, signature(
			parameters(parameter(pointerTo(identifier(recordName)), outputID.Name), parameter(pointerTo(identifier(decodeContext)), decodeContextID.Name)), nil,
		))
		for _, field := range fields {
			e.emitFillMapValuesStatement(field, fillDocument)
		}
		e.end()
	}
}

// emitRootDecode generates Decode with a fresh decoder that copies strings so the result
// owns its storage.
//
// A nonzero index in a recursive root identifies a child view and uses detached decoding.
//
// Takes record (*schema.RecordDeclaration) which describes the root record.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes recordName (string) which names the root DTO type.
func (e *emitter) emitRootDecode(record *schema.RecordDeclaration, receiver []*ast.Field, recordName string) {
	e.beginFunction(symbolDecode, receiver, signature(nil, parameters(parameter(identifier(recordName)))))
	e.add(local(token.VAR, outputID.Name, identifier(recordName)))
	if record.InCyclicSCC && e.scope.surface.childDecode() {
		e.begin(when(binaryExpression(selector(viewReceiverID, indexID.Name), token.NEQ, integer(0))))
		e.add(local(token.VAR, decodeContextID.Name, identifier(e.internalSymbol(symbolDecodeContext))))
		e.add(evaluate(invoke(selector(viewReceiverID, symbolFill), unary(token.AND, outputID), unary(token.AND, decodeContextID))))
		e.emitDetachedDecodeFinish(unary(token.AND, viewReceiverID))
		e.add(giveBack(outputID))
		e.end()
	}
	e.add(local(token.VAR, decoderID.Name, identifier(e.rootName+symbolDecoderSuffix)))
	e.add(evaluate(invoke(selector(viewReceiverID, symbolDecodeInto), unary(token.AND, outputID), unary(token.AND, decoderID))))
	e.add(giveBack(outputID))
	e.end()
}

// emitRootDecodeInto generates a decoder that fills section arenas without recursion.
//
// DecodeInto overwrites the destination and reuses direct root maps. References point
// into arenas. Slices have no spare capacity, so appending cannot overwrite a
// neighbouring slice. The next DecodeInto or Reset on the same decoder can overwrite the
// result.
//
// Takes record (*schema.RecordDeclaration) which describes the root record.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes recordName (string) which names the root DTO type.
// Takes document (ast.Expr) which selects the root view.
func (e *emitter) emitRootDecodeInto(record *schema.RecordDeclaration, receiver []*ast.Field, recordName string, document ast.Expr) {
	decoderName := e.rootName + symbolDecoderSuffix
	e.beginFunction(symbolDecodeInto, receiver, signature(
		parameters(parameter(pointerTo(identifier(recordName)), "destination"), parameter(pointerTo(identifier(decoderName)), decoderID.Name)), nil,
	))
	e.add(set(decodeContextID, token.DEFINE, unary(token.AND, selector(decoderID, "context"))))
	if e.scope.surface.childDecode() {
		e.add(set(contextArenas, token.ASSIGN, trueID))
	}
	e.emitDecodeIntoSlabs(document, decoderID)
	arenas := e.decodeArenas()
	e.emitDecodeArenaStorage(arenas, document)
	recordArenas := recordTableArenas(arenas)
	splitTables := e.emitRootDecodeTableLoops(document, recordArenas)
	if isDirectRoot(record) {
		e.emitDecodeIntoDirectRoot(record, recordName)
	}
	for _, arena := range recordArenas {
		if len(e.byValueMapFields(arena.owner)) == 0 {
			continue
		}
		e.emitDecodeIntoTableLoop(arena, document, symbolFillMapValues, !splitTables)
	}
	if isDirectRoot(record) {
		if len(e.byValueMapFields(record)) > 0 {
			e.add(evaluate(invoke(selector(viewReceiverID, symbolFillMapValues), destinationID, decodeContextID)))
		}
	} else {
		arena := selector(decodeContextID, arenaFieldName(&e.schema.Sections[record.Slot]))
		e.add(set(pointerTo(destinationID), token.ASSIGN, indexed(arena, selector(viewReceiverID, indexID.Name))))
	}
	e.end()
	if splitTables {
		e.emitDecodeTableHelpers(receiver, document, recordArenas)
	}
}

// emitDecodeIntoTableLoop fills a table using its arena as the loop bound.
//
// A cyclic root view holds the whole document. Moving one cursor through the table avoids
// copying the document for each record.
//
// Takes arena (decodeArena) which identifies the table and its storage.
// Takes document (ast.Expr) which selects the root view.
// Takes method (string) which names the fill method.
// Takes reuseCursor (bool) which reports whether a previous loop declared the cursor.
func (e *emitter) emitDecodeIntoTableLoop(arena decodeArena, document ast.Expr, method string, reuseCursor bool) {
	if method == symbolFill && e.isSimpleLeafChildRecord(arena.owner) {
		e.emitHoistedLeafTableLoop(arena, document)
		return
	}
	header := loop(
		multiSet(expressions(indexID, tableID), token.DEFINE, integer(0), selector(decodeContextID, arena.name)),
		binaryExpression(indexID, token.LSS, lengthOf(tableID)),
		increment(indexID, token.INC),
		blockOf(),
	)
	entry := unary(token.AND, indexed(tableID, indexID))
	if isCyclicRoot(arena.owner) {
		if !reuseCursor {
			e.add(set(cursorID, token.DEFINE, viewReceiverID))
		}
		e.begin(header)
		e.add(evaluate(invoke(selector(cursorID, symbolRecordSeek+arena.owner.Name), asUint32(indexID))))
		e.add(evaluate(invoke(selector(cursorID, method), entry, decodeContextID)))
		e.end()
		return
	}
	e.begin(header)
	view := invoke(selector(document, symbolRecordGetter+arena.owner.Name), asUint32(indexID))
	e.add(evaluate(invoke(selector(view, method), entry, decodeContextID)))
	e.end()
}

// emitDecodeIntoDirectRoot resets and fills the destination, reusing maps only for
// non-empty fields so empty maps still decode to nil.
//
// Takes record (*schema.RecordDeclaration) which describes the root record.
// Takes recordName (string) which names the root DTO type.
func (e *emitter) emitDecodeIntoDirectRoot(record *schema.RecordDeclaration, recordName string) {
	var maps []*schema.FieldDeclaration
	for index := range record.Fields {
		field := &record.Fields[index]
		if !field.Deprecated && field.Type.Kind == schema.TypeMap {
			maps = append(maps, field)
		}
	}
	for _, field := range maps {
		e.add(set(identifier("reused"+goName(field.Name)), token.DEFINE, selector(destinationID, goName(field.Name))))
	}
	if !recordOverwritesAllFields(record) {
		e.add(set(pointerTo(destinationID), token.ASSIGN, composite(identifier(recordName))))
	}
	for _, field := range maps {
		name := goName(field.Name)
		reused := identifier("reused" + name)
		e.begin(when(binaryExpression(
			binaryExpression(reused, token.NEQ, nilID), token.LAND,
			binaryExpression(lengthCall(name), token.GTR, integer(0)),
		)))
		e.add(evaluate(invoke(identifier("clear"), reused)))
		e.add(set(selector(destinationID, name), token.ASSIGN, reused))
		e.end()
	}
	e.add(evaluate(invoke(selector(viewReceiverID, symbolFill), destinationID, decodeContextID)))
}

// emitFillMapValuesStatement copies the by-value records of one map into the map made by
// pwkFill.
//
// Takes field (*schema.FieldDeclaration) which declares the map.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitFillMapValuesStatement(field *schema.FieldDeclaration, document ast.Expr) {
	name := goName(field.Name)
	target, ok := e.byValueMapRecord(field.Type.Value)
	if !ok {
		return
	}
	arena := selector(decodeContextID, arenaFieldName(&e.schema.Sections[target.Slot]))
	e.begin(ifStatement(set(countID, token.DEFINE, lengthCall(name)), binaryExpression(countID, token.GTR, integer(0)), blockOf(), nil))
	e.add(set(targetMapID, token.DEFINE, selector(outputID, name)))
	e.begin(rangeLoop(indexID, nil, countID, blockOf()))
	e.add(set(
		indexed(targetMapID, e.decodeStringCall(document, invoke(selector(viewReceiverID, name+"KeyReferenceAt"), indexID))),
		token.ASSIGN,
		indexed(arena, invoke(selector(invoke(selector(viewReceiverID, name+symbolValueAt), indexID), symbolRecordIndex))),
	))
	e.end()
	e.end()
}

// emitRecordDecodeEpochs generates field reads in declaration order within each epoch.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes document (ast.Expr) which selects the verified document.
// Takes isRoot (bool) which selects the root view layout.
// Takes owner (*schema.RecordDeclaration) which supplies the optional-value arenas or is
// nil when the view has no record index.
func (e *emitter) emitRecordDecodeEpochs(record *schema.RecordDeclaration, document ast.Expr, isRoot bool, owner *schema.RecordDeclaration) {
	for index := range record.Fields {
		field := &record.Fields[index]
		if !field.Deprecated && field.Since == 0 {
			e.emitDecodeRecordFieldStatement(field, document, owner)
		}
	}
	if len(record.Epochs) <= 1 {
		return
	}
	strideExpression := e.recordDecodeStrideExpression(record, isRoot)
	byEpoch, ok := e.groupLaterEpochFields(record)
	if !ok {
		return
	}
	for epochIndex, fields := range byEpoch {
		if len(fields) != 0 {
			e.emitOneDecodeEpoch(fields, e.strideConstant(record.Name, record.Epochs[epochIndex].Epoch), strideExpression, document, owner)
		}
	}
}

// recordDecodeStrideExpression selects the stride used to check for later fields.
//
// Takes record (*schema.RecordDeclaration) which identifies the record table.
// Takes isRoot (bool) which selects the root view layout.
//
// Returns ast.Expr which reads the stride from the record length, directory or child
// view.
func (e *emitter) recordDecodeStrideExpression(record *schema.RecordDeclaration, isRoot bool) ast.Expr {
	if isRoot && e.fixedLeafView() {
		return asUint32(lengthOf(viewRaw))
	}
	if isRoot {
		rootSection := &e.schema.Sections[record.Slot]
		return selector(indexed(e.rootDocSelect(viewReceiverID, sectionsID.Name), identifier(e.slotConstant(rootSection))), metaStride)
	}
	return selector(viewReceiverID, strideID.Name)
}

// groupLaterEpochFields groups live fields by the epoch that introduced them, skipping
// epoch zero.
//
// Takes record (*schema.RecordDeclaration) which supplies the fields and epochs.
//
// Returns [][]*schema.FieldDeclaration which lists fields by epoch or is nil on failure.
// Returns bool which is false if a field names an invalid epoch and generation fails.
func (e *emitter) groupLaterEpochFields(record *schema.RecordDeclaration) ([][]*schema.FieldDeclaration, bool) {
	byEpoch := make([][]*schema.FieldDeclaration, len(record.Epochs))
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated || field.Since == 0 {
			continue
		}
		if uint64(field.Since) >= uint64(len(byEpoch)) {
			e.fail("invalid field epoch for " + field.Name)
			return nil, false
		}
		byEpoch[field.Since] = append(byEpoch[field.Since], field)
	}
	return byEpoch, true
}

// emitOneDecodeEpoch guards a group of fields by stride and supplies defaults for older
// records.
//
// Takes epochFields ([]*schema.FieldDeclaration) which lists live fields introduced in
// this epoch.
// Takes requiredStride (string) which names the minimum stride for the epoch.
// Takes strideExpression (ast.Expr) which reads the record stride from the view.
// Takes document (ast.Expr) which selects the verified document.
// Takes owner (*schema.RecordDeclaration) which supplies the optional-value arenas or is
// nil when the view has no record index.
func (e *emitter) emitOneDecodeEpoch(
	epochFields []*schema.FieldDeclaration,
	requiredStride string, strideExpression, document ast.Expr,
	owner *schema.RecordDeclaration,
) {
	var defaultFields []*schema.FieldDeclaration
	e.begin(when(binaryExpression(strideExpression, token.GEQ, identifier(requiredStride))))
	for _, field := range epochFields {
		e.emitDecodeRecordFieldStatement(field, document, owner)
		if !field.Layout.HasBitmask && !field.Type.Optional && field.Default.Kind != schema.DefaultNone {
			defaultFields = append(defaultFields, field)
		}
	}
	if len(defaultFields) > 0 {
		e.otherwise(nil)
		for _, field := range defaultFields {
			e.add(set(selector(outputID, goName(field.Name)), token.ASSIGN, e.defaultValueExpression(field)))
		}
	}
	e.end()
}

// emitDecodeRecordFieldStatement generates the assignment for one decoded field.
//
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes document (ast.Expr) which selects the verified document.
// Takes owner (*schema.RecordDeclaration) which supplies the optional-value arenas or is
// nil when the view has no record index.
func (e *emitter) emitDecodeRecordFieldStatement(field *schema.FieldDeclaration, document ast.Expr, owner *schema.RecordDeclaration) {
	name := goName(field.Name)
	switch field.Type.Kind {
	case schema.TypeScalar, schema.TypeArray:
		if field.Layout.HasBitmask {
			e.begin(ifStatement(multiSet(expressions(valueID, okID), token.DEFINE, invoke(selector(viewReceiverID, name))), okID, blockOf(), nil))
			e.emitDecodeOptionalAssignment(owner, field, valueID)
			e.end()
		} else {
			e.add(set(selector(outputID, name), token.ASSIGN, invoke(selector(viewReceiverID, name))))
		}
	case schema.TypeString:
		e.emitDecodeStringFieldStatement(field, name, document, owner)
	case schema.TypeBytes:
		e.add(set(selector(outputID, name), token.ASSIGN,
			decodeBlobCall(document, contextBlobArena, invoke(selector(viewReceiverID, name+field.ReferenceMethodSuffix())))))
	case schema.TypeValue:
		if field.Layout.HasBitmask {
			e.begin(ifStatement(multiSet(expressions(valueID, okID), token.DEFINE, invoke(selector(viewReceiverID, name))), okID, blockOf(), nil))
			e.emitDecodeOptionalAssignment(owner, field, invoke(selector(valueID, symbolDecode)))
			e.end()
		} else {
			e.add(set(selector(outputID, name), token.ASSIGN, invoke(selector(invoke(selector(viewReceiverID, name)), symbolDecode))))
		}
	case schema.TypeNamed:
		e.emitDecodeNamedFieldStatement(field, name, document, owner)
	case schema.TypeSlice:
		e.emitDecodeSliceFieldStatement(field, name, document)
	case schema.TypeMap:
		e.emitDecodeMapFieldStatement(field, name, document, owner == nil && isDirectRoot(e.root))
	}
}

// emitDecodeOptionalAssignment stores an optional inline value behind a pointer.
//
// Indexed records use the owner's arena. Detached decodes and records without an index
// allocate each value separately.
//
// Takes owner (*schema.RecordDeclaration) which supplies the arena or is nil.
// Takes field (*schema.FieldDeclaration) which declares the optional value.
// Takes value (ast.Expr) which produces the decoded value.
func (e *emitter) emitDecodeOptionalAssignment(owner *schema.RecordDeclaration, field *schema.FieldDeclaration, value ast.Expr) {
	target := selector(outputID, goName(field.Name))
	if _, ok := e.optionalArenaElementType(field); !ok || owner == nil {
		e.add(set(target, token.ASSIGN, invoke(newID, value)))
		return
	}
	arena := selector(decodeContextID, optionalArenaFieldName(owner, field))
	if !e.scope.surface.childDecode() {
		e.add(set(slotID, token.DEFINE, unary(token.AND, indexed(arena, selector(viewReceiverID, indexID.Name)))))
		e.add(set(pointerTo(slotID), token.ASSIGN, value))
		e.add(set(target, token.ASSIGN, slotID))
		return
	}
	e.begin(when(contextArenas))
	e.add(set(slotID, token.DEFINE, unary(token.AND, indexed(arena, selector(viewReceiverID, indexID.Name)))))
	e.add(set(pointerTo(slotID), token.ASSIGN, value))
	e.add(set(target, token.ASSIGN, slotID))
	e.otherwise(nil)
	e.add(set(target, token.ASSIGN, invoke(newID, value)))
	e.end()
}

// emitDecodeStringFieldStatement generates a string read that preserves optional field
// presence.
//
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes name (string) which supplies the exported field name.
// Takes document (ast.Expr) which selects the verified document.
// Takes owner (*schema.RecordDeclaration) which supplies the optional-value arenas or is
// nil when the view has no record index.
func (e *emitter) emitDecodeStringFieldStatement(field *schema.FieldDeclaration, name string, document ast.Expr, owner *schema.RecordDeclaration) {
	referenceMethod := name + field.ReferenceMethodSuffix()
	value := e.decodeStringCall(document, invoke(selector(viewReceiverID, referenceMethod)))
	if field.Layout.HasBitmask {
		e.begin(ifStatement(nil, invoke(selector(viewReceiverID, symbolPresence+name)), blockOf(), nil))
		e.emitDecodeOptionalAssignment(owner, field, value)
		e.end()
		return
	}
	e.add(set(selector(outputID, name), token.ASSIGN, value))
}

// emitDecodeNamedFieldStatement selects the decoder for a named field.
//
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes name (string) which supplies the exported field name.
// Takes document (ast.Expr) which selects the verified document.
// Takes owner (*schema.RecordDeclaration) which supplies the optional-value arenas or is
// nil when the view has no record index.
func (e *emitter) emitDecodeNamedFieldStatement(field *schema.FieldDeclaration, name string, document ast.Expr, owner *schema.RecordDeclaration) {
	if _, ok := e.isEnum(field.Type.Name); ok {
		if field.Layout.HasBitmask {
			e.begin(ifStatement(multiSet(expressions(valueID, okID), token.DEFINE, invoke(selector(viewReceiverID, name))), okID, blockOf(), nil))
			e.emitDecodeOptionalAssignment(owner, field, valueID)
			e.end()
		} else {
			e.add(set(selector(outputID, name), token.ASSIGN, invoke(selector(viewReceiverID, name))))
		}
		return
	}
	if _, ok := e.isStruct(field.Type.Name); ok {
		if field.Layout.HasBitmask {
			e.begin(ifStatement(multiSet(expressions(valueID, okID), token.DEFINE, invoke(selector(viewReceiverID, name))), okID, blockOf(), nil))
			e.emitDecodeOptionalAssignment(owner, field, invoke(selector(valueID, symbolDecode)))
			e.end()
		} else {
			e.add(set(selector(outputID, name), token.ASSIGN, invoke(selector(invoke(selector(viewReceiverID, name)), symbolDecode))))
		}
		return
	}
	if _, ok := e.isUnion(field.Type.Name); ok {
		e.add(set(selector(outputID, name), token.ASSIGN, invoke(selector(invoke(selector(viewReceiverID, name)), symbolPeriwinkleDecode), decodeContextID)))
		return
	}
	if target, ok := e.isRecord(field.Type.Name); ok {
		e.emitDecodeRecordReferenceStatement(field, target, name, document)
	}
}

// emitDecodeRecordReferenceStatement generates a child lookup through the record's
// pointer decoder.
//
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes target (*schema.RecordDeclaration) which describes the referenced record.
// Takes name (string) which supplies the exported field name.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitDecodeRecordReferenceStatement(field *schema.FieldDeclaration, target *schema.RecordDeclaration, name string, document ast.Expr) {
	lookup := selector(decodeContextID, symbolRecordLookup+target.Name)
	if field.Type.Optional {
		e.begin(ifStatement(multiSet(expressions(childID, okID), token.DEFINE, invoke(selector(viewReceiverID, name))), okID, blockOf(), nil))
		e.add(set(selector(outputID, name), token.ASSIGN, invoke(lookup, document, invoke(selector(childID, symbolRecordIndex)))))
		e.end()
		return
	}
	e.add(set(selector(outputID, name), token.ASSIGN, invoke(lookup, document, invoke(selector(invoke(selector(viewReceiverID, name)), symbolRecordIndex)))))
}

// emitDecodeSliceFieldStatement generates a capped slice of the section arena or
// allocates a new slice for a detached decode.
//
// Records and numeric scalars are filled separately in their arenas. Each owner decodes
// its other vector elements in place.
//
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes name (string) which supplies the exported field name.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitDecodeSliceFieldStatement(field *schema.FieldDeclaration, name string, document ast.Expr) {
	element := field.Type.Element
	section, ok := e.schema.SectionByID(field.TargetSectionID)
	if !ok {
		e.fail("missing slice section for " + field.Name)
		return
	}
	if isBulkScalarVector(section) {
		e.emitDecodeScalarSliceField(field, name, section, document)
		return
	}
	elementDTO, _, _, _ := e.dtoSliceElementType(element)
	arena := selector(decodeContextID, arenaFieldName(section))
	capped := sliceOf(arena, startID, endID, endID)
	e.begin(ifStatement(set(countID, token.DEFINE, lengthCall(name)), binaryExpression(countID, token.GTR, integer(0)), blockOf(), nil))
	if section.Kind == wire.SectionKindRecordTable {
		e.emitDecodeRecordTableSlice(field, name, elementDTO, capped)
		return
	}
	e.emitDecodeVectorSliceHeader(field, name, elementDTO, capped)
	e.begin(rangeLoop(indexID, nil, countID, blockOf()))
	switch element.Kind {
	case schema.TypeScalar, schema.TypeArray:
		e.add(set(indexed(sliceID, indexID), token.ASSIGN, elementCall(name, indexID)))
	case schema.TypeString:
		e.add(set(
			indexed(sliceID, indexID), token.ASSIGN,
			e.decodeStringCall(document, invoke(selector(viewReceiverID, name+"ReferenceAt"), indexID)),
		))
	case schema.TypeBytes:
		e.add(set(
			indexed(sliceID, indexID), token.ASSIGN,
			decodeBlobCall(document, contextBlobArena, invoke(selector(viewReceiverID, name+"ReferenceAt"), indexID)),
		))
	case schema.TypeValue:
		e.add(set(indexed(sliceID, indexID), token.ASSIGN, invoke(selector(elementCall(name, indexID), symbolDecode))))
	case schema.TypeNamed:
		e.emitDecodeNamedItem(element, indexed(sliceID, indexID), elementCall(name, indexID), document)
	case schema.TypeSlice, schema.TypeMap:
	}
	e.end()
	e.add(set(selector(outputID, name), token.ASSIGN, sliceID))
	e.otherwise(nil)
	e.add(set(selector(outputID, name), token.ASSIGN, nilID))
	e.end()
}

// emitDecodeRecordTableSlice assigns a capped record-table arena slice or fills a
// detached record slice when child decoding is enabled.
//
// Takes field (*schema.FieldDeclaration) which declares the slice.
// Takes name (string) which supplies the exported field name.
// Takes elementDTO (string) which names the Go element type.
// Takes capped (ast.Expr) which slices the arena with capped capacity.
func (e *emitter) emitDecodeRecordTableSlice(field *schema.FieldDeclaration, name, elementDTO string, capped ast.Expr) {
	if !e.scope.surface.childDecode() {
		e.add(set(startID, token.DEFINE, sliceStartExpression(field, name)))
		e.add(set(endID, token.DEFINE, binaryExpression(startID, token.ADD, asUint32(countID))))
		e.add(set(selector(outputID, name), token.ASSIGN, capped))
		e.otherwise(nil)
		e.add(set(selector(outputID, name), token.ASSIGN, nilID))
		e.end()
		return
	}
	e.begin(when(contextArenas))
	e.add(set(startID, token.DEFINE, sliceStartExpression(field, name)))
	e.add(set(endID, token.DEFINE, binaryExpression(startID, token.ADD, asUint32(countID))))
	e.add(set(selector(outputID, name), token.ASSIGN, capped))
	e.otherwise(nil)
	e.add(set(sliceID, token.DEFINE, invoke(makeID, arrayOf(nil, e.expression(elementDTO)), countID)))
	e.emitDetachedTableSliceFill(field, name)
	e.add(set(selector(outputID, name), token.ASSIGN, sliceID))
	e.end()
	e.otherwise(nil)
	e.add(set(selector(outputID, name), token.ASSIGN, nilID))
	e.end()
}

// emitDecodeVectorSliceHeader binds sliceID to a capped vector arena or a fresh slice.
//
// Takes field (*schema.FieldDeclaration) which declares the slice.
// Takes name (string) which supplies the exported field name.
// Takes elementDTO (string) which names the Go element type.
// Takes capped (ast.Expr) which slices the arena with capped capacity.
func (e *emitter) emitDecodeVectorSliceHeader(field *schema.FieldDeclaration, name, elementDTO string, capped ast.Expr) {
	if !e.scope.surface.childDecode() {
		e.add(set(startID, token.DEFINE, sliceStartExpression(field, name)))
		e.add(set(endID, token.DEFINE, binaryExpression(startID, token.ADD, asUint32(countID))))
		e.add(set(sliceID, token.DEFINE, capped))
		return
	}
	e.add(local(token.VAR, sliceID.Name, arrayOf(nil, e.expression(elementDTO))))
	e.begin(when(contextArenas))
	e.add(set(startID, token.DEFINE, sliceStartExpression(field, name)))
	e.add(set(endID, token.DEFINE, binaryExpression(startID, token.ADD, asUint32(countID))))
	e.add(set(sliceID, token.ASSIGN, capped))
	e.otherwise(nil)
	e.add(set(sliceID, token.ASSIGN, invoke(makeID, arrayOf(nil, e.expression(elementDTO)), countID)))
	e.end()
}

// emitDecodeMapFieldStatement decodes map entries and reuses any map retained from the
// direct root.
//
// When decoding by section, pwkFillMapValues copies records stored by value after all
// record tables are complete.
//
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes name (string) which supplies the exported field name.
// Takes document (ast.Expr) which selects the verified document.
// Takes reuse (bool) which allows a direct root to reuse the destination map.
func (e *emitter) emitDecodeMapFieldStatement(field *schema.FieldDeclaration, name string, document ast.Expr, reuse bool) {
	valueExpression := field.Type.Value
	valueDTO, _, _, _ := e.dtoMapValueType(valueExpression)
	mapType := mapOf(stringID, e.expression(valueDTO))
	e.begin(ifStatement(set(countID, token.DEFINE, lengthCall(name)), binaryExpression(countID, token.GTR, integer(0)), blockOf(), nil))
	if reuse {
		e.add(set(targetMapID, token.DEFINE, selector(outputID, name)))
		e.add(ifStatement(nil, binaryExpression(targetMapID, token.EQL, nilID), blockOf(set(targetMapID, token.ASSIGN, invoke(makeID, mapType, countID))), nil))
	} else {
		e.add(set(targetMapID, token.DEFINE, invoke(makeID, mapType, countID)))
	}
	keyExpression := e.decodeStringCall(document, invoke(selector(viewReceiverID, name+"KeyReferenceAt"), indexID))
	if target, ok := e.byValueMapRecord(valueExpression); ok {
		if e.scope.surface.childDecode() {
			e.begin(when(unary(token.NOT, contextArenas)))
			e.begin(rangeLoop(indexID, nil, countID, blockOf()))
			e.emitDetachedMapValueFill(target, invoke(selector(viewReceiverID, name+symbolValueAt), indexID), keyExpression)
			e.end()
			e.end()
		}
		e.add(set(selector(outputID, name), token.ASSIGN, targetMapID))
		e.end()
		return
	}
	e.begin(rangeLoop(indexID, nil, countID, blockOf()))
	e.add(set(decodedKeyID, token.DEFINE, keyExpression))
	if mapValueNeedsView(valueExpression) {
		mapRecord, ok := e.isRecord(field.DesugaredRecord)
		if !ok || len(mapRecord.Fields) < 2 || int(mapRecord.Slot) >= len(e.schema.Sections) {
			e.fail("invalid map entry layout for " + field.Name)
			return
		}
		e.add(set(viewReceiverID, token.DEFINE, invoke(selector(viewReceiverID, name+symbolValueAt), indexID)))
		e.add(local(token.VAR, outputID.Name, structOf(parameters(parameter(e.expression(valueDTO), valueFieldName.Name)))))
		e.emitDecodeRecordFieldStatement(&mapRecord.Fields[1], viewDocument, nil)
		e.add(set(indexed(targetMapID, decodedKeyID), token.ASSIGN, selector(outputID, valueFieldName.Name)))
	} else {
		switch valueExpression.Kind {
		case schema.TypeScalar, schema.TypeArray:
			e.add(set(indexed(targetMapID, decodedKeyID), token.ASSIGN, invoke(selector(viewReceiverID, name+symbolValueAt), indexID)))
		case schema.TypeString:
			e.add(set(
				indexed(targetMapID, decodedKeyID), token.ASSIGN,
				e.decodeStringCall(document, invoke(selector(viewReceiverID, name+"ValueReferenceAt"), indexID)),
			))
		case schema.TypeBytes:
			e.add(set(
				indexed(targetMapID, decodedKeyID), token.ASSIGN,
				decodeBlobCall(document, contextBlobArena, invoke(selector(viewReceiverID, "pwk"+name+"ValueReferenceAt"), indexID)),
			))
		case schema.TypeValue:
			e.add(set(indexed(targetMapID, decodedKeyID), token.ASSIGN, invoke(selector(invoke(selector(viewReceiverID, name+symbolValueAt), indexID), symbolDecode))))
		case schema.TypeNamed:
			e.emitDecodeNamedItem(valueExpression, indexed(targetMapID, decodedKeyID), invoke(selector(viewReceiverID, name+symbolValueAt), indexID), document)
		case schema.TypeSlice, schema.TypeMap:
		}
	}
	e.end()
	e.add(set(selector(outputID, name), token.ASSIGN, targetMapID))
	e.end()
}

// emitDecodeNamedItem generates the assignment for a named slice element or map value.
//
// Takes expression (*schema.TypeExpression) which describes the type to read.
// Takes leftHandSide (ast.Expr) which identifies the assignment target.
// Takes getterExpression (ast.Expr) which reads the current element or map value.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitDecodeNamedItem(expression *schema.TypeExpression, leftHandSide, getterExpression, document ast.Expr) {
	if _, ok := e.isEnum(expression.Name); ok {
		e.add(set(leftHandSide, token.ASSIGN, getterExpression))
		return
	}
	if _, ok := e.isStruct(expression.Name); ok {
		e.add(set(leftHandSide, token.ASSIGN, invoke(selector(getterExpression, symbolDecode))))
		return
	}
	if _, ok := e.isUnion(expression.Name); ok {
		e.add(set(leftHandSide, token.ASSIGN, invoke(selector(getterExpression, symbolPeriwinkleDecode), decodeContextID)))
		return
	}
	if target, ok := e.isRecord(expression.Name); ok {
		e.add(set(
			leftHandSide, token.ASSIGN,
			invoke(selector(decodeContextID, symbolRecordLookup+target.Name), document, invoke(selector(getterExpression, symbolRecordIndex))),
		))
	}
}

// decodeStringCall builds a string lookup that accounts for copies during child decoding.
//
// Takes document (ast.Expr) which refers to the root view.
// Takes reference (ast.Expr) which supplies the slab reference.
//
// Returns ast.Expr which calls document.pwkDecodeString with the context's string copy.
func (e *emitter) decodeStringCall(document, reference ast.Expr) ast.Expr {
	if e.scope.surface.childDecode() {
		reference = invoke(selector(decodeContextID, symbolChargeString), document, reference)
	}
	return invoke(selector(document, symbolPeriwinkleDecodeString), contextStringArena, reference)
}

// hasDeferredFillRecord reports whether any record of a schema lies in a cycle, so
// detached decoding fills it with a depth bound.
//
// Takes definition (*schema.Schema) which supplies the resolved schema.
//
// Returns bool which is true when the decode context needs the fill queues.
func hasDeferredFillRecord(definition *schema.Schema) bool {
	for index := range definition.Records {
		if isDeferredFillRecord(&definition.Records[index]) {
			return true
		}
	}
	return false
}

// memoisedDecodeRecords selects declared DAG and shared records in declaration order.
//
// Takes definition (*schema.Schema) which supplies the resolved schema.
//
// Returns []*schema.RecordDeclaration which lists the records whose identity decoding
// preserves.
func memoisedDecodeRecords(definition *schema.Schema) []*schema.RecordDeclaration {
	var output []*schema.RecordDeclaration
	for index := range definition.Records {
		record := &definition.Records[index]
		if !record.Synthetic && (record.Graph == schema.GraphDAG || record.Graph == schema.GraphShared) {
			output = append(output, record)
		}
	}
	return output
}

// mapValueNeedsView reports whether a map value needs its own presence or slice getters.
//
// Takes value (*schema.TypeExpression) which describes the declared map value type.
//
// Returns bool which reports whether the value requires a separate view.
func mapValueNeedsView(value *schema.TypeExpression) bool {
	return value.Kind == schema.TypeSlice || value.Optional && value.Kind != schema.TypeBytes && value.Kind != schema.TypeString
}

// decodeBlobCall builds a call to the root view's pwkDecodeBlob.
//
// Takes document (ast.Expr) which refers to the root view.
// Takes arena (ast.Expr) which supplies the shared blob copy or nil.
// Takes reference (ast.Expr) which supplies the slab reference.
//
// Returns ast.Expr which calls document.pwkDecodeBlob(arena, reference).
func decodeBlobCall(document, arena, reference ast.Expr) ast.Expr {
	return invoke(selector(document, "pwkDecodeBlob"), arena, reference)
}

// arenaFieldName names the decode context field that holds a section's elements.
//
// Takes section (*schema.ResolvedSection) which identifies the record table or vector.
//
// Returns string which names the field.
func arenaFieldName(section *schema.ResolvedSection) string {
	return "arena_" + section.Name
}

// memoFieldName names the decode context map of the DAG or shared nodes that detached
// decoding has reached.
//
// Takes record (*schema.RecordDeclaration) which declares the DAG or shared record.
//
// Returns string which names the context field.
func memoFieldName(record *schema.RecordDeclaration) string {
	return "memo_" + record.Name
}

// pendingFieldName names the decode context queue of detached fills of one record.
//
// Takes record (*schema.RecordDeclaration) which declares the record.
//
// Returns string which names the context field.
func pendingFieldName(record *schema.RecordDeclaration) string {
	return "pending_" + record.Name
}

// pendingMapFieldName names the decode context queue of detached fills of map values of
// one record.
//
// Takes record (*schema.RecordDeclaration) which declares the record.
//
// Returns string which names the context field.
func pendingMapFieldName(record *schema.RecordDeclaration) string {
	return "pendingMap_" + record.Name
}

// optionalArenaFieldName names the decode context field for one optional inline field.
//
// Takes record (*schema.RecordDeclaration) which owns the field.
// Takes field (*schema.FieldDeclaration) which declares the optional value.
//
// Returns string which names the field.
func optionalArenaFieldName(record *schema.RecordDeclaration, field *schema.FieldDeclaration) string {
	return "optional_" + record.Name + "_" + field.Name
}

// sliceStartExpression reads the first section index of a slice field from its view.
//
// Takes field (*schema.FieldDeclaration) which declares the slice.
// Takes name (string) which supplies the exported field name.
//
// Returns ast.Expr which reads the start index.
func sliceStartExpression(field *schema.FieldDeclaration, name string) ast.Expr {
	if field.Since > 0 {
		return invoke(selector(viewReceiverID, "pwkStart_"+name))
	}
	return invoke(littleEndianUint32, sliceOf(viewRaw, integer(field.Layout.Offset), nil))
}

// isCyclicRoot reports whether a record is a root that is part of a cycle.
//
// Takes record (*schema.RecordDeclaration) which is the record to test, or nil.
//
// Returns bool which is true when the record's child views are views of the root type.
func isCyclicRoot(record *schema.RecordDeclaration) bool {
	return record != nil && record.IsRoot && record.InCyclicSCC
}

// verifiedCount converts a verified section count to int.
//
// Each record or vector element occupies at least one byte. Each slab entry has its own
// offset. The frame size therefore bounds every count below 2^31.
//
// Takes count (ast.Expr) which reads a verified section count.
//
// Returns ast.Expr which converts the count to int on all platforms.
func verifiedCount(count ast.Expr) ast.Expr {
	return invoke(intID, count)
}

// isDeferredFillRecord reports whether detached decoding fills a record through its
// depth-bounded fill method.
//
// Takes record (*schema.RecordDeclaration) which describes the record.
//
// Returns bool which is true for a non-synthetic record in a cycle.
func isDeferredFillRecord(record *schema.RecordDeclaration) bool {
	return record.InCyclicSCC && !record.Synthetic
}
