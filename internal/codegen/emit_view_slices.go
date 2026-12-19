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

	"piko.sh/periwinkle/internal/schema"
)

const (
	// indexOutOfRangeMessage gives indexed accessors the same panic message as
	// wire.CheckIndex.
	indexOutOfRangeMessage = "wire: index out of range"

	// symbolLength suffixes the field name in the length accessor of a slice or map.
	symbolLength = "Len"

	// symbolElementAt suffixes the field name in the indexed accessor of a slice.
	symbolElementAt = "At"

	// rocqSliceAllocatesZero annotates zero-allocation slice accessors and searches.
	rocqSliceAllocatesZero = "allocates 0 claim=P-CODEGEN-PERF"
)

var (
	// searchPrefixID names the prefix parameter of a generated lower-bound search.
	searchPrefixID = identifier("prefix")

	// panicID names the panic builtin.
	panicID = identifier("panic")

	// uintID names the uint type.
	uintID = identifier("uint")
)

// collectionBounds locates the elements of a slice or map field.
type collectionBounds struct {
	// start reads the index of the first element in the element section.
	start ast.Expr

	// length reads the element count that indexed accessors check against.
	length ast.Expr
}

// emitSliceFieldGetters generates length, indexing and iteration methods for a slice.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitSliceFieldGetters(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	receiver []*ast.Field, document ast.Expr,
	isRoot bool,
) {
	name := goName(field.Name)
	element := field.Type.Element

	e.rocqInlineWithCallers(name + symbolLength)
	e.rocqLine(rocqSliceAllocatesZero)
	if field.Since == 0 {
		e.rocqLine("codegen boundschecks == 0 claim=P-CODEGEN-PERF")
	}
	e.emitCollectionLength(record, field, receiver, isRoot)

	bounds := collectionBounds{start: e.emitCollectionStart(record, field, receiver, isRoot), length: collectionLength(field, name)}

	section, ok := e.schema.SectionByID(field.TargetSectionID)
	if !ok {
		e.fail("missing vector section for " + field.Name)
		return
	}
	e.emitSliceElementAccessors(name, bounds, element, section, receiver, document)
}

// emitSliceElementAccessors selects element accessors and adds binary search for sorted
// records.
//
// Takes name (string) which supplies the exported field name.
// Takes bounds (collectionBounds) which locates the elements in their section.
// Takes element (*schema.TypeExpression) which describes the element type.
// Takes section (*schema.ResolvedSection) which describes the section containing the
// elements.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitSliceElementAccessors(
	name string, bounds collectionBounds,
	element *schema.TypeExpression,
	section *schema.ResolvedSection,
	receiver []*ast.Field, document ast.Expr,
) {
	slot := e.slotConstant(section)
	if element.Kind == schema.TypeString {
		e.emitStringSliceAccessors(name, bounds, slot, receiver, document)
		return
	}
	if element.Kind == schema.TypeBytes {
		e.emitBytesSliceAccessors(name, bounds, slot, receiver, document)
		return
	}
	if element.Kind == schema.TypeValue {
		e.emitValueSliceAccessors(name, bounds, slot, receiver, document)
		return
	}

	viewType := e.viewElementType(element)
	if _, isRecord := e.isRecord(element.Name); element.Kind == schema.TypeNamed && isRecord && !section.IsReferenceVector {
		e.rocqInlineWithCallers(name + symbolElementAt)
		e.rocqLine(rocqSliceAllocatesZero)
	}
	e.beginFunction(name+symbolElementAt, receiver, signature(parameters(parameterIntIndex()), parameters(parameter(e.expression(viewType)))))
	e.emitIndexCheck(bounds.length)
	e.emitSliceAtBody(bounds.start, element, section, slot, document)
	e.end()

	e.emitSliceIterator(name, receiver, e.expression(viewType))

	if element.Kind == schema.TypeNamed {
		if targetRecord, ok := e.isRecord(element.Name); ok && targetRecord.SortedBy != "" && targetRecord.SortedByFieldIndex >= 0 {
			e.emitSortedSliceSearchMethods(name, bounds.start, section, targetRecord, receiver, document)
		} else if targetStruct, ok := e.isStruct(element.Name); ok && targetStruct.SortedBy != "" && targetStruct.SortedByFieldIndex >= 0 {
			keyField := &targetStruct.Fields[targetStruct.SortedByFieldIndex]
			e.emitScalarSortedSliceSearchMethods(name, goName(keyField.Name), e.scopedType(targetStruct.Name)+viewSuffix, &keyField.Type, receiver)
		}
	}
}

// emitStringSliceAccessors generates string slice accessors and iteration.
//
// Takes name (string) which supplies the exported field name.
// Takes bounds (collectionBounds) which locates the elements in their section.
// Takes slot (string) which names the slot of the element section.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitStringSliceAccessors(name string, bounds collectionBounds, slot string, receiver []*ast.Field, document ast.Expr) {
	referenceMethod := e.accessorName(AccessorReference, name+"ReferenceAt")
	e.beginFunction(referenceMethod, receiver, signature(parameters(parameterIntIndex()), parameters(parameter(uint32ID))))
	e.emitIndexCheck(bounds.length)
	e.add(giveBack(invoke(
		littleEndianUint32,
		sliceOf(
			selector(document, bufferID.Name),
			binaryExpression(
				selector(indexed(selector(document, sectionsID.Name), identifier(slot)), metaOffset), token.ADD,
				binaryExpression(parenthesised(binaryExpression(bounds.start, token.ADD, asUint32(indexID))), token.MUL, integer(size4)),
			),
			nil,
		),
	)))
	e.end()
	borrowed := invoke(selector(document, symbolStringBytes), invoke(selector(viewReceiverID, referenceMethod), indexID))
	if e.scope.surface.accessor(AccessorBytes) {
		e.function(
			name+"BytesAt", receiver, signature(parameters(parameterIntIndex()), parameters(parameter(byteSliceType()))),
			blockOf(giveBack(borrowed)),
		)
		borrowed = invoke(selector(viewReceiverID, name+"BytesAt"), indexID)
	}
	e.function(
		name+symbolElementAt, receiver, signature(parameters(parameterIntIndex()), parameters(parameter(stringID))),
		blockOf(giveBack(invoke(stringID, borrowed))),
	)
	if e.scope.surface.accessor(AccessorPinned) {
		e.function(
			name+"PinnedAt", receiver, signature(parameters(parameterIntIndex()), parameters(parameter(stringID))),
			blockOf(giveBack(invoke(wireBytesToStringPinned, borrowed))),
		)
	}
	e.emitSliceIterator(name, receiver, stringID)
}

// emitBytesSliceAccessors generates blob slice accessors and iteration.
//
// Takes name (string) which supplies the exported field name.
// Takes bounds (collectionBounds) which locates the elements in their section.
// Takes slot (string) which names the slot of the element section.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitBytesSliceAccessors(name string, bounds collectionBounds, slot string, receiver []*ast.Field, document ast.Expr) {
	referenceMethod := e.accessorName(AccessorReference, name+"ReferenceAt")
	e.beginFunction(referenceMethod, receiver, signature(parameters(parameterIntIndex()), parameters(parameter(uint32ID))))
	e.emitIndexCheck(bounds.length)
	e.add(set(
		offsetID, token.DEFINE,
		binaryExpression(
			asUint64(selector(indexed(selector(document, sectionsID.Name), identifier(slot)), metaOffset)), token.ADD,
			binaryExpression(asUint64(binaryExpression(bounds.start, token.ADD, asUint32(indexID))), token.MUL, integer(size4)),
		),
	))
	e.add(giveBack(invoke(littleEndianUint32, sliceOf(selector(document, bufferID.Name), offsetID, nil))))
	e.end()
	e.function(
		name+symbolElementAt, receiver, signature(parameters(parameterIntIndex()), parameters(parameter(byteSliceType()))),
		blockOf(giveBack(invoke(selector(document, "BlobBytes"), invoke(selector(viewReceiverID, referenceMethod), indexID)))),
	)
	e.emitSliceIterator(name, receiver, byteSliceType())
}

// emitIndexCheck generates a bounds check that panics for indices outside [0, length) in
// every build.
//
// Checking the field length prevents reads from neighbouring values in the same section.
// The unsigned comparison also rejects negative indices.
//
// Takes length (ast.Expr) which reads the element count as an integer.
func (e *emitter) emitIndexCheck(length ast.Expr) {
	e.add(ifStatement(
		nil,
		binaryExpression(invoke(uintID, indexID), token.GEQ, invoke(uintID, length)),
		blockOf(evaluate(invoke(panicID, quoted(indexOutOfRangeMessage)))),
		nil,
	))
}

// emitSliceAtBody generates the indexed read for one slice element.
//
// Takes startExpression (ast.Expr) which gives the first element index in the section.
// Takes element (*schema.TypeExpression) which describes the element type.
// Takes section (*schema.ResolvedSection) which describes the section containing the
// elements.
// Takes slot (string) which names the slot of the element section.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitSliceAtBody(startExpression ast.Expr, element *schema.TypeExpression, section *schema.ResolvedSection, slot string, document ast.Expr) {
	switch element.Kind {
	case schema.TypeScalar:
		e.add(set(
			offsetID, token.DEFINE,
			binaryExpression(
				asUint64(selector(indexed(selector(document, sectionsID.Name), identifier(slot)), metaOffset)), token.ADD,
				binaryExpression(parenthesised(binaryExpression(asUint64(startExpression), token.ADD, asUint64(indexID))), token.MUL, integer(section.Stride)),
			),
		))
		e.add(giveBack(readScalarExpression(element.Scalar, selector(document, bufferID.Name), offsetID)))
	case schema.TypeArray:
		e.add(set(
			offsetID, token.DEFINE,
			binaryExpression(
				asUint64(selector(indexed(selector(document, sectionsID.Name), identifier(slot)), metaOffset)), token.ADD,
				binaryExpression(parenthesised(binaryExpression(asUint64(startExpression), token.ADD, asUint64(indexID))), token.MUL, integer(section.Stride)),
			),
		))
		arrayType, _, _, _ := e.dtoTypeForExpression(element, false)
		e.emitReadArray(element, section.Stride, selector(document, bufferID.Name), offsetID, arrayType, false)
	case schema.TypeNamed:
		e.emitNamedSliceAtBody(startExpression, element, section, slot, document)
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
	}
}

// emitNamedSliceAtBody generates an indexed read of an enum, struct, union or record.
//
// Takes startExpression (ast.Expr) which gives the first element index in the section.
// Takes element (*schema.TypeExpression) which describes the element type.
// Takes section (*schema.ResolvedSection) which describes the section containing the
// elements.
// Takes slot (string) which names the slot of the element section.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitNamedSliceAtBody(startExpression ast.Expr, element *schema.TypeExpression, section *schema.ResolvedSection, slot string, document ast.Expr) {
	if enumDeclaration, ok := e.isEnum(element.Name); ok {
		e.emitVectorOffset(startExpression, slot, document, section.Stride)
		e.add(giveBack(invoke(identifier(e.typeReference(enumDeclaration.Name)), readScalarExpression(enumDeclaration.Underlying, selector(document, bufferID.Name), offsetID))))
		return
	}
	if structDeclaration, ok := e.isStruct(element.Name); ok {
		e.emitVectorOffset(startExpression, slot, document, structDeclaration.Size)
		e.add(giveBack(composite(
			identifier(e.scopedType(structDeclaration.Name)+viewSuffix),
			keyed(
				rawID,
				invoke(
					parenthesised(pointerTo(arrayOf(integer(structDeclaration.Size), byteID))),
					sliceOf(selector(document, bufferID.Name), offsetID, binaryExpression(offsetID, token.ADD, integer(structDeclaration.Size))),
				),
			),
		)))
		return
	}
	if unionDeclaration, ok := e.isUnion(element.Name); ok {
		unionName := e.scopedType(unionDeclaration.Name)
		e.emitVectorOffset(startExpression, slot, document, size8)
		e.add(giveBack(composite(
			identifier(unionName+viewSuffix), keyed(documentID, document),
			keyed(identifier("tag"), invoke(identifier(unionTagType(unionName)), indexed(selector(document, bufferID.Name), offsetID))),
			keyed(
				payloadID,
				invoke(
					littleEndianUint32,
					sliceOf(selector(document, bufferID.Name), binaryExpression(offsetID, token.ADD, integer(size4)), binaryExpression(offsetID, token.ADD, integer(size8))),
				),
			),
		)))
		return
	}
	if targetRecord, ok := e.isRecord(element.Name); ok {
		if section.IsReferenceVector {
			meta := indexed(selector(document, sectionsID.Name), identifier(slot))
			e.add(giveBack(invoke(
				selector(document, symbolRecordGetter+targetRecord.Name),
				binaryExpression(
					invoke(littleEndianUint32, sliceOf(selector(document, bufferID.Name), checkedElementOffset(meta, startExpression, integer(size4)), nil)),
					token.SUB, integer(1),
				),
			)))
			return
		}
		e.add(giveBack(invoke(selector(document, symbolRecordGetter+targetRecord.Name), binaryExpression(startExpression, token.ADD, asUint32(indexID)))))
	}
}

// emitVectorOffset generates the byte offset calculation for a fixed-width element.
//
// Takes startExpression (ast.Expr) which gives the first element index in the section.
// Takes slot (string) which names the slot of the element section.
// Takes document (ast.Expr) which selects the verified document.
// Takes stride (uint32) which gives the element size in bytes.
func (e *emitter) emitVectorOffset(startExpression ast.Expr, slot string, document ast.Expr, stride uint32) {
	e.add(set(
		offsetID, token.DEFINE,
		binaryExpression(
			asUint64(selector(indexed(selector(document, sectionsID.Name), identifier(slot)), metaOffset)), token.ADD,
			binaryExpression(parenthesised(binaryExpression(asUint64(startExpression), token.ADD, asUint64(indexID))), token.MUL, integer(stride)),
		),
	))
}

// emitSliceIterator generates a wire-order iterator when iterator accessors are enabled.
//
// Takes name (string) which supplies the exported field name.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes elementType (ast.Expr) which gives the type of each yielded element.
func (e *emitter) emitSliceIterator(name string, receiver []*ast.Field, elementType ast.Expr) {
	if !e.scope.surface.accessor(AccessorIter) {
		return
	}
	e.beginFunction(name, receiver, signature(nil, parameters(parameter(indexed(selector(identifier("iter"), "Seq"), elementType)))))
	e.begin(giveBack(closure(signature(parameters(parameter(signature(parameters(parameter(elementType)), parameters(parameter(boolID))), yieldID.Name)), nil), blockOf())))
	e.add(set(countID, token.DEFINE, lengthCall(name)))
	e.begin(rangeLoop(indexID, nil, countID, blockOf()))
	e.add(returnIf(unary(token.NOT, invoke(yieldID, elementCall(name, indexID)))))
	e.end()
	e.end()
	e.end()
}

// emitSortedSliceSearchMethods generates binary searches on the declared sort key.
//
// Takes name (string) which supplies the exported field name.
// Takes startExpression (ast.Expr) which gives the first element index in the section.
// Takes section (*schema.ResolvedSection) which describes the backing slice section.
// Takes target (*schema.RecordDeclaration) which describes the referenced record.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitSortedSliceSearchMethods(
	name string,
	startExpression ast.Expr,
	section *schema.ResolvedSection,
	target *schema.RecordDeclaration,
	receiver []*ast.Field,
	document ast.Expr,
) {
	keyField := &target.Fields[target.SortedByFieldIndex]
	keyName := goName(keyField.Name)
	targetView := e.scopedType(target.Name) + viewSuffix
	if keyField.Type.Kind == schema.TypeString {
		recordSlot := e.slotConstant(&e.schema.Sections[target.Slot])
		refVectorSlot := ""
		if section.IsReferenceVector {
			refVectorSlot = e.slotConstant(section)
		}
		keyIndexMethod := e.emitStringKeyIndexHelper(name, recordSlot, refVectorSlot, startExpression, keyField.Layout.Offset, receiver, document)
		valueAt := func(index ast.Expr) ast.Expr { return elementCall(name, index) }
		e.emitStringKeyFind("Find"+name, keyIndexMethod, false, receiver, valueAt, identifier(targetView), composite(identifier(targetView)))
		e.emitStringKeyLowerBound("LowerBound"+name, keyIndexMethod, false, receiver)
		if e.scope.surface.accessor(AccessorBytes) {
			e.emitStringKeyFind("Find"+name+"ByBytes", keyIndexMethod, true, receiver, valueAt, identifier(targetView), composite(identifier(targetView)))
			e.emitStringKeyLowerBound("LowerBound"+name+"ByBytes", keyIndexMethod, true, receiver)
		}
		return
	}

	e.emitScalarSortedSliceSearchMethods(name, keyName, targetView, &keyField.Type, receiver)
}

// emitScalarSortedSliceSearchMethods generates zero-allocation binary search methods for
// a sorted slice keyed by an integer scalar or enum field.
//
// Takes name (string) which supplies the exported field name.
// Takes keyName (string) which supplies the exported key getter name.
// Takes targetView (string) which names the element view type.
// Takes keyTypeExpression (*schema.TypeExpression) which describes the key type.
// Takes receiver ([]*ast.Field) which declares the view receiver.
func (e *emitter) emitScalarSortedSliceSearchMethods(
	name, keyName, targetView string,
	keyTypeExpression *schema.TypeExpression,
	receiver []*ast.Field,
) {
	keyType := e.expression(e.viewElementType(keyTypeExpression))
	e.rocqLine(rocqSliceAllocatesZero)
	e.beginFunction(
		"Find"+name, receiver,
		signature(parameters(parameter(keyType, keyID.Name)), parameters(parameter(identifier(targetView)), parameter(boolID))),
	)
	e.beginBinarySearch(name)
	e.add(set(itemID, token.DEFINE, elementCall(name, middleID)))
	e.add(set(currentID, token.DEFINE, invoke(selector(itemID, keyName))))
	e.add(returnIf(binaryExpression(currentID, token.EQL, keyID), itemID, trueID))
	e.narrowBinarySearch(binaryExpression(currentID, token.LSS, keyID))
	e.end()
	e.add(giveBack(composite(identifier(targetView)), falseID))
	e.end()
	e.rocqLine(rocqSliceAllocatesZero)
	e.emitLowerBound(
		"LowerBound"+name, name, receiver, parameter(e.expression(e.viewElementType(keyTypeExpression)), keyID.Name),
		binaryExpression(invoke(selector(elementCall(name, middleID), keyName)), token.LSS, keyID),
	)
}

// emitStringKeyIndexHelper emits the unexported helper building a wire.StringKeyIndex for
// a sorted slice or map field.
//
// Takes name (string) which supplies the exported field name.
// Takes sectionSlot (string) which names the record table slot holding the key field.
// Takes refVectorSlot (string) which names the reference vector slot, or is empty.
// Takes startExpression (ast.Expr) which gives the first element index in the section.
// Takes keyOffset (uint32) which locates the 4-byte string reference inside each record.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
//
// Returns string which names the generated helper method.
func (e *emitter) emitStringKeyIndexHelper(
	name, sectionSlot, refVectorSlot string,
	startExpression ast.Expr,
	keyOffset uint32,
	receiver []*ast.Field,
	document ast.Expr,
) string {
	methodName := "pwkKeyIndex_" + name
	stringSlot := e.slotConstant(&e.schema.Sections[e.stringSlot])
	fields := []ast.Expr{
		keyed(identifier("Buffer"), selector(document, bufferID.Name)),
		keyed(identifier("StringOffsets"), selector(document, symbolStringOffsets)),
		keyed(identifier("StringData"), selector(document, symbolStringData)),
		keyed(identifier("Section"), indexed(selector(document, sectionsID.Name), identifier(sectionSlot))),
	}
	if refVectorSlot != "" {
		fields = append(fields, keyed(identifier("RefVector"), indexed(selector(document, sectionsID.Name), identifier(refVectorSlot))))
	}
	fields = append(
		fields,
		keyed(identifier("Start"), startExpression),
		keyed(identifier("Count"), countID),
		keyed(identifier("KeyOffset"), integer(keyOffset)),
		keyed(identifier("StringCount"), selector(indexed(selector(document, sectionsID.Name), identifier(stringSlot)), metaCount)),
		keyed(identifier("Offsets16"), selector(document, "stringOffsets16")),
	)
	e.function(
		methodName, receiver, signature(nil, parameters(parameter(selector(wireID, "StringKeyIndex")))),
		blockOf(
			set(countID, token.DEFINE, asUint32(lengthCall(name))),
			giveBack(composite(selector(wireID, "StringKeyIndex"), fields...)),
		),
	)
	return methodName
}

// emitStringKeyFind generates a string or byte-slice exact lookup delegating to wire.
//
// Takes functionName (string) which names the generated method.
// Takes keyIndexMethod (string) which names the receiver helper returning
// wire.StringKeyIndex.
// Takes byBytes (bool) which selects a []byte key instead of string.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes found (func(ast.Expr) ast.Expr) which builds the element read at the matched
// index.
// Takes foundType (ast.Expr) which gives the type of the matched value.
// Takes missing (ast.Expr) which gives the value returned when no key matches.
func (e *emitter) emitStringKeyFind(
	functionName, keyIndexMethod string,
	byBytes bool,
	receiver []*ast.Field,
	found func(ast.Expr) ast.Expr,
	foundType, missing ast.Expr,
) {
	keyType := ast.Expr(stringID)
	helper := selector(wireID, "FindStringKey")
	if byBytes {
		keyType = byteSliceType()
		helper = selector(wireID, "FindStringKeyBytes")
	}
	e.beginFunction(functionName, receiver, signature(parameters(parameter(keyType, keyID.Name)), parameters(parameter(foundType), parameter(boolID))))
	e.add(ifStatement(
		multiSet(expressions(indexID, okID), token.DEFINE, invoke(helper, invoke(selector(viewReceiverID, keyIndexMethod)), keyID)),
		okID, blockOf(giveBack(found(indexID), trueID)), nil,
	))
	e.add(giveBack(missing, falseID))
	e.end()
}

// emitStringKeyLowerBound generates a string or byte-slice lower-bound lookup delegating
// to wire.
//
// Takes functionName (string) which names the generated method.
// Takes keyIndexMethod (string) which names the receiver helper returning
// wire.StringKeyIndex.
// Takes byBytes (bool) which selects a []byte prefix instead of string.
// Takes receiver ([]*ast.Field) which declares the view receiver.
func (e *emitter) emitStringKeyLowerBound(functionName, keyIndexMethod string, byBytes bool, receiver []*ast.Field) {
	keyType := ast.Expr(stringID)
	helper := selector(wireID, "LowerBoundStringKey")
	if byBytes {
		keyType = byteSliceType()
		helper = selector(wireID, "LowerBoundStringKeyBytes")
	}
	e.function(
		functionName, receiver, signature(parameters(parameter(keyType, searchPrefixID.Name)), parameters(parameter(intID))),
		blockOf(giveBack(invoke(helper, invoke(selector(viewReceiverID, keyIndexMethod)), searchPrefixID))),
	)
}

// emitLowerBound generates a method that returns the index of the first element whose key
// does not sort before the argument.
//
// Takes functionName (string) which names the generated method.
// Takes name (string) which supplies the exported field name.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes argument (*ast.Field) which declares the key or prefix parameter.
// Takes below (ast.Expr) which reports whether the key at middleID sorts before the
// argument.
func (e *emitter) emitLowerBound(functionName, name string, receiver []*ast.Field, argument *ast.Field, below ast.Expr) {
	e.beginFunction(functionName, receiver, signature(parameters(argument), parameters(parameter(intID))))
	e.beginBinarySearch(name)
	e.narrowBinarySearch(below)
	e.end()
	e.add(giveBack(lowID))
	e.end()
}

// beginBinarySearch opens the loop of a binary search over the elements of a field and
// declares middleID inside it.
//
// The caller closes the loop with end.
//
// Takes name (string) which supplies the exported field name whose length bounds the
// search.
func (e *emitter) beginBinarySearch(name string) {
	e.add(multiSet(expressions(lowID, highID), token.DEFINE, integer(0), lengthCall(name)))
	e.begin(loop(nil, binaryExpression(lowID, token.LSS, highID), nil, blockOf()))
	e.add(set(middleID, token.DEFINE, binaryExpression(lowID, token.ADD, binaryExpression(parenthesised(binaryExpression(highID, token.SUB, lowID)), token.QUO, integer(2)))))
}

// narrowBinarySearch keeps the upper half of the range when the test holds and the lower
// half otherwise.
//
// Takes below (ast.Expr) which reports whether the element at middleID sorts before the
// target.
func (e *emitter) narrowBinarySearch(below ast.Expr) {
	e.add(ifStatement(
		nil, below, blockOf(set(lowID, token.ASSIGN, binaryExpression(middleID, token.ADD, integer(1)))),
		blockOf(set(highID, token.ASSIGN, middleID)),
	))
}

// emitCollectionLength generates the element count getter for a slice or map.
//
// Takes record (*schema.RecordDeclaration) which defines the record layout.
// Takes field (*schema.FieldDeclaration) which identifies the collection.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes isRoot (bool) which selects the full root view layout.
func (e *emitter) emitCollectionLength(record *schema.RecordDeclaration, field *schema.FieldDeclaration, receiver []*ast.Field, isRoot bool) {
	name := goName(field.Name)
	e.beginFunction(name+symbolLength, receiver, signature(nil, parameters(parameter(intID))))
	sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, integer(0))
	e.add(giveBack(invoke(intID, invoke(littleEndianUint32, sliceOf(sliceVariable, integer(relativeOffset+size4), integer(relativeOffset+size8))))))
	e.end()
}

// emitCollectionStart supplies the start index of a slice or map.
//
// Fields added after the first epoch need a getter that checks the record stride.
//
// Takes record (*schema.RecordDeclaration) which defines the record layout.
// Takes field (*schema.FieldDeclaration) which identifies the collection.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes isRoot (bool) which selects the full root view layout.
//
// Returns ast.Expr which reads the first element index.
func (e *emitter) emitCollectionStart(record *schema.RecordDeclaration, field *schema.FieldDeclaration, receiver []*ast.Field, isRoot bool) ast.Expr {
	name := goName(field.Name)
	if field.Since > 0 {
		e.beginFunction("pwkStart_"+name, receiver, signature(nil, parameters(parameter(uint32ID))))
		source, offset, _ := e.epochSlicePrep(record, field, isRoot, integer(0))
		e.add(giveBack(readScalarConstantOffset(schema.ScalarU32, source, offset)))
		e.end()
	}
	return sliceStartExpression(field, name)
}

// collectionLength reads the element count of a slice or map field for an index check.
//
// Fields present since the first epoch read the count from the record directly. Later
// fields call the epoch-aware length accessor, which returns zero for older records.
//
// Takes field (*schema.FieldDeclaration) which identifies the collection.
// Takes name (string) which supplies the exported field name.
//
// Returns ast.Expr which reads the element count.
func collectionLength(field *schema.FieldDeclaration, name string) ast.Expr {
	if field.Since > 0 {
		return lengthCall(name)
	}
	return invoke(littleEndianUint32, sliceOf(viewRaw, integer(field.Layout.Offset+size4), nil))
}

// checkedElementOffset builds the byte offset of element index in uint32 arithmetic.
//
// Only accessors that have already checked index against the field's verified length may
// use it. The element then lies inside its verified section, and frames stay below
// MaxWireBytesV1, so no term can overflow. Skipping the uint64 conversions keeps the
// record-returning accessors inlinable once the index check is added.
//
// Takes section (ast.Expr) which selects the element section's metadata.
// Takes start (ast.Expr) which reads the first element index as a uint32.
// Takes stride (ast.Expr) which gives the element stride as a uint32.
//
// Returns ast.Expr which computes Offset + (start+index)*stride.
func checkedElementOffset(section, start, stride ast.Expr) ast.Expr {
	return binaryExpression(
		selector(section, metaOffset), token.ADD,
		binaryExpression(parenthesised(binaryExpression(start, token.ADD, asUint32(indexID))), token.MUL, stride),
	)
}

// lengthCall builds a call to the length accessor of a slice or map field.
//
// Takes name (string) which supplies the exported field name.
//
// Returns ast.Expr which calls v.<name>Len().
func lengthCall(name string) ast.Expr {
	return invoke(selector(viewReceiverID, name+symbolLength))
}

// elementCall builds a call to the indexed element accessor of a slice field.
//
// Takes name (string) which supplies the exported field name.
// Takes index (ast.Expr) which selects the element.
//
// Returns ast.Expr which calls v.<name>At(index).
func elementCall(name string, index ast.Expr) ast.Expr {
	return invoke(selector(viewReceiverID, name+symbolElementAt), index)
}
