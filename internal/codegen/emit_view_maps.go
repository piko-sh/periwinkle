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
	// symbolValueAt suffixes the field name in the indexed value accessor of a map.
	symbolValueAt = "ValueAt"

	// symbolFindPrefix prefixes exact-match binary search methods on maps.
	symbolFindPrefix = "Find"
)

// emitMapFieldGetters generates indexed access, binary search and iteration for a map.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitMapFieldGetters(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	receiver []*ast.Field, document ast.Expr,
	isRoot bool,
) {
	name := goName(field.Name)
	mapRecord, ok := e.isRecord(field.DesugaredRecord)
	if !ok || len(mapRecord.Fields) < 2 || int(mapRecord.Slot) >= len(e.schema.Sections) {
		e.fail("invalid map entry layout for " + field.Name)
		return
	}
	mapSection := &e.schema.Sections[mapRecord.Slot]
	mapSlot := e.slotConstant(mapSection)
	keyOffset := mapRecord.Fields[0].Layout.Offset
	valueField := &mapRecord.Fields[1]
	valueType := e.viewElementType(&valueField.Type)

	e.emitCollectionLength(record, field, receiver, isRoot)

	bounds := collectionBounds{start: e.emitCollectionStart(record, field, receiver, isRoot), length: collectionLength(field, name)}

	e.emitMapStringAccessors(name+"Key", bounds, mapSlot, receiver, document, keyOffset)
	if mapValueNeedsView(&valueField.Type) {
		valueType = mapValueViewName(e.scopedType(record.Name), name)
		e.beginType(valueType, structOf(nil), false)
		e.member(parameter(pointerTo(identifier(e.documentType())), "document"))
		e.member(parameter(pointerTo(arrayOf(integer(mapRecord.Epoch0Stride), byteID)), rawID.Name))
		e.end()
		e.emitOneRecordFieldGetter(mapRecord, valueField, viewReceiver(valueType, false), viewDocument, false)
		e.beginFunction(name+symbolValueAt, receiver, signature(parameters(parameterIntIndex()), parameters(parameter(e.expression(valueType)))))
		e.emitIndexCheck(bounds.length)
		e.add(set(sectionIdentifier, token.DEFINE, unary(token.AND, indexed(selector(document, sectionsID.Name), identifier(mapSlot)))))
		e.add(set(
			offsetID, token.DEFINE,
			binaryExpression(
				asUint64(selector(sectionIdentifier, metaOffset)), token.ADD,
				binaryExpression(asUint64(binaryExpression(bounds.start, token.ADD, asUint32(indexID))), token.MUL, asUint64(selector(sectionIdentifier, metaStride))),
			),
		))
		e.add(giveBack(composite(
			e.expression(valueType), keyed(documentID, document),
			keyed(
				rawID,
				invoke(parenthesised(pointerTo(arrayOf(integer(mapRecord.Epoch0Stride), byteID))), sliceOf(selector(document, bufferID.Name), offsetID, nil)),
			),
		)))
		e.end()
	} else {
		e.emitMapValueAccessors(name, bounds, mapSlot, valueField, valueType, receiver, document)
	}
	e.emitMapSearchAndIter(name, mapRecord, bounds.start, valueType, receiver, document)
}

// emitMapStringAccessors generates reference, byte and string accessors for a map column.
//
// Takes name (string) which supplies the accessor prefix for the key or value column.
// Takes bounds (collectionBounds) which locates the map entries in their section.
// Takes mapSlot (string) which names the section slot holding the map entries.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
// Takes offset (uint32) which locates the string reference within an entry.
func (e *emitter) emitMapStringAccessors(name string, bounds collectionBounds, mapSlot string, receiver []*ast.Field, document ast.Expr, offset uint32) {
	referenceMethod := e.accessorName(AccessorReference, name+"ReferenceAt")
	bytesMethod := e.accessorName(AccessorBytes, name+"BytesAt")
	e.beginFunction(referenceMethod, receiver, signature(parameters(parameterIntIndex()), parameters(parameter(uint32ID))))
	e.emitIndexCheck(bounds.length)
	e.add(set(sectionIdentifier, token.DEFINE, unary(token.AND, indexed(selector(document, sectionsID.Name), identifier(mapSlot)))))
	e.add(set(
		offsetID, token.DEFINE,
		binaryExpression(
			asUint64(selector(sectionIdentifier, metaOffset)), token.ADD,
			binaryExpression(asUint64(binaryExpression(bounds.start, token.ADD, asUint32(indexID))), token.MUL, asUint64(selector(sectionIdentifier, metaStride))),
		),
	))
	e.add(giveBack(invoke(littleEndianUint32, sliceOf(selector(document, bufferID.Name), binaryExpression(offsetID, token.ADD, integer(offset)), nil))))
	e.end()
	e.function(
		bytesMethod, receiver, signature(parameters(parameterIntIndex()), parameters(parameter(byteSliceType()))),
		blockOf(giveBack(invoke(selector(document, symbolStringBytes), invoke(selector(viewReceiverID, referenceMethod), indexID)))),
	)
	e.function(
		name+symbolElementAt, receiver, signature(parameters(parameterIntIndex()), parameters(parameter(stringID))),
		blockOf(giveBack(invoke(stringID, invoke(selector(viewReceiverID, bytesMethod), indexID)))),
	)
	if !e.scope.surface.accessor(AccessorPinned) {
		return
	}
	e.function(
		name+"PinnedAt", receiver, signature(parameters(parameterIntIndex()), parameters(parameter(stringID))),
		blockOf(giveBack(invoke(wireBytesToStringPinned, invoke(selector(viewReceiverID, bytesMethod), indexID)))),
	)
}

// emitMapBlobReferenceAccessor generates the unexported blob reference reader that
// decoding uses for a map of byte slices.
//
// Takes name (string) which supplies the exported field name.
// Takes bounds (collectionBounds) which locates the map entries in their section.
// Takes mapSlot (string) which names the section slot holding the map entries.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
// Takes valueOffset (uint32) which locates the blob reference within an entry.
func (e *emitter) emitMapBlobReferenceAccessor(name string, bounds collectionBounds, mapSlot string, receiver []*ast.Field, document ast.Expr, valueOffset uint32) {
	e.beginFunction("pwk"+name+"ValueReferenceAt", receiver, signature(parameters(parameterIntIndex()), parameters(parameter(uint32ID))))
	e.emitIndexCheck(bounds.length)
	e.add(set(sectionIdentifier, token.DEFINE, unary(token.AND, indexed(selector(document, sectionsID.Name), identifier(mapSlot)))))
	e.add(set(
		offsetID, token.DEFINE,
		binaryExpression(
			binaryExpression(
				asUint64(selector(sectionIdentifier, metaOffset)), token.ADD,
				binaryExpression(asUint64(binaryExpression(bounds.start, token.ADD, asUint32(indexID))), token.MUL, asUint64(selector(sectionIdentifier, metaStride))),
			),
			token.ADD, integer(valueOffset),
		),
	))
	e.add(giveBack(invoke(littleEndianUint32, sliceOf(selector(document, bufferID.Name), offsetID, binaryExpression(offsetID, token.ADD, integer(size4))))))
	e.end()
}

// emitMapValueAccessors generates indexed accessors for a map value.
//
// Takes name (string) which supplies the exported field name.
// Takes bounds (collectionBounds) which locates the map entries in their section.
// Takes mapSlot (string) which names the section slot holding the map entries.
// Takes valueField (*schema.FieldDeclaration) which describes the value column of the map
// entry.
// Takes valueType (string) which names the Go type returned for a map value.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitMapValueAccessors(
	name string, bounds collectionBounds, mapSlot string, valueField *schema.FieldDeclaration, valueType string, receiver []*ast.Field, document ast.Expr,
) {
	valueOffset := valueField.Layout.Offset
	if valueField.Type.Kind == schema.TypeString {
		e.emitMapStringAccessors(name+valueFieldName.Name, bounds, mapSlot, receiver, document, valueOffset)
		return
	}

	if valueField.Type.Kind == schema.TypeBytes {
		e.emitMapBlobReferenceAccessor(name, bounds, mapSlot, receiver, document, valueOffset)
	}

	e.beginFunction(name+symbolValueAt, receiver, signature(parameters(parameterIntIndex()), parameters(parameter(e.expression(valueType)))))
	e.emitIndexCheck(bounds.length)
	if valueField.Type.Kind == schema.TypeNamed {
		if target, ok := e.isRecord(valueField.Type.Name); ok {
			meta := indexed(selector(document, sectionsID.Name), identifier(mapSlot))
			e.add(giveBack(invoke(
				selector(document, symbolRecordGetter+target.Name),
				binaryExpression(
					invoke(
						littleEndianUint32,
						sliceOf(
							selector(document, bufferID.Name),
							binaryExpression(checkedElementOffset(meta, bounds.start, selector(meta, metaStride)), token.ADD, integer(valueOffset)),
							nil,
						),
					),
					token.SUB, integer(1),
				),
			)))
			e.end()
			return
		}
	}
	e.add(set(sectionIdentifier, token.DEFINE, unary(token.AND, indexed(selector(document, sectionsID.Name), identifier(mapSlot)))))
	e.add(set(
		offsetID, token.DEFINE,
		binaryExpression(
			binaryExpression(
				asUint64(selector(sectionIdentifier, metaOffset)), token.ADD,
				binaryExpression(asUint64(binaryExpression(bounds.start, token.ADD, asUint32(indexID))), token.MUL, asUint64(selector(sectionIdentifier, metaStride))),
			),
			token.ADD, integer(valueOffset),
		),
	))
	e.emitMapValueReadStatement(valueField, document)
	e.end()
}

// emitMapValueReadStatement generates the return statement for a map entry at the current
// offset.
//
// Takes valueField (*schema.FieldDeclaration) which describes the value column of the map
// entry.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitMapValueReadStatement(valueField *schema.FieldDeclaration, document ast.Expr) {
	switch valueField.Type.Kind {
	case schema.TypeScalar:
		e.add(giveBack(readScalarExpression(valueField.Type.Scalar, selector(document, bufferID.Name), offsetID)))
	case schema.TypeBytes:
		e.add(giveBack(invoke(
			selector(document, "BlobBytes"),
			invoke(littleEndianUint32, sliceOf(selector(document, bufferID.Name), offsetID, binaryExpression(offsetID, token.ADD, integer(size4)))),
		)))
	case schema.TypeValue:
		e.add(giveBack(invoke(
			selector(document, symbolValueViewMethod),
			invoke(littleEndianUint32, sliceOf(selector(document, bufferID.Name), offsetID, binaryExpression(offsetID, token.ADD, integer(size4)))),
		)))
	case schema.TypeArray:
		arrayType, _, _, _ := e.dtoTypeForExpression(&valueField.Type, false)
		e.emitReadArray(&valueField.Type, valueField.Layout.Size, selector(document, bufferID.Name), offsetID, arrayType, false)
	case schema.TypeNamed:
		if enumDeclaration, ok := e.isEnum(valueField.Type.Name); ok {
			e.add(giveBack(invoke(identifier(e.typeReference(enumDeclaration.Name)),
				readScalarExpression(enumDeclaration.Underlying, selector(document, bufferID.Name), offsetID))))
			return
		}
		if structDeclaration, ok := e.isStruct(valueField.Type.Name); ok {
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
		if unionDeclaration, ok := e.isUnion(valueField.Type.Name); ok {
			unionName := e.scopedType(unionDeclaration.Name)
			e.add(giveBack(composite(
				identifier(unionName+viewSuffix), keyed(documentID, document),
				keyed(identifier("tag"), invoke(identifier(unionTagType(unionName)), indexed(selector(document, bufferID.Name), offsetID))),
				keyed(
					payloadID,
					invoke(
						littleEndianUint32,
						sliceOf(selector(document, bufferID.Name),
							binaryExpression(offsetID, token.ADD, integer(size4)), binaryExpression(offsetID, token.ADD, integer(size8))),
					),
				),
			)))
			return
		}
		if target, ok := e.isRecord(valueField.Type.Name); ok {
			e.add(giveBack(invoke(
				selector(document, symbolRecordGetter+target.Name),
				binaryExpression(invoke(littleEndianUint32, sliceOf(selector(document, bufferID.Name), offsetID, nil)), token.SUB, integer(1)),
			)))
		}
	case schema.TypeString, schema.TypeSlice, schema.TypeMap:
	}
}

// emitMapSearchAndIter generates binary searches and ordered iteration by map key.
//
// Takes name (string) which supplies the exported field name.
// Takes mapRecord (*schema.RecordDeclaration) which describes the desugared map entry.
// Takes startExpression (ast.Expr) which gives the first element index in the section.
// Takes valueType (string) which names the Go type returned for a map value.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitMapSearchAndIter(
	name string,
	mapRecord *schema.RecordDeclaration,
	startExpression ast.Expr,
	valueType string,
	receiver []*ast.Field,
	document ast.Expr,
) {
	mapSlot := e.slotConstant(&e.schema.Sections[mapRecord.Slot])
	keyOffset := mapRecord.Fields[0].Layout.Offset
	valueField := &mapRecord.Fields[1]
	zeroValue := e.zeroValueExpression(&valueField.Type)
	if mapValueNeedsView(&valueField.Type) {
		zeroValue = composite(identifier(valueType))
	}
	valueAt := func(index ast.Expr) ast.Expr { return invoke(selector(viewReceiverID, name+symbolValueAt), index) }
	valueBytesAt := func(index ast.Expr) ast.Expr { return invoke(selector(viewReceiverID, name+"ValueBytesAt"), index) }
	withValueBytes := valueField.Type.Kind == schema.TypeString && e.scope.surface.accessor(AccessorBytes)

	keyIndexMethod := e.emitStringKeyIndexHelper(name, mapSlot, "", startExpression, keyOffset, receiver, document)
	e.emitStringKeyFind(symbolFindPrefix+name, keyIndexMethod, false, receiver, valueAt, e.expression(valueType), zeroValue)
	if withValueBytes {
		e.emitStringKeyFind(symbolFindPrefix+name+"Bytes", keyIndexMethod, false, receiver, valueBytesAt, byteSliceType(), nilID)
	}
	e.emitStringKeyLowerBound("LowerBound"+name, keyIndexMethod, false, receiver)
	if e.scope.surface.accessor(AccessorBytes) {
		e.emitStringKeyFind(symbolFindPrefix+name+"ByBytes", keyIndexMethod, true, receiver, valueAt, e.expression(valueType), zeroValue)
		e.emitStringKeyLowerBound("LowerBound"+name+"ByBytes", keyIndexMethod, true, receiver)
		if withValueBytes {
			e.emitStringKeyFind(symbolFindPrefix+name+"BytesByBytes", keyIndexMethod, true, receiver, valueBytesAt, byteSliceType(), nilID)
		}
	}

	if e.scope.surface.accessor(AccessorIter) {
		e.emitMapIterator(name, valueType, receiver)
	}
}

// emitMapIterator generates an iterator over entries in ascending key order.
//
// Takes name (string) which supplies the exported field name.
// Takes valueType (string) which names the Go type returned for a map value.
// Takes receiver ([]*ast.Field) which declares the view receiver.
func (e *emitter) emitMapIterator(name, valueType string, receiver []*ast.Field) {
	e.beginFunction(name, receiver, signature(nil, parameters(parameter(specialise(selector(identifier("iter"), "Seq2"), stringID, e.expression(valueType))))))
	e.begin(giveBack(closure(
		signature(
			parameters(parameter(signature(parameters(parameter(stringID), parameter(e.expression(valueType))), parameters(parameter(boolID))), yieldID.Name)),
			nil,
		),
		blockOf(),
	)))
	e.add(set(countID, token.DEFINE, lengthCall(name)))
	e.begin(rangeLoop(indexID, nil, countID, blockOf()))
	e.add(returnIf(unary(token.NOT, invoke(yieldID, invoke(selector(viewReceiverID, name+"KeyAt"), indexID), invoke(selector(viewReceiverID, name+symbolValueAt), indexID)))))
	e.end()
	e.end()
	e.end()
}

// byValueMapValueRecords collects the records that some map stores by value.
//
// Returns map[string]bool which holds the record names.
func (e *emitter) byValueMapValueRecords() map[string]bool {
	if e.byValueMapValues != nil {
		return e.byValueMapValues
	}
	output := make(map[string]bool)
	for index := range e.schema.Records {
		for _, field := range e.byValueMapFields(&e.schema.Records[index]) {
			if target, ok := e.byValueMapRecord(field.Type.Value); ok {
				output[target.Name] = true
			}
		}
	}
	e.byValueMapValues = output
	return output
}

// mapValueViewName names the exported view for a map value that needs its own accessors.
//
// Takes scopedRecord (string) which names the owning record with any revision suffix.
// Takes field (string) which supplies the exported map field name.
//
// Returns string which is the record name, the field name and Value.
func mapValueViewName(scopedRecord, field string) string {
	return scopedRecord + field + "Value"
}
