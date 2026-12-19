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
	"fmt"
	"go/ast"
	"go/token"

	"piko.sh/periwinkle/internal/schema"
)

// optionalStringGetter names the accessors an optional string getter reads through.
type optionalStringGetter struct {
	// document selects the verified document in the view.
	document ast.Expr

	// referenceExpr evaluates to the uint32 string reference.
	referenceExpr ast.Expr

	// field supplies the exported field name.
	field string

	// reference names the reference accessor of the field.
	reference string

	// bytes names the borrowed bytes accessor, or is empty when none is generated.
	bytes string

	// inlineReference reports whether referenceExpr reads v.raw directly without a reference
	// getter method.
	inlineReference bool
}

// emitRecordFieldGetters generates getters for the live fields of a record view.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes viewName (string) which names the generated view type.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitRecordFieldGetters(record *schema.RecordDeclaration, viewName string, isRoot bool) {
	receiver := viewReceiver(viewName, isRoot && e.rootUsesPointerReceiver())
	var document ast.Expr = viewDocument
	if isRoot {
		document = e.rootDocumentExpression()
	}

	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated {
			continue
		}
		e.emitOneRecordFieldGetter(record, field, receiver, document, isRoot)
	}
}

// emitOneRecordFieldGetter selects the getter for a record field.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitOneRecordFieldGetter(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	receiver []*ast.Field, document ast.Expr,
	isRoot bool,
) {
	switch field.Type.Kind {
	case schema.TypeScalar:
		e.emitScalarFieldGetter(record, field, receiver, isRoot)
	case schema.TypeString:
		e.emitStringFieldGetters(record, field, receiver, document, isRoot)
	case schema.TypeBytes:
		e.emitBytesFieldGetters(record, field, receiver, document, isRoot)
	case schema.TypeValue:
		e.emitValueFieldGetters(record, field, receiver, document, isRoot)
	case schema.TypeArray:
		e.emitArrayFieldGetter(record, field, receiver, isRoot)
	case schema.TypeNamed:
		e.emitNamedFieldGetter(record, field, receiver, document, isRoot)
	case schema.TypeSlice:
		e.emitSliceFieldGetters(record, field, receiver, document, isRoot)
	case schema.TypeMap:
		e.emitMapFieldGetters(record, field, receiver, document, isRoot)
	}
}

// epochSlicePrep guards reads of later epochs against shorter record strides.
//
// Fixed and trusted root views use the length of their record bytes as the stride. Other
// root views read the stride from the section directory.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes isRoot (bool) which selects the root view layout.
// Takes absentReturn (...ast.Expr) which lists the results for a missing field.
//
// Returns ast.Expr which selects the bytes of the field's epoch.
// Returns uint32 which gives the field offset relative to those bytes.
// Returns bool which reports whether the read needs a stride check.
func (e *emitter) epochSlicePrep(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	isRoot bool,
	absentReturn ...ast.Expr,
) (sliceVariable ast.Expr, relativeOffset uint32, guarded bool) {
	if field.Since == 0 {
		return viewRaw, field.Layout.Offset, false
	}
	epoch := &record.Epochs[field.Since]
	var strideConstant ast.Expr = identifier(e.strideConstant(record.Name, epoch.Epoch))
	var stride ast.Expr = selector(viewReceiverID, strideID.Name)
	var base ast.Expr = asUint64(selector(viewReceiverID, offsetID.Name))
	var buffer ast.Expr = selector(viewDocument, bufferID.Name)
	if (isRoot && e.fixedLeafView()) || (!isRoot && record.IsRoot) {
		stride, strideConstant = asUint64(lengthOf(viewRaw)), asUint64(strideConstant)
		base = integer(0)
		buffer = viewRaw
	} else if isRoot {
		section := indexed(e.rootDocSelect(viewReceiverID, sectionsID.Name), identifier(e.slotConstant(&e.schema.Sections[record.Slot])))
		stride = selector(section, metaStride)
		base = asUint64(selector(section, metaOffset))
		if record.InCyclicSCC {
			delta := binaryExpression(asUint64(selector(viewReceiverID, indexID.Name)), token.MUL, asUint64(stride))
			base = binaryExpression(base, token.ADD, delta)
		}
		buffer = e.rootDocSelect(viewReceiverID, bufferID.Name)
	}
	e.add(returnIf(binaryExpression(stride, token.LSS, strideConstant), absentReturn...))
	extensionWidth := epoch.EndOffset - epoch.StartOffset
	start := binaryExpression(base, token.ADD, integer(epoch.StartOffset))
	end := binaryExpression(base, token.ADD, integer(epoch.EndOffset))
	e.add(set(
		identifier("extension"), token.DEFINE,
		invoke(parenthesised(pointerTo(arrayOf(integer(extensionWidth), byteID))), sliceOf(buffer, start, end)),
	))
	return identifier("extension"), field.Layout.Offset - epoch.StartOffset, true
}

// emitBitmaskHasMethod generates a presence test for an optional field.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitBitmaskHasMethod(record *schema.RecordDeclaration, field *schema.FieldDeclaration, receiver []*ast.Field, isRoot bool) {
	name := goName(field.Name)
	e.beginFunction(symbolPresence+name, receiver, signature(nil, parameters(parameter(boolID))))
	sliceVariable, _, _ := e.epochSlicePrep(record, field, isRoot, falseID)
	e.add(giveBack(binaryExpression(presenceBit(record, field, sliceVariable), token.NEQ, integer(0))))
	e.end()
}

// emitReturnIfAbsent returns early when the presence bit of an optional field is clear.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes sliceVariable (ast.Expr) which identifies the bytes that hold the field's epoch.
// Takes results (...ast.Expr) which lists the values to return when the field is absent.
func (e *emitter) emitReturnIfAbsent(record *schema.RecordDeclaration, field *schema.FieldDeclaration, sliceVariable ast.Expr, results ...ast.Expr) {
	e.add(returnIf(binaryExpression(presenceBit(record, field, sliceVariable), token.EQL, integer(0)), results...))
}

// emitScalarFieldGetter generates a scalar getter with a presence result for optional
// fields.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitScalarFieldGetter(record *schema.RecordDeclaration, field *schema.FieldDeclaration, receiver []*ast.Field, isRoot bool) {
	name := goName(field.Name)
	goType := field.Type.Scalar.GoType()
	if field.Layout.HasBitmask {
		e.emitBitmaskHasMethod(record, field, receiver, isRoot)
		zero := e.zeroValueExpression(&field.Type)
		e.beginFunction(name, receiver, signature(nil, parameters(parameter(e.expression(goType)), parameter(boolID))))
		sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, zero, falseID)
		e.emitReturnIfAbsent(record, field, sliceVariable, zero, falseID)
		e.add(giveBack(readScalarConstantOffset(field.Type.Scalar, sliceVariable, relativeOffset), trueID))
		e.end()

		return
	}

	e.beginFunction(name, receiver, signature(nil, parameters(parameter(e.expression(goType)))))
	sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, e.defaultValueExpression(field))
	e.add(giveBack(readScalarConstantOffset(field.Type.Scalar, sliceVariable, relativeOffset)))
	e.end()
}

// emitSlabReferenceGetter reads the numeric reference of a string or blob.
//
// Takes record (*schema.RecordDeclaration) which defines the record layout.
// Takes field (*schema.FieldDeclaration) which identifies the reference.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes referenceMethod (string) which names the getter.
// Takes isRoot (bool) which selects the full root view layout.
func (e *emitter) emitSlabReferenceGetter(record *schema.RecordDeclaration, field *schema.FieldDeclaration, receiver []*ast.Field, referenceMethod string, isRoot bool) {
	e.beginFunction(referenceMethod, receiver, signature(nil, parameters(parameter(uint32ID))))
	sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, integer(0))
	e.add(giveBack(invoke(littleEndianUint32, sliceOf(sliceVariable, integer(relativeOffset), integer(relativeOffset+size4)))))
	e.end()
}

// slabReferenceExpression returns an inline read for an epoch-zero slab reference, or a
// method call when the reference getter must be emitted.
//
// Takes field (*schema.FieldDeclaration) which identifies the reference.
// Takes referenceMethod (string) which names the getter when emitted.
//
// Returns ast.Expr which evaluates to the uint32 slab reference.
// Returns bool which reports whether the expression was inlined without a getter.
func (e *emitter) slabReferenceExpression(field *schema.FieldDeclaration, referenceMethod string) (ast.Expr, bool) {
	if !e.scope.surface.accessor(AccessorReference) && field.Since == 0 {
		offset := field.Layout.Offset
		return invoke(littleEndianUint32, sliceOf(viewRaw, integer(offset), integer(offset+size4))), true
	}
	return invoke(selector(viewReceiverID, referenceMethod)), false
}

// emitStringFieldGetters generates getters for references, borrowed bytes and copied or
// pinned strings.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitStringFieldGetters(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	receiver []*ast.Field, document ast.Expr,
	isRoot bool,
) {
	name := goName(field.Name)
	referenceMethod := e.accessorName(AccessorReference, name+field.ReferenceMethodSuffix())
	bytesMethod := e.accessorName(AccessorBytes, name+"Bytes")
	withBytes := e.scope.surface.accessor(AccessorBytes) || isSortKeyField(record, field)
	referenceExpr, inlineReference := e.slabReferenceExpression(field, referenceMethod)
	borrowed := invoke(selector(document, symbolStringBytes), referenceExpr)
	if withBytes {
		borrowed = invoke(selector(viewReceiverID, bytesMethod))
	}

	if field.Layout.HasBitmask {
		getter := optionalStringGetter{
			document:        document,
			referenceExpr:   referenceExpr,
			field:           name,
			reference:       referenceMethod,
			bytes:           "",
			inlineReference: inlineReference,
		}
		if withBytes {
			getter.bytes = bytesMethod
		}
		e.emitOptionalStringFieldGetters(record, field, receiver, getter, isRoot)
		return
	}

	if !inlineReference {
		e.emitSlabReferenceGetter(record, field, receiver, referenceMethod, isRoot)
	}
	if withBytes {
		e.function(
			bytesMethod, receiver, signature(nil, parameters(parameter(byteSliceType()))),
			blockOf(giveBack(invoke(selector(document, symbolStringBytes), referenceExpr))),
		)
	}
	e.function(name, receiver, signature(nil, parameters(parameter(stringID))), blockOf(giveBack(invoke(stringID, borrowed))))
	if !e.scope.surface.accessor(AccessorPinned) {
		return
	}
	if isRoot && e.scope.emitRocqDirectives {
		e.rocqLine("agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE")
	}
	e.function(
		name+"Pinned", receiver, signature(nil, parameters(parameter(stringID))),
		blockOf(giveBack(invoke(wireBytesToStringPinned, borrowed))),
	)
}

// emitOptionalStringFieldGetters generates the presence test and the getters of an
// optional string field.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes getter (optionalStringGetter) which names the accessors to generate.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitOptionalStringFieldGetters(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	receiver []*ast.Field,
	getter optionalStringGetter,
	isRoot bool,
) {
	e.emitBitmaskHasMethod(record, field, receiver, isRoot)
	if !getter.inlineReference {
		e.emitSlabReferenceGetter(record, field, receiver, getter.reference, isRoot)
	}
	if getter.bytes != "" {
		e.beginFunction(getter.bytes, receiver, signature(nil, parameters(parameter(byteSliceType()), parameter(boolID))))
		e.add(returnIf(unary(token.NOT, invoke(selector(viewReceiverID, symbolPresence+getter.field))), nilID, falseID))
		e.add(giveBack(invoke(selector(getter.document, symbolStringBytes), getter.referenceExpr), trueID))
		e.end()
	}
	e.emitOptionalStringGetter(getter.field, receiver, getter, stringID)
	if !e.scope.surface.accessor(AccessorPinned) {
		return
	}
	if isRoot && e.scope.emitRocqDirectives {
		e.rocqLine("agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE")
	}
	e.emitOptionalStringGetter(getter.field+"Pinned", receiver, getter, wireBytesToStringPinned)
}

// emitOptionalStringGetter generates a string getter that reports false when the field is
// absent.
//
// Takes name (string) which names the generated method.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes getter (optionalStringGetter) which names the accessors to read through.
// Takes convert (ast.Expr) which converts the borrowed bytes into a string.
func (e *emitter) emitOptionalStringGetter(name string, receiver []*ast.Field, getter optionalStringGetter, convert ast.Expr) {
	e.beginFunction(name, receiver, signature(nil, parameters(parameter(stringID), parameter(boolID))))
	if getter.bytes != "" {
		e.add(multiSet(expressions(rawBytesID, okID), token.DEFINE, invoke(selector(viewReceiverID, getter.bytes))))
		e.add(returnIf(unary(token.NOT, okID), quoted(""), falseID))
		e.add(giveBack(invoke(convert, rawBytesID), trueID))
		e.end()
		return
	}
	e.add(returnIf(unary(token.NOT, invoke(selector(viewReceiverID, symbolPresence+getter.field))), quoted(""), falseID))
	e.add(giveBack(invoke(convert, invoke(selector(getter.document, symbolStringBytes), getter.referenceExpr)), trueID))
	e.end()
}

// emitBytesFieldGetters generates getters for a blob reference and its borrowed bytes.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitBytesFieldGetters(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	receiver []*ast.Field, document ast.Expr,
	isRoot bool,
) {
	name := goName(field.Name)
	referenceMethod := e.accessorName(AccessorReference, name+field.ReferenceMethodSuffix())
	referenceExpr, inlineReference := e.slabReferenceExpression(field, referenceMethod)
	if !inlineReference {
		e.emitSlabReferenceGetter(record, field, receiver, referenceMethod, isRoot)
	}
	e.function(
		name, receiver, signature(nil, parameters(parameter(byteSliceType()))),
		blockOf(giveBack(invoke(selector(document, "BlobBytes"), referenceExpr))),
	)
}

// emitArrayFieldGetter generates a getter that copies an inline array.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitArrayFieldGetter(record *schema.RecordDeclaration, field *schema.FieldDeclaration, receiver []*ast.Field, isRoot bool) {
	name := goName(field.Name)
	arrayType, _, _, _ := e.dtoTypeForExpression(&schema.TypeExpression{
		Element:     field.Type.Element,
		Key:         nil,
		Value:       nil,
		Qualifier:   "",
		Name:        "",
		Position:    schema.Position{},
		ArrayLength: field.Type.ArrayLength,
		Kind:        schema.TypeArray,
		Scalar:      schema.ScalarNone,
		Optional:    false,
	}, false)
	if field.Layout.HasBitmask {
		e.emitBitmaskHasMethod(record, field, receiver, isRoot)
		e.beginFunction(name, receiver, signature(nil, parameters(parameter(e.expression(arrayType)), parameter(boolID))))
		sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, composite(e.expression(arrayType)), falseID)
		e.emitReturnIfAbsent(record, field, sliceVariable, composite(e.expression(arrayType)), falseID)
		e.emitReadArray(&field.Type, field.Layout.Size, sliceVariable, integer(relativeOffset), arrayType, true)
		e.end()

		return
	}

	e.beginFunction(name, receiver, signature(nil, parameters(parameter(e.expression(arrayType)))))
	sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, composite(e.expression(arrayType)))
	e.emitReadArray(&field.Type, field.Layout.Size, sliceVariable, integer(relativeOffset), arrayType, false)
	e.end()
}

// emitReadArray generates the nested reads needed to return an inline array.
//
// Takes expression (*schema.TypeExpression) which describes the array.
// Takes size (uint32) which gives the total array size in bytes.
// Takes source (ast.Expr) which supplies the array bytes.
// Takes offset (ast.Expr) which locates the first byte in the source.
// Takes arrayType (string) which names the Go array type to return.
// Takes optional (bool) which requests a presence result alongside the array.
func (e *emitter) emitReadArray(expression *schema.TypeExpression, size uint32, source, offset ast.Expr, arrayType string, optional bool) {
	if expression.Element.Kind == schema.TypeScalar && expression.Element.Scalar == schema.ScalarU8 {
		e.returnArray(e.readInlineValueExpression(expression, source, offset), optional)
		return
	}
	e.add(local(token.VAR, outputID.Name, e.expression(arrayType)))
	var destination ast.Expr = outputID
	level := 0
	for expression.Kind == schema.TypeArray && (expression.Element.Kind != schema.TypeScalar || expression.Element.Scalar != schema.ScalarU8) {
		index := identifier(fmt.Sprintf("index%d", level))
		nextOffset := identifier(fmt.Sprintf("offset%d", level))
		size /= expression.ArrayLength
		e.begin(rangeLoop(index, nil, integer(expression.ArrayLength), blockOf()))
		delta := binaryExpression(asUint64(index), token.MUL, integer(size))
		e.add(set(nextOffset, token.DEFINE, binaryExpression(offset, token.ADD, delta)))
		destination = indexed(destination, index)
		offset = nextOffset
		expression = expression.Element
		level++
	}
	e.add(set(destination, token.ASSIGN, e.readInlineValueExpression(expression, source, offset)))
	for range level {
		e.end()
	}
	e.returnArray(outputID, optional)
}

// emitNamedFieldGetter selects the getter for an enum, struct, union or record reference.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitNamedFieldGetter(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	receiver []*ast.Field, document ast.Expr,
	isRoot bool,
) {
	if enumDeclaration, ok := e.isEnum(field.Type.Name); ok {
		e.emitEnumFieldGetter(record, field, enumDeclaration, receiver, isRoot)
		return
	}
	if structDeclaration, ok := e.isStruct(field.Type.Name); ok {
		e.emitInlineStructFieldGetter(record, field, structDeclaration, receiver, isRoot)
		return
	}
	if unionDeclaration, ok := e.isUnion(field.Type.Name); ok {
		e.emitUnionFieldGetter(record, field, unionDeclaration, receiver, document, isRoot)
		return
	}
	if target, ok := e.isRecord(field.Type.Name); ok {
		e.emitRecordReferenceFieldGetter(record, field, target, receiver, document, isRoot)
	}
}

// emitEnumFieldGetter generates an enum getter with a presence result for optional
// fields.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes enumDeclaration (*schema.EnumDeclaration) which specifies the enum and its
// underlying scalar.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitEnumFieldGetter(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	enumDeclaration *schema.EnumDeclaration,
	receiver []*ast.Field,
	isRoot bool,
) {
	name := goName(field.Name)
	enumName := e.typeReference(enumDeclaration.Name)
	if field.Layout.HasBitmask {
		e.emitBitmaskHasMethod(record, field, receiver, isRoot)
		e.beginFunction(name, receiver, signature(nil, parameters(parameter(identifier(enumName)), parameter(boolID))))
		sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, integer(0), falseID)
		e.emitReturnIfAbsent(record, field, sliceVariable, integer(0), falseID)
		e.add(giveBack(invoke(identifier(enumName), readScalarConstantOffset(enumDeclaration.Underlying, sliceVariable, relativeOffset)), trueID))
		e.end()

		return
	}

	e.beginFunction(name, receiver, signature(nil, parameters(parameter(identifier(enumName)))))
	sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, e.defaultValueExpression(field))
	e.add(giveBack(invoke(identifier(enumName), readScalarConstantOffset(enumDeclaration.Underlying, sliceVariable, relativeOffset))))
	e.end()
}

// emitInlineStructFieldGetter generates a view over a nested struct.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes structDeclaration (*schema.StructDeclaration) which describes the inline struct
// and its layout.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitInlineStructFieldGetter(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	structDeclaration *schema.StructDeclaration,
	receiver []*ast.Field,
	isRoot bool,
) {
	name := goName(field.Name)
	structName := e.scopedType(structDeclaration.Name)
	viewType := structName + viewSuffix
	if field.Layout.HasBitmask {
		e.emitBitmaskHasMethod(record, field, receiver, isRoot)
		e.beginFunction(name, receiver, signature(nil, parameters(parameter(e.expression(viewType)), parameter(boolID))))
		sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, composite(identifier(viewType)), falseID)
		e.emitReturnIfAbsent(record, field, sliceVariable, composite(e.expression(viewType)), falseID)
		e.add(giveBack(inlineStructView(viewType, structDeclaration, sliceVariable, relativeOffset), trueID))
		e.end()

		return
	}

	e.beginFunction(name, receiver, signature(nil, parameters(parameter(e.expression(viewType)))))

	sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, zeroStructView(viewType, structDeclaration.Size))
	e.add(giveBack(inlineStructView(viewType, structDeclaration, sliceVariable, relativeOffset)))
	e.end()
}

// emitUnionFieldGetter generates tag and view accessors and a presence test for optional
// unions.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes unionDeclaration (*schema.UnionDeclaration) which defines the union variants.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitUnionFieldGetter(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	unionDeclaration *schema.UnionDeclaration,
	receiver []*ast.Field, document ast.Expr,
	isRoot bool,
) {
	name := goName(field.Name)
	unionName := e.scopedType(unionDeclaration.Name)
	tagType := unionTagType(unionName)
	noneConstant := unionTagConstant(unionName, "None")
	viewType := unionName + viewSuffix

	e.beginFunction(name+"Tag", receiver, signature(nil, parameters(parameter(identifier(tagType)))))
	sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, identifier(noneConstant))
	e.add(giveBack(invoke(identifier(tagType), indexed(sliceVariable, integer(relativeOffset)))))
	e.end()
	if field.Type.Optional {
		e.function(
			symbolPresence+name, receiver, signature(nil, parameters(parameter(boolID))),
			blockOf(giveBack(binaryExpression(invoke(selector(viewReceiverID, name+"Tag")), token.NEQ, identifier(noneConstant)))),
		)
	}
	e.beginFunction(name, receiver, signature(nil, parameters(parameter(e.expression(viewType)))))
	secondSliceVariable, relativeOffset2, _ := e.epochSlicePrep(record, field, isRoot, composite(identifier(viewType)))
	e.add(giveBack(composite(
		e.expression(viewType), keyed(documentID, document),
		keyed(identifier("tag"), invoke(identifier(tagType), indexed(secondSliceVariable, integer(relativeOffset2)))),
		keyed(payloadID, invoke(littleEndianUint32, sliceOf(secondSliceVariable, integer(relativeOffset2+size4), integer(relativeOffset2+size8)))),
	)))
	e.end()
}

// emitRecordReferenceFieldGetter generates child view accessors for a record reference.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes target (*schema.RecordDeclaration) which describes the referenced record.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitRecordReferenceFieldGetter(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	target *schema.RecordDeclaration,
	receiver []*ast.Field, document ast.Expr,
	isRoot bool,
) {
	name := goName(field.Name)
	targetView := e.scopedType(target.Name) + viewSuffix

	if field.Type.Optional {
		e.beginFunction(symbolPresence+name, receiver, signature(nil, parameters(parameter(boolID))))
		sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, falseID)
		e.add(giveBack(binaryExpression(invoke(littleEndianUint32, sliceOf(sliceVariable, integer(relativeOffset), integer(relativeOffset+size4))), token.NEQ, integer(0))))
		e.end()
		e.beginFunction(name, receiver, signature(nil, parameters(parameter(identifier(targetView)), parameter(boolID))))
		secondSliceVariable, relativeOffset2, _ := e.epochSlicePrep(record, field, isRoot, composite(identifier(targetView)), falseID)
		e.add(set(referenceID, token.DEFINE, invoke(littleEndianUint32, sliceOf(secondSliceVariable, integer(relativeOffset2), integer(relativeOffset2+size4)))))
		e.add(returnIf(binaryExpression(referenceID, token.EQL, integer(0)), composite(identifier(targetView)), falseID))
		e.add(giveBack(invoke(selector(document, symbolRecordGetter+target.Name), binaryExpression(referenceID, token.SUB, integer(1))), trueID))
		e.end()

		return
	}

	e.beginFunction(name, receiver, signature(nil, parameters(parameter(identifier(targetView)))))
	sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, composite(identifier(targetView)))
	e.add(set(referenceID, token.DEFINE, invoke(littleEndianUint32, sliceOf(sliceVariable, integer(relativeOffset), integer(relativeOffset+size4)))))
	e.add(giveBack(invoke(selector(document, symbolRecordGetter+target.Name), binaryExpression(referenceID, token.SUB, integer(1)))))
	e.end()
}

// returnArray emits an array return with a presence flag for optional fields.
//
// Takes value (ast.Expr) which supplies the array expression.
// Takes optional (bool) which requests a presence result alongside the array.
func (e *emitter) returnArray(value ast.Expr, optional bool) {
	if optional {
		e.add(giveBack(value, trueID))
		return
	}
	e.add(giveBack(value))
}

// presenceBit masks the presence bit of an optional field out of its epoch bitmask.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes sliceVariable (ast.Expr) which identifies the bytes that hold the field's epoch.
//
// Returns ast.Expr which is non-zero when the field is present.
func presenceBit(record *schema.RecordDeclaration, field *schema.FieldDeclaration, sliceVariable ast.Expr) ast.Expr {
	epoch := &record.Epochs[field.Since]
	maskExpression := readBitmaskExpression(sliceVariable, epoch.BitmaskOffset-epoch.StartOffset, epoch.BitmaskSize)
	bit := parenthesised(binaryExpression(asUint64(integer(1)), token.SHL, integer(field.Layout.BitmaskBit)))
	return parenthesised(binaryExpression(maskExpression, token.AND, bit))
}
