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
	// viewAllocatesNone claims that a generated view method does not allocate.
	viewAllocatesNone = "allocates 0 claim=P-CODEGEN-PERF"

	// symbolRecordIndex names the method that reads a record's index in its table.
	symbolRecordIndex = "RecordIndex"

	// symbolRecordGetter prefixes methods that find a child record view by index.
	symbolRecordGetter = "pwkGet_"

	// symbolRecordSeek prefixes methods that move a cyclic root view to another record in
	// place.
	symbolRecordSeek = "pwkSeek_"

	// symbolUnionAccessor prefixes the variant name in a union view accessor.
	symbolUnionAccessor = "As"

	// symbolPresence prefixes the field name in the method that reports whether an optional
	// field is present.
	symbolPresence = "Has"

	// arenaParameter names the shared string or blob copy used by slab decoders.
	arenaParameter = "arena"
)

// emitViews generates section metadata, typed views and decoders.
func (e *emitter) emitViews() {
	if e.scope.emitSharedHelpers {
		e.typeSpecification(e.sharedSymbol("SectionMeta"), selector(wireID, "SectionMeta"), true)
	}
	if !e.scope.surface.views() {
		return
	}

	if e.scope.surface.decode() {
		e.emitDecodeTypes()
	}

	for index := range e.schema.Structs {
		e.emitStructView(&e.schema.Structs[index])
	}
	for index := range e.schema.Unions {
		if declaration := &e.schema.Unions[index]; e.unionFitsSlabs(declaration) {
			e.emitUnionView(declaration)
		}
	}

	if e.multiRoot() {
		if e.needsDocumentView() {
			e.emitDocumentView()
		}
		e.forEachRoot(e.emitRootView)
	} else {
		e.emitRootView()
	}

	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if record.Synthetic || record.IsRoot {
			continue
		}
		e.emitChildRecordView(record)
	}
}

// emitStructView generates a view that borrows the bytes of an inline struct.
//
// Takes structDeclaration (*schema.StructDeclaration) which describes the inline struct
// and its layout.
func (e *emitter) emitStructView(structDeclaration *schema.StructDeclaration) {
	structName := e.scopedType(structDeclaration.Name)
	viewName := structName + viewSuffix
	e.beginType(viewName, structOf(nil), false)
	e.member(parameter(pointerTo(arrayOf(integer(structDeclaration.Size), byteID)), rawID.Name))
	e.end()

	for index := range structDeclaration.Fields {
		e.emitStructFieldGetter(viewName, &structDeclaration.Fields[index])
	}

	e.beginFunction(symbolDecode, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(identifier(structName)))))
	e.begin(giveBack(composite(identifier(e.typeReference(structDeclaration.Name)))))
	for index := range structDeclaration.Fields {
		field := &structDeclaration.Fields[index]
		name := goName(field.Name)
		e.element(keyed(identifier(name), e.decodeStructFieldExpression(name, &field.Type)))
	}
	e.end()
	e.end()
}

// emitStructFieldGetter generates a getter at a fixed offset in an inline struct.
//
// Takes viewName (string) which names the generated view type.
// Takes field (*schema.StructField) which describes the field and its wire layout.
func (e *emitter) emitStructFieldGetter(viewName string, field *schema.StructField) {
	name := goName(field.Name)
	switch field.Type.Kind {
	case schema.TypeScalar:
		if e.scope.emitRocqDirectives {
			e.rocqLine("inline claim=P-CODEGEN-PERF")
			e.rocqLine(viewAllocatesNone)
			e.rocqLine("codegen boundschecks == 0 claim=P-CODEGEN-PERF")
		}
		e.function(
			name, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(e.expression(field.Type.Scalar.GoType())))),
			blockOf(giveBack(readScalarConstantOffset(field.Type.Scalar, viewRaw, field.Offset))),
		)
	case schema.TypeNamed:
		e.emitStructNamedFieldGetter(viewName, name, field)
	case schema.TypeArray:
		e.emitStructArrayFieldGetter(viewName, name, field)
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
	}
}

// emitStructNamedFieldGetter generates a getter for an enum or nested struct.
//
// Takes viewName (string) which names the generated view type.
// Takes name (string) which supplies the exported field name.
// Takes field (*schema.StructField) which describes the field and its wire layout.
func (e *emitter) emitStructNamedFieldGetter(viewName, name string, field *schema.StructField) {
	if enumDeclaration, ok := e.isEnum(field.Type.Name); ok {
		enumName := e.typeReference(enumDeclaration.Name)
		readExpression := readScalarConstantOffset(enumDeclaration.Underlying, viewRaw, field.Offset)
		e.function(
			name, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(identifier(enumName)))),
			blockOf(giveBack(invoke(identifier(enumName), readExpression))),
		)
		return
	}
	if child, ok := e.isStruct(field.Type.Name); ok {
		childName := e.scopedType(child.Name)
		e.function(
			name, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(identifier(childName+viewSuffix)))),
			blockOf(giveBack(composite(
				identifier(childName+viewSuffix),
				keyed(
					rawID,
					invoke(parenthesised(pointerTo(arrayOf(integer(child.Size), byteID))), sliceOf(viewRaw, integer(field.Offset), integer(field.Offset+child.Size))),
				),
			))),
		)
	}
}

// emitStructArrayFieldGetter generates a getter that copies an inline array.
//
// Takes viewName (string) which names the generated view type.
// Takes name (string) which supplies the exported field name.
// Takes field (*schema.StructField) which describes the field and its wire layout.
func (e *emitter) emitStructArrayFieldGetter(viewName, name string, field *schema.StructField) {
	element := field.Type.Element
	if element.Kind == schema.TypeScalar && element.Scalar == schema.ScalarU8 {
		e.function(
			name, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(arrayOf(integer(field.Type.ArrayLength), uint8ID)))),
			blockOf(giveBack(invoke(arrayOf(integer(field.Type.ArrayLength), uint8ID), sliceOf(viewRaw, integer(field.Offset), integer(field.Offset+field.Size))))),
		)
		return
	}
	arrayGoType, _, _, _ := e.dtoTypeForExpression(&field.Type, false)
	e.beginFunction(name, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(e.expression(arrayGoType)))))
	e.emitReadArray(&field.Type, field.Size, viewRaw, integer(field.Offset), arrayGoType, false)
	e.end()
}

// readInlineValueExpression builds a read of an inline array element.
//
// Takes expression (*schema.TypeExpression) which describes the element type.
// Takes source (ast.Expr) which supplies the array bytes.
// Takes offset (ast.Expr) which locates the first byte of the element.
//
// Returns ast.Expr which decodes the element.
func (e *emitter) readInlineValueExpression(expression *schema.TypeExpression, source, offset ast.Expr) ast.Expr {
	bytesAt := func(length uint32) ast.Expr {
		return sliceOf(source, offset, binaryExpression(offset, token.ADD, integer(length)))
	}
	switch expression.Kind {
	case schema.TypeScalar:
		return readScalarExpression(expression.Scalar, source, offset)
	case schema.TypeNamed:
		if declaration, ok := e.isEnum(expression.Name); ok {
			value := readScalarExpression(declaration.Underlying, source, offset)
			return invoke(identifier(e.typeReference(declaration.Name)), value)
		}
		if declaration, ok := e.isStruct(expression.Name); ok {
			rawType := pointerTo(arrayOf(integer(declaration.Size), byteID))
			raw := invoke(parenthesised(rawType), bytesAt(declaration.Size))
			view := composite(identifier(e.scopedType(declaration.Name)+viewSuffix), keyed(rawID, raw))
			return invoke(selector(view, symbolDecode))
		}
	case schema.TypeArray:
		if expression.Element.Kind == schema.TypeScalar && expression.Element.Scalar == schema.ScalarU8 {
			return invoke(arrayOf(integer(expression.ArrayLength), uint8ID), bytesAt(expression.ArrayLength))
		}
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
	}
	return integer(0)
}

// decodeStructFieldExpression selects a direct read or nested decode for a struct field.
//
// Takes name (string) which supplies the exported field name.
// Takes expression (*schema.TypeExpression) which describes the field type.
//
// Returns ast.Expr which reads the field from the view.
func (e *emitter) decodeStructFieldExpression(name string, expression *schema.TypeExpression) ast.Expr {
	value := invoke(selector(viewReceiverID, name))
	if expression.Kind == schema.TypeNamed {
		if _, ok := e.isStruct(expression.Name); ok {
			return invoke(selector(value, symbolDecode))
		}
	}
	return value
}

// unionFitsSlabs reports whether the schema declares every slab a union payload needs.
//
// An unused union can name strings or blobs without requiring their slabs. Such a union
// still gets a Go type but no wire helpers.
//
// Takes declaration (*schema.UnionDeclaration) which defines the union variants.
//
// Returns bool which is false when a payload needs a slab the schema does not use.
func (e *emitter) unionFitsSlabs(declaration *schema.UnionDeclaration) bool {
	return (e.schema.UsesStrings || !unionHasStringVariant(declaration)) && (e.schema.UsesBlobs || !unionNeedsBlobSlab(declaration))
}

// emitUnionView generates a tagged union view and its decoder.
//
// Takes declaration (*schema.UnionDeclaration) which defines the union variants.
func (e *emitter) emitUnionView(declaration *schema.UnionDeclaration) {
	unionName := e.scopedType(declaration.Name)
	viewName := unionName + viewSuffix
	tagType := unionTagType(unionName)
	e.beginType(viewName, structOf(nil), false)
	e.member(parameter(pointerTo(identifier(e.documentType())), "document"))
	e.member(parameter(uint32ID, "payload"))
	e.member(parameter(identifier(tagType), "tag"))
	e.end()

	e.function("Tag", parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(identifier(tagType)))), blockOf(giveBack(viewTag)))
	e.function(
		"IsPresent", parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(boolID))),
		blockOf(giveBack(binaryExpression(viewTag, token.NEQ, identifier(unionTagConstant(unionName, "None"))))),
	)

	for index := range declaration.Variants {
		e.emitUnionVariantViewMethods(unionName, viewName, &declaration.Variants[index])
	}

	e.emitUnionDecodeMethod(declaration, viewName)
}

// emitUnionVariantViewMethods generates typed accessors for one union variant.
//
// Takes unionName (string) which names the generated union type.
// Takes viewName (string) which names the generated view type.
// Takes variant (*schema.UnionVariant) which describes the variant and its payload.
func (e *emitter) emitUnionVariantViewMethods(unionName, viewName string, variant *schema.UnionVariant) {
	tagConstant := unionTagConstant(unionName, variant.Name)
	switch variant.PayloadKind {
	case schema.UnionPayloadUnit:
		e.function(
			symbolUnionAccessor+variant.Name, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(boolID))),
			blockOf(giveBack(binaryExpression(viewTag, token.EQL, identifier(tagConstant)))),
		)
	case schema.UnionPayloadScalar:
		e.emitUnionScalarAccessor(viewName, variant, tagConstant)
	case schema.UnionPayloadEnum:
		enumName := e.typeReference(variant.Payload.Name)
		e.beginFunction(symbolUnionAccessor+variant.Name, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(identifier(enumName)),
			parameter(boolID))))
		e.add(returnIf(binaryExpression(viewTag, token.NEQ, identifier(tagConstant)), integer(0), falseID))
		e.add(giveBack(invoke(identifier(enumName), viewPayload), trueID))
		e.end()
	case schema.UnionPayloadString:
		e.emitUnionStringAccessors(viewName, variant.Name, tagConstant)
	case schema.UnionPayloadBytes:
		if e.scope.surface.accessor(AccessorReference) {
			e.emitUnionReferenceAccessor(viewName, variant.Name, tagConstant)
		}
		e.beginFunction(symbolUnionAccessor+variant.Name, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(byteSliceType()), parameter(boolID))))
		e.add(returnIf(binaryExpression(viewTag, token.NEQ, identifier(tagConstant)), nilID, falseID))
		e.add(giveBack(invoke(selector(viewDocument, "BlobBytes"), viewPayload), trueID))
		e.end()
	case schema.UnionPayloadRecord:
		recordName := variant.Payload.Name
		childView := e.scopedType(recordName) + viewSuffix
		e.beginFunction(symbolUnionAccessor+variant.Name, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil,
			parameters(parameter(identifier(childView)), parameter(boolID))))
		e.add(returnIf(binaryExpression(viewTag, token.NEQ, identifier(tagConstant)), composite(identifier(childView)), falseID))
		e.add(giveBack(invoke(selector(viewDocument, symbolRecordGetter+recordName), binaryExpression(viewPayload, token.SUB, integer(1))), trueID))
		e.end()
	case schema.UnionPayloadValue:
		e.beginFunction(symbolUnionAccessor+variant.Name, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil,
			parameters(parameter(wireValueViewType), parameter(boolID))))
		e.add(returnIf(binaryExpression(viewTag, token.NEQ, identifier(tagConstant)), composite(wireValueViewType), falseID))
		e.add(giveBack(invoke(selector(viewDocument, symbolValueViewMethod), viewPayload), trueID))
		e.end()
	}
}

// emitUnionScalarAccessor generates a checked getter for an inline scalar variant.
//
// Takes viewName (string) which names the generated view type.
// Takes variant (*schema.UnionVariant) which describes the variant and its payload.
// Takes tagConstant (string) which names the tag that activates the variant.
func (e *emitter) emitUnionScalarAccessor(viewName string, variant *schema.UnionVariant, tagConstant string) {
	kind := variant.Payload.Scalar
	goType := kind.GoType()
	e.beginFunction(symbolUnionAccessor+variant.Name, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(e.expression(goType)), parameter(boolID))))
	zero := zeroLiteral
	if kind == schema.ScalarBool {
		zero = "false"
	}
	e.add(returnIf(binaryExpression(viewTag, token.NEQ, identifier(tagConstant)), e.expression(zero), falseID))
	switch kind {
	case schema.ScalarBool:
		e.add(giveBack(binaryExpression(viewPayload, token.NEQ, integer(0)), trueID))
	case schema.ScalarF32:
		e.add(giveBack(invoke(selector(identifier("math"), "Float32frombits"), viewPayload), trueID))
	case schema.ScalarU8, schema.ScalarI8, schema.ScalarU16, schema.ScalarI16, schema.ScalarU32, schema.ScalarI32:
		e.add(giveBack(invoke(e.expression(goType), viewPayload), trueID))
	case schema.ScalarNone, schema.ScalarU64, schema.ScalarI64, schema.ScalarF64:
		e.add(giveBack(integer(0), trueID))
	}
	e.end()
}

// emitUnionStringAccessors generates reference, byte and string accessors for a union
// variant.
//
// Takes viewName (string) which names the generated view type.
// Takes variantName (string) which names the string variant.
// Takes tagConstant (string) which names the tag that activates the variant.
func (e *emitter) emitUnionStringAccessors(viewName, variantName, tagConstant string) {
	if e.scope.surface.accessor(AccessorReference) {
		e.emitUnionReferenceAccessor(viewName, variantName, tagConstant)
	}
	if e.scope.surface.accessor(AccessorBytes) {
		e.beginFunction(symbolUnionAccessor+variantName+"Bytes", parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil,
			parameters(parameter(byteSliceType()), parameter(boolID))))
		e.add(returnIf(binaryExpression(viewTag, token.NEQ, identifier(tagConstant)), nilID, falseID))
		e.add(giveBack(invoke(selector(viewDocument, symbolStringBytes), viewPayload), trueID))
		e.end()
	}
	e.beginFunction(symbolUnionAccessor+variantName, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(stringID), parameter(boolID))))
	e.add(returnIf(binaryExpression(viewTag, token.NEQ, identifier(tagConstant)), quoted(""), falseID))
	e.add(giveBack(invoke(stringID, invoke(selector(viewDocument, symbolStringBytes), viewPayload)), trueID))
	e.end()
	if !e.scope.surface.accessor(AccessorPinned) {
		return
	}
	e.beginFunction(symbolUnionAccessor+variantName+"Pinned", parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(stringID), parameter(boolID))))
	e.add(returnIf(binaryExpression(viewTag, token.NEQ, identifier(tagConstant)), quoted(""), falseID))
	e.add(giveBack(invoke(wireBytesToStringPinned, invoke(selector(viewDocument, symbolStringBytes), viewPayload)), trueID))
	e.end()
}

// emitUnionReferenceAccessor generates the raw slab reference accessor of a string or
// bytes union variant.
//
// Takes viewName (string) which names the generated view type.
// Takes variantName (string) which names the variant.
// Takes tagConstant (string) which names the tag that activates the variant.
func (e *emitter) emitUnionReferenceAccessor(viewName, variantName, tagConstant string) {
	e.beginFunction(symbolUnionAccessor+variantName+"Reference", parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(uint32ID), parameter(boolID))))
	e.add(returnIf(binaryExpression(viewTag, token.NEQ, identifier(tagConstant)), integer(0), falseID))
	e.add(giveBack(viewPayload, trueID))
	e.end()
}

// emitRootView generates a root view, its accessors and any requested decoder.
//
// Fixed roots store only the record bytes. Other root views retain the depth limit used
// to open the frame for JSON output.
func (e *emitter) emitRootView() {
	root := e.root
	viewName := e.rootName + viewSuffix
	if e.fixedLeafView() {
		e.beginType(viewName, structOf(nil), false)
		if len(root.Epochs) == 1 {
			e.member(parameter(pointerTo(arrayOf(integer(root.Epoch0Stride), byteID)), rawID.Name))
		} else {
			e.member(parameter(byteSliceType(), rawID.Name))
		}
		e.end()
		e.emitRecordFieldGetters(root, viewName, true)
		e.emitRecordDecodeMethod(root, viewName, true)
		return
	}
	e.beginType(viewName, structOf(nil), false)
	if e.multiRoot() {
		e.member(parameter(pointerTo(arrayOf(integer(root.Epoch0Stride), byteID)), rawID.Name))
		e.member(parameter(identifier(e.documentType()), symbolDoc))
		e.end()
		e.emitRootForwardingMethods(viewName)
		e.emitRecordFieldGetters(root, viewName, true)
		e.emitRecordDecodeMethod(root, viewName, true)
		return
	}
	e.member(parameter(pointerTo(arrayOf(integer(root.Epoch0Stride), byteID)), rawID.Name))
	e.emitDocumentFields()
	if root.InCyclicSCC {
		e.member(parameterIndex())
	}
	e.member(parameter(uint32ID, maxDepthID.Name))
	e.emitDocumentFlagFields()
	e.end()

	if root.InCyclicSCC {
		e.function(symbolRecordIndex, viewReceiver(viewName, false), signature(nil, parameters(parameter(uint32ID))),
			blockOf(giveBack(selector(viewReceiverID, indexID.Name))))
	}

	e.emitRootSlabHelpers(viewName)
	e.emitRootRecordAccessors(viewName)
	e.emitRecordFieldGetters(root, viewName, true)
	e.emitRecordDecodeMethod(root, viewName, true)
}

// needsDocumentView checks whether a multi-root schema needs shared frame storage.
//
// Returns bool which is true for a non-fixed root, a child record or a union with a view.
func (e *emitter) needsDocumentView() bool {
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if !record.Synthetic && !record.IsRoot {
			return true
		}
	}
	for index := range e.schema.Unions {
		if e.unionFitsSlabs(&e.schema.Unions[index]) {
			return true
		}
	}
	needed := false
	e.forEachRoot(func() {
		if !e.fixedLeafView() {
			needed = true
		}
	})
	return needed
}

// emitRootForwardingMethods emits only the slab, count and DAG methods reachable from the
// selected root of a multi-root schema.
//
// Takes viewName (string) which names the generated root view type.
func (e *emitter) emitRootForwardingMethods(viewName string) {
	receiver := parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name))
	doc := selector(viewReceiverID, symbolDoc)
	if e.rootHasStrings() {
		e.function(
			symbolStringBytes, receiver,
			signature(parameters(parameterReference()), parameters(parameter(byteSliceType()))),
			blockOf(giveBack(invoke(selector(doc, symbolStringBytes), referenceID))),
		)
		e.function(
			"CloneStringSlab", receiver,
			signature(nil, parameters(parameter(selector(wireID, "DetachedStrings")))),
			blockOf(giveBack(invoke(selector(doc, "CloneStringSlab")))),
		)
	}
	if e.rootHasBlobs() {
		e.function(
			symbolBlobBytes, receiver,
			signature(parameters(parameterReference()), parameters(parameter(byteSliceType()))),
			blockOf(giveBack(invoke(selector(doc, symbolBlobBytes), referenceID))),
		)
	}
	e.emitRootRecordForwardingMethods(receiver, doc)
	if !e.scope.surface.accessor(AccessorCounts) {
		return
	}
	for _, sectionIndex := range e.scopedSections() {
		section := &e.schema.Sections[sectionIndex]
		if name, ok := e.schema.ElementCountName(section); ok {
			e.function(name, receiver, signature(nil, parameters(parameter(intID))), blockOf(giveBack(invoke(selector(doc, name)))))
		}
	}
}

// emitRootRecordForwardingMethods forwards reachable DAG accessors and record counts to
// the shared document.
//
// Takes receiver ([]*ast.Field) which declares the root view receiver.
// Takes doc (ast.Expr) which selects the root view's document.
func (e *emitter) emitRootRecordForwardingMethods(receiver []*ast.Field, doc ast.Expr) {
	for _, recordIndex := range e.scopedRecords() {
		record := &e.schema.Records[recordIndex]
		if record.Synthetic || isDirectRoot(record) {
			continue
		}
		if record.Graph == schema.GraphDAG {
			countName := schema.RecordCountName(record.Name)
			scopedRecord := e.scopedType(record.Name)
			e.function(countName, receiver, signature(nil, parameters(parameter(intID))), blockOf(giveBack(invoke(selector(doc, countName)))))
			e.function(
				record.Name+symbolElementAt, receiver,
				signature(parameters(parameterIntIndex()), parameters(parameter(identifier(scopedRecord+viewSuffix)))),
				blockOf(giveBack(invoke(selector(doc, record.Name+symbolElementAt), indexID))),
			)
			e.function(
				"Walk"+record.Name, receiver,
				signature(
					parameters(parameter(signature(parameters(parameterIndex(), parameter(identifier(scopedRecord+viewSuffix), "node")), parameters(parameter(errorID))), symbolVisitParam)),
					parameters(parameter(errorID)),
				),
				blockOf(giveBack(invoke(selector(doc, "Walk"+record.Name), identifier(symbolVisitParam)))),
			)
			continue
		}
		if e.scope.surface.accessor(AccessorCounts) {
			countName := schema.RecordCountName(record.Name)
			e.function(countName, receiver, signature(nil, parameters(parameter(intID))), blockOf(giveBack(invoke(selector(doc, countName)))))
		}
	}
}

// emitDocumentFields declares the frame buffer, the slab regions and the verified section
// table that root views and the shared document hold.
func (e *emitter) emitDocumentFields() {
	e.member(parameterBuffer())
	if e.hasString {
		e.member(parameter(byteSliceType(), symbolStringOffsets))
		e.member(parameter(byteSliceType(), symbolStringData))
	}
	if e.hasBlob {
		e.member(parameter(byteSliceType(), symbolBlobOffsets))
		e.member(parameter(byteSliceType(), symbolBlobData))
	}
	if e.schema.UsesValue {
		e.member(parameter(wireValueTableType, symbolValueTableField))
	}
	e.member(parameter(arrayOf(identifier(e.internalSymbol("SlotCount")), identifier(e.sharedSymbol("SectionMeta"))), sectionsID.Name))
}

// emitDocumentFlagFields declares flags for slabs with 16-bit offsets.
func (e *emitter) emitDocumentFlagFields() {
	if e.hasString {
		e.member(parameter(boolID, "stringOffsets16"))
	}
	if e.hasBlob {
		e.member(parameter(boolID, "blobOffsets16"))
	}
}

// emitDocumentView generates the shared frame state held by non-fixed root views.
//
// Child views reference the same document type for every root. Sections unreachable from
// a root have empty directory entries.
func (e *emitter) emitDocumentView() {
	documentName := e.documentType()
	e.beginType(documentName, structOf(nil), false)
	e.emitDocumentFields()
	e.member(parameter(uint32ID, maxDepthID.Name))
	e.emitDocumentFlagFields()
	e.end()

	e.emitRootSlabHelpers(documentName)
	e.emitRootRecordAccessors(documentName)
}

// emitRootSlabHelpers generates string and blob slab accessors used by the schema.
//
// Takes viewName (string) which names the generated view type.
func (e *emitter) emitRootSlabHelpers(viewName string) {
	if e.hasString {
		e.emitRootStringSlabHelpers(viewName)
	}
	if e.hasBlob {
		e.emitRootBlobSlabHelpers(viewName)
	}
	if e.schema.UsesValue {
		e.emitRootValueHelpers(viewName)
	}
}

// emitRootStringSlabHelpers generates string accessors and the optional string decoder.
//
// Takes viewName (string) which names the view that holds the slab.
func (e *emitter) emitRootStringSlabHelpers(viewName string) {
	stringSection := &e.schema.Sections[e.stringSlot]
	receiver := parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name))
	e.beginFunction(symbolStringBytes, receiver, signature(parameters(parameterReference()), parameters(parameter(byteSliceType()))))
	e.emitSlabBytesLookup(stringSection, "stringOffsets16", symbolStringOffsets, symbolStringData)
	e.end()

	if e.scope.surface.decode() {
		e.emitStringDecoder(viewName)
	}
	e.beginFunction("CloneStringSlab", receiver, signature(nil, parameters(parameter(selector(wireID, "DetachedStrings")))))
	e.add(set(sectionIdentifier, token.DEFINE, indexed(viewSections, identifier(e.slotConstant(stringSection)))))
	e.begin(when(binaryExpression(unary(token.NOT, selector(sectionIdentifier, symbolPresent)), token.LOR, binaryExpression(selector(sectionIdentifier, metaCount), token.EQL, integer(0)))))
	e.add(giveBack(composite(selector(wireID, "DetachedStrings"))))
	e.end()
	e.add(set(offsetID, token.DEFINE, asUint64(selector(sectionIdentifier, metaOffset))))
	e.add(giveBack(invoke(
		selector(wireID, "CloneVerifiedStringSlabWithFlags"),
		sliceOf(selector(viewReceiverID, bufferID.Name), offsetID, binaryExpression(offsetID, token.ADD, asUint64(selector(sectionIdentifier, metaByteLength)))),
		selector(sectionIdentifier, metaCount), selector(sectionIdentifier, metaFlags),
	)))
	e.end()
}

// emitRootBlobSlabHelpers generates BlobBytes and the optional blob decoder.
//
// Takes viewName (string) which names the view that holds the slab.
func (e *emitter) emitRootBlobSlabHelpers(viewName string) {
	blobSection := &e.schema.Sections[e.blobSlot]
	receiver := parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name))
	e.beginFunction(symbolBlobBytes, receiver, signature(parameters(parameterReference()), parameters(parameter(byteSliceType()))))
	e.emitSlabBytesLookup(blobSection, "blobOffsets16", symbolBlobOffsets, symbolBlobData)
	e.end()
	if e.scope.surface.decode() {
		e.emitBlobDecoder(viewName)
	}
}

// emitSlabBytesLookup generates a lookup that returns a borrowed slice with no spare
// capacity so appending cannot overwrite the next entry.
//
// Takes section (*schema.ResolvedSection) which supplies the slab slot constant.
// Takes flagField (string) which names the flag for 16-bit offsets.
// Takes offsetsField (string) which names the slab offset table.
// Takes dataField (string) which names the slab payload.
func (e *emitter) emitSlabBytesLookup(section *schema.ResolvedSection, flagField, offsetsField, dataField string) {
	e.add(ifStatement(
		increment(referenceID, token.DEC),
		binaryExpression(referenceID, token.GEQ, selector(indexed(viewSections, identifier(e.slotConstant(section))), metaCount)),
		blockOf(giveBack(nilID)),
		nil,
	))
	e.begin(when(selector(viewReceiverID, flagField)))
	e.add(set(
		pairID, token.DEFINE,
		invoke(littleEndianUint32, sliceOf(selector(viewReceiverID, offsetsField), binaryExpression(referenceID, token.MUL, integer(size2)), nil)),
	))
	e.add(giveBack(sliceOf(
		selector(viewReceiverID, dataField),
		invoke(uint16ID, pairID),
		binaryExpression(pairID, token.SHR, integer(size16)),
		binaryExpression(pairID, token.SHR, integer(size16)),
	)))
	e.end()
	e.add(set(
		pairID, token.DEFINE,
		invoke(littleEndianUint64, sliceOf(selector(viewReceiverID, offsetsField), binaryExpression(referenceID, token.MUL, integer(size4)), nil)),
	))
	e.add(giveBack(sliceOf(
		selector(viewReceiverID, dataField),
		asUint32(pairID),
		binaryExpression(pairID, token.SHR, integer(floatBits32)),
		binaryExpression(pairID, token.SHR, integer(floatBits32)),
	)))
}

// emitBlobDecoder generates a decoder that returns nil for a zero reference or an empty
// blob.
//
// The decoder copies the blob unless an arena is available. Arena slices have no spare
// capacity, so appending cannot overwrite the next blob.
//
// Takes viewName (string) which names the generated view type.
func (e *emitter) emitBlobDecoder(viewName string) {
	e.rocqInlineWithCallers("pwkDecodeBlob")
	e.beginFunction(
		"pwkDecodeBlob", parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name)),
		signature(parameters(parameter(byteSliceType(), arenaParameter), parameterReference()), parameters(parameter(byteSliceType(), outputID.Name))),
	)
	e.add(returnIf(binaryExpression(referenceID, token.EQL, integer(0))))
	e.emitSlabStartEndLookup("blobOffsets16", symbolBlobOffsets)
	e.add(returnIf(
		binaryExpression(binaryExpression(identifier(arenaParameter), token.NEQ, nilID), token.LAND, binaryExpression(referenceID, token.LSS, endID)),
		sliceOf(identifier(arenaParameter), referenceID, endID, endID),
	))
	e.add(giveBack(spreadCall(appendID, outputID, sliceOf(selector(viewReceiverID, symbolBlobData), referenceID, endID))))
	e.end()
}

// emitStringDecoder generates a decoder that reads strings from an arena or copies each
// string when no arena is available.
//
// Takes viewName (string) which names the generated view type.
func (e *emitter) emitStringDecoder(viewName string) {
	e.rocqInlineWithCallers(symbolPeriwinkleDecodeString)
	e.rocqLine("borrows arena claim=P-CODEGEN-PERF")
	e.beginFunction(
		symbolPeriwinkleDecodeString, parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name)),
		signature(parameters(parameter(stringID, arenaParameter), parameterReference()), parameters(parameter(stringID))),
	)
	e.begin(when(binaryExpression(referenceID, token.EQL, integer(0))))
	e.add(giveBack(quoted("")))
	e.end()
	e.emitSlabStartEndLookup("stringOffsets16", symbolStringOffsets)
	e.begin(when(binaryExpression(identifier(arenaParameter), token.NEQ, quoted(""))))
	e.add(giveBack(sliceOf(identifier(arenaParameter), referenceID, endID)))
	e.end()
	e.add(giveBack(invoke(stringID, sliceOf(selector(viewReceiverID, symbolStringData), referenceID, endID))))
	e.end()
}

// emitSlabStartEndLookup replaces the one-based reference with the entry's start offset
// and sets its exclusive end offset.
//
// Takes flagField (string) which names the flag for 16-bit offsets.
// Takes offsetsField (string) which names the slab offset table.
func (e *emitter) emitSlabStartEndLookup(flagField, offsetsField string) {
	e.add(increment(referenceID, token.DEC))
	e.add(local(token.VAR, endID.Name, uint32ID))
	e.begin(when(selector(viewReceiverID, flagField)))
	e.add(set(
		pairID, token.DEFINE,
		invoke(
			littleEndianUint32,
			sliceOf(selector(viewReceiverID, offsetsField), binaryExpression(referenceID, token.MUL, integer(size2)), nil),
		),
	))
	e.add(multiSet(expressions(referenceID, endID), token.ASSIGN, binaryExpression(pairID, token.AND, hexInteger(uint16Mask)), binaryExpression(pairID, token.SHR, integer(size16))))
	e.otherwise(nil)
	e.add(set(
		pairID, token.DEFINE,
		invoke(
			littleEndianUint64,
			sliceOf(selector(viewReceiverID, offsetsField), binaryExpression(referenceID, token.MUL, integer(size4)), nil),
		),
	))
	e.add(multiSet(expressions(referenceID, endID), token.ASSIGN, asUint32(pairID), asUint32(binaryExpression(pairID, token.SHR, integer(floatBits32)))))
	e.end()
}

// emitRootRecordAccessors generates record lookups and DAG traversals on the root view.
//
// Takes viewName (string) which names the generated view type.
func (e *emitter) emitRootRecordAccessors(viewName string) {
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if record.Synthetic || isDirectRoot(record) {
			continue
		}
		section := &e.schema.Sections[record.Slot]
		scopedRecord := e.scopedType(record.Name)
		if e.scope.surface.accessor(AccessorCounts) && record.Graph != schema.GraphDAG {
			e.emitRecordCount(viewName, record, section)
		}
		if record.IsRoot {
			e.emitCyclicRootRecordAccessors(viewName, record, section)
			continue
		}
		e.rocqInlineWithCallers(symbolRecordGetter + record.Name)
		e.rocqLine(viewAllocatesNone)
		e.beginFunction(
			symbolRecordGetter+record.Name, parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name)),
			signature(parameters(parameterIndex()), parameters(parameter(identifier(scopedRecord+viewSuffix)))),
		)
		if len(record.Epochs) > 1 {
			e.add(set(sectionIdentifier, token.DEFINE, unary(token.AND, indexed(viewSections, identifier(e.slotConstant(section))))))
			e.add(set(offsetID, token.DEFINE, recordOffset(sectionIdentifier)))
			e.add(giveBack(composite(
				identifier(scopedRecord+viewSuffix), keyed(documentID, viewReceiverID),
				keyed(rawID, invoke(parenthesised(pointerTo(arrayOf(integer(record.Epoch0Stride), byteID))), sliceOf(selector(viewReceiverID, bufferID.Name), offsetID, nil))),
				keyed(offsetID, asUint32(offsetID)), keyed(indexID, indexID), keyed(strideID, selector(sectionIdentifier, metaStride)),
			)))
		} else {
			e.add(giveBack(composite(
				identifier(scopedRecord+viewSuffix), keyed(documentID, viewReceiverID),
				keyed(
					rawID,
					invoke(
						parenthesised(pointerTo(arrayOf(integer(record.Epoch0Stride), byteID))),
						sliceOf(selector(viewReceiverID, bufferID.Name), recordOffset(indexed(viewSections, identifier(e.slotConstant(section)))), nil),
					),
				),
				keyed(indexID, indexID),
			)))
		}
		e.end()

		if record.Graph == schema.GraphDAG {
			e.emitDAGWalkerMethods(viewName, record, section)
		}
	}
	if e.scope.surface.accessor(AccessorCounts) {
		e.emitVectorElementCounts(viewName)
	}
}

// emitVectorElementCounts generates counts for vector fields across all records in a
// frame.
//
// Synthetic map entries have no public accessors.
//
// Takes viewName (string) which names the generated view type.
func (e *emitter) emitVectorElementCounts(viewName string) {
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		name, ok := e.schema.ElementCountName(section)
		if !ok {
			continue
		}
		e.emitSectionCountAccessor(viewName, name, section)
	}
}

// emitSectionCountAccessor generates a root view method that returns the entry count of
// one section from the verified section table.
//
// Takes viewName (string) which names the generated view type.
// Takes name (string) which is the method name.
// Takes section (*schema.ResolvedSection) which is the counted section.
func (e *emitter) emitSectionCountAccessor(viewName, name string, section *schema.ResolvedSection) {
	e.rocqInlineWithCallers(name)
	e.rocqLine(viewAllocatesNone)
	e.beginFunction(name, parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name)), signature(nil, parameters(parameter(intID))))
	e.add(giveBack(invoke(intID, selector(indexed(viewSections, identifier(e.slotConstant(section))), metaCount))))
	e.end()
}

// emitRecordCount generates a frame-wide record count that returns zero for a missing
// section.
//
// Takes viewName (string) which names the generated view type.
// Takes record (*schema.RecordDeclaration) which declares the counted record.
// Takes section (*schema.ResolvedSection) which holds the record's section.
func (e *emitter) emitRecordCount(viewName string, record *schema.RecordDeclaration, section *schema.ResolvedSection) {
	e.emitSectionCountAccessor(viewName, schema.RecordCountName(record.Name), section)
}

// emitCyclicRootRecordAccessors generates child lookups for a recursive root.
//
// pwkSeek reuses a view in place. pwkGet copies the document metadata, so its child view
// can outlive the parent while the frame buffer remains valid.
//
// Takes viewName (string) which names the root view type.
// Takes record (*schema.RecordDeclaration) which describes the root record.
// Takes section (*schema.ResolvedSection) which describes the root record table.
func (e *emitter) emitCyclicRootRecordAccessors(viewName string, record *schema.RecordDeclaration, section *schema.ResolvedSection) {
	if e.scope.emitRocqDirectives {
		e.rocqLine("inline claim=P-CODEGEN-PERF")
		e.rocqLine(viewAllocatesNone)
	}
	e.beginFunction(
		symbolRecordSeek+record.Name, parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name)),
		signature(parameters(parameterIndex()), nil),
	)
	e.add(set(selector(viewReceiverID, "index"), token.ASSIGN, indexID))
	e.add(set(
		selector(viewReceiverID, rawID.Name), token.ASSIGN,
		invoke(
			parenthesised(pointerTo(arrayOf(integer(record.Epoch0Stride), byteID))),
			sliceOf(selector(viewReceiverID, bufferID.Name), recordOffset(indexed(viewSections, identifier(e.slotConstant(section)))), nil),
		),
	))
	e.end()

	e.beginFunction(
		symbolRecordGetter+record.Name, parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name)),
		signature(parameters(parameterIndex()), parameters(parameter(identifier(viewName)))),
	)
	e.add(set(childID, token.DEFINE, pointerTo(viewReceiverID)))
	e.add(evaluate(invoke(selector(childID, symbolRecordSeek+record.Name), indexID)))
	e.add(giveBack(childID))
	e.end()

	if record.Graph == schema.GraphDAG {
		e.emitDAGWalkerMethods(viewName, record, section)
	}
}

// emitDAGWalkerMethods generates node counts, indexed lookups and a topological walk.
//
// Takes viewName (string) which names the generated view type.
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes section (*schema.ResolvedSection) which describes the section containing the DAG
// nodes.
func (e *emitter) emitDAGWalkerMethods(viewName string, record *schema.RecordDeclaration, section *schema.ResolvedSection) {
	slot := e.slotConstant(section)
	scopedRecord := e.scopedType(record.Name)
	countName := schema.RecordCountName(record.Name)
	e.function(
		countName, parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name)), signature(nil, parameters(parameter(intID))),
		blockOf(giveBack(verifiedCount(selector(indexed(viewSections, identifier(slot)), metaCount)))),
	)
	e.beginFunction(
		record.Name+symbolElementAt, parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name)),
		signature(parameters(parameterIntIndex()), parameters(parameter(identifier(scopedRecord+viewSuffix)))),
	)
	e.emitIndexCheck(selector(indexed(viewSections, identifier(slot)), metaCount))
	e.add(giveBack(invoke(selector(viewReceiverID, symbolRecordGetter+record.Name), asUint32(indexID))))
	e.end()
	e.beginFunction(
		"Walk"+record.Name, parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name)),
		signature(
			parameters(parameter(signature(parameters(parameterIndex(), parameter(identifier(scopedRecord+viewSuffix), "node")), parameters(parameter(errorID))), symbolVisitParam)),
			parameters(parameter(errorID)),
		),
	)
	e.add(set(countID, token.DEFINE, selector(indexed(viewSections, identifier(slot)), metaCount)))
	e.begin(rangeLoop(indexID, nil, countID, blockOf()))
	e.begin(ifStatement(
		set(errID, token.DEFINE, invoke(identifier(symbolVisitParam), indexID, invoke(selector(viewReceiverID, symbolRecordGetter+record.Name), indexID))),
		errNotNil(), blockOf(), nil,
	))
	e.add(giveBack(errID))
	e.end()
	e.end()
	e.add(giveBack(nilID))
	e.end()
}

// emitChildRecordView generates a child record view and its methods.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
func (e *emitter) emitChildRecordView(record *schema.RecordDeclaration) {
	scopedRecord := e.scopedType(record.Name)
	viewName := scopedRecord + viewSuffix
	e.beginType(viewName, structOf(nil), false)
	e.member(parameter(pointerTo(identifier(e.documentType())), "document"))
	e.member(parameter(pointerTo(arrayOf(integer(record.Epoch0Stride), byteID)), rawID.Name))
	if len(record.Epochs) > 1 {
		e.member(parameter(uint32ID, offsetID.Name))
		e.member(parameterIndex())
		e.member(parameter(uint32ID, strideID.Name))
	} else {
		e.member(parameterIndex())
	}
	e.end()

	e.function(symbolRecordIndex, viewReceiver(viewName, false), signature(nil, parameters(parameter(uint32ID))),
		blockOf(giveBack(selector(viewReceiverID, indexID.Name))))

	e.emitRecordFieldGetters(record, viewName, false)
	e.emitRecordDecodeMethod(record, viewName, false)
}

// viewReceiver declares the receiver of a generated view method.
//
// Takes name (string) which names the view type.
// Takes pointer (bool) which selects a pointer receiver.
//
// Returns []*ast.Field which declares v with the requested type.
func viewReceiver(name string, pointer bool) []*ast.Field {
	var view ast.Expr = identifier(name)
	if pointer {
		view = pointerTo(view)
	}
	return parameters(parameter(view, viewReceiverID.Name))
}

// zeroStructView builds a readable view for a struct absent from an older record.
//
// Takes name (string) which names the struct view type.
// Takes size (uint32) which gives the inline size in bytes.
//
// Returns ast.Expr which constructs the view over zeroed bytes.
func zeroStructView(name string, size uint32) ast.Expr {
	return composite(identifier(name), keyed(rawID, invoke(newID, arrayOf(integer(size), byteID))))
}

// recordOffset builds the byte offset of record index within a record table.
//
// The getters inline the expression rather than binding the section and offset to locals,
// which keeps them cheap enough for their callers to stay inlinable.
//
// Takes section (ast.Expr) which selects the table's section metadata.
//
// Returns ast.Expr which computes Offset + index*Stride in uint64.
func recordOffset(section ast.Expr) ast.Expr {
	return binaryExpression(asUint64(selector(section, metaOffset)), token.ADD, binaryExpression(asUint64(indexID), token.MUL, asUint64(selector(section, metaStride))))
}
