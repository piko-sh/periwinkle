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
	// symbolValueTableField names the wire.ValueTable field on root/document views.
	symbolValueTableField = "pwkValues"

	// symbolInitValues names the generated view helper initialising pwkValues.
	symbolInitValues = "pwkInitValues"

	// symbolValueViewMethod names the document helper returning wire.ValueView by ref.
	symbolValueViewMethod = "pwkValueView"

	// symbolValueVerifier names the wire.ValueVerifier local in generated verifiers.
	symbolValueVerifier = "pwkValueVerifier"

	// symbolValueCounts names the wire.ValueCounts field on generated encoders.
	symbolValueCounts = "valueCounts"

	// symbolValueWriter names the wire.ValueWriter field on generated encoders.
	symbolValueWriter = "valueWriter"

	// symbolValueNodesField names the Nodes field on wire.ValueTable and wire.ValueCounts.
	symbolValueNodesField = "Nodes"

	// symbolValueMapEntriesField names the MapEntries field on value structs.
	symbolValueMapEntriesField = "MapEntries"

	// vectorValuesPrefix prefixes deferred []value scratch slices on generated encoders.
	vectorValuesPrefix = "vecValues_"
)

var (
	// wireValueViewType references wire.ValueView.
	wireValueViewType = selector(wireID, "ValueView")

	// wireValueTableType references wire.ValueTable.
	wireValueTableType = selector(wireID, "ValueTable")

	// wireValueVerifierType references wire.ValueVerifier.
	wireValueVerifierType = selector(wireID, "ValueVerifier")

	// wireValueCountsType references wire.ValueCounts.
	wireValueCountsType = selector(wireID, "ValueCounts")

	// wireValueWriterType references wire.ValueWriter.
	wireValueWriterType = selector(wireID, "ValueWriter")

	// valueVerifierID names the wire.ValueVerifier local or parameter.
	valueVerifierID = identifier(symbolValueVerifier)
)

// emitRootValueHelpers generates pwkInitValues and pwkValueView on the root or document
// view when the schema uses the built-in value type.
//
// pwkInitValues copies the view's maxDepth into the value table, so callers set maxDepth
// first.
//
// Takes viewName (string) which names the view holding the frame slices.
func (e *emitter) emitRootValueHelpers(viewName string) {
	if !e.schema.UsesValue {
		return
	}
	receiver := parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name))
	nodeSlot := e.slotConstant(&e.schema.Sections[e.schema.ValueNodeSlot])
	mapSlot := e.slotConstant(&e.schema.Sections[e.schema.ValueMapSlot])
	stringSlot := e.slotConstant(&e.schema.Sections[e.stringSlot])
	blobSlot := e.slotConstant(&e.schema.Sections[e.blobSlot])

	e.beginFunction(symbolInitValues, receiver, signature(nil, nil))
	nodeMetaID := identifier("nodeMeta")
	mapMetaID := identifier("mapMeta")
	nodesID := identifier("nodes")
	mapEntriesID := identifier("mapEntries")
	e.add(set(nodeMetaID, token.DEFINE, indexed(viewSections, identifier(nodeSlot))))
	e.add(set(mapMetaID, token.DEFINE, indexed(viewSections, identifier(mapSlot))))
	e.add(local(token.VAR, nodesID.Name, byteSliceType()))
	e.begin(when(binaryExpression(selector(nodeMetaID, symbolPresent), token.LAND, binaryExpression(selector(nodeMetaID, metaByteLength), token.GTR, integer(0)))))
	e.add(set(nodesID, token.ASSIGN, sliceOf(
		selector(viewReceiverID, bufferID.Name),
		asUint64(selector(nodeMetaID, metaOffset)),
		binaryExpression(asUint64(selector(nodeMetaID, metaOffset)), token.ADD, asUint64(selector(nodeMetaID, metaByteLength))),
	)))
	e.end()
	e.add(local(token.VAR, mapEntriesID.Name, byteSliceType()))
	e.begin(when(binaryExpression(selector(mapMetaID, symbolPresent), token.LAND, binaryExpression(selector(mapMetaID, metaByteLength), token.GTR, integer(0)))))
	e.add(set(mapEntriesID, token.ASSIGN, sliceOf(
		selector(viewReceiverID, bufferID.Name),
		asUint64(selector(mapMetaID, metaOffset)),
		binaryExpression(asUint64(selector(mapMetaID, metaOffset)), token.ADD, asUint64(selector(mapMetaID, metaByteLength))),
	)))
	e.end()
	e.add(set(selector(viewReceiverID, symbolValueTableField), token.ASSIGN, composite(
		wireValueTableType,
		keyed(identifier(symbolValueNodesField), nodesID),
		keyed(identifier(symbolValueMapEntriesField), mapEntriesID),
		keyed(identifier("StringOffsets"), selector(viewReceiverID, symbolStringOffsets)),
		keyed(identifier("StringData"), selector(viewReceiverID, symbolStringData)),
		keyed(identifier("BlobOffsets"), selector(viewReceiverID, symbolBlobOffsets)),
		keyed(identifier("BlobData"), selector(viewReceiverID, symbolBlobData)),
		keyed(identifier("NodeCount"), selector(nodeMetaID, metaCount)),
		keyed(identifier("MapEntryCount"), selector(mapMetaID, metaCount)),
		keyed(identifier("StringCount"), selector(indexed(viewSections, identifier(stringSlot)), metaCount)),
		keyed(identifier("BlobCount"), selector(indexed(viewSections, identifier(blobSlot)), metaCount)),
		keyed(identifier("MaxDepth"), selector(viewReceiverID, maxDepthID.Name)),
		keyed(identifier("StringOffsets16"), selector(viewReceiverID, "stringOffsets16")),
		keyed(identifier("BlobOffsets16"), selector(viewReceiverID, "blobOffsets16")),
	)))
	e.end()

	e.beginFunction(symbolValueViewMethod, receiver, signature(parameters(parameterReference()), parameters(parameter(wireValueViewType))))
	e.add(giveBack(invoke(selector(wireID, "NewValueView"), unary(token.AND, selector(viewReceiverID, symbolValueTableField)), referenceID)))
	e.end()
}

// emitValueFieldGetters generates view accessors for a dynamic value or ?value field.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the dynamic value field.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
// Takes isRoot (bool) which selects the root view layout.
func (e *emitter) emitValueFieldGetters(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	receiver []*ast.Field,
	document ast.Expr,
	isRoot bool,
) {
	name := goName(field.Name)
	if field.Layout.HasBitmask {
		e.emitBitmaskHasMethod(record, field, receiver, isRoot)
		e.beginFunction(name, receiver, signature(nil, parameters(parameter(wireValueViewType), parameter(boolID))))
		sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, composite(wireValueViewType), falseID)
		e.emitReturnIfAbsent(record, field, sliceVariable, composite(wireValueViewType), falseID)
		referenceExpression := invoke(littleEndianUint32, sliceOf(sliceVariable, integer(relativeOffset), integer(relativeOffset+size4)))
		e.add(giveBack(invoke(selector(document, symbolValueViewMethod), referenceExpression), trueID))
		e.end()
		return
	}

	e.beginFunction(name, receiver, signature(nil, parameters(parameter(wireValueViewType))))
	sliceVariable, relativeOffset, _ := e.epochSlicePrep(record, field, isRoot, composite(wireValueViewType))
	referenceExpression := invoke(littleEndianUint32, sliceOf(sliceVariable, integer(relativeOffset), integer(relativeOffset+size4)))
	e.add(giveBack(invoke(selector(document, symbolValueViewMethod), referenceExpression)))
	e.end()
}

// emitValueSliceAccessors generates At and All accessors for a []value slice field.
//
// Takes name (string) which supplies the exported field name.
// Takes bounds (collectionBounds) which locates the elements in their vector section.
// Takes slot (string) which names the slot constant of the []value vector section.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitValueSliceAccessors(
	name string,
	bounds collectionBounds,
	slot string,
	receiver []*ast.Field,
	document ast.Expr,
) {
	e.beginFunction(name+symbolElementAt, receiver, signature(parameters(parameterIntIndex()), parameters(parameter(wireValueViewType))))
	e.emitIndexCheck(bounds.length)
	e.emitVectorOffset(bounds.start, slot, document, size4)
	referenceExpression := invoke(littleEndianUint32, sliceOf(selector(document, bufferID.Name), offsetID, binaryExpression(offsetID, token.ADD, integer(size4))))
	e.add(giveBack(invoke(selector(document, symbolValueViewMethod), referenceExpression)))
	e.end()
	e.emitSliceIterator(name, receiver, wireValueViewType)
}

// emitValueVerifierInit emits the wire.ValueVerifier setup after slab checks.
func (e *emitter) emitValueVerifierInit() {
	if !e.rootUsesValue() {
		return
	}
	nodeSlot := e.slotConstant(&e.schema.Sections[e.schema.ValueNodeSlot])
	mapSlot := e.slotConstant(&e.schema.Sections[e.schema.ValueMapSlot])
	stringSlot := e.slotConstant(&e.schema.Sections[e.stringSlot])
	blobSlot := e.slotConstant(&e.schema.Sections[e.blobSlot])

	e.add(local(token.VAR, symbolValueVerifier, wireValueVerifierType))
	nodeMetaID := identifier("pwkValueNodeMeta")
	mapMetaID := identifier("pwkValueMapMeta")
	nodesID := identifier("pwkValueNodes")
	mapEntriesID := identifier("pwkValueMapEntries")
	e.emitValueSectionSlice(nodeSlot, nodeMetaID, nodesID)
	e.emitValueSectionSlice(mapSlot, mapMetaID, mapEntriesID)

	stringMetaID := identifier("pwkValueStringMeta")
	stringOffsetsID := identifier("pwkValueStringOffsets")
	stringDataID := identifier("pwkValueStringData")
	stringOffsets16ID := identifier("pwkValueStringOffsets16")
	e.emitValueStringSlabSetup(stringSlot, stringMetaID, stringOffsetsID, stringDataID, stringOffsets16ID)

	var seenArgument ast.Expr = nilID
	if e.rootHasStrings() {
		seenArgument = seenID
	}
	tableID := identifier("pwkValueTable")
	e.add(set(tableID, token.DEFINE, composite(
		wireValueTableType,
		keyed(identifier(symbolValueNodesField), nodesID),
		keyed(identifier(symbolValueMapEntriesField), mapEntriesID),
		keyed(identifier("StringOffsets"), stringOffsetsID),
		keyed(identifier("StringData"), stringDataID),
		keyed(identifier("NodeCount"), selector(nodeMetaID, metaCount)),
		keyed(identifier("MapEntryCount"), selector(mapMetaID, metaCount)),
		keyed(identifier("StringCount"), selector(stringMetaID, metaCount)),
		keyed(identifier("BlobCount"), selector(indexed(sectionsID, identifier(blobSlot)), metaCount)),
		keyed(identifier("MaxDepth"), selector(limitsID, "MaxDepth")),
		keyed(identifier("StringOffsets16"), stringOffsets16ID),
	)))
	e.add(ifStatement(
		set(errID, token.DEFINE, invoke(selector(valueVerifierID, "Init"), unary(token.AND, tableID), limitsID, seenArgument)),
		errNotNil(),
		blockOf(giveBack(verificationFailure(wirePhaseRecords, integer(e.schema.ValueNodeSectionID), integer(0), integer(0), quoted("dynamic value section invalid"), errID))),
		nil,
	))
}

// emitValueStringSlabSetup emits the string slab slices that the value verifier reads.
//
// The generated code returns a verification failure when the slab cannot be split. The
// slices stay nil when the frame has no string slab.
//
// Takes stringSlot (string) which names the section slot constant.
// Takes stringMetaID (*ast.Ident) which names the section metadata variable.
// Takes stringOffsetsID (*ast.Ident) which names the offset table variable.
// Takes stringDataID (*ast.Ident) which names the string bytes variable.
// Takes stringOffsets16ID (*ast.Ident) which names the 16-bit offset flag variable.
func (e *emitter) emitValueStringSlabSetup(stringSlot string, stringMetaID, stringOffsetsID, stringDataID, stringOffsets16ID *ast.Ident) {
	stringOKID := identifier("pwkValueStringOK")
	e.add(set(stringMetaID, token.DEFINE, indexed(sectionsID, identifier(stringSlot))))
	e.add(local(token.VAR, stringOffsetsID.Name, byteSliceType()))
	e.add(local(token.VAR, stringDataID.Name, byteSliceType()))
	e.add(local(token.VAR, stringOffsets16ID.Name, boolID))
	e.add(local(token.VAR, stringOKID.Name, boolID))
	e.begin(when(selector(stringMetaID, symbolPresent)))
	e.add(set(stringOffsets16ID, token.ASSIGN, binaryExpression(binaryExpression(selector(stringMetaID, metaFlags), token.AND, wireSectionFlagOffsets16), token.NEQ, integer(0))))
	e.add(multiSet(expressions(stringOffsetsID, stringDataID, stringOKID), token.ASSIGN, invoke(selector(wireID, "TrustedSlabSlices"), bufferID, stringMetaID, stringOffsets16ID)))
	e.add(ifStatement(
		nil,
		unary(token.NOT, stringOKID),
		blockOf(giveBack(verificationFailure(
			wirePhaseRecords,
			integer(e.schema.ValueNodeSectionID),
			integer(0),
			integer(0),
			quoted("dynamic value string slab invalid"),
			selector(wireID, "ErrBoundsViolation"),
		))),
		nil,
	))
	e.end()
}

// emitValueSectionSlice extracts one present dynamic value section slice from buffer.
//
// Takes slot (string) which names the section slot constant.
// Takes metaID (*ast.Ident) which receives the section metadata.
// Takes sliceID (*ast.Ident) which receives the sliced bytes.
func (e *emitter) emitValueSectionSlice(slot string, metaID, sliceID *ast.Ident) {
	e.add(set(metaID, token.DEFINE, indexed(sectionsID, identifier(slot))))
	e.add(local(token.VAR, sliceID.Name, byteSliceType()))
	e.begin(when(binaryExpression(selector(metaID, symbolPresent), token.LAND, binaryExpression(selector(metaID, metaByteLength), token.GTR, integer(0)))))
	e.add(set(sliceID, token.ASSIGN, sliceOf(
		bufferID,
		asUint64(selector(metaID, metaOffset)),
		binaryExpression(asUint64(selector(metaID, metaOffset)), token.ADD, asUint64(selector(metaID, metaByteLength))),
	)))
	e.end()
}

// emitValueVerifierFinish checks for hidden cycles or depth violations in unvisited
// dynamic value nodes after all records are verified.
func (e *emitter) emitValueVerifierFinish() {
	if !e.rootUsesValue() {
		return
	}
	e.add(ifStatement(
		set(errID, token.DEFINE, invoke(selector(valueVerifierID, "Finish"))),
		errNotNil(),
		blockOf(giveBack(verificationFailure(wirePhaseRecords, integer(e.schema.ValueNodeSectionID), integer(0), integer(0), quoted("dynamic value graph invalid"), errID))),
		nil,
	))
}

// emitVerifyValueRef emits a valueVerifier.VerifyRef(referenceExpression) check returning
// a verification failure on error.
//
// Takes sectionID (uint16) which identifies the containing section in diagnostics.
// Takes offsetExpr (ast.Expr) which locates the failing field or element.
// Takes indexExpr (ast.Expr) which identifies the failing record or element index.
// Takes referenceExpression (ast.Expr) which evaluates to the 4-byte dynamic value
// reference.
func (e *emitter) emitVerifyValueRef(sectionID uint16, offsetExpr, indexExpr, referenceExpression ast.Expr) {
	blobSlot := e.slotConstant(&e.schema.Sections[e.blobSlot])
	nextCursorID := identifier("pwkValueBlobCursor")
	e.add(multiSet(
		expressions(nextCursorID, errID), token.DEFINE,
		invoke(selector(valueVerifierID, "VerifyRef"), referenceExpression, indexed(ownedCursorID, identifier(blobSlot))),
	))
	e.add(ifStatement(
		nil, errNotNil(),
		blockOf(giveBack(verificationFailure(wirePhaseRecords, integer(sectionID), offsetExpr, indexExpr, quoted("dynamic value reference invalid"), errID))),
		nil,
	))
	e.add(set(indexed(ownedCursorID, identifier(blobSlot)), token.ASSIGN, nextCursorID))
}

// emitCollectValueCall measures a dynamic value using the current encode limits.
//
// Takes valueExpression (ast.Expr) which evaluates to a wire.Value.
func (e *emitter) emitCollectValueCall(valueExpression ast.Expr) {
	var limitsArg ast.Expr = nilID
	if e.scope.surface.verifyOnEncode() {
		limitsArg = selector(encoderReceiverID, planLimitsField)
	}
	e.add(ifStatement(
		set(errID, token.DEFINE, invoke(
			selector(wireID, "CollectValue"),
			valueExpression,
			unary(token.AND, encoderStringTable),
			unary(token.AND, selector(encoderReceiverID, symbolValueCounts)),
			limitsArg,
		)),
		errNotNil(),
		blockOf(giveBack(errID)),
		nil,
	))
}

// emitValueWriterInit prepares e.valueWriter to write directly into output during
// pwkWrite.
func (e *emitter) emitValueWriterInit() {
	if !e.schema.UsesValue {
		return
	}
	nodeSlot := e.slotConstant(&e.schema.Sections[e.schema.ValueNodeSlot])
	mapSlot := e.slotConstant(&e.schema.Sections[e.schema.ValueMapSlot])
	nodesID := identifier("pwkValueNodeBytes")
	mapEntriesID := identifier("pwkValueMapEntryBytes")
	nodeStartID := identifier("pwkValueNodeStart")
	mapStartID := identifier("pwkValueMapStart")

	e.add(local(token.VAR, nodesID.Name, byteSliceType()))
	e.begin(when(binaryExpression(selector(selector(encoderReceiverID, symbolValueCounts), symbolValueNodesField), token.GTR, integer(0))))
	e.add(set(nodeStartID, token.DEFINE, asUint64(indexed(sectionOffsetID, identifier(nodeSlot)))))
	e.add(set(nodesID, token.ASSIGN, sliceOf(
		outputID, nodeStartID,
		binaryExpression(nodeStartID, token.ADD, binaryExpression(selector(selector(encoderReceiverID, symbolValueCounts), symbolValueNodesField), token.MUL, integer(schema.ValueNodeStride))),
	)))
	e.end()

	e.add(local(token.VAR, mapEntriesID.Name, byteSliceType()))
	e.begin(when(binaryExpression(selector(selector(encoderReceiverID, symbolValueCounts), symbolValueMapEntriesField), token.GTR, integer(0))))
	e.add(set(mapStartID, token.DEFINE, asUint64(indexed(sectionOffsetID, identifier(mapSlot)))))
	e.add(set(mapEntriesID, token.ASSIGN, sliceOf(
		outputID, mapStartID,
		binaryExpression(mapStartID, token.ADD, binaryExpression(selector(selector(encoderReceiverID, symbolValueCounts), symbolValueMapEntriesField), token.MUL, integer(schema.ValueMapEntryStride))),
	)))
	e.end()

	writerField := selector(encoderReceiverID, symbolValueWriter)
	e.add(set(selector(writerField, "Strings"), token.ASSIGN, unary(token.AND, encoderStringTable)))
	e.add(set(selector(writerField, symbolValueNodesField), token.ASSIGN, nodesID))
	e.add(set(selector(writerField, symbolValueMapEntriesField), token.ASSIGN, mapEntriesID))
	e.add(set(selector(writerField, "NextNode"), token.ASSIGN, integer(0)))
	e.add(set(selector(writerField, "NextMapEntry"), token.ASSIGN, integer(0)))
}

// emitWriteValueRef encodes valueExpression with e.valueWriter and writes its 4-byte
// reference into destination.
//
// Takes destination (ast.Expr) which selects the 4-byte destination slice.
// Takes valueExpression (ast.Expr) which evaluates to wire.Value.
func (e *emitter) emitWriteValueRef(destination, valueExpression ast.Expr) {
	referenceID := identifier("pwkValueReference")
	e.add(multiSet(expressions(referenceID, errID), token.DEFINE, invoke(selector(selector(encoderReceiverID, symbolValueWriter), "Write"), valueExpression, blobWriterID)))
	e.add(returnIf(errNotNil(), errID))
	e.add(evaluate(invoke(littleEndianPutUint32, destination, referenceID)))
}

// emitWriteDeferredValuesVector writes deferred []value references directly into output.
//
// Takes section (*schema.ResolvedSection) which describes the []value vector section.
// Takes slot (string) which names the section slot constant.
func (e *emitter) emitWriteDeferredValuesVector(section *schema.ResolvedSection, slot string) {
	e.add(set(countID, token.DEFINE, lengthOf(selector(encoderReceiverID, vectorValuesPrefix+section.Name))))
	e.add(returnIf(binaryExpression(countID, token.EQL, integer(0)), nilID))
	e.add(set(vectorOffsetID, token.DEFINE, asUint64(indexed(sectionOffsetID, identifier(slot)))))
	e.add(set(cursorID, token.DEFINE, sliceOf(outputID, vectorOffsetID, binaryExpression(vectorOffsetID, token.ADD, binaryExpression(asUint64(countID), token.MUL, integer(size4))))))
	valueItemID := identifier("valueItem")
	e.begin(rangeLoop(blankID, valueItemID, selector(encoderReceiverID, vectorValuesPrefix+section.Name), blockOf()))
	e.emitWriteValueRef(sliceOf(cursorID, nil, integer(size4)), valueItemID)
	e.add(set(cursorID, token.ASSIGN, sliceOf(cursorID, integer(size4), nil)))
	e.end()
	e.add(giveBack(nilID))
}
