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
	"piko.sh/periwinkle/wire"
)

// sectionWriteParameters declares the frame buffer and section offsets.
//
// Returns []*ast.Field which lists the two writer parameters in order.
func (e *emitter) sectionWriteParameters() []*ast.Field {
	return parameters(
		parameter(byteSliceType(), outputID.Name),
		parameter(pointerTo(arrayOf(identifier(e.symbolSlotCount()), uint32ID)), sectionOffsetID.Name),
	)
}

// appendWriteScratchParameters adds the owned record cursor and blob writer when needed.
//
// Takes fields ([]*ast.Field) which holds the preceding parameters.
// Takes hasOwned (bool) which selects the owned record cursor.
// Takes hasBlob (bool) which selects the blob writer.
//
// Returns []*ast.Field which includes the selected parameters in writer order.
func (e *emitter) appendWriteScratchParameters(fields []*ast.Field, hasOwned, hasBlob bool) []*ast.Field {
	if hasOwned {
		fields = append(fields, parameter(pointerTo(arrayOf(identifier(e.symbolSlotCount()), uint32ID)), ownedCursorID.Name))
	}
	if hasBlob {
		fields = append(fields, parameter(pointerTo(selector(wireID, "BlobWriter")), blobWriterID.Name))
	}
	return fields
}

// emitEncodeUnionHelpers generates union writers for each tree that uses the union and
// for records outside trees.
//
// Takes encoderType (string) which names the encoder type that owns the helpers.
func (e *emitter) emitEncodeUnionHelpers(encoderType string) {
	for index := range e.schema.Unions {
		declaration := &e.schema.Unions[index]
		if !e.unionFitsSlabs(declaration) {
			continue
		}
		trees, outside := e.unionSites(declaration)
		if outside || len(trees) == 0 {
			e.emitEncodeUnionHelper(encoderType, declaration, -1)
		}
		for _, component := range trees {
			e.emitEncodeUnionHelper(encoderType, declaration, component)
		}
	}
}

// emitEncoderWrite generates section writers that use the computed frame offsets.
func (e *emitter) emitEncoderWrite() {
	encoderType := e.encoderCoreType()

	if e.schemaHasWrittenStringVector() {
		e.emitWriteStringVectorHelper()
	}
	e.emitEncodeUnionHelpers(encoderType)
	for index := range e.schema.Records {
		if e.isSharedRoot(&e.schema.Records[index]) {
			continue
		}
		e.emitWriteRecord(encoderType, &e.schema.Records[index])
	}
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		if section.Kind == wire.SectionKindFixedVector && e.fixedVectorNeedsDeferredWrite(section) {
			e.emitWriteDeferredFixedVector(encoderType, section)
		}
	}

	if !e.multiRoot() && !e.fixedRoot() {
		e.emitWriteOrchestrator(encoderType)
	}
}

// emitWriteOrchestrator emits pwkWrite writing all sections into output in
// TopologicalVerifyOrder.
//
// Takes encoderType (string) which names the generated encoder.
func (e *emitter) emitWriteOrchestrator(encoderType string) {
	slotCount := e.symbolSlotCount()
	rootStringSlotCount := e.stringSlots[e.root.Name].end
	hasOwned := e.schemaHasEncoderOwnedCursor()

	inputs := e.appendRootParameters(e.sectionWriteParameters(), rootStringSlotCount)
	inputs = e.appendWriteScratchParameters(inputs, false, e.hasBlob)
	e.beginFunction("pwkWrite", encoderReceiver(encoderType), signature(inputs, parameters(parameter(errorID))))
	if hasOwned {
		e.add(local(token.VAR, ownedCursorID.Name, arrayOf(identifier(slotCount), uint32ID)))
	}
	e.emitValueWriterInit()
	for _, sectionID := range e.scopedVerifyOrder() {
		section, ok := e.schema.SectionByID(sectionID)
		if !ok {
			continue
		}
		if section.Kind == wire.SectionKindRecordTable {
			if section.RecordIndex < 0 {
				continue
			}
			record := &e.schema.Records[section.RecordIndex]
			e.emitWriteRecordCall(record, hasOwned)
		} else if section.Kind == wire.SectionKindFixedVector && e.fixedVectorNeedsDeferredWrite(section) {
			e.emitWriteVectorCall(section, hasOwned)
		}
	}
	e.add(giveBack(nilID))
	e.end()
}

// emitWriteRecordCall emits one pwkWriteRecord_<R> invocation inside pwkWrite.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
// Takes hasOwned (bool) which reports whether owned records need cursors.
func (e *emitter) emitWriteRecordCall(record *schema.RecordDeclaration, hasOwned bool) {
	arguments := expressions(outputID, sectionOffsetID)
	slots := e.stringSlots[record.Name]
	if isDirectRoot(record) {
		arguments = append(arguments, rootID)
		if slots.width > 0 {
			arguments = append(arguments, rootStringReferencesID)
		}
	} else if field := e.directRecordSlices[record.Name]; field != nil {
		arguments = append(arguments, selector(rootID, goName(field.Name)))
		if slots.width > 0 {
			arguments = append(arguments, sliceOf(rootStringReferencesID, integer(slots.start), integer(slots.end)))
		}
	}
	if hasOwned {
		arguments = append(arguments, unary(token.AND, ownedCursorID))
	}
	if e.hasBlob {
		arguments = append(arguments, blobWriterID)
	}
	call := invoke(selector(encoderReceiverID, recordWriteMethodPrefix+record.Name), arguments...)
	e.add(ifStatement(set(errID, token.DEFINE, call), errNotNil(), blockOf(giveBack(errID)), nil))
}

// emitWriteVectorCall emits one pwkWriteVector_<S> invocation inside pwkWrite.
//
// Takes section (*schema.ResolvedSection) which describes the wire section.
// Takes hasOwned (bool) which reports whether owned records need cursors.
func (e *emitter) emitWriteVectorCall(section *schema.ResolvedSection, hasOwned bool) {
	arguments := expressions(outputID, sectionOffsetID)
	if hasOwned {
		arguments = append(arguments, unary(token.AND, ownedCursorID))
	}
	if e.hasBlob {
		arguments = append(arguments, blobWriterID)
	}
	call := invoke(selector(encoderReceiverID, "pwkWriteVector_"+section.Name), arguments...)
	e.add(ifStatement(set(errID, token.DEFINE, call), errNotNil(), blockOf(giveBack(errID)), nil))
}

// fixedVectorNeedsDeferredWrite checks whether a vector holds blobs or unions.
//
// Takes section (*schema.ResolvedSection) which describes the wire section.
//
// Returns bool which reports whether the vector needs a separate write pass.
func (e *emitter) fixedVectorNeedsDeferredWrite(section *schema.ResolvedSection) bool {
	if section.ElementType == nil {
		return false
	}
	if section.ElementType.Kind == schema.TypeBytes || section.ElementType.Kind == schema.TypeValue {
		return true
	}
	if section.ElementType.Kind == schema.TypeNamed {
		_, isUnion := e.isUnion(section.ElementType.Name)
		return isUnion
	}
	return false
}

// emitEncodeUnionHelper emits pwkEncodeUnion_<U> writing an 8-byte tagged union slot.
//
// Takes encoderType (string) which names the generated encoder.
// Takes declaration (*schema.UnionDeclaration) which declares the union.
// Takes treeComponent (int) which selects the @tree component whose records hold the
// union, or is -1 for records outside every tree.
func (e *emitter) emitEncodeUnionHelper(encoderType string, declaration *schema.UnionDeclaration, treeComponent int) {
	hasOwned := e.schemaHasEncoderOwnedCursor()
	hasBlob := e.hasBlob && unionNeedsBlobSlab(declaration)
	hasString := e.hasString && unionHasStringVariant(declaration)
	hasTreeOwned := e.unionHasTreeOwnedArm(declaration, treeComponent)
	unionName := e.scopedType(declaration.Name)
	inputs := parameters(parameterDestination(), parameter(identifier(unionName), valueID.Name), parameter(boolID, "optional"))
	inputs = e.appendWriteScratchParameters(inputs, hasOwned, hasBlob)
	if hasTreeOwned {
		inputs = append(inputs, parameter(uint32SliceType(), treeOwnedID.Name), parameter(pointerTo(intID), treeOwnedPositionID.Name))
	}
	if hasString {
		inputs = append(inputs,
			parameter(uint32SliceType(), stringReferencesID.Name),
			parameter(pointerTo(intID), stringPositionID.Name),
			parameter(uint32SliceType(), stringRankID.Name),
		)
	}
	e.beginFunction(
		e.encodeUnionMethod(declaration, treeComponent), encoderReceiver(encoderType),
		signature(inputs, parameters(parameter(errorID))),
	)
	if hasOwned {
		e.add(set(blankID, token.ASSIGN, ownedCursorID))
	}
	if hasBlob {
		e.add(set(blankID, token.ASSIGN, blobWriterID))
	}
	if hasString {
		e.add(multiSet(expressions(blankID, blankID, blankID), token.ASSIGN, stringReferencesID, stringPositionID, stringRankID))
	}
	if hasTreeOwned {
		e.add(multiSet(expressions(blankID, blankID), token.ASSIGN, treeOwnedID, treeOwnedPositionID))
	}
	e.begin(when(binaryExpression(valueID, token.EQL, nilID)))
	e.add(returnIf(unary(token.NOT, identifier("optional")), wireErrInvalidValue))
	e.add(giveBack(nilID))
	e.end()
	if e.unionEncodeUsesUnionValue(declaration, treeComponent) {
		e.begin(switchType(set(unionValueID, token.DEFINE, assertType(valueID, nil))))
	} else {
		e.begin(switchType(evaluate(assertType(valueID, nil))))
	}
	for index := range declaration.Variants {
		variant := &declaration.Variants[index]
		wrap := unionVariantStruct(unionName, variant.Name)
		tagConstant := unionTagConstant(unionName, variant.Name)
		e.cases(identifier(wrap))
		e.add(set(indexed(destinationID, integer(0)), token.ASSIGN, invoke(uint8ID, identifier(tagConstant))))
		e.emitEncodeUnionVariantPayload(variant, treeComponent)
		e.add(giveBack(nilID))
	}
	e.cases()
	e.add(giveBack(wireErrInvalidValue))
	e.end()
	e.end()
}

// unionEncodeUsesUnionValue reports whether any arm of declaration references uv in
// pwkEncodeUnion.
//
// Takes declaration (*schema.UnionDeclaration) which declares the union.
// Takes treeComponent (int) which selects the @tree component of the writer, or -1.
//
// Returns bool which reports whether any arm reads the payload.
func (e *emitter) unionEncodeUsesUnionValue(declaration *schema.UnionDeclaration, treeComponent int) bool {
	for index := range declaration.Variants {
		variant := &declaration.Variants[index]
		switch variant.PayloadKind {
		case schema.UnionPayloadScalar, schema.UnionPayloadEnum, schema.UnionPayloadBytes, schema.UnionPayloadValue:
			return true
		case schema.UnionPayloadRecord:
			target, ok := e.isRecord(variant.Payload.Name)
			if ok && (e.isDAGVertex(target) || target.Graph == schema.GraphShared || (target.IsSCCAnchor && target.SCCIndex == treeComponent)) {
				return true
			}
		case schema.UnionPayloadUnit, schema.UnionPayloadString:
		}
	}
	return false
}

// emitEncodeUnionVariantPayload writes the 4-byte payload for one union variant arm.
//
// Takes variant (*schema.UnionVariant) which declares the active union arm.
// Takes treeComponent (int) which selects the @tree component of the writer, or -1.
func (e *emitter) emitEncodeUnionVariantPayload(variant *schema.UnionVariant, treeComponent int) {
	switch variant.PayloadKind {
	case schema.UnionPayloadUnit:
	case schema.UnionPayloadScalar:
		e.emitWriteUnionScalarPayload(variant.Payload.Scalar)
	case schema.UnionPayloadEnum:
		e.add(returnIf(unary(token.NOT, invoke(selector(selector(unionValueID, valueFieldName.Name), symbolValid))), wireErrInvalidValue))
		switch variant.PayloadSize {
		case size1:
			e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)), asUint32(invoke(uint8ID, selector(unionValueID, valueFieldName.Name))))))
		case size2:
			e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)), asUint32(invoke(uint16ID, selector(unionValueID, valueFieldName.Name))))))
		default:
			e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)), asUint32(selector(unionValueID, valueFieldName.Name)))))
		}
	case schema.UnionPayloadString:
		e.add(set(rawReferenceID, token.DEFINE, indexed(stringReferencesID, pointerTo(stringPositionID))))
		e.add(increment(pointerTo(stringPositionID), token.INC))
		e.add(ifStatement(
			nil, binaryExpression(rawReferenceID, token.NEQ, integer(0)),
			blockOf(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)), indexed(stringRankID, rawReferenceID)))), nil,
		))
	case schema.UnionPayloadBytes:
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)), invoke(selector(blobWriterID, "Append"), selector(unionValueID, valueFieldName.Name)))))
	case schema.UnionPayloadValue:
		e.emitWriteValueRef(sliceOf(destinationID, integer(size4), integer(size8)), selector(unionValueID, valueFieldName.Name))
	case schema.UnionPayloadRecord:
		target, ok := e.isRecord(variant.Payload.Name)
		if !ok {
			e.fail("missing union payload record " + variant.Payload.Name)
			return
		}
		e.emitWriteUnionRecordReference(target, treeComponent)
	}
}

// emitWriteUnionScalarPayload writes a scalar into the union's four-byte payload.
//
// Takes kind (schema.ScalarKind) which selects the scalar representation.
func (e *emitter) emitWriteUnionScalarPayload(kind schema.ScalarKind) {
	switch kind {
	case schema.ScalarBool:
		e.add(evaluate(invoke(
			littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)),
			asUint32(invoke(selector(wireID, "BoolByte"), selector(unionValueID, valueFieldName.Name))),
		)))
	case schema.ScalarU8, schema.ScalarU16, schema.ScalarI32:
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)), asUint32(selector(unionValueID, valueFieldName.Name)))))
	case schema.ScalarI8:
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)), asUint32(invoke(uint8ID, selector(unionValueID, valueFieldName.Name))))))
	case schema.ScalarI16:
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)), asUint32(invoke(uint16ID, selector(unionValueID, valueFieldName.Name))))))
	case schema.ScalarU32:
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)), selector(unionValueID, valueFieldName.Name))))
	case schema.ScalarF32:
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)),
			invoke(selector(wireID, "CanonicalF32Bits"), selector(unionValueID, valueFieldName.Name)))))
	case schema.ScalarNone, schema.ScalarU64, schema.ScalarI64, schema.ScalarF64:
	}
}

// emitWriteUnionRecordReference writes a one-based record reference for a union arm.
//
// An arm into the @tree anchor writes a breadth-first index when the source record is in
// the same cyclic component. Other references to that anchor claim the next owned slot as
// external roots.
//
// Takes target (*schema.RecordDeclaration) which declares the referenced record.
// Takes treeComponent (int) which selects the @tree component of the writer, or -1.
func (e *emitter) emitWriteUnionRecordReference(target *schema.RecordDeclaration, treeComponent int) {
	targetSection := &e.schema.Sections[target.Slot]
	slot := e.slotConstant(targetSection)
	switch {
	case e.isDAGVertex(target):
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)),
			indexed(selector(encoderReceiverID, dagReferencePrefix+target.Name), selector(unionValueID, valueFieldName.Name)))))
	case target.Graph == schema.GraphShared:
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)),
			indexed(selector(encoderReceiverID, "sharedReference_"+target.Name), selector(unionValueID, valueFieldName.Name)))))
	case target.IsSCCAnchor && target.Graph == schema.GraphTree && target.SCCIndex == treeComponent:
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)),
			indexed(selector(encoderReceiverID, treeReferencePrefix+target.Name), selector(unionValueID, valueFieldName.Name)))))
	case e.isTreeIntermediate(target) && target.SCCIndex == treeComponent:
		e.emitTreeOwnedWrite(sliceOf(destinationID, integer(size4), integer(size8)), true)
	default:
		e.add(increment(indexed(ownedCursorID, identifier(slot)), token.INC))
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationID, integer(size4), integer(size8)), indexed(ownedCursorID, identifier(slot)))))
	}
}

// writeRecordParameters selects the input slice and scratch space for a table writer.
//
// Takes record (*schema.RecordDeclaration) which defines the table to write.
// Takes hasOwned (bool) which reports whether the encoder tracks owned records.
//
// Returns []*ast.Field which lists the writer parameters in call order.
func (e *emitter) writeRecordParameters(record *schema.RecordDeclaration, hasOwned bool) []*ast.Field {
	slots := e.stringSlots[record.Name]
	inputs := e.sectionWriteParameters()
	if isDirectRoot(record) {
		inputs = append(inputs, parameter(pointerTo(identifier(e.rootName)), itemID.Name))
		if slots.width > 0 {
			inputs = append(inputs, parameter(pointerTo(arrayOf(integer(slots.end), uint32ID)), rootStringReferencesID.Name))
		}
	} else if e.directRecordSlices[record.Name] != nil {
		inputs = append(inputs, parameter(arrayOf(nil, identifier(e.scopedType(record.Name))), "items"))
		if slots.width > 0 {
			inputs = append(inputs, parameter(uint32SliceType(), stringReferencesID.Name))
		}
	}
	return e.appendWriteScratchParameters(inputs, hasOwned, e.hasBlob)
}

// emitWriteRecord generates the encoder for one record table.
//
// A blob vector can grow the queue of deferred blobs, so its writer has no
// zero-allocation guarantee.
//
// Takes encoderType (string) which names the generated encoder.
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
func (e *emitter) emitWriteRecord(encoderType string, record *schema.RecordDeclaration) {
	section := &e.schema.Sections[record.Slot]
	directRoot := isDirectRoot(record)
	if directRoot && e.fixedRoot() {
		e.emitWriteFixedRootRecord(encoderType, record)
		return
	}
	hasOwned := e.schemaHasEncoderOwnedCursor()
	if e.scope.emitRocqDirectives && !e.schema.UsesValue && !recordHasSliceOf(record, schema.TypeBytes) {
		e.rocqLine("allocates 0 claim=P-CODEGEN-PERF")
	}
	inputs := e.writeRecordParameters(record, hasOwned)
	e.beginFunction(recordWriteMethodPrefix+record.Name, encoderReceiver(encoderType), signature(inputs, parameters(parameter(errorID))))
	e.emitWriteRecordPrologue(record, directRoot, hasOwned)
	if directRoot {
		e.emitWriteDirectRootBody(record, section)
		return
	}
	e.emitWriteMultiRecordLoop(record, section)
}

// emitWriteRecordPrologue prepares string ranks and ownership state for a record writer.
//
// Takes record (*schema.RecordDeclaration) which describes the record to write.
// Takes directRoot (bool) which reports whether the writer reads the root directly.
// Takes hasOwned (bool) which reports whether the writer takes an ownership cursor.
func (e *emitter) emitWriteRecordPrologue(record *schema.RecordDeclaration, directRoot, hasOwned bool) {
	slots := e.stringSlots[record.Name]
	usesStringSlice := e.recordUsesStringReferencesSlice(record)
	if hasOwned {
		e.add(set(blankID, token.ASSIGN, ownedCursorID))
	}
	if e.hasBlob {
		e.add(set(blankID, token.ASSIGN, blobWriterID))
	}
	if usesStringSlice || (directRoot && slots.width > 0) {
		e.add(set(stringRankID, token.DEFINE, invoke(selector(encoderStringTable, "Ranks"))))
		e.add(set(blankID, token.ASSIGN, stringRankID))
	}
	if usesStringSlice {
		e.emitWriteRecordStringSliceSetup(record, directRoot, slots.width > 0)
	}
	e.emitTreeOwnedLocals(e.recordHasTreeOwnedClaims(record), record.Name)
}

// emitWriteRecordStringSliceSetup selects the record writer's interned string references.
//
// Takes record (*schema.RecordDeclaration) which identifies the reference buffer.
// Takes directRoot (bool) which reports whether the writer reads the root directly.
// Takes hasStringSlots (bool) which reports whether fixed string slots are available.
func (e *emitter) emitWriteRecordStringSliceSetup(record *schema.RecordDeclaration, directRoot, hasStringSlots bool) {
	buffer := selector(encoderReceiverID, stringReferencesPrefix+record.Name)
	if !directRoot && hasStringSlots {
		e.add(ifStatement(nil, binaryExpression(lengthOf(buffer), token.GTR, integer(0)), blockOf(set(stringReferencesID, token.ASSIGN, buffer)), nil))
	} else {
		e.add(set(stringReferencesID, token.DEFINE, buffer))
	}
	if _, fixed := e.writeFixedStringCount(record); fixed && !directRoot {
		e.add(set(blankID, token.ASSIGN, stringReferencesID))
		return
	}
	e.add(set(stringPositionID, token.DEFINE, integer(0)))
	e.add(multiSet(expressions(blankID, blankID), token.ASSIGN, stringReferencesID, stringPositionID))
}

// emitWriteDirectRootBody completes the writer for a direct root with variable data.
//
// Takes record (*schema.RecordDeclaration) which supplies the root layout.
// Takes section (*schema.ResolvedSection) which identifies the root table.
func (e *emitter) emitWriteDirectRootBody(record *schema.RecordDeclaration, section *schema.ResolvedSection) {
	e.add(set(recordOffsetID, token.DEFINE, asUint64(indexed(sectionOffsetID, identifier(e.slotConstant(section))))))
	e.add(set(
		recordID, token.DEFINE,
		invoke(
			parenthesised(pointerTo(arrayOf(integer(record.KnownStride), byteID))),
			sliceOf(outputID, recordOffsetID, binaryExpression(recordOffsetID, token.ADD, integer(record.KnownStride))),
		),
	))
	e.add(multiSet(expressions(blankID, blankID), token.ASSIGN, itemID, recordID))
	e.emitWriteRecordBody(record, true)
	e.add(giveBack(nilID))
	e.end()
}

// emitWriteFixedRootRecord generates a fixed root writer that returns an error only when
// a field can fail validation.
//
// Takes encoderType (string) which names the generated encoder.
// Takes record (*schema.RecordDeclaration) which describes the root record.
func (e *emitter) emitWriteFixedRootRecord(encoderType string, record *schema.RecordDeclaration) {
	canFail := e.recordWriteCanFail(record)
	if e.scope.emitRocqDirectives {
		e.rocqLine("allocates 0 claim=P-CODEGEN-PERF")
	}
	inputs := parameters(
		parameter(byteSliceType(), outputID.Name),
		parameter(uint32ID, recordOffsetID.Name),
		parameter(pointerTo(identifier(e.rootName)), itemID.Name),
	)
	var results []*ast.Field
	if canFail {
		results = parameters(parameter(errorID))
	}
	e.beginFunction(recordWriteMethodPrefix+record.Name, encoderReceiver(encoderType), signature(inputs, results))
	e.add(set(
		recordID, token.DEFINE,
		invoke(
			parenthesised(pointerTo(arrayOf(integer(record.KnownStride), byteID))),
			sliceOf(outputID, recordOffsetID, binaryExpression(asUint64(recordOffsetID), token.ADD, integer(record.KnownStride))),
		),
	))
	e.add(multiSet(expressions(blankID, blankID), token.ASSIGN, itemID, recordID))
	e.emitWriteRecordBody(record, true)
	if canFail {
		e.add(giveBack(nilID))
	}
	e.end()
}

// recordWriteCanFail checks whether a fixed record writer needs an error result.
//
// Takes record (*schema.RecordDeclaration) which supplies the fields to check.
//
// Returns bool which reports whether a live field can fail validation.
func (e *emitter) recordWriteCanFail(record *schema.RecordDeclaration) bool {
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated {
			continue
		}
		if e.typeWriteCanFail(&field.Type) {
			return true
		}
	}
	return false
}

// typeWriteCanFail checks for enum or union validation in a field or its nested elements.
//
// Takes expression (*schema.TypeExpression) which describes the field type.
//
// Returns bool which reports whether the writer can return a validation error.
func (e *emitter) typeWriteCanFail(expression *schema.TypeExpression) bool {
	if expression == nil {
		return false
	}
	switch expression.Kind {
	case schema.TypeNamed:
		if _, ok := e.isEnum(expression.Name); ok {
			return true
		}
		if _, ok := e.isUnion(expression.Name); ok {
			return true
		}
		if structDeclaration, ok := e.isStruct(expression.Name); ok {
			for index := range structDeclaration.Fields {
				if e.typeWriteCanFail(&structDeclaration.Fields[index].Type) {
					return true
				}
			}
		}
		return false
	case schema.TypeArray, schema.TypeSlice:
		return e.typeWriteCanFail(expression.Element)
	default:
		return false
	}
}

// emitWriteMultiRecordLoop writes a borrowed slice or queued records into the frame.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
// Takes section (*schema.ResolvedSection) which describes the wire section.
func (e *emitter) emitWriteMultiRecordLoop(record *schema.RecordDeclaration, section *schema.ResolvedSection) {
	input := e.recordPassSource(record)
	e.add(set(countID, token.DEFINE, lengthOf(input)))
	e.add(returnIf(binaryExpression(countID, token.EQL, integer(0)), nilID))
	e.add(set(recordOffsetID, token.DEFINE, asUint64(indexed(sectionOffsetID, identifier(e.slotConstant(section))))))
	e.add(set(tableID, token.DEFINE, sliceOf(outputID, recordOffsetID, binaryExpression(recordOffsetID, token.ADD, binaryExpression(asUint64(countID), token.MUL, integer(record.KnownStride))))))
	fixedStringCount, fixedStrings := e.writeFixedStringCount(record)
	if fixedStrings {
		e.add(set(stringReferencesID, token.ASSIGN, sliceOf(stringReferencesID, nil, binaryExpression(countID, token.MUL, integer(fixedStringCount)))))
	}
	e.begin(rangeLoop(indexID, nil, countID, blockOf()))
	e.add(set(itemID, token.DEFINE, e.recordPassItem(record, input)))
	e.add(set(
		recordID, token.DEFINE,
		invoke(parenthesised(pointerTo(arrayOf(integer(record.KnownStride), byteID))), tableID),
	))
	e.add(set(tableID, token.ASSIGN, sliceOf(tableID, integer(record.KnownStride), nil)))
	e.add(multiSet(expressions(blankID, blankID), token.ASSIGN, itemID, recordID))
	if fixedStrings {
		e.emitRecordStringSlots(fixedStringCount)
	}
	e.emitWriteRecordBody(record, false)
	e.end()
	e.add(giveBack(nilID))
	e.end()
}

// emitRecordStringSlots selects the next record's fixed string references.
//
// Takes count (int) which gives the number of references in one record.
func (e *emitter) emitRecordStringSlots(count int) {
	e.add(set(stringSlotsID, token.DEFINE, invoke(parenthesised(pointerTo(arrayOf(integer(count), uint32ID))), stringReferencesID)))
	e.add(set(stringReferencesID, token.ASSIGN, sliceOf(stringReferencesID, integer(count), nil)))
}

// emitWriteRecordBody writes bitmask accumulators and all fields for one record.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
// Takes directRoot (bool) which reports whether the input root bypasses the record queue.
func (e *emitter) emitWriteRecordBody(record *schema.RecordDeclaration, directRoot bool) {
	for epochIndex := range record.Epochs {
		epoch := &record.Epochs[epochIndex]
		if epoch.BitmaskSize > 0 {
			e.add(local(token.VAR, "presenceMaskEpoch"+fmt.Sprint(epoch.Epoch), uint64ID))
		}
	}

	fixedStringIndex := 0
	if _, fixed := e.writeFixedStringCount(record); !directRoot && !fixed {
		fixedStringIndex = -1
	}
	if e.recordSupportsPadOnlyZeroing(record) {
		e.emitZeroRecordPads(record)
	}
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		if field.Deprecated {
			continue
		}
		e.emitWriteRecordField(record, field, directRoot, &fixedStringIndex)
	}

	for epochIndex := range record.Epochs {
		epoch := &record.Epochs[epochIndex]
		if epoch.BitmaskSize > 0 {
			e.writeBitmaskStatement(recordVariable, epoch.BitmaskOffset, epoch.BitmaskSize, fmt.Sprintf("presenceMaskEpoch%d", epoch.Epoch))
		}
	}
}

// emitWriteRecordField serialises one non-deprecated record field.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes directRoot (bool) which reports whether the input root bypasses the record queue.
// Takes fixedStringIndex (*int) which tracks the next fixed string reference.
func (e *emitter) emitWriteRecordField(record *schema.RecordDeclaration, field *schema.FieldDeclaration, directRoot bool, fixedStringIndex *int) {
	fieldName := goName(field.Name)
	if record.Synthetic {
		if field.Name == "key" {
			fieldName = "key"
		} else {
			fieldName = "value"
		}
	}
	valueExpression := itemID.Name + "." + fieldName

	offset := field.Layout.Offset
	if field.Layout.HasBitmask {
		e.begin(when(binaryExpression(e.expression(valueExpression), token.NEQ, nilID)))
		e.add(set(identifier("presenceMaskEpoch"+fmt.Sprint(field.Since)), token.OR_ASSIGN, binaryExpression(asUint64(integer(1)), token.SHL, integer(field.Layout.BitmaskBit))))
		e.emitWriteBitmaskPresentField(field, "*"+valueExpression, offset, directRoot, fixedStringIndex)
		e.end()
		return
	}

	switch field.Type.Kind {
	case schema.TypeScalar:
		e.writeScalarStatement(field.Type.Scalar, recordVariable, fmt.Sprintf(decimalFormat, offset), valueExpression, field.RawIEEE754)
	case schema.TypeString:
		e.emitWriteStringWrite(offset, directRoot, fixedStringIndex)
	case schema.TypeBytes:
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset), integer(offset+size4)), invoke(selector(blobWriterID, "Append"), e.expression(valueExpression)))))
	case schema.TypeValue:
		e.emitWriteValueRef(sliceOf(recordID, integer(offset), integer(offset+size4)), e.expression(valueExpression))
	case schema.TypeArray:
		e.emitWriteInlineExpression(recordVariable, &field.Type, fmt.Sprintf(decimalFormat, offset), field.Layout.Size, valueExpression, field.RawIEEE754)
	case schema.TypeNamed:
		e.emitWriteNamedField(record, field, fieldName, offset, directRoot, fixedStringIndex)
	case schema.TypeSlice:
		e.emitWriteSliceField(record, field, valueExpression, offset)
	case schema.TypeMap:
		e.emitWriteMapField(record, field, valueExpression, offset)
	}
}

// emitWriteStringWrite writes a ranked StringRef from rootStringReferences, the record's
// string slots or stringReferences.
//
// Takes offset (uint32) which gives the starting byte offset.
// Takes directRoot (bool) which reports whether the input root bypasses the record queue.
// Takes fixedStringIndex (*int) which tracks the next fixed string reference. It is
// negative when the record reads a varying number of references through stringPosition.
func (e *emitter) emitWriteStringWrite(offset uint32, directRoot bool, fixedStringIndex *int) {
	if directRoot || *fixedStringIndex >= 0 {
		slot := *fixedStringIndex
		*fixedStringIndex++
		source := stringSlotsID
		if directRoot {
			source = rootStringReferencesID
		}
		e.add(evaluate(invoke(
			littleEndianPutUint32,
			sliceOf(recordID, integer(offset), integer(offset+size4)),
			indexed(stringRankID, indexed(source, integer(slot))),
		)))
		return
	}
	e.add(evaluate(invoke(
		littleEndianPutUint32,
		sliceOf(recordID, integer(offset), integer(offset+size4)),
		indexed(stringRankID, indexed(stringReferencesID, stringPositionID)),
	)))
	e.add(increment(stringPositionID, token.INC))
}

// emitWriteBitmaskPresentField writes a present bitmask-backed optional field payload.
//
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes dereferenceExpression (string) which reads the pointed-to field.
// Takes offset (uint32) which gives the starting byte offset.
// Takes directRoot (bool) which reports whether the input root bypasses the record queue.
// Takes fixedStringIndex (*int) which tracks the next fixed string reference.
func (e *emitter) emitWriteBitmaskPresentField(
	field *schema.FieldDeclaration,
	dereferenceExpression string,
	offset uint32,
	directRoot bool,
	fixedStringIndex *int,
) {
	switch field.Type.Kind {
	case schema.TypeScalar:
		e.writeScalarStatement(field.Type.Scalar, recordVariable, fmt.Sprintf(decimalFormat, offset), dereferenceExpression, field.RawIEEE754)
	case schema.TypeString:
		e.emitWriteStringWrite(offset, directRoot, fixedStringIndex)
	case schema.TypeArray, schema.TypeNamed:
		e.emitWriteInlineExpression(recordVariable, &field.Type, fmt.Sprintf(decimalFormat, offset), field.Layout.Size, dereferenceExpression, field.RawIEEE754)
	case schema.TypeValue:
		e.emitWriteValueRef(sliceOf(recordID, integer(offset), integer(offset+size4)), e.expression(dereferenceExpression))
	case schema.TypeBytes, schema.TypeSlice, schema.TypeMap:
	}
}

// emitWriteNamedField writes an enum, struct, union or record reference.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes fieldName (string) which names the Go field to encode.
// Takes offset (uint32) which gives the starting byte offset.
// Takes directRoot (bool) which reports whether the input root bypasses the record queue.
// Takes fixedStringIndex (*int) which tracks the next fixed string reference.
func (e *emitter) emitWriteNamedField(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	fieldName string,
	offset uint32,
	directRoot bool,
	fixedStringIndex *int,
) {
	valueExpression := itemID.Name + "." + fieldName
	if _, ok := e.isEnum(field.Type.Name); ok {
		e.emitWriteInlineExpression(recordVariable, &field.Type, fmt.Sprintf(decimalFormat, offset), field.Layout.Size, valueExpression, false)
		return
	}
	if _, ok := e.isStruct(field.Type.Name); ok {
		e.emitWriteInlineExpression(recordVariable, &field.Type, fmt.Sprintf(decimalFormat, offset), field.Layout.Size, valueExpression, false)
		return
	}
	if unionDeclaration, ok := e.isUnion(field.Type.Name); ok {
		e.emitWriteUnionFieldCall(record, field, unionDeclaration, selector(itemID, fieldName), offset, directRoot, fixedStringIndex)
		return
	}
	target, ok := e.isRecord(field.Type.Name)
	if !ok {
		return
	}
	e.emitWriteRecordReference(record, target, valueExpression, field.Type.Optional, offset)
}

// emitWriteUnionFieldCall emits a pwkEncodeUnion_<U> call for a record union field.
//
// Takes record (*schema.RecordDeclaration) which holds the field.
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes unionDeclaration (*schema.UnionDeclaration) which declares the possible payloads.
// Takes valueExpression (ast.Expr) which selects the union value to encode.
// Takes offset (uint32) which gives the starting byte offset.
// Takes directRoot (bool) which reports whether the input root bypasses the record queue.
// Takes fixedStringIndex (*int) which tracks the next fixed string reference.
func (e *emitter) emitWriteUnionFieldCall(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	unionDeclaration *schema.UnionDeclaration,
	valueExpression ast.Expr,
	offset uint32,
	directRoot bool,
	fixedStringIndex *int,
) {
	optional := falseID
	if field.Type.Optional {
		optional = trueID
	}
	arguments := expressions(sliceOf(recordID, integer(offset), integer(offset+size8)), valueExpression, optional)
	if e.schemaHasEncoderOwnedCursor() {
		arguments = append(arguments, ownedCursorID)
	}
	if e.hasBlob && unionNeedsBlobSlab(unionDeclaration) {
		arguments = append(arguments, blobWriterID)
	}
	treeComponent := e.unionTreeComponent(record, unionDeclaration)
	if e.unionHasTreeOwnedArm(unionDeclaration, treeComponent) {
		arguments = append(arguments, treeOwnedID, unary(token.AND, treeOwnedPositionID))
	}
	hasString := e.hasString && unionHasStringVariant(unionDeclaration)
	usesRootStringSlots := hasString && directRoot
	if usesRootStringSlots {
		slot := *fixedStringIndex
		*fixedStringIndex++
		unionPosition := identifier("unionPosition")
		e.begin(blockOf())
		e.add(set(unionPosition, token.DEFINE, integer(slot)))
		arguments = append(arguments, sliceOf(rootStringReferencesID, nil, nil), unary(token.AND, unionPosition), stringRankID)
	} else if hasString {
		arguments = append(arguments, stringReferencesID, unary(token.AND, stringPositionID), stringRankID)
	}
	method := e.encodeUnionMethod(unionDeclaration, treeComponent)
	call := invoke(selector(encoderReceiverID, method), arguments...)
	e.add(ifStatement(set(errID, token.DEFINE, call), errNotNil(), blockOf(giveBack(errID)), nil))
	if usesRootStringSlots {
		e.end()
	}
}

// emitWriteRecordReference writes a four-byte, one-based reference to the target record.
//
// Takes source (*schema.RecordDeclaration) which holds the reference.
// Takes target (*schema.RecordDeclaration) which declares the referenced record.
// Takes valueExpression (string) which names the expression to encode.
// Takes optional (bool) which reports whether an absent payload is valid.
// Takes offset (uint32) which gives the starting byte offset.
func (e *emitter) emitWriteRecordReference(source, target *schema.RecordDeclaration, valueExpression string, optional bool, offset uint32) {
	targetSection := &e.schema.Sections[target.Slot]
	slot := e.slotConstant(targetSection)

	if e.isTreeOwnedClaim(source, target) {
		if optional {
			e.begin(when(binaryExpression(e.expression(valueExpression), token.NEQ, nilID)))
		}
		e.emitTreeOwnedWrite(sliceOf(recordID, integer(offset), integer(offset+size4)), false)
		if optional {
			e.end()
		}
		return
	}
	if source.Synthetic && !optional && target.Graph != schema.GraphDAG && target.Graph != schema.GraphShared {
		if isTreeEdge(source, target) {
			e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset), integer(offset+size4)), selector(itemID, mapEntryTreeIndex))))
			return
		}
		e.add(increment(indexed(ownedCursorID, identifier(slot)), token.INC))
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset), integer(offset+size4)), indexed(ownedCursorID, identifier(slot)))))
		return
	}

	if optional {
		e.begin(when(binaryExpression(e.expression(valueExpression), token.NEQ, nilID)))
	}
	switch {
	case e.isDAGVertex(target):
		e.add(evaluate(invoke(
			littleEndianPutUint32, sliceOf(recordID, integer(offset), integer(offset+size4)),
			indexed(selector(encoderReceiverID, dagReferencePrefix+target.Name), e.expression(valueExpression)),
		)))
	case target.Graph == schema.GraphShared:
		e.add(evaluate(invoke(
			littleEndianPutUint32, sliceOf(recordID, integer(offset), integer(offset+size4)),
			indexed(selector(encoderReceiverID, "sharedReference_"+target.Name), e.expression(valueExpression)),
		)))
	case isTreeEdge(source, target):
		e.add(evaluate(invoke(
			littleEndianPutUint32, sliceOf(recordID, integer(offset), integer(offset+size4)),
			indexed(selector(encoderReceiverID, treeReferencePrefix+target.Name), e.expression(valueExpression)),
		)))
	default:
		e.add(increment(indexed(ownedCursorID, identifier(slot)), token.INC))
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset), integer(offset+size4)), indexed(ownedCursorID, identifier(slot)))))
	}
	if optional {
		e.end()
	}
}

// emitTreeOwnedLocals reads the walk references of one record table or vector into
// treeOwned, with treeOwnedPosition at the first.
//
// Takes needed (bool) which reports whether the table or vector has walk references.
// Takes name (string) which names the record or the vector section.
func (e *emitter) emitTreeOwnedLocals(needed bool, name string) {
	if !needed {
		return
	}
	e.add(set(treeOwnedID, token.DEFINE, selector(encoderReceiverID, treeOwnedReferencePrefix+name)))
	e.add(set(treeOwnedPositionID, token.DEFINE, integer(0)))
}

// emitTreeOwnedWrite writes the next reference that the tree walk recorded for this
// table.
//
// Takes destination (ast.Expr) which selects the four output bytes.
// Takes throughPointer (bool) which reports whether treeOwnedPosition is a pointer, as in
// a union writer.
func (e *emitter) emitTreeOwnedWrite(destination ast.Expr, throughPointer bool) {
	var index ast.Expr = treeOwnedPositionID
	if throughPointer {
		index = pointerTo(treeOwnedPositionID)
	}
	e.add(evaluate(invoke(littleEndianPutUint32, destination, indexed(treeOwnedID, index))))
	e.add(increment(index, token.INC))
}

// emitWriteSliceField writes the slice start and count, then handles the elements for
// fixed-width vectors.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes valueExpression (string) which names the expression to encode.
// Takes offset (uint32) which gives the starting byte offset.
func (e *emitter) emitWriteSliceField(record *schema.RecordDeclaration, field *schema.FieldDeclaration, valueExpression string, offset uint32) {
	targetSection, ok := e.schema.SectionByID(field.TargetSectionID)
	if !ok {
		return
	}
	slot := e.slotConstant(targetSection)
	e.begin(ifStatement(set(elementCountID, token.DEFINE, asUint32(lengthOf(e.expression(valueExpression)))), binaryExpression(elementCountID, token.GTR, integer(0)), blockOf(), nil))

	if targetSection.Kind == wire.SectionKindRecordTable && targetSection.RecordIndex >= 0 {
		target := &e.schema.Records[targetSection.RecordIndex]
		switch {
		case isTreeEdge(record, target):
			e.emitTreeSliceStart(target, e.expression(valueExpression))
			e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset), integer(offset+size4)), startID)))
			e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset+size4), integer(offset+size8)), elementCountID)))
		case e.isTreeOwnedClaim(record, target):
			e.emitTreeOwnedWrite(sliceOf(recordID, integer(offset), integer(offset+size4)), false)
			e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset+size4), integer(offset+size8)), elementCountID)))
		default:
			e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset), integer(offset+size4)), indexed(ownedCursorID, identifier(slot)))))
			e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset+size4), integer(offset+size8)), elementCountID)))
			e.add(set(indexed(ownedCursorID, identifier(slot)), token.ADD_ASSIGN, elementCountID))
		}
		e.otherwise(nil)
		e.add(evaluate(invoke(littleEndianPutUint64, sliceOf(recordID, integer(offset), integer(offset+size8)), integer(0))))
		e.end()
		return
	}

	e.add(set(startID, token.DEFINE, indexed(ownedCursorID, identifier(slot))))
	e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset), integer(offset+size4)), startID)))
	e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset+size4), integer(offset+size8)), elementCountID)))
	e.add(set(indexed(ownedCursorID, identifier(slot)), token.ASSIGN, binaryExpression(startID, token.ADD, elementCountID)))
	e.emitWriteFixedVectorElements(targetSection, slot, valueExpression)
	e.otherwise(nil)
	e.add(evaluate(invoke(littleEndianPutUint64, sliceOf(recordID, integer(offset), integer(offset+size8)), integer(0))))
	e.end()
}

// emitVectorDestination selects the output bytes for a fixed-width vector.
//
// Takes slot (string) which names the section slot constant.
// Takes stride (uint32) which gives the number of bytes per element.
func (e *emitter) emitVectorDestination(slot string, stride uint32) {
	sectionStart := asUint64(indexed(sectionOffsetID, identifier(slot)))
	offset := binaryExpression(asUint64(startID), token.MUL, integer(stride))
	length := binaryExpression(asUint64(elementCountID), token.MUL, integer(stride))
	e.add(set(vectorOffsetID, token.DEFINE, binaryExpression(sectionStart, token.ADD, offset)))
	e.add(set(destinationVectorID, token.DEFINE,
		sliceOf(outputID, vectorOffsetID, binaryExpression(vectorOffsetID, token.ADD, length))))
}

// emitWriteFixedVectorElements writes a vector or queues its elements for a later pass.
//
// Takes section (*schema.ResolvedSection) which describes the wire section.
// Takes slot (string) which names the section slot constant.
// Takes valueExpression (string) which names the expression to encode.
func (e *emitter) emitWriteFixedVectorElements(section *schema.ResolvedSection, slot, valueExpression string) {
	if section.IsReferenceVector {
		target, ok := e.recordBySectionID(section.ReferenceTargetSectionID)
		if !ok {
			return
		}
		e.emitVectorDestination(slot, size4)
		values := e.expression(valueExpression)
		if target.SortedBy != "" && target.SortedByFieldIndex >= 0 {
			values = sliceOf(selector(encoderReceiverID, sortedReferencesPrefix+section.Name), startID, binaryExpression(startID, token.ADD, elementCountID))
		}
		e.begin(rangeLoop(blankID, elementID, values, blockOf()))
		if e.isDAGVertex(target) {
			e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationVectorID, nil, integer(size4)), indexed(selector(encoderReceiverID, dagReferencePrefix+target.Name), elementID))))
		} else {
			e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationVectorID, nil, integer(size4)), indexed(selector(encoderReceiverID, "sharedReference_"+target.Name), elementID))))
		}
		e.add(set(destinationVectorID, token.ASSIGN, sliceOf(destinationVectorID, integer(size4), nil)))
		e.end()
		return
	}

	element := section.ElementType
	if element == nil {
		return
	}
	switch element.Kind {
	case schema.TypeBytes:
		e.add(set(selector(encoderReceiverID, vectorBlobsPrefix+section.Name), token.ASSIGN, spreadCall(appendID, selector(encoderReceiverID, vectorBlobsPrefix+section.Name),
			e.expression(valueExpression))))
	case schema.TypeValue:
		e.add(set(selector(encoderReceiverID, vectorValuesPrefix+section.Name), token.ASSIGN, spreadCall(appendID, selector(encoderReceiverID, vectorValuesPrefix+section.Name),
			e.expression(valueExpression))))
	case schema.TypeString:
		e.add(set(
			stringPositionID, token.ASSIGN,
			invoke(
				identifier(e.internalSymbol("WriteStringVector")),
				outputID, indexed(sectionOffsetID, identifier(slot)), startID, elementCountID,
				stringRankID, stringReferencesID, stringPositionID,
			),
		))
	case schema.TypeScalar:
		e.emitWriteScalarFixedVector(section, slot, element.Scalar, valueExpression)
	case schema.TypeArray:
		e.emitVectorDestination(slot, section.Stride)
		e.begin(rangeLoop(elementIndexID, elementID, e.expression(valueExpression), blockOf()))
		e.add(set(
			identifier("slotSlice"), token.DEFINE,
			sliceOf(
				destinationVectorID, binaryExpression(elementIndexID, token.MUL, integer(section.Stride)),
				binaryExpression(parenthesised(binaryExpression(elementIndexID, token.ADD, integer(1))), token.MUL, integer(section.Stride)),
			),
		))
		e.emitWriteInlineExpression("slotSlice", element, zeroLiteral, section.Stride, "element", section.ElementRawIEEE754)
		e.end()
	case schema.TypeNamed:
		e.emitWriteNamedFixedVector(section, slot, element, valueExpression)
	case schema.TypeSlice, schema.TypeMap:
	}
}

// emitWriteScalarFixedVector writes contiguous scalar elements straight into output.
//
// Takes section (*schema.ResolvedSection) which describes the wire section.
// Takes slot (string) which names the section slot constant.
// Takes kind (schema.ScalarKind) which selects the scalar representation.
// Takes valueExpression (string) which names the expression to encode.
func (e *emitter) emitWriteScalarFixedVector(section *schema.ResolvedSection, slot string, kind schema.ScalarKind, valueExpression string) {
	e.emitVectorDestination(slot, section.Stride)
	values := e.expression(valueExpression)
	switch {
	case kind == schema.ScalarU8:
		e.add(evaluate(invoke(identifier("copy"), destinationVectorID, values)))
		return
	case kind.IsInteger(), kind.IsFloat() && section.ElementRawIEEE754:
		call := invoke(selector(wireID, "PutScalarVector"), destinationVectorID, values)
		e.add(ifStatement(set(errID, token.DEFINE, call), errNotNil(), blockOf(giveBack(errID)), nil))
		return
	}
	e.begin(rangeLoop(elementIndexID, elementID, values, blockOf()))
	offsetExpression := fmt.Sprintf("elementIndex*%d", section.Stride)
	e.writeScalarStatement(kind, destinationVectorID.Name, offsetExpression, "element", section.ElementRawIEEE754)
	e.end()
}

// emitWriteNamedFixedVector writes enum and struct elements. The plan step queues union
// elements for pwkWriteVector_<S>.
//
// Takes section (*schema.ResolvedSection) which describes the wire section.
// Takes slot (string) which names the section slot constant.
// Takes element (*schema.TypeExpression) which describes the element type.
// Takes valueExpression (string) which names the expression to encode.
func (e *emitter) emitWriteNamedFixedVector(section *schema.ResolvedSection, slot string, element *schema.TypeExpression, valueExpression string) {
	if enumDeclaration, ok := e.isEnum(element.Name); ok {
		e.emitVectorDestination(slot, section.Stride)
		e.begin(rangeLoop(elementIndexID, elementID, e.expression(valueExpression), blockOf()))
		e.add(returnIf(unary(token.NOT, invoke(selector(elementID, symbolValid))), wireErrInvalidValue))
		e.writeScalarStatement(enumDeclaration.Underlying, destinationVectorID.Name,
			fmt.Sprintf("elementIndex*%d", section.Stride), fmt.Sprintf("%s(element)", enumDeclaration.Underlying.GoType()), false)
		e.end()
		return
	}
	if structDeclaration, ok := e.isStruct(element.Name); ok {
		e.emitWriteStructFixedVector(section, slot, structDeclaration, valueExpression)
		return
	}
}

// emitWriteMapField writes SliceRef{start, count} for a desugared map[string]V field.
//
// Takes record (*schema.RecordDeclaration) which holds the field.
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes valueExpression (string) which names the expression to encode.
// Takes offset (uint32) which gives the starting byte offset.
func (e *emitter) emitWriteMapField(record *schema.RecordDeclaration, field *schema.FieldDeclaration, valueExpression string, offset uint32) {
	targetSection, ok := e.schema.SectionByID(field.TargetSectionID)
	if !ok {
		return
	}
	slot := e.slotConstant(targetSection)
	e.begin(ifStatement(set(elementCountID, token.DEFINE, asUint32(lengthOf(e.expression(valueExpression)))), binaryExpression(elementCountID, token.GTR, integer(0)), blockOf(), nil))
	if mapRecord, ok := e.isRecord(field.DesugaredRecord); ok && e.isTreeOwnedClaim(record, mapRecord) {
		e.emitTreeOwnedWrite(sliceOf(recordID, integer(offset), integer(offset+size4)), false)
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset+size4), integer(offset+size8)), elementCountID)))
		e.end()
		return
	}
	e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset), integer(offset+size4)), indexed(ownedCursorID, identifier(slot)))))
	e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(recordID, integer(offset+size4), integer(offset+size8)), elementCountID)))
	e.add(set(indexed(ownedCursorID, identifier(slot)), token.ADD_ASSIGN, elementCountID))
	e.otherwise(nil)
	e.add(evaluate(invoke(littleEndianPutUint64, sliceOf(recordID, integer(offset), integer(offset+size8)), integer(0))))
	e.end()
}

// emitWriteDeferredFixedVector writes queued blob, dynamic value or union elements to the
// frame, and closes the function the element writers fill.
//
// Takes encoderType (string) which names the generated encoder.
// Takes section (*schema.ResolvedSection) which describes the wire section.
func (e *emitter) emitWriteDeferredFixedVector(encoderType string, section *schema.ResolvedSection) {
	slot := e.slotConstant(section)
	hasOwned := e.schemaHasEncoderOwnedCursor()

	inputs := e.appendWriteScratchParameters(e.sectionWriteParameters(), hasOwned, e.hasBlob)
	e.beginFunction("pwkWriteVector_"+section.Name, encoderReceiver(encoderType), signature(inputs, parameters(parameter(errorID))))
	if hasOwned {
		e.add(set(blankID, token.ASSIGN, ownedCursorID))
	}
	if e.hasBlob {
		e.add(set(blankID, token.ASSIGN, blobWriterID))
	}
	unionDeclaration, isUnion := e.isUnion(section.ElementType.Name)
	switch {
	case section.ElementType.Kind == schema.TypeBytes:
		e.emitWriteDeferredBytesVector(section, slot)
	case section.ElementType.Kind == schema.TypeValue:
		e.emitWriteDeferredValuesVector(section, slot)
	case section.ElementType.Kind == schema.TypeNamed && isUnion:
		e.emitWriteDeferredUnionVector(section, slot, unionDeclaration, hasOwned)
	default:
		e.fail("unsupported deferred vector element in section " + section.Name)
	}
	e.end()
}

// emitWriteDeferredBytesVector writes deferred []bytes BlobRefs directly into output.
//
// Takes section (*schema.ResolvedSection) which describes the wire section.
// Takes slot (string) which names the section slot constant.
func (e *emitter) emitWriteDeferredBytesVector(section *schema.ResolvedSection, slot string) {
	e.add(set(countID, token.DEFINE, lengthOf(selector(encoderReceiverID, vectorBlobsPrefix+section.Name))))
	e.add(returnIf(binaryExpression(countID, token.EQL, integer(0)), nilID))
	e.add(set(vectorOffsetID, token.DEFINE, asUint64(indexed(sectionOffsetID, identifier(slot)))))
	e.add(set(cursorID, token.DEFINE, sliceOf(outputID, vectorOffsetID, binaryExpression(vectorOffsetID, token.ADD, binaryExpression(asUint64(countID), token.MUL, integer(size4))))))
	e.begin(rangeLoop(blankID, blobItemID, selector(encoderReceiverID, vectorBlobsPrefix+section.Name), blockOf()))
	e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(cursorID, nil, integer(size4)), invoke(selector(blobWriterID, "Append"), blobItemID))))
	e.add(set(cursorID, token.ASSIGN, sliceOf(cursorID, integer(size4), nil)))
	e.end()
	e.add(giveBack(nilID))
}

// emitWriteDeferredUnionVector writes deferred []Union slots directly into output.
//
// Takes section (*schema.ResolvedSection) which describes the wire section.
// Takes slot (string) which names the section slot constant.
// Takes unionDeclaration (*schema.UnionDeclaration) which declares the possible payloads.
// Takes hasOwned (bool) which reports whether owned records need cursors.
func (e *emitter) emitWriteDeferredUnionVector(
	section *schema.ResolvedSection,
	slot string,
	unionDeclaration *schema.UnionDeclaration,
	hasOwned bool,
) {
	e.add(set(countID, token.DEFINE, lengthOf(selector(encoderReceiverID, vectorUnionsPrefix+section.Name))))
	e.add(returnIf(binaryExpression(countID, token.EQL, integer(0)), nilID))
	e.add(set(vectorOffsetID, token.DEFINE, asUint64(indexed(sectionOffsetID, identifier(slot)))))
	e.add(set(cursorID, token.DEFINE, sliceOf(outputID, vectorOffsetID, binaryExpression(vectorOffsetID, token.ADD, binaryExpression(asUint64(countID), token.MUL, integer(size8))))))
	arguments := expressions(sliceOf(cursorID, nil, integer(size8)), unionValueID, falseID)
	if hasOwned {
		arguments = append(arguments, ownedCursorID)
	}
	if e.hasBlob && unionNeedsBlobSlab(unionDeclaration) {
		arguments = append(arguments, blobWriterID)
	}
	if e.sectionHasTreeOwnedClaims(section) {
		e.emitTreeOwnedLocals(true, section.Name)
		arguments = append(arguments, treeOwnedID, unary(token.AND, treeOwnedPositionID))
	}
	if e.hasString && unionHasStringVariant(unionDeclaration) {
		vectorStringPosition := identifier("vectorStringPosition")
		e.add(set(stringRankID, token.DEFINE, invoke(selector(encoderStringTable, "Ranks"))))
		e.add(set(vectorStringPosition, token.DEFINE, integer(0)))
		arguments = append(arguments, selector(encoderReceiverID, "vecStrRefs_"+section.Name), unary(token.AND, vectorStringPosition), stringRankID)
	}
	owner, ok := e.isRecord(section.OwnerRecord)
	if !ok {
		e.fail("missing union vector owner record " + section.OwnerRecord)
		return
	}
	e.begin(rangeLoop(blankID, unionValueID, selector(encoderReceiverID, vectorUnionsPrefix+section.Name), blockOf()))
	method := e.encodeUnionMethod(unionDeclaration, e.unionTreeComponent(owner, unionDeclaration))
	call := invoke(selector(encoderReceiverID, method), arguments...)
	e.add(ifStatement(set(errID, token.DEFINE, call), errNotNil(), blockOf(giveBack(errID)), nil))
	e.add(set(cursorID, token.ASSIGN, sliceOf(cursorID, integer(size8), nil)))
	e.end()
	e.add(giveBack(nilID))
}

// schemaHasWrittenStringVector reports whether any non-deprecated record field writes a
// fixed string vector.
//
// Returns bool which is true when pwkWriteStringVector is referenced by the encoder.
func (e *emitter) schemaHasWrittenStringVector() bool {
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		for fieldIndex := range record.Fields {
			field := &record.Fields[fieldIndex]
			if field.Deprecated || field.Type.Kind != schema.TypeSlice {
				continue
			}
			section, ok := e.schema.SectionByID(field.TargetSectionID)
			if ok && section.Kind == wire.SectionKindFixedVector && !section.IsReferenceVector &&
				section.ElementType != nil && section.ElementType.Kind == schema.TypeString {
				return true
			}
		}
	}
	return false
}

// emitWriteStringVectorHelper emits the compact helper that writes ranked string
// references into a fixed string vector section.
func (e *emitter) emitWriteStringVectorHelper() {
	sectionOffsetParam := identifier("sectionOffset")
	countParam := identifier("count")
	e.beginFunction(
		e.internalSymbol("WriteStringVector"), nil,
		signature(
			parameters(
				parameter(byteSliceType(), outputID.Name),
				parameter(uint32ID, sectionOffsetParam.Name, startID.Name, countParam.Name),
				parameter(uint32SliceType(), stringRankID.Name, stringReferencesID.Name),
				parameter(intID, stringPositionID.Name),
			),
			parameters(parameter(intID)),
		),
	)
	offset := binaryExpression(asUint64(sectionOffsetParam), token.ADD, binaryExpression(asUint64(startID), token.MUL, integer(size4)))
	e.add(set(vectorOffsetID, token.DEFINE, offset))
	e.add(set(destinationVectorID, token.DEFINE, sliceOf(outputID, vectorOffsetID, binaryExpression(vectorOffsetID, token.ADD, binaryExpression(asUint64(countParam), token.MUL, integer(size4))))))
	nextPosition := binaryExpression(stringPositionID, token.ADD, invoke(intID, countParam))
	e.begin(rangeLoop(blankID, rawReferenceID, sliceOf(stringReferencesID, stringPositionID, nextPosition), blockOf()))
	e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(destinationVectorID, nil, integer(size4)), indexed(stringRankID, rawReferenceID))))
	e.add(set(destinationVectorID, token.ASSIGN, sliceOf(destinationVectorID, integer(size4), nil)))
	e.end()
	e.add(giveBack(nextPosition))
	e.end()
}

// encodeUnionMethod names the union writer for records in treeComponent.
//
// Takes declaration (*schema.UnionDeclaration) which declares the union.
// Takes treeComponent (int) which selects the @tree component of the writer, or -1.
//
// Returns string which is pwkEncodeUnion_<U>, or pwkEncodeUnion_<U>_InTree_<Anchor>
// inside a tree.
func (e *emitter) encodeUnionMethod(declaration *schema.UnionDeclaration, treeComponent int) string {
	if treeComponent < 0 {
		return encodeUnionPrefix + declaration.Name
	}
	return encodeUnionPrefix + declaration.Name + inTreeInfix + e.schema.Records[e.schema.SCCs[treeComponent].AnchorRecord].Name
}

// unionNeedsBlobSlab reports whether declaration has a bytes or dynamic value payload,
// both of which store data in the blob slab.
//
// Takes declaration (*schema.UnionDeclaration) which declares the union.
//
// Returns bool which reports whether a variant carries a byte slice or dynamic value.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func unionNeedsBlobSlab(declaration *schema.UnionDeclaration) bool {
	if declaration == nil {
		return false
	}
	for index := range declaration.Variants {
		kind := declaration.Variants[index].PayloadKind
		if kind == schema.UnionPayloadBytes || kind == schema.UnionPayloadValue {
			return true
		}
	}
	return false
}
