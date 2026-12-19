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
	"slices"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

// recordVerifySlice identifies the fixed-width byte array and base offset for an epoch.
type recordVerifySlice struct {
	// sliceVariable names the fixed-width byte array for the epoch.
	sliceVariable string

	// sectionID identifies the record section in diagnostics.
	sectionID string

	// epochStart locates the epoch relative to the start of a record.
	epochStart uint32
}

// emitRecordVerifySignature declares the record verifier with the required cursors and
// bitmap.
//
// Takes record (*schema.RecordDeclaration) which identifies the record and its fields.
// Takes slotCount (string) which names the length of the section table.
// Takes sectionMetadata (string) which names the section layout type.
// Takes hasString (bool) which reports whether the table contains string references.
// Takes slot (string) which selects the section in the metadata array.
func (e *emitter) emitRecordVerifySignature(record *schema.RecordDeclaration, slotCount string, sectionMetadata string, hasString bool, slot string) {
	e.rocqLine("allocates 0 claim=P-CODEGEN-PERF")
	e.beginFunction(
		e.internalSymbol("VerifyRecord_"+record.Name), nil,
		signature(
			slices.Concat(
				parameters(parameterBuffer(), parameter(boolID, "strict")), maxSliceLengthParameterIf(recordHasCollectionField(record)),
				parameters(parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))), sectionsID.Name)),
				e.verifyCursorParameters(), seenParameterIf(hasString), parameters(parameterDiagnostic()),
			),
			parameters(parameter(errorID)),
		),
	)
	e.add(set(blankID, token.ASSIGN, strictID))
	if recordHasCollectionField(record) {
		e.add(set(blankID, token.ASSIGN, maxSliceLengthID))
	}
	if e.schemaUsesOwnedCursor() {
		e.add(set(blankID, token.ASSIGN, ownedCursorID))
	}
	if e.schemaUsesSharedCursor() {
		e.add(set(blankID, token.ASSIGN, sharedCursorID))
	}
	if hasString {
		e.add(set(blankID, token.ASSIGN, seenID))
	}
	e.add(set(metadataID, token.DEFINE, indexed(sectionsID, identifier(slot))))
}

// emitRecordStringCheck checks the bounds and usage of a string reference.
//
// Takes slice (recordVerifySlice) which locates the epoch bytes and their containing
// section.
// Takes relativeOffset (uint32) which gives the field offset within the current epoch.
// Takes absoluteOffset (uint32) which gives the byte offset within the record.
func (e *emitter) emitRecordStringCheck(slice recordVerifySlice, relativeOffset uint32, absoluteOffset uint32) {
	reference := invoke(littleEndianUint32, sliceOf(e.expression(slice.sliceVariable), integer(relativeOffset), integer(relativeOffset+size4)))
	e.add(ifStatement(
		set(errID, token.DEFINE, invoke(selector(wireID, "CheckStringRef"), reference, stringEntryCountID, seenID, verifySiteExpression(slice.sectionID, absoluteOffset))),
		errNotNil(), blockOf(giveBack(errID)), nil,
	))
}

// emitRecordEnumCheck checks an enum tag against the declared members.
//
// Takes enumDeclaration (*schema.EnumDeclaration) which identifies the enumeration and
// its members.
// Takes slice (recordVerifySlice) which locates the epoch bytes and their containing
// section.
// Takes relativeOffset (uint32) which gives the field offset within the current epoch.
// Takes absoluteOffset (uint32) which gives the byte offset within the record.
func (e *emitter) emitRecordEnumCheck(enumDeclaration *schema.EnumDeclaration, slice recordVerifySlice, relativeOffset uint32, absoluteOffset uint32) {
	readExpression := readScalarConstantOffset(enumDeclaration.Underlying, e.expression(slice.sliceVariable), relativeOffset)
	enumName := e.typeReference(enumDeclaration.Name)
	if enumDeclaration.Open {
		e.add(returnIf(
			binaryExpression(strictID, token.LAND, unary(token.NOT, invoke(selector(invoke(identifier(enumName), readExpression), symbolValid)))),
			verificationFailure(
				wirePhaseRecords, identifier(slice.sectionID), binaryExpression(recordOffsetID, token.ADD, integer(absoluteOffset)), recordIndexID,
				quoted("unknown open enum value in strict mode"), wireErrInvalidValue,
			),
		))
		return
	}
	e.add(returnIf(
		unary(token.NOT, invoke(selector(invoke(identifier(enumName), readExpression), symbolValid))),
		verificationFailure(
			wirePhaseRecords, identifier(slice.sectionID), binaryExpression(recordOffsetID, token.ADD, integer(absoluteOffset)), recordIndexID,
			quoted("invalid enum value"), wireErrInvalidValue,
		),
	))
}

// emitRecordUnionCheck checks an inline union and its optional references.
//
// Takes record (*schema.RecordDeclaration) which holds the union field.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes unionDeclaration (*schema.UnionDeclaration) which describes the possible union
// variants.
// Takes slice (recordVerifySlice) which locates the epoch bytes and their containing
// section.
// Takes relativeOffset (uint32) which gives the field offset within the current epoch.
// Takes absoluteOffset (uint32) which gives the byte offset within the record.
func (e *emitter) emitRecordUnionCheck(record *schema.RecordDeclaration, field *schema.FieldDeclaration, unionDeclaration *schema.UnionDeclaration,
	slice recordVerifySlice, relativeOffset uint32, absoluteOffset uint32) {
	optionalArgument := falseID
	if field.Type.Optional {
		optionalArgument = trueID
	}
	e.add(ifStatement(
		set(
			errID, token.DEFINE,
			invoke(
				identifier(e.verifyUnionSymbol(unionDeclaration, e.unionTreeComponent(record, unionDeclaration))),
				slices.Concat(
					expressions(sliceOf(e.expression(slice.sliceVariable), integer(relativeOffset), integer(relativeOffset+size8)), optionalArgument, strictID, sectionsID),
					e.verifyCursorArguments(false), seenArgumentIf(unionHasStringVariant(unionDeclaration)),
				)...,
			),
		),
		errNotNil(),
		blockOf(giveBack(verificationFailure(
			wirePhaseRecords, identifier(slice.sectionID), binaryExpression(recordOffsetID, token.ADD, integer(absoluteOffset)), recordIndexID,
			quoted("invalid union slot"), errID,
		))),
		nil,
	))
}

// emitKeyOrderCheck compares adjacent keys using their declared type.
//
// Takes keyField (*schema.FieldDeclaration) which identifies the field that determines
// the sort order.
// Takes sectionID (string) which identifies the section in the wire directory.
// Takes offset (uint32) which locates the field within the record for diagnostics.
func (e *emitter) emitKeyOrderCheck(keyField *schema.FieldDeclaration, sectionID string, offset uint32) {
	e.emitKeyTypeOrderCheck(&keyField.Type, sectionID, offset)
}

// emitKeyTypeOrderCheck compares adjacent keys at previousOffsetID and currentOffsetID
// using keyType.
//
// Takes keyType (*schema.TypeExpression) which gives the sort key wire type.
// Takes sectionID (string) which identifies the section in the wire directory.
// Takes offset (uint32) which locates the field within the record for diagnostics.
func (e *emitter) emitKeyTypeOrderCheck(keyType *schema.TypeExpression, sectionID string, offset uint32) {
	switch keyType.Kind {
	case schema.TypeString:
		e.add(returnIf(
			binaryExpression(
				invoke(littleEndianUint32, sliceOf(bufferID, previousOffsetID, binaryExpression(previousOffsetID, token.ADD, integer(size4)))), token.GEQ,
				invoke(littleEndianUint32, sliceOf(bufferID, currentOffsetID, binaryExpression(currentOffsetID, token.ADD, integer(size4)))),
			),
			verificationFailure(
				wirePhaseRecords, identifier(sectionID), binaryExpression(recordOffsetID, token.ADD, integer(offset)), recordIndexID,
				quoted("sorted table keys not strictly ascending"), wireErrUnsorted,
			),
		))
	case schema.TypeScalar:
		e.add(returnIf(
			binaryExpression(
				readScalarExpression(keyType.Scalar, bufferID, previousOffsetID), token.GEQ,
				readScalarExpression(keyType.Scalar, bufferID, currentOffsetID),
			),
			verificationFailure(
				wirePhaseRecords, identifier(sectionID), binaryExpression(recordOffsetID, token.ADD, integer(offset)), recordIndexID,
				quoted("sorted table keys not strictly ascending"), wireErrUnsorted,
			),
		))
	case schema.TypeNamed:
		if enumDeclaration, ok := e.isEnum(keyType.Name); ok {
			e.add(returnIf(
				binaryExpression(
					readScalarExpression(enumDeclaration.Underlying, bufferID, previousOffsetID), token.GEQ,
					readScalarExpression(enumDeclaration.Underlying, bufferID, currentOffsetID),
				),
				verificationFailure(
					wirePhaseRecords, identifier(sectionID), binaryExpression(recordOffsetID, token.ADD, integer(offset)), recordIndexID,
					quoted("sorted table keys not strictly ascending"), wireErrUnsorted,
				),
			))
		}
	case schema.TypeBytes, schema.TypeArray, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
	}
}

// emitRecordAndVectorVerifiers generates the record table and vector verifiers.
func (e *emitter) emitRecordAndVectorVerifiers() {
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if e.recordNeedsVerify(record) {
			e.emitOneRecordVerifier(record)
		}
	}
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		if section.Kind == wire.SectionKindFixedVector && e.fixedVectorNeedsVerify(section) {
			e.emitOneFixedVectorVerifier(section)
		}
	}
}

// recordNeedsVerify identifies records with fields or reserved bytes to validate.
//
// Takes record (*schema.RecordDeclaration) which describes the fields and layout.
//
// Returns bool which is true when any epoch needs a per-record check.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (e *emitter) recordNeedsVerify(record *schema.RecordDeclaration) bool {
	for i := range record.Epochs {
		epoch := &record.Epochs[i]
		if len(epoch.Pads) != 0 || epoch.BitmaskSize != 0 {
			return true
		}
	}
	for i := range record.Fields {
		if e.fieldNeedsVerify(&record.Fields[i]) {
			return true
		}
	}
	return false
}

// fieldNeedsVerify identifies fields that can contain invalid wire values.
//
// Takes field (*schema.FieldDeclaration) which describes the field and its encoding.
//
// Returns bool which reports whether the verifier must inspect the field.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (e *emitter) fieldNeedsVerify(field *schema.FieldDeclaration) bool {
	if field.Deprecated {
		return true
	}
	switch field.Type.Kind {
	case schema.TypeScalar, schema.TypeArray, schema.TypeNamed:
		return e.inlineTypeNeedsCheck(&field.Type, field.RawIEEE754)
	default:
		return true
	}
}

// fixedVectorNeedsVerify identifies vectors whose elements need individual checks.
//
// Takes section (*schema.ResolvedSection) which describes the resolved directory entry.
//
// Returns bool which reports whether the vector needs element checks.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (e *emitter) fixedVectorNeedsVerify(section *schema.ResolvedSection) bool {
	if section.IsReferenceVector {
		return e.inlineReferenceTarget(section) == nil
	}
	element := section.ElementType
	if element == nil {
		return false
	}
	switch element.Kind {
	case schema.TypeScalar:
		return element.Scalar == schema.ScalarBool || (element.Scalar.IsFloat() && !section.ElementRawIEEE754)
	case schema.TypeString, schema.TypeBytes, schema.TypeValue:
		return true
	case schema.TypeArray:
		return e.inlineTypeNeedsCheck(element, section.ElementRawIEEE754)
	case schema.TypeNamed:
		if _, ok := e.isEnum(element.Name); ok {
			return true
		}
		if structDeclaration, ok := e.isStruct(element.Name); ok {
			return e.structNeedsCheck(structDeclaration)
		}
		_, isUnion := e.isUnion(element.Name)
		return isUnion
	case schema.TypeSlice, schema.TypeMap:
		return false
	}
	return false
}

// fixedVectorHasStringReference identifies vectors that may contain string references.
//
// Takes section (*schema.ResolvedSection) which describes the resolved directory entry.
//
// Returns bool which reports whether an element can refer to the string table.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (e *emitter) fixedVectorHasStringReference(section *schema.ResolvedSection) bool {
	element := section.ElementType
	if element == nil {
		return false
	}
	if element.Kind == schema.TypeString {
		return true
	}
	if element.Kind == schema.TypeNamed {
		if unionDeclaration, ok := e.isUnion(element.Name); ok {
			return unionHasStringVariant(unionDeclaration)
		}
	}
	return false
}

// emitOneRecordVerifier emits checks for every record in a table.
//
// Takes record (*schema.RecordDeclaration) which identifies the record and its fields.
func (e *emitter) emitOneRecordVerifier(record *schema.RecordDeclaration) {
	section := &e.schema.Sections[record.Slot]
	slot := e.slotConstant(section)
	sectionID := e.sectionIDConstant(section)
	hasString := e.hasString && e.recordHasStringReference(record)
	slotCount := e.symbolSlotCount()
	sectionMetadata := e.symbolSectionMetadata()

	if !isDirectRoot(record) && hasString && e.canGroupStringChecks(record) {
		e.emitGroupedStringRecordVerifier(record, slot, sectionID, slotCount, sectionMetadata)
		return
	}

	e.emitRecordVerifySignature(record, slotCount, sectionMetadata, hasString, slot)
	if hasString {
		stringSection := &e.schema.Sections[e.stringSlot]
		e.add(set(stringEntryCountID, token.DEFINE, selector(indexed(sectionsID, identifier(e.slotConstant(stringSection))), metaCount)))
		e.add(set(blankID, token.ASSIGN, stringEntryCountID))
	}
	if len(record.Epochs) > 1 {
		e.add(set(identifier("checkStride"), token.DEFINE, invoke(identifier("min"), selector(metadataID, metaStride), asUint32(integer(record.KnownStride)))))
	}
	if isDirectRoot(record) {
		e.emitDirectRootVerifierBody(record, sectionID)
		return
	}

	e.add(returnIf(binaryExpression(unary(token.NOT, selector(metadataID, symbolPresent)), token.LOR, binaryExpression(selector(metadataID, metaCount), token.EQL, integer(0))), nilID))
	e.add(set(strideID, token.DEFINE, asUint64(selector(metadataID, metaStride))))
	e.add(returnIf(binaryExpression(strideID, token.LSS, integer(record.Epoch0Stride)), shortStrideFailure(sectionID)))
	e.add(set(
		tableID, token.DEFINE,
		sliceOf(bufferID, asUint64(selector(metadataID, metaOffset)), binaryExpression(asUint64(selector(metadataID, metaOffset)), token.ADD, asUint64(selector(metadataID, metaByteLength)))),
	))
	e.add(set(recordOffsetID, token.DEFINE, asUint64(selector(metadataID, metaOffset))))
	e.begin(loop(set(recordIndexID, token.DEFINE, asUint32(integer(0))), binaryExpression(asUint64(lengthOf(tableID)), token.GEQ, strideID), increment(recordIndexID, token.INC), blockOf()))
	e.add(set(
		recordEpoch0ID, token.DEFINE,
		invoke(parenthesised(pointerTo(arrayOf(integer(record.Epoch0Stride), byteID))), sliceOf(tableID, nil, integer(record.Epoch0Stride))),
	))
	e.add(set(blankID, token.ASSIGN, recordEpoch0ID))
	for epochIndex := range record.Epochs {
		e.emitRecordEpochVerify(record, &record.Epochs[epochIndex], sectionID)
	}
	e.add(set(tableID, token.ASSIGN, sliceOf(tableID, strideID, nil)))
	e.add(set(recordOffsetID, token.ADD_ASSIGN, strideID))
	e.end()
	e.add(giveBack(nilID))
	e.end()
}

// emitGroupedStringRecordVerifier emits the function wrapper delegating a string-only
// record table to wire.VerifyStringRecords1..4.
//
// Takes record (*schema.RecordDeclaration) which identifies the record and its fields.
// Takes slot (string) which names the section slot constant.
// Takes sectionID (string) which names the section ID constant.
// Takes slotCount (string) which names the slot count constant.
// Takes sectionMetadata (string) which names the section metadata type.
func (e *emitter) emitGroupedStringRecordVerifier(record *schema.RecordDeclaration, slot, sectionID, slotCount, sectionMetadata string) {
	e.rocqLine("allocates 0 claim=P-CODEGEN-PERF")
	e.beginFunction(
		e.internalSymbol("VerifyRecord_"+record.Name), nil,
		signature(
			slices.Concat(
				parameters(parameterBuffer(), parameter(boolID, "strict")), maxSliceLengthParameterIf(recordHasCollectionField(record)),
				parameters(parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))), sectionsID.Name)),
				e.verifyCursorParameters(), seenParameterIf(true), parameters(parameterDiagnostic()),
			),
			parameters(parameter(errorID)),
		),
	)
	e.emitGroupedStringRecordBody(record, slot, sectionID)
	e.end()
}

// emitDirectRootVerifierBody emits checks for the single root of an acyclic schema.
//
// Takes record (*schema.RecordDeclaration) which identifies the record and its fields.
// Takes sectionID (string) which identifies the section in the wire directory.
func (e *emitter) emitDirectRootVerifierBody(record *schema.RecordDeclaration, sectionID string) {
	e.add(returnIf(binaryExpression(selector(metadataID, metaStride), token.LSS, integer(record.Epoch0Stride)), shortStrideFailure(sectionID)))
	e.add(set(recordOffsetID, token.DEFINE, asUint64(selector(metadataID, metaOffset))))
	e.add(set(tableID, token.DEFINE, sliceOf(bufferID, recordOffsetID, binaryExpression(recordOffsetID, token.ADD, asUint64(selector(metadataID, metaByteLength))))))
	e.add(local(token.CONST, "recordIndex", uint32ID, integer(0)))
	e.add(multiSet(expressions(blankID, blankID), token.ASSIGN, recordOffsetID, recordIndexID))
	e.add(set(
		recordEpoch0ID, token.DEFINE,
		invoke(parenthesised(pointerTo(arrayOf(integer(record.Epoch0Stride), byteID))), sliceOf(tableID, nil, integer(record.Epoch0Stride))),
	))
	e.add(set(blankID, token.ASSIGN, recordEpoch0ID))
	for epochIndex := range record.Epochs {
		e.emitRecordEpochVerify(record, &record.Epochs[epochIndex], sectionID)
	}
	e.add(giveBack(nilID))
	e.end()
}

// emitRecordEpochVerify emits checks for padding, presence bits and fields in one epoch.
//
// Takes record (*schema.RecordDeclaration) which identifies the record and its fields.
// Takes epoch (*schema.EpochLayout) which describes one record layout.
// Takes sectionID (string) which identifies the section in the wire directory.
func (e *emitter) emitRecordEpochVerify(record *schema.RecordDeclaration, epoch *schema.EpochLayout, sectionID string) {
	slice := recordVerifySlice{
		sliceVariable: recordEpoch0ID.Name,
		sectionID:     sectionID,
		epochStart:    epoch.StartOffset,
	}
	if epoch.Epoch > 0 {
		extensionWidth := epoch.EndOffset - epoch.StartOffset
		slice.sliceVariable = fmt.Sprintf("recordEpoch%d", epoch.Epoch)
		e.begin(when(binaryExpression(identifier("checkStride"), token.GEQ, integer(epoch.EndOffset))))
		e.add(set(
			e.expression(slice.sliceVariable), token.DEFINE,
			invoke(parenthesised(pointerTo(arrayOf(integer(extensionWidth), byteID))), sliceOf(tableID, integer(epoch.StartOffset), integer(epoch.EndOffset))),
		))
		e.add(set(blankID, token.ASSIGN, e.expression(slice.sliceVariable)))
	}
	for padIndex := range epoch.Pads {
		pad := epoch.Pads[padIndex]
		e.emitRecordZeroCheck(slice, pad.Offset, pad.Length, "non-zero record padding", nonCanonicalError)
	}

	if epoch.BitmaskSize > 0 {
		maskVariable := fmt.Sprintf("presenceMaskEpoch%d", epoch.Epoch)
		maskRelative := epoch.BitmaskOffset - epoch.StartOffset
		e.add(set(identifier(maskVariable), token.DEFINE, readBitmaskExpression(e.expression(slice.sliceVariable), maskRelative, epoch.BitmaskSize)))
		if uint32(epoch.BitmaskFieldCount) < epoch.BitmaskSize*bitsPerByte {
			usedMask := (uint64(1) << epoch.BitmaskFieldCount) - 1
			e.add(returnIf(
				binaryExpression(binaryExpression(identifier(maskVariable), token.AND_NOT, asUint64(hexInteger(usedMask))), token.NEQ, integer(0)),
				verificationFailure(
					wirePhaseRecords, identifier(sectionID), binaryExpression(recordOffsetID, token.ADD, integer(epoch.BitmaskOffset)), recordIndexID,
					quoted("unused bitmask bits set"), wireErrNonCanonical,
				),
			))
		}
		e.add(set(blankID, token.ASSIGN, identifier(maskVariable)))
	}

	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		if field.Since != epoch.Epoch {
			continue
		}
		e.emitRecordFieldVerify(record, field, epoch, slice)
	}

	if epoch.Epoch > 0 {
		e.end()
	}
}

// emitRecordZeroCheck emits a diagnostic when a reserved byte range contains data.
//
// Takes slice (recordVerifySlice) which locates the epoch bytes and their containing
// section.
// Takes absoluteOffset (uint32) which gives the byte offset within the record.
// Takes length (uint32) which counts the bytes to check.
// Takes message (string) which describes the validation failure.
// Takes errorExpression (string) which supplies the error returned for non-zero bytes.
func (e *emitter) emitRecordZeroCheck(slice recordVerifySlice, absoluteOffset, length uint32, message, errorExpression string) {
	if length == 0 {
		return
	}
	relativeOffset := absoluteOffset - slice.epochStart
	e.add(returnIf(
		e.expression(zeroCheckConditionExpression(slice.sliceVariable, relativeOffset, length)),
		verificationFailure(
			wirePhaseRecords, identifier(slice.sectionID), binaryExpression(recordOffsetID, token.ADD, integer(absoluteOffset)), recordIndexID,
			quoted(message), e.expression(errorExpression),
		),
	))
}

// emitRecordFieldVerify emits presence and value checks for one field.
//
// Takes record (*schema.RecordDeclaration) which identifies the record and its fields.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes epoch (*schema.EpochLayout) which describes one record layout.
// Takes slice (recordVerifySlice) which locates the epoch bytes and their containing
// section.
func (e *emitter) emitRecordFieldVerify(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	epoch *schema.EpochLayout,
	slice recordVerifySlice,
) {
	offset := field.Layout.Offset
	if field.Deprecated {
		e.begin(when(strictID))
		if field.Layout.HasBitmask {
			maskVariable := fmt.Sprintf("presenceMaskEpoch%d", epoch.Epoch)
			e.add(returnIf(
				binaryExpression(
					parenthesised(binaryExpression(identifier(maskVariable), token.AND, parenthesised(binaryExpression(asUint64(integer(1)), token.SHL, integer(field.Layout.BitmaskBit))))),
					token.NEQ, integer(0),
				),
				verificationFailure(
					wirePhaseRecords, identifier(slice.sectionID), binaryExpression(recordOffsetID, token.ADD, integer(epoch.BitmaskOffset)), recordIndexID,
					quoted("deprecated bitmask bit set"), wireErrNonCanonical,
				),
			))
		}
		e.emitRecordZeroCheck(slice, offset, field.Layout.Size, "non-zero deprecated field", nonCanonicalError)
		e.end()
		return
	}

	if field.Layout.HasBitmask {
		maskVariable := fmt.Sprintf("presenceMaskEpoch%d", epoch.Epoch)
		e.begin(when(binaryExpression(
			parenthesised(binaryExpression(identifier(maskVariable), token.AND, parenthesised(binaryExpression(asUint64(integer(1)), token.SHL, integer(field.Layout.BitmaskBit))))),
			token.EQL, integer(0),
		)))
		e.emitRecordZeroCheck(slice, offset, field.Layout.Size, "non-zero masked-off optional slot", nonCanonicalError)
		e.otherwise(nil)
		e.emitRecordFieldValueCheck(record, field, slice)
		e.end()
		return
	}

	e.emitRecordFieldValueCheck(record, field, slice)
}

// emitRecordFieldValueCheck emits checks for a present field and its references.
//
// Takes record (*schema.RecordDeclaration) which identifies the record and its fields.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes slice (recordVerifySlice) which locates the epoch bytes and their containing
// section.
func (e *emitter) emitRecordFieldValueCheck(record *schema.RecordDeclaration, field *schema.FieldDeclaration, slice recordVerifySlice) {
	absoluteOffset := field.Layout.Offset
	relativeOffset := absoluteOffset - slice.epochStart
	switch field.Type.Kind {
	case schema.TypeScalar:
		e.emitRecordScalarCheck(slice, field.Type.Scalar, absoluteOffset, field.RawIEEE754)
	case schema.TypeString:
		e.emitRecordStringCheck(slice, relativeOffset, absoluteOffset)
	case schema.TypeBytes:
		blobSection := &e.schema.Sections[e.blobSlot]
		slot := e.slotConstant(blobSection)
		e.add(ifStatement(
			set(
				errID, token.DEFINE,
				invoke(
					selector(wireID, "CheckBlobRef"),
					invoke(littleEndianUint32, sliceOf(e.expression(slice.sliceVariable), integer(relativeOffset), integer(relativeOffset+size4))),
					selector(indexed(sectionsID, identifier(slot)), metaCount),
					unary(token.AND, indexed(ownedCursorID, identifier(slot))),
					strictID,
					verifySiteExpression(slice.sectionID, absoluteOffset),
				),
			),
			errNotNil(), blockOf(giveBack(errID)), nil,
		))
	case schema.TypeValue:
		referenceExpression := invoke(littleEndianUint32, sliceOf(e.expression(slice.sliceVariable), integer(relativeOffset), integer(relativeOffset+size4)))
		e.emitVerifyValueRef(record.SectionID, binaryExpression(recordOffsetID, token.ADD, integer(absoluteOffset)), recordIndexID, referenceExpression)
	case schema.TypeArray:
		if e.inlineTypeNeedsCheck(&field.Type, field.RawIEEE754) {
			e.emitRecordInlineCheck(slice, &field.Type, absoluteOffset, field.Layout.Size, field.RawIEEE754)
		}
	case schema.TypeNamed:
		e.emitRecordNamedFieldCheck(record, field, slice)
	case schema.TypeSlice, schema.TypeMap:
		e.emitRecordSliceFieldCheck(record, field, slice)
	}
}

// emitRecordScalarCheck emits checks for Boolean and floating-point fields.
//
// Takes slice (recordVerifySlice) which locates the epoch bytes and their containing
// section.
// Takes kind (schema.ScalarKind) which identifies the scalar representation.
// Takes absoluteOffset (uint32) which gives the byte offset within the record.
// Takes rawIEEE (bool) which permits every floating-point bit pattern when set.
func (e *emitter) emitRecordScalarCheck(slice recordVerifySlice, kind schema.ScalarKind, absoluteOffset uint32, rawIEEE bool) {
	relativeOffset := absoluteOffset - slice.epochStart
	switch kind {
	case schema.ScalarBool:
		e.add(returnIf(
			binaryExpression(indexed(e.expression(slice.sliceVariable), integer(relativeOffset)), token.GTR, integer(1)),
			verificationFailure(
				wirePhaseRecords, identifier(slice.sectionID), binaryExpression(recordOffsetID, token.ADD, integer(absoluteOffset)), recordIndexID,
				quoted("invalid bool byte"), wireErrInvalidValue,
			),
		))
	case schema.ScalarF32:
		if !rawIEEE {
			e.add(returnIf(
				unary(
					token.NOT,
					invoke(
						selector(wireID, "IsCanonicalF32Bits"),
						invoke(littleEndianUint32, sliceOf(e.expression(slice.sliceVariable), integer(relativeOffset), integer(relativeOffset+size4))),
					),
				),
				verificationFailure(
					wirePhaseRecords, identifier(slice.sectionID), binaryExpression(recordOffsetID, token.ADD, integer(absoluteOffset)), recordIndexID,
					quoted("non-canonical float32"), wireErrNonCanonical,
				),
			))
		}
	case schema.ScalarF64:
		if !rawIEEE {
			e.add(returnIf(
				unary(
					token.NOT,
					invoke(
						selector(wireID, "IsCanonicalF64Bits"),
						invoke(littleEndianUint64, sliceOf(e.expression(slice.sliceVariable), integer(relativeOffset), integer(relativeOffset+size8))),
					),
				),
				verificationFailure(
					wirePhaseRecords, identifier(slice.sectionID), binaryExpression(recordOffsetID, token.ADD, integer(absoluteOffset)), recordIndexID,
					quoted("non-canonical float64"), wireErrNonCanonical,
				),
			))
		}
	case schema.ScalarNone, schema.ScalarU8, schema.ScalarI8, schema.ScalarU16, schema.ScalarI16,
		schema.ScalarU32, schema.ScalarI32, schema.ScalarU64, schema.ScalarI64:
	}
}

// emitRecordInlineCheck checks an inline array or struct field inside a record.
//
// Takes slice (recordVerifySlice) which locates the epoch bytes and their containing
// section.
// Takes expression (*schema.TypeExpression) which describes the field type.
// Takes absoluteOffset (uint32) which gives the byte offset within the record.
// Takes size (uint32) which gives the encoded width in bytes.
// Takes rawIEEE (bool) which permits every floating-point bit pattern when set.
func (e *emitter) emitRecordInlineCheck(slice recordVerifySlice, expression *schema.TypeExpression, absoluteOffset, size uint32, rawIEEE bool) {
	relativeOffset := absoluteOffset - slice.epochStart
	e.beginCheck()
	e.emitInlineValueCheck(slice.sliceVariable, expression, relativeOffset, size, rawIEEE)
	e.add(giveBack(nilID))
	e.endCheck(ifStatement(nil, errNotNil(), blockOf(giveBack(verificationFailure(
		wirePhaseRecords, identifier(slice.sectionID), binaryExpression(recordOffsetID, token.ADD, integer(absoluteOffset)), recordIndexID,
		quoted("invalid inline value"), errID,
	))), nil))
}

// emitRecordNamedFieldCheck emits checks for a named record field.
//
// Takes record (*schema.RecordDeclaration) which identifies the record and its fields.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes slice (recordVerifySlice) which locates the epoch bytes and their containing
// section.
func (e *emitter) emitRecordNamedFieldCheck(record *schema.RecordDeclaration, field *schema.FieldDeclaration, slice recordVerifySlice) {
	absoluteOffset := field.Layout.Offset
	relativeOffset := absoluteOffset - slice.epochStart
	if enumDeclaration, ok := e.isEnum(field.Type.Name); ok {
		e.emitRecordEnumCheck(enumDeclaration, slice, relativeOffset, absoluteOffset)
		return
	}
	if structDeclaration, ok := e.isStruct(field.Type.Name); ok {
		if e.structNeedsCheck(structDeclaration) {
			e.add(ifStatement(
				set(
					errID, token.DEFINE,
					invoke(
						identifier(e.internalSymbol("VerifyStruct_"+structDeclaration.Name)),
						sliceOf(e.expression(slice.sliceVariable), integer(relativeOffset), integer(relativeOffset+structDeclaration.Size)), strictID,
					),
				),
				errNotNil(),
				blockOf(giveBack(verificationFailure(
					wirePhaseRecords, identifier(slice.sectionID), binaryExpression(recordOffsetID, token.ADD, integer(absoluteOffset)), recordIndexID,
					quoted("invalid inline struct"), errID,
				))),
				nil,
			))
		}
		return
	}
	if unionDeclaration, ok := e.isUnion(field.Type.Name); ok {
		e.emitRecordUnionCheck(record, field, unionDeclaration, slice, relativeOffset, absoluteOffset)
		return
	}
	if target, ok := e.isRecord(field.Type.Name); ok {
		isSameTree := e.isTreeWalkReference(record, target)
		referenceExpression := invoke(littleEndianUint32, sliceOf(e.expression(slice.sliceVariable), integer(relativeOffset), integer(relativeOffset+size4)))
		e.emitRecordReferenceDiagnosticCheck(referenceExpression, target, field.Type.Optional, isSameTree, slice.sectionID, absoluteOffset)
	}
}

// emitRecordReferenceDiagnosticCheck emits a diagnostic for an invalid record reference.
//
// Takes referenceExpression (ast.Expr) which supplies the one-based record reference.
// Takes target (*schema.RecordDeclaration) which identifies the referenced record type.
// Takes optional (bool) which permits an absent reference.
// Takes isSameTree (bool) which reports whether the tree walk checks the order of the
// reference, so this pass checks only its bounds.
// Takes sectionID (string) which identifies the section in the wire directory.
// Takes offset (uint32) which locates the field within the record for diagnostics.
func (e *emitter) emitRecordReferenceDiagnosticCheck(referenceExpression ast.Expr, target *schema.RecordDeclaration, optional, isSameTree bool, sectionID string, offset uint32) {
	targetSection := &e.schema.Sections[target.Slot]
	slot := e.slotConstant(targetSection)
	count := selector(indexed(sectionsID, identifier(slot)), metaCount)
	optionalExpr := falseID
	if optional {
		optionalExpr = trueID
	}
	site := verifySiteExpression(sectionID, offset)
	var check ast.Expr
	switch {
	case !isSameTree && (target.Graph == schema.GraphOwned || target.Graph == schema.GraphTree):
		check = invoke(selector(wireID, "CheckOwnedRef"), referenceExpression, count, unary(token.AND, indexed(ownedCursorID, identifier(slot))), optionalExpr, strictID, site)
	case !isSameTree && target.Graph == schema.GraphShared && !e.isDAGVertex(target):
		check = invoke(selector(wireID, "CheckSharedRef"), referenceExpression, count, unary(token.AND, indexed(sharedCursorID, identifier(slot))), optionalExpr, strictID, site)
	default:
		check = invoke(selector(wireID, "CheckOwnedRef"), referenceExpression, count, nilID, optionalExpr, strictID, site)
	}
	e.add(ifStatement(set(errID, token.DEFINE, check), errNotNil(), blockOf(giveBack(errID)), nil))
}

// emitRecordSliceFieldCheck emits bounds, ownership and ordering checks for a collection.
//
// Takes record (*schema.RecordDeclaration) which identifies the record and its fields.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes slice (recordVerifySlice) which locates the epoch bytes and their containing
// section.
func (e *emitter) emitRecordSliceFieldCheck(record *schema.RecordDeclaration, field *schema.FieldDeclaration, slice recordVerifySlice) {
	absoluteOffset := field.Layout.Offset
	relativeOffset := absoluteOffset - slice.epochStart
	targetSection, ok := e.schema.SectionByID(field.TargetSectionID)
	if !ok {
		return
	}
	slot := e.slotConstant(targetSection)
	var targetRecord *schema.RecordDeclaration
	isSameTree, isTreeChildren := false, false
	if targetSection.Kind == wire.SectionKindRecordTable && targetSection.RecordIndex >= 0 {
		targetRecord = &e.schema.Records[targetSection.RecordIndex]
		isSameTree = e.isTreeWalkReference(record, targetRecord)
		isTreeChildren = isTreeEdge(record, targetRecord)
	}
	var cursorExpr ast.Expr = nilID
	if !isSameTree {
		cursorExpr = unary(token.AND, indexed(ownedCursorID, identifier(slot)))
	}
	var targetStruct *schema.StructDeclaration
	if targetSection.Kind == wire.SectionKindFixedVector && targetSection.ElementType != nil && targetSection.ElementType.Kind == schema.TypeNamed {
		if candidate, ok := e.isStruct(targetSection.ElementType.Name); ok && candidate.SortedBy != "" && candidate.SortedByFieldIndex >= 0 {
			targetStruct = candidate
		}
	}
	raw8 := sliceOf(e.expression(slice.sliceVariable), integer(relativeOffset), integer(relativeOffset+size8))
	targetCount := selector(indexed(sectionsID, identifier(slot)), metaCount)
	site := verifySiteExpression(slice.sectionID, absoluteOffset)
	needSorted := !isTreeChildren && targetRecord != nil && targetRecord.SortedBy != "" && targetRecord.SortedByFieldIndex >= 0
	inlineRefTarget := e.inlineReferenceTarget(targetSection)
	if !needSorted && targetStruct == nil && inlineRefTarget == nil {
		e.add(ifStatement(
			set(errID, token.DEFINE, invoke(selector(wireID, "CheckOwnedSlice"), raw8, targetCount, cursorExpr, maxSliceLengthID, strictID, site)),
			errNotNil(), blockOf(giveBack(errID)), nil,
		))
		return
	}
	e.begin(blockOf())
	e.add(multiSet(
		expressions(sliceStartID, sliceCountID, errID), token.DEFINE,
		invoke(selector(wireID, "CheckOwnedSliceRange"), raw8, targetCount, cursorExpr, maxSliceLengthID, strictID, site),
	))
	e.add(returnIf(errNotNil(), errID))
	e.begin(when(binaryExpression(sliceCountID, token.GTR, integer(0))))
	if needSorted {
		e.emitPerSliceSortedCheck(targetRecord, slot, slice.sectionID, absoluteOffset)
	}
	if targetStruct != nil {
		e.emitPerSliceSortedStructCheck(targetStruct, slot, slice.sectionID, absoluteOffset)
	}
	if inlineRefTarget != nil {
		e.emitReferenceSliceCheck(inlineRefTarget, targetSection, slice.sectionID, absoluteOffset)
	}
	e.end()
	e.end()
}

// emitPerSliceSortedStructCheck requires strictly increasing keys within a packed
// FixedVector slice of a @sorted_by inline struct.
//
// Takes targetStruct (*schema.StructDeclaration) which describes the inline struct.
// Takes slot (string) which selects the vector section in the metadata array.
// Takes sectionID (string) which identifies the referring record section.
// Takes offset (uint32) which locates the field within the record for diagnostics.
func (e *emitter) emitPerSliceSortedStructCheck(targetStruct *schema.StructDeclaration, slot, sectionID string, offset uint32) {
	keyField := &targetStruct.Fields[targetStruct.SortedByFieldIndex]
	e.add(set(targetMetadataID, token.DEFINE, indexed(sectionsID, identifier(slot))))
	e.emitSortedSliceKeyLoop(integer(targetStruct.Size), keyField.Offset, func() {
		e.emitKeyTypeOrderCheck(&keyField.Type, sectionID, offset)
	})
}

// emitPerSliceSortedCheck requires strictly increasing keys within each sorted slice.
//
// The resolved sort key must index a field in targetRecord. An invalid field index causes
// a panic.
//
// Takes targetRecord (*schema.RecordDeclaration) which describes the records to compare.
// Takes slot (string) which selects the section in the metadata array.
// Takes sectionID (string) which identifies the section in the wire directory.
// Takes offset (uint32) which locates the field within the record for diagnostics.
func (e *emitter) emitPerSliceSortedCheck(targetRecord *schema.RecordDeclaration, slot, sectionID string, offset uint32) {
	keyField := &targetRecord.Fields[targetRecord.SortedByFieldIndex]
	keyOffset := keyField.Layout.Offset
	e.add(set(targetMetadataID, token.DEFINE, indexed(sectionsID, identifier(slot))))
	if keyField.Since > 0 {
		e.begin(when(binaryExpression(
			binaryExpression(sliceCountID, token.GTR, integer(1)), token.LAND,
			binaryExpression(selector(targetMetadataID, metaStride), token.LSS, integer(keyOffset+keyField.Layout.Size)),
		)))
		e.add(giveBack(verificationFailure(
			wirePhaseRecords, identifier(sectionID), binaryExpression(recordOffsetID, token.ADD, integer(offset)), recordIndexID,
			quoted("missing sort keys compare equal"), wireErrUnsorted,
		)))
		e.end()
	}
	e.emitSortedSliceKeyLoop(asUint64(selector(targetMetadataID, metaStride)), keyOffset, func() {
		e.emitKeyOrderCheck(keyField, sectionID, offset)
	})
}

// emitSortedSliceKeyLoop emits the loop that visits each adjacent pair of elements in a
// sorted slice, with previousOffset and currentOffset set to their sort keys.
//
// Takes stride (ast.Expr) which gives the element width as a uint64 expression.
// Takes keyOffset (uint32) which locates the sort key inside an element.
// Takes compare (func()) which emits the key comparison inside the loop.
func (e *emitter) emitSortedSliceKeyLoop(stride ast.Expr, keyOffset uint32, compare func()) {
	keyAt := func(position ast.Expr) ast.Expr {
		return binaryExpression(
			binaryExpression(
				asUint64(selector(targetMetadataID, metaOffset)), token.ADD,
				binaryExpression(asUint64(position), token.MUL, stride),
			),
			token.ADD, integer(keyOffset),
		)
	}
	e.begin(loop(set(elementPositionID, token.DEFINE, asUint32(integer(1))), binaryExpression(elementPositionID, token.LSS, sliceCountID), increment(elementPositionID, token.INC), blockOf()))
	e.add(set(previousOffsetID, token.DEFINE, keyAt(binaryExpression(binaryExpression(sliceStartID, token.ADD, elementPositionID), token.SUB, integer(1)))))
	e.add(set(currentOffsetID, token.DEFINE, keyAt(binaryExpression(sliceStartID, token.ADD, elementPositionID))))
	compare()
	e.end()
}

// emitOneFixedVectorVerifier generates element checks for one fixed-width vector.
//
// Takes section (*schema.ResolvedSection) which describes the resolved directory entry.
func (e *emitter) emitOneFixedVectorVerifier(section *schema.ResolvedSection) {
	slot := e.slotConstant(section)
	sectionID := e.sectionIDConstant(section)
	hasString := e.hasString && e.fixedVectorHasStringReference(section)
	slotCount := e.symbolSlotCount()
	sectionMetadata := e.symbolSectionMetadata()
	e.rocqLine("allocates 0 claim=P-CODEGEN-PERF")
	e.beginFunction(
		e.internalSymbol("VerifyVector_"+section.Name), nil,
		signature(
			slices.Concat(
				parameters(parameterBuffer(), parameter(boolID, "strict"), parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))), sectionsID.Name)),
				e.verifyCursorParameters(), seenParameterIf(hasString), parameters(parameterDiagnostic()),
			),
			parameters(parameter(errorID)),
		),
	)
	if e.emitWireFixedVectorCall(section, slot, sectionID) {
		e.end()
		return
	}
	e.add(multiSet(expressions(blankID, blankID, blankID), token.ASSIGN, bufferID, strictID, diagnosticID))
	if e.schemaUsesOwnedCursor() {
		e.add(set(blankID, token.ASSIGN, ownedCursorID))
	}
	if e.schemaUsesSharedCursor() {
		e.add(set(blankID, token.ASSIGN, sharedCursorID))
	}
	if hasString {
		e.add(set(blankID, token.ASSIGN, seenID))
	}
	e.add(set(metadataID, token.DEFINE, indexed(sectionsID, identifier(slot))))
	e.add(returnIf(binaryExpression(unary(token.NOT, selector(metadataID, symbolPresent)), token.LOR, binaryExpression(selector(metadataID, metaCount), token.EQL, integer(0))), nilID))
	e.emitFixedVectorLoopBody(section, sectionID)
	e.add(giveBack(nilID))
	e.end()
}

// emitWireFixedVectorCall emits a single-call wire verifier for vector kinds handled
// directly by wire.Verify*Vector helpers.
//
// Takes section (*schema.ResolvedSection) which describes the resolved directory entry.
// Takes slot (string) which names the vector section's slot constant.
// Takes sectionID (string) which names the vector section's ID constant.
//
// Returns bool which is true when a direct wire helper call was emitted.
func (e *emitter) emitWireFixedVectorCall(section *schema.ResolvedSection, slot, sectionID string) bool {
	metaExpr := indexed(sectionsID, identifier(slot))
	if section.IsReferenceVector {
		return e.emitWireRefVectorCall(section, metaExpr, sectionID)
	}
	element := section.ElementType
	if element == nil {
		return false
	}
	switch element.Kind {
	case schema.TypeString:
		stringSlot := e.slotConstant(&e.schema.Sections[e.stringSlot])
		e.add(giveBack(invoke(
			selector(wireID, "VerifyStringVector"),
			bufferID, metaExpr, identifier(sectionID),
			selector(indexed(sectionsID, identifier(stringSlot)), metaCount), seenID, diagnosticID,
		)))
		return true
	case schema.TypeBytes:
		blobSlot := e.slotConstant(&e.schema.Sections[e.blobSlot])
		e.add(giveBack(invoke(
			selector(wireID, "VerifyBlobVector"),
			bufferID, metaExpr, identifier(sectionID),
			selector(indexed(sectionsID, identifier(blobSlot)), metaCount),
			unary(token.AND, indexed(ownedCursorID, identifier(blobSlot))), strictID, diagnosticID,
		)))
		return true
	case schema.TypeScalar:
		if element.Scalar == schema.ScalarBool {
			e.add(giveBack(invoke(selector(wireID, "VerifyBoolVector"), bufferID, metaExpr, identifier(sectionID), diagnosticID)))
			return true
		}
	case schema.TypeNamed:
		return e.emitWireEnumVectorCall(element.Name, metaExpr, sectionID)
	case schema.TypeArray, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
	}
	return false
}

// emitWireRefVectorCall emits wire.VerifyRefVector for a fixed reference vector.
//
// Takes section (*schema.ResolvedSection) which describes the reference vector.
// Takes metaExpr (ast.Expr) which selects the section metadata.
// Takes sectionID (string) which names the section ID constant.
//
// Returns bool which is true when the target record was resolved.
func (e *emitter) emitWireRefVectorCall(section *schema.ResolvedSection, metaExpr ast.Expr, sectionID string) bool {
	target, ok := e.recordBySectionID(section.ReferenceTargetSectionID)
	if !ok {
		return false
	}
	targetSlot := e.slotConstant(&e.schema.Sections[target.Slot])
	var sharedPtr ast.Expr = nilID
	if target.Graph == schema.GraphShared && !e.isDAGVertex(target) {
		sharedPtr = unary(token.AND, indexed(sharedCursorID, identifier(targetSlot)))
	}
	e.add(giveBack(invoke(
		selector(wireID, "VerifyRefVector"),
		bufferID, metaExpr, identifier(sectionID),
		selector(indexed(sectionsID, identifier(targetSlot)), metaCount), sharedPtr, strictID, diagnosticID,
	)))
	return true
}

// emitWireEnumVectorCall emits wire.VerifyEnumVector when name resolves to an enum.
//
// Takes name (string) which names the element type.
// Takes metaExpr (ast.Expr) which selects the section metadata.
// Takes sectionID (string) which names the section ID constant.
//
// Returns bool which is true when name is an enum and the call was emitted.
func (e *emitter) emitWireEnumVectorCall(name string, metaExpr ast.Expr, sectionID string) bool {
	enumDeclaration, ok := e.isEnum(name)
	if !ok {
		return false
	}
	openExpr := falseID
	if enumDeclaration.Open {
		openExpr = trueID
	}
	enumName := e.typeReference(enumDeclaration.Name)
	validFunc := closure(
		signature(parameters(parameter(uint64ID, rawID.Name)), parameters(parameter(boolID))),
		blockOf(giveBack(invoke(selector(invoke(identifier(enumName), rawID), symbolValid)))),
	)
	e.add(giveBack(invoke(
		selector(wireID, "VerifyEnumVector"),
		bufferID, metaExpr, identifier(sectionID), openExpr, strictID, validFunc, diagnosticID,
	)))
	return true
}

// emitFixedVectorLoopBody generates the checks for each entry in a vector not handled by
// a wire.Verify*Vector helper.
//
// Takes section (*schema.ResolvedSection) which describes the resolved directory entry.
// Takes sectionID (string) which identifies the section in the wire directory.
func (e *emitter) emitFixedVectorLoopBody(section *schema.ResolvedSection, sectionID string) {
	element := section.ElementType
	if element == nil {
		return
	}
	switch element.Kind {
	case schema.TypeScalar:
		if element.Scalar.IsFloat() && !section.ElementRawIEEE754 {
			e.emitFixedVectorStepStart(section.Stride)
			e.emitFixedVectorFloatCheck(element.Scalar, sectionID)
			e.emitFixedVectorStepEnd(section.Stride)
		}
	case schema.TypeArray:
		if e.inlineTypeNeedsCheck(element, section.ElementRawIEEE754) {
			e.emitFixedVectorStepStart(section.Stride)
			e.add(set(itemID, token.DEFINE, invoke(parenthesised(pointerTo(arrayOf(integer(section.Stride), byteID))), sliceOf(vectorID, nil, integer(section.Stride)))))
			e.beginCheck()
			e.emitInlineValueCheck("item", element, 0, section.Stride, section.ElementRawIEEE754)
			e.add(giveBack(nilID))
			e.endCheck(ifStatement(nil, errNotNil(), blockOf(giveBack(verificationFailure(
				wirePhaseRecords, identifier(sectionID), elementOffsetID, indexID, quoted("invalid array vector element"), errID,
			))), nil))
			e.emitFixedVectorStepEnd(section.Stride)
		}
	case schema.TypeNamed:
		e.emitFixedVectorNamedCheck(section, element, sectionID)
	case schema.TypeValue:
		e.emitFixedVectorStepStart(section.Stride)
		referenceExpression := invoke(littleEndianUint32, sliceOf(vectorID, nil, integer(size4)))
		e.emitVerifyValueRef(section.SectionID, elementOffsetID, indexID, referenceExpression)
		e.emitFixedVectorStepEnd(section.Stride)
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap:
	}
}

// emitFixedVectorBytes selects the verified byte range of a vector.
func (e *emitter) emitFixedVectorBytes() {
	start := asUint64(selector(metadataID, metaOffset))
	end := binaryExpression(start, token.ADD, asUint64(selector(metadataID, metaByteLength)))
	e.add(set(vectorID, token.DEFINE, sliceOf(bufferID, start, end)))
}

// emitFixedVectorStepStart opens a loop over fixed-width entries in a vector.
//
// Takes stride (uint32) which gives the distance between consecutive entries in bytes.
func (e *emitter) emitFixedVectorStepStart(stride uint32) {
	e.emitFixedVectorBytes()
	e.add(set(elementOffsetID, token.DEFINE, asUint64(selector(metadataID, metaOffset))))
	e.begin(loop(set(indexID, token.DEFINE, asUint32(integer(0))), binaryExpression(lengthOf(vectorID), token.GEQ, integer(stride)), increment(indexID, token.INC), blockOf()))
}

// emitFixedVectorStepEnd advances the byte slice and offset before closing the loop.
//
// Takes stride (uint32) which gives the distance between consecutive entries in bytes.
func (e *emitter) emitFixedVectorStepEnd(stride uint32) {
	e.add(set(vectorID, token.ASSIGN, sliceOf(vectorID, integer(stride), nil)))
	e.add(set(elementOffsetID, token.ADD_ASSIGN, integer(stride)))
	e.end()
}

// emitFixedVectorReferenceCheck emits checks for a single inline-verified vector
// reference (used by sorted and shared reference slices).
//
// Takes target (*schema.RecordDeclaration) which identifies the referenced record type.
// Takes sectionID (string) which identifies the section in the wire directory.
func (e *emitter) emitFixedVectorReferenceCheck(target *schema.RecordDeclaration, sectionID string) {
	targetSection := &e.schema.Sections[target.Slot]
	targetSlotName := e.slotConstant(targetSection)
	e.add(returnIf(
		binaryExpression(referenceID, token.EQL, integer(0)),
		verificationFailure(wirePhaseRecords, identifier(sectionID), elementOffsetID, indexID, quoted("reference vector entry is zero"), wireErrInvalidValue),
	))
	e.add(returnIf(
		binaryExpression(referenceID, token.GTR, selector(indexed(sectionsID, identifier(targetSlotName)), metaCount)),
		verificationFailure(wirePhaseRecords, identifier(sectionID), elementOffsetID, indexID, quoted("reference vector entry out of bounds"), wireErrBoundsViolation),
	))
	if target.Graph == schema.GraphShared && !e.isDAGVertex(target) {
		e.begin(when(strictID))
		e.add(set(identifier("targetIndex"), token.DEFINE, asUint64(binaryExpression(referenceID, token.SUB, integer(1)))))
		e.add(returnIf(
			binaryExpression(identifier("targetIndex"), token.GTR, indexed(sharedCursorID, identifier(targetSlotName))),
			verificationFailure(wirePhaseRecords, identifier(sectionID), elementOffsetID, indexID, quoted("shared reference vector out of order"), wireErrNonCanonical),
		))
		e.add(ifStatement(
			nil, binaryExpression(identifier("targetIndex"), token.EQL, indexed(sharedCursorID, identifier(targetSlotName))),
			blockOf(increment(indexed(sharedCursorID, identifier(targetSlotName)), token.INC)), nil,
		))
		e.end()
	}
}

// emitFixedVectorFloatCheck checks the canonical bits of one floating-point element.
//
// Takes kind (schema.ScalarKind) which identifies the scalar representation.
// Takes sectionID (string) which identifies the section in the wire directory.
func (e *emitter) emitFixedVectorFloatCheck(kind schema.ScalarKind, sectionID string) {
	switch kind {
	case schema.ScalarF32:
		e.add(returnIf(
			unary(token.NOT, invoke(selector(wireID, "IsCanonicalF32Bits"), invoke(littleEndianUint32, sliceOf(vectorID, nil, integer(size4))))),
			verificationFailure(wirePhaseRecords, identifier(sectionID), elementOffsetID, indexID, quoted("non-canonical float32 in vector"), wireErrNonCanonical),
		))
	case schema.ScalarF64:
		e.add(returnIf(
			unary(token.NOT, invoke(selector(wireID, "IsCanonicalF64Bits"), invoke(littleEndianUint64, sliceOf(vectorID, nil, integer(size8))))),
			verificationFailure(wirePhaseRecords, identifier(sectionID), elementOffsetID, indexID, quoted("non-canonical float64 in vector"), wireErrNonCanonical),
		))
	case schema.ScalarNone, schema.ScalarBool, schema.ScalarU8, schema.ScalarI8, schema.ScalarU16, schema.ScalarI16,
		schema.ScalarU32, schema.ScalarI32, schema.ScalarU64, schema.ScalarI64:
	}
}

// emitFixedVectorNamedCheck checks struct or union elements in a vector.
//
// Takes section (*schema.ResolvedSection) which describes the vector and its owner.
// Takes element (*schema.TypeExpression) which describes the inline type of each element.
// Takes sectionID (string) which identifies the section in the wire directory.
func (e *emitter) emitFixedVectorNamedCheck(section *schema.ResolvedSection, element *schema.TypeExpression, sectionID string) {
	if structDeclaration, ok := e.isStruct(element.Name); ok {
		if !e.structNeedsCheck(structDeclaration) {
			return
		}
		e.emitFixedVectorStepStart(structDeclaration.Size)
		e.add(ifStatement(
			set(errID, token.DEFINE, invoke(identifier(e.internalSymbol("VerifyStruct_"+structDeclaration.Name)), sliceOf(vectorID, nil, integer(structDeclaration.Size)), strictID)),
			errNotNil(),
			blockOf(giveBack(verificationFailure(wirePhaseRecords, identifier(sectionID), elementOffsetID, indexID, quoted("invalid struct in vector"), errID))),
			nil,
		))
		e.emitFixedVectorStepEnd(structDeclaration.Size)
		return
	}
	if unionDeclaration, ok := e.isUnion(element.Name); ok {
		owner, ok := e.isRecord(section.OwnerRecord)
		if !ok {
			e.fail("missing union vector owner record " + section.OwnerRecord)
			return
		}
		e.emitFixedVectorStepStart(size8)
		e.add(ifStatement(
			set(
				errID, token.DEFINE,
				invoke(
					identifier(e.verifyUnionSymbol(unionDeclaration, e.unionTreeComponent(owner, unionDeclaration))),
					slices.Concat(
						expressions(sliceOf(vectorID, nil, integer(size8)), falseID, strictID, sectionsID),
						e.verifyCursorArguments(false), seenArgumentIf(unionHasStringVariant(unionDeclaration)),
					)...,
				),
			),
			errNotNil(),
			blockOf(giveBack(verificationFailure(wirePhaseRecords, identifier(sectionID), elementOffsetID, indexID, quoted("invalid union in vector"), errID))),
			nil,
		))
		e.emitFixedVectorStepEnd(size8)
	}
}

// shortStrideFailure generates an ErrInvalidDirectory diagnostic for a record stride
// shorter than the first epoch.
//
// Takes sectionID (string) which names the section ID constant of the table.
//
// Returns ast.Expr which calls wire.FailVerify with wire.ErrInvalidDirectory.
func shortStrideFailure(sectionID string) ast.Expr {
	return verificationFailure(
		wirePhaseDirectory, identifier(sectionID), asUint64(selector(metadataID, metaOffset)), integer(0),
		quoted("record stride is shorter than the first epoch"), wireErrInvalidDirectory,
	)
}
