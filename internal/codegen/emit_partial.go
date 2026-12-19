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
	// partialAllocatesNone claims that a partial view function does not allocate.
	partialAllocatesNone = "allocates 0 claim=P-CODEGEN-PERF"

	// partialNoNarrowing claims that a partial view function narrows no integer.
	partialNoNarrowing = "no-narrowing claim=P-CODEGEN-PERF"

	// partialRequiresSelf states that a partial view method needs a non-nil receiver.
	partialRequiresSelf = "requires self != nil claim=P-CODEGEN-PERF"

	// partialRequiresSection requires a non-nil section and raw record for partial views.
	partialRequiresSection = "requires self.section != nil && self.raw != nil claim=P-CODEGEN-PERF"

	// symbolSlotForID names the generated helper that maps a section ID to its slot.
	symbolSlotForID = "SlotForID"

	// sectionIDParameter names the section ID parameter of the section openers.
	sectionIDParameter = "sectionID"

	// partialSectionCoreField names the embedded wire.PartialSectionCore field.
	partialSectionCoreField = "PartialSectionCore"
)

// emitPartialViews generates section views and record accessors that check bounds on each
// read.
//
// Secondary roots get an alias of the primary root's section view and their own
// Open<Root>Section functions.
func (e *emitter) emitPartialViews() {
	root := e.rootName
	sectionView := root + "SectionView"
	primaryConfig := e.partialConfigVariableName()

	e.beginType(sectionView, structOf(nil), false)
	e.member(parameter(selector(wireID, partialSectionCoreField)))
	e.member(parameter(arrayOf(identifier(e.internalSymbol("SlotCount")), identifier(e.sharedSymbol("SectionMeta"))), sectionsID.Name))
	e.end()

	e.emitPartialSectionReferenceMethods(sectionView)
	directory := root + directorySuffix
	e.emitDirectoryType(sectionView, directory, primaryConfig)
	if e.multiRoot() {
		e.forEachRoot(func() {
			if e.rootName+"SectionView" != sectionView {
				e.typeSpecification(e.rootName+"SectionView", identifier(sectionView), true)
				e.typeSpecification(e.rootName+directorySuffix, identifier(directory), true)
			}
			e.emitPartialOpenConfigVariable()
			e.emitOpenSectionFunction(sectionView)
			e.emitOpenDirectoryFunction(directory)
		})
	} else {
		e.emitPartialOpenConfigVariable()
		e.emitOpenSectionFunction(sectionView)
		e.emitOpenDirectoryFunction(directory)
	}

	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if record.Synthetic {
			continue
		}
		e.emitRecordPartialView(sectionView, record)
	}
}

// partialConfigVariableName returns the package-level PartialOpenConfig variable name for
// the active root.
//
// Returns string which uniquely names the root's PartialOpenConfig variable.
func (e *emitter) partialConfigVariableName() string {
	return e.internalSymbol("PartialConfig_" + e.rootName)
}

// emitPartialOpenConfigVariable declares the static wire.PartialOpenConfig for the active
// root.
func (e *emitter) emitPartialOpenConfigVariable() {
	rootSection := &e.schema.Sections[e.root.Slot]
	fields := []ast.Expr{
		keyed(identifier("Specs"), sliceOf(identifier(e.internalSymbol("SectionSpecs")), nil, nil)),
	}
	if e.multiRoot() {
		var unreachable []ast.Expr
		for index := range e.schema.Sections {
			section := &e.schema.Sections[index]
			if !e.sectionInScope(section) {
				unreachable = append(unreachable, identifier(e.slotConstant(section)))
			}
		}
		if len(unreachable) > 0 {
			fields = append(fields, keyed(identifier("UnreachableSlots"), composite(arrayOf(nil, uint16ID), unreachable...)))
		}
	}
	stringSlotExpr := ast.Expr(unary(token.SUB, integer(1)))
	if e.hasString {
		stringSlotExpr = invoke(identifier("int16"), identifier(e.slotConstant(&e.schema.Sections[e.stringSlot])))
	}
	blobSlotExpr := ast.Expr(unary(token.SUB, integer(1)))
	if e.hasBlob {
		blobSlotExpr = invoke(identifier("int16"), identifier(e.slotConstant(&e.schema.Sections[e.blobSlot])))
	}
	fields = append(
		fields,
		keyed(identifier("RootSectionID"), identifier(rootSectionIDConstant(e.rootName))),
		keyed(identifier("RootSlot"), identifier(e.slotConstant(rootSection))),
		keyed(identifier("StringSlot"), stringSlotExpr),
		keyed(identifier("BlobSlot"), blobSlotExpr),
	)
	if e.multiRoot() || !e.root.InCyclicSCC {
		fields = append(fields, keyed(identifier("RequireSingleRoot"), trueID))
	}
	e.group(token.VAR)
	e.valueSpecification(e.partialConfigVariableName(), nil, composite(selector(wireID, "PartialOpenConfig"), fields...))
	e.end()
}

// emitPartialSectionReferenceMethods generates bounds checks for record and slice
// references.
//
// Takes sectionView (string) which names the section view type.
func (e *emitter) emitPartialSectionReferenceMethods(sectionView string) {
	if e.scope.emitRocqDirectives {
		e.rocqLine(partialAllocatesNone)
		e.rocqLine(partialNoNarrowing)
		e.rocqLine(partialRequiresSelf)
		e.rocqLine("nopanic claim=P-CODEGEN-PERF")
	}
	e.beginFunction(
		"ReferenceValid", parameters(parameter(pointerTo(identifier(sectionView)), sectionViewReceiverID.Name)),
		signature(parameters(parameter(uint16ID, targetSectionIdentifierID.Name), parameterReference()), parameters(parameter(boolID))),
	)
	e.add(multiSet(expressions(slotID, okID), token.DEFINE, invoke(identifier(e.internalSymbol(symbolSlotForID)), targetSectionIdentifierID)))
	e.add(giveBack(invoke(selector(wireID, "PartialReferenceValid"), sliceOf(selector(sectionViewReceiverID, sectionsID.Name), nil, nil), slotID, okID, referenceID)))
	e.end()

	if e.scope.emitRocqDirectives {
		e.rocqLine(partialAllocatesNone)
		e.rocqLine(partialNoNarrowing)
		e.rocqLine(partialRequiresSelf)
		e.rocqLine("nopanic claim=P-CODEGEN-PERF")
	}
	e.beginFunction(
		"SliceValid", parameters(parameter(pointerTo(identifier(sectionView)), sectionViewReceiverID.Name)),
		signature(parameters(parameter(uint16ID, targetSectionIdentifierID.Name), parameter(uint32ID, "start", countID.Name)), parameters(parameter(boolID))),
	)
	e.add(multiSet(expressions(slotID, okID), token.DEFINE, invoke(identifier(e.internalSymbol(symbolSlotForID)), targetSectionIdentifierID)))
	e.add(giveBack(invoke(selector(wireID, "PartialSliceValid"), sliceOf(selector(sectionViewReceiverID, sectionsID.Name), nil, nil), slotID, okID, startID, countID)))
	e.end()
}

// emitOpenSectionFunction generates a section opener that checks the header, checksum,
// schema identity and directory.
//
// The opener defers record checks until access.
//
// Takes sectionView (string) which names the section view type.
func (e *emitter) emitOpenSectionFunction(sectionView string) {
	configID := identifier("config")
	e.beginFunction(
		e.openSectionFunctionName(), nil,
		signature(
			parameters(parameterBuffer(), parameter(uint16ID, sectionIDParameter), parameterLimits(), parameterCompatibilityID(), parameterFingerprint()),
			parameters(parameter(identifier(sectionView), outputID.Name), parameter(errorID, errID.Name)),
		),
	)
	e.add(set(configID, token.DEFINE, identifier(e.partialConfigVariableName())))
	e.add(set(selector(configID, "CompatibilityID"), token.ASSIGN, compatibilityIDParameter))
	e.add(set(selector(configID, "Fingerprint"), token.ASSIGN, fingerprintParameter))
	e.begin(ifStatement(
		set(errID, token.ASSIGN, invoke(
			selector(wireID, "OpenSectionBase"), bufferID, identifier(sectionIDParameter), e.limitsArgument(),
			unary(token.AND, configID), sliceOf(selector(outputID, sectionsID.Name), nil, nil), unary(token.AND, selector(outputID, partialSectionCoreField)),
		)),
		errNotNil(), blockOf(), nil,
	))
	e.add(giveBack(composite(identifier(sectionView)), errID))
	e.end()
	e.add(giveBack(outputID, nilID))
	e.end()
}

// emitDirectoryType generates the checked directory type and a constant-time Section
// lookup that reuses the verified metadata.
//
// Takes sectionView (string) which names the section view type.
// Takes directory (string) which names the directory type.
// Takes configName (string) which names the PartialOpenConfig variable passed to
// InitPartialSection.
func (e *emitter) emitDirectoryType(sectionView, directory, configName string) {
	e.beginType(directory, structOf(nil), false)
	e.member(parameterBuffer())
	e.member(parameter(arrayOf(identifier(e.internalSymbol("SlotCount")), identifier(e.sharedSymbol("SectionMeta"))), sectionsID.Name))
	e.end()

	if e.scope.emitRocqDirectives {
		e.rocqLine(partialAllocatesNone)
		e.rocqLine(partialNoNarrowing)
		e.rocqLine(partialRequiresSelf)
	}
	e.beginFunction(
		"Section", parameters(parameter(pointerTo(identifier(directory)), sectionViewReceiverID.Name)),
		signature(parameters(parameter(uint16ID, sectionIDParameter)), parameters(parameter(identifier(sectionView), outputID.Name), parameter(errorID, errID.Name))),
	)
	e.begin(ifStatement(
		set(errID, token.ASSIGN, invoke(
			selector(wireID, "InitPartialSection"), selector(sectionViewReceiverID, bufferID.Name), identifier(sectionIDParameter),
			unary(token.AND, identifier(configName)), sliceOf(selector(sectionViewReceiverID, sectionsID.Name), nil, nil),
			unary(token.AND, selector(outputID, partialSectionCoreField)),
		)),
		errNotNil(), blockOf(), nil,
	))
	e.add(giveBack(composite(identifier(sectionView)), errID))
	e.end()
	e.add(set(selector(outputID, sectionsID.Name), token.ASSIGN, selector(sectionViewReceiverID, sectionsID.Name)))
	e.add(giveBack(outputID, nilID))
	e.end()
}

// emitOpenDirectoryFunction generates directory openers that check the frame metadata
// once for all subsequent section lookups.
//
// Takes directory (string) which names the directory type.
func (e *emitter) emitOpenDirectoryFunction(directory string) {
	configID := identifier("config")
	if e.scope.emitRocqDirectives {
		e.rocqLine("allocates 0 except=indirect claim=P-CODEGEN-PERF")
		e.rocqLine(partialNoNarrowing)
	}
	e.beginFunction(
		e.openDirectoryFunctionName(), nil,
		signature(
			parameters(parameterBuffer(), parameterLimits(), parameterCompatibilityID(), parameterFingerprint()),
			parameters(parameter(identifier(directory), outputID.Name), parameter(errorID, errID.Name)),
		),
	)
	e.add(set(configID, token.DEFINE, identifier(e.partialConfigVariableName())))
	e.add(set(selector(configID, "CompatibilityID"), token.ASSIGN, compatibilityIDParameter))
	e.add(set(selector(configID, "Fingerprint"), token.ASSIGN, fingerprintParameter))
	e.begin(ifStatement(
		set(errID, token.ASSIGN, invoke(
			selector(wireID, "OpenDirectoryBase"), bufferID, e.limitsArgument(), unary(token.AND, configID), sliceOf(selector(outputID, sectionsID.Name), nil, nil),
		)),
		errNotNil(), blockOf(), nil,
	))
	e.add(giveBack(composite(identifier(directory)), errID))
	e.end()
	e.add(set(selector(outputID, bufferID.Name), token.ASSIGN, bufferID))
	e.add(giveBack(outputID, nilID))
	e.end()

	root := e.rootName
	e.beginFunction(
		openPrefix+root+directorySuffix, nil,
		signature(parameters(parameterBuffer(), parameterLimits()), parameters(parameter(identifier(directory)), parameter(errorID))),
	)
	e.add(giveBack(invoke(
		identifier(e.openDirectoryFunctionName()), bufferID, limitsID,
		identifier(expectedCompatibilityConstant(root)), identifier(expectedFingerprintVariable(root)),
	)))
	e.end()

	e.beginFunction(
		openPrefix+root+directorySuffix+"WithIdentity", nil,
		signature(
			parameters(parameterBuffer(), parameterLimits(), parameter(identifier(e.identityTypeName()), identityID.Name)),
			parameters(parameter(identifier(directory)), parameter(errorID)),
		),
	)
	e.add(giveBack(invoke(
		identifier(e.openDirectoryFunctionName()), bufferID, limitsID,
		selector(identityID, symbolSchemaCompatibilityID), selector(identityID, symbolSchemaFingerprint),
	)))
	e.end()
}

// emitRecordPartialView generates a record view and a checked lookup by index.
//
// Takes sectionView (string) which names the section view type.
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
func (e *emitter) emitRecordPartialView(sectionView string, record *schema.RecordDeclaration) {
	recordSection := &e.schema.Sections[record.Slot]
	partialView := e.scopedType(record.Name) + "PartialView"

	e.beginFunction(
		record.Name+symbolElementAt, parameters(parameter(pointerTo(identifier(sectionView)), sectionViewReceiverID.Name)),
		signature(parameters(parameterIndex()), parameters(parameter(identifier(partialView)), parameter(boolID))),
	)
	e.add(multiSet(
		expressions(rawID, offsetID, strideID, okID), token.DEFINE,
		invoke(
			selector(wireID, "PartialRecordRawAt"), unary(token.AND, selector(sectionViewReceiverID, partialSectionCoreField)),
			identifier(e.sectionIDConstant(recordSection)), indexID, integer(record.Epoch0Stride),
		),
	))
	e.add(returnIf(unary(token.NOT, okID), composite(identifier(partialView)), falseID))
	e.add(giveBack(
		composite(
			identifier(partialView), keyed(sectionIdentifier, sectionViewReceiverID),
			keyed(rawID, invoke(parenthesised(pointerTo(arrayOf(integer(record.Epoch0Stride), byteID))), rawID)),
			keyed(offsetID, offsetID), keyed(strideID, strideID),
		),
		trueID,
	))
	e.end()

	e.beginType(partialView, structOf(nil), false)
	e.member(parameter(pointerTo(identifier(sectionView)), "section"))
	e.member(parameter(pointerTo(arrayOf(integer(record.Epoch0Stride), byteID)), rawID.Name))
	e.member(parameter(uint32ID, offsetID.Name))
	e.member(parameter(uint32ID, strideID.Name))
	e.end()

	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated {
			continue
		}
		e.emitPartialFieldGetter(record, partialView, field)
	}
}

// emitPartialFieldGetter selects the checked getter for the field type.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes partialView (string) which names the partial record view type.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
func (e *emitter) emitPartialFieldGetter(record *schema.RecordDeclaration, partialView string, field *schema.FieldDeclaration) {
	name := goName(field.Name)
	switch field.Type.Kind {
	case schema.TypeScalar:
		e.emitPartialScalarGetter(record, partialView, name, field)
	case schema.TypeString:
		e.emitPartialStringGetter(record, partialView, name, field)
	case schema.TypeBytes:
		e.emitPartialBytesGetter(record, partialView, name, field)
	case schema.TypeNamed:
		e.emitPartialNamedGetter(record, partialView, name, field)
	case schema.TypeSlice, schema.TypeMap:
		e.emitPartialSliceGetter(record, partialView, name, field)
	case schema.TypeArray, schema.TypeValue:
	}
}

// partialEpochPrep emits stride and buffer bounds checks for fields added after the first
// epoch.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes absentReturn (...ast.Expr) which lists the results for a missing field.
//
// Returns ast.Expr which selects the bytes of the field's epoch.
// Returns uint32 which gives the field offset relative to those bytes.
func (e *emitter) partialEpochPrep(record *schema.RecordDeclaration, field *schema.FieldDeclaration, absentReturn ...ast.Expr) (ast.Expr, uint32) {
	if field.Since == 0 {
		return viewRaw, field.Layout.Offset
	}
	epoch := &record.Epochs[field.Since]
	extensionID := identifier("extension")
	e.add(multiSet(
		expressions(extensionID, okID), token.DEFINE,
		invoke(
			selector(wireID, "PartialEpochBytes"), unary(token.AND, selector(viewSection, partialSectionCoreField)),
			selector(viewReceiverID, offsetID.Name), selector(viewReceiverID, strideID.Name),
			integer(epoch.StartOffset), identifier(e.strideConstant(record.Name, epoch.Epoch)),
		),
	))
	e.add(returnIf(unary(token.NOT, okID), absentReturn...))
	return extensionID, field.Layout.Offset - epoch.StartOffset
}

// beginPartialViewMethod starts a record partial view method with its RocqHopper
// precondition when directives are enabled.
//
// Takes name (string) which names the method.
// Takes partialView (string) which names the partial record view receiver type.
// Takes functionType (*ast.FuncType) which supplies the method signature.
func (e *emitter) beginPartialViewMethod(name, partialView string, functionType *ast.FuncType) {
	if e.scope.emitRocqDirectives {
		e.rocqLine(partialRequiresSection)
	}
	e.beginFunction(name, parameters(parameter(identifier(partialView), viewReceiverID.Name)), functionType)
}

// emitPartialScalarGetter generates a checked scalar getter for a partial view.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes partialView (string) which names the partial record view type.
// Takes name (string) which supplies the exported field name.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
func (e *emitter) emitPartialScalarGetter(record *schema.RecordDeclaration, partialView, name string, field *schema.FieldDeclaration) {
	goType := field.Type.Scalar.GoType()
	if field.Layout.HasBitmask {
		e.emitPartialHasMethod(record, partialView, name, field)
		zero := e.zeroValueExpression(&field.Type)
		e.beginPartialViewMethod(name, partialView, signature(nil, parameters(parameter(e.expression(goType)), parameter(boolID))))
		sliceVariable, relativeOffset := e.partialEpochPrep(record, field, zero, falseID)
		e.emitReturnIfAbsent(record, field, sliceVariable, zero, falseID)
		e.add(giveBack(readScalarConstantOffset(field.Type.Scalar, sliceVariable, relativeOffset), trueID))
		e.end()

		return
	}
	e.beginPartialViewMethod(name, partialView, signature(nil, parameters(parameter(e.expression(goType)))))
	sliceVariable, relativeOffset := e.partialEpochPrep(record, field, e.defaultValueExpression(field))
	e.add(giveBack(readScalarConstantOffset(field.Type.Scalar, sliceVariable, relativeOffset)))
	e.end()
}

// emitPartialStringGetter generates checked string and byte getters for a partial view.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes partialView (string) which names the partial record view type.
// Takes name (string) which supplies the exported field name.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
func (e *emitter) emitPartialStringGetter(record *schema.RecordDeclaration, partialView, name string, field *schema.FieldDeclaration) {
	if field.Layout.HasBitmask {
		e.emitPartialHasMethod(record, partialView, name, field)
	}
	e.beginPartialViewMethod(name+"Bytes", partialView, signature(nil, parameters(parameter(byteSliceType()), parameter(boolID))))
	sliceVariable, relativeOffset := e.partialEpochPrep(record, field, nilID, falseID)
	if field.Layout.HasBitmask {
		e.emitReturnIfAbsent(record, field, sliceVariable, nilID, falseID)
	}
	e.add(giveBack(invoke(
		selector(wireID, "PartialStringBytesAt"), unary(token.AND, selector(viewSection, partialSectionCoreField)),
		invoke(littleEndianUint32, sliceOf(sliceVariable, integer(relativeOffset), nil)),
	)))
	e.end()
	e.beginPartialViewMethod(name, partialView, signature(nil, parameters(parameter(stringID), parameter(boolID))))
	if field.Since == 0 && !field.Layout.HasBitmask {
		e.add(giveBack(invoke(
			selector(wireID, "PartialStringAt"), unary(token.AND, selector(viewSection, partialSectionCoreField)),
			invoke(littleEndianUint32, sliceOf(viewRaw, integer(field.Layout.Offset), nil)),
		)))
	} else {
		e.add(multiSet(expressions(rawBytesID, okID), token.DEFINE, invoke(selector(viewReceiverID, name+"Bytes"))))
		e.add(returnIf(unary(token.NOT, okID), quoted(""), falseID))
		e.add(giveBack(invoke(stringID, rawBytesID), trueID))
	}
	e.end()
}

// emitPartialBytesGetter generates a checked blob getter for a partial view.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes partialView (string) which names the partial record view type.
// Takes name (string) which supplies the exported field name.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
func (e *emitter) emitPartialBytesGetter(record *schema.RecordDeclaration, partialView, name string, field *schema.FieldDeclaration) {
	e.beginPartialViewMethod(name, partialView, signature(nil, parameters(parameter(byteSliceType()), parameter(boolID))))
	sliceVariable, relativeOffset := e.partialEpochPrep(record, field, nilID, falseID)
	e.add(giveBack(invoke(
		selector(wireID, "PartialBlobBytesAt"), unary(token.AND, selector(viewSection, partialSectionCoreField)),
		invoke(littleEndianUint32, sliceOf(sliceVariable, integer(relativeOffset), nil)),
	)))
	e.end()
}

// emitPartialNamedGetter generates checked enum or record accessors for a partial view.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes partialView (string) which names the partial record view type.
// Takes name (string) which supplies the exported field name.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
func (e *emitter) emitPartialNamedGetter(record *schema.RecordDeclaration, partialView, name string, field *schema.FieldDeclaration) {
	if enumDeclaration, ok := e.isEnum(field.Type.Name); ok {
		e.emitPartialEnumGetter(record, partialView, name, field, enumDeclaration)
		return
	}
	if structDeclaration, ok := e.isStruct(field.Type.Name); ok {
		e.emitPartialStructGetter(record, partialView, name, field, structDeclaration)
		return
	}
	if unionDeclaration, ok := e.isUnion(field.Type.Name); ok {
		e.emitPartialUnionGetters(record, partialView, name, field, unionDeclaration)
		return
	}
	if target, ok := e.isRecord(field.Type.Name); ok {
		targetSection := &e.schema.Sections[target.Slot]
		targetPartialView := e.scopedType(target.Name) + "PartialView"
		e.beginPartialViewMethod(name, partialView, signature(nil, parameters(parameter(identifier(targetPartialView)), parameter(boolID))))
		sliceVariable, relativeOffset := e.partialEpochPrep(record, field, composite(identifier(targetPartialView)), falseID)
		e.add(multiSet(
			expressions(rawID, offsetID, strideID, okID), token.DEFINE,
			invoke(
				selector(wireID, "PartialRefRawAt"), unary(token.AND, selector(viewSection, partialSectionCoreField)),
				indexed(selector(viewSection, sectionsID.Name), identifier(e.slotConstant(targetSection))),
				invoke(littleEndianUint32, sliceOf(sliceVariable, integer(relativeOffset), integer(relativeOffset+size4))),
				integer(target.Epoch0Stride),
			),
		))
		e.add(returnIf(unary(token.NOT, okID), composite(identifier(targetPartialView)), falseID))
		e.add(giveBack(
			composite(
				identifier(targetPartialView), keyed(sectionIdentifier, viewSection),
				keyed(rawID, invoke(parenthesised(pointerTo(arrayOf(integer(target.Epoch0Stride), byteID))), rawID)),
				keyed(offsetID, offsetID), keyed(strideID, strideID),
			),
			trueID,
		))
		e.end()
	}
}

// emitPartialHasMethod generates the presence test of an optional field on a partial
// view.
//
// A record whose stride ends before the field's epoch reports the field as absent.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes partialView (string) which names the partial record view type.
// Takes name (string) which supplies the exported field name.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
func (e *emitter) emitPartialHasMethod(record *schema.RecordDeclaration, partialView, name string, field *schema.FieldDeclaration) {
	e.beginPartialViewMethod(symbolPresence+name, partialView, signature(nil, parameters(parameter(boolID))))
	sliceVariable, _ := e.partialEpochPrep(record, field, falseID)
	e.add(giveBack(binaryExpression(presenceBit(record, field, sliceVariable), token.NEQ, integer(0))))
	e.end()
}

// emitPartialEnumGetter generates a checked enum getter for a partial view.
//
// An optional enum also gets a presence test. Callers can use Valid on the result to
// check membership, since partial views only check bounds.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes partialView (string) which names the partial record view type.
// Takes name (string) which supplies the exported field name.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes enumDeclaration (*schema.EnumDeclaration) which specifies the enum and its
// underlying scalar.
func (e *emitter) emitPartialEnumGetter(
	record *schema.RecordDeclaration,
	partialView, name string,
	field *schema.FieldDeclaration,
	enumDeclaration *schema.EnumDeclaration,
) {
	enumName := e.typeReference(enumDeclaration.Name)
	if field.Layout.HasBitmask {
		e.emitPartialHasMethod(record, partialView, name, field)
		e.beginPartialViewMethod(name, partialView, signature(nil, parameters(parameter(identifier(enumName)), parameter(boolID))))
		sliceVariable, relativeOffset := e.partialEpochPrep(record, field, integer(0), falseID)
		e.emitReturnIfAbsent(record, field, sliceVariable, integer(0), falseID)
		e.add(giveBack(invoke(identifier(enumName), readScalarConstantOffset(enumDeclaration.Underlying, sliceVariable, relativeOffset)), trueID))
		e.end()

		return
	}
	e.beginPartialViewMethod(name, partialView, signature(nil, parameters(parameter(identifier(enumName)))))
	sliceVariable, relativeOffset := e.partialEpochPrep(record, field, e.defaultValueExpression(field))
	e.add(giveBack(invoke(identifier(enumName), readScalarConstantOffset(enumDeclaration.Underlying, sliceVariable, relativeOffset))))
	e.end()
}

// emitPartialStructGetter generates a getter that borrows a bounded range of inline
// record bytes.
//
// The getter returns a zero struct when the record stride predates the field's epoch.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes partialView (string) which names the partial record view type.
// Takes name (string) which supplies the exported field name.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes structDeclaration (*schema.StructDeclaration) which describes the inline struct
// and its layout.
func (e *emitter) emitPartialStructGetter(
	record *schema.RecordDeclaration,
	partialView, name string,
	field *schema.FieldDeclaration,
	structDeclaration *schema.StructDeclaration,
) {
	viewType := e.scopedType(structDeclaration.Name) + viewSuffix
	if field.Layout.HasBitmask {
		e.emitPartialHasMethod(record, partialView, name, field)
		e.beginPartialViewMethod(name, partialView, signature(nil, parameters(parameter(identifier(viewType)), parameter(boolID))))
		sliceVariable, relativeOffset := e.partialEpochPrep(record, field, composite(identifier(viewType)), falseID)
		e.emitReturnIfAbsent(record, field, sliceVariable, composite(identifier(viewType)), falseID)
		e.add(giveBack(inlineStructView(viewType, structDeclaration, sliceVariable, relativeOffset), trueID))
		e.end()

		return
	}
	e.beginPartialViewMethod(name, partialView, signature(nil, parameters(parameter(identifier(viewType)))))
	sliceVariable, relativeOffset := e.partialEpochPrep(record, field, zeroStructView(viewType, structDeclaration.Size))
	e.add(giveBack(inlineStructView(viewType, structDeclaration, sliceVariable, relativeOffset)))
	e.end()
}

// emitPartialUnionGetters generates checked tag and payload getters for a partial view.
//
// A record that predates the field yields the None tag. Callers can check tags with Valid
// and payload references with ReferenceValid.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes partialView (string) which names the partial record view type.
// Takes name (string) which supplies the exported field name.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes unionDeclaration (*schema.UnionDeclaration) which defines the union variants.
func (e *emitter) emitPartialUnionGetters(
	record *schema.RecordDeclaration,
	partialView, name string,
	field *schema.FieldDeclaration,
	unionDeclaration *schema.UnionDeclaration,
) {
	unionName := e.scopedType(unionDeclaration.Name)
	tagType := unionTagType(unionName)
	noneConstant := unionTagConstant(unionName, "None")

	e.beginPartialViewMethod(name+"Tag", partialView, signature(nil, parameters(parameter(identifier(tagType)))))
	sliceVariable, relativeOffset := e.partialEpochPrep(record, field, identifier(noneConstant))
	e.add(giveBack(invoke(identifier(tagType), indexed(sliceVariable, integer(relativeOffset)))))
	e.end()
	if field.Type.Optional {
		if e.scope.emitRocqDirectives {
			e.rocqLine(partialRequiresSection)
		}
		e.function(
			symbolPresence+name, parameters(parameter(identifier(partialView), viewReceiverID.Name)), signature(nil, parameters(parameter(boolID))),
			blockOf(giveBack(binaryExpression(invoke(selector(viewReceiverID, name+"Tag")), token.NEQ, identifier(noneConstant)))),
		)
	}
	e.beginPartialViewMethod(name+"Payload", partialView, signature(nil, parameters(parameter(uint32ID))))
	payloadSlice, payloadOffset := e.partialEpochPrep(record, field, integer(0))
	e.add(giveBack(invoke(littleEndianUint32, sliceOf(payloadSlice, integer(payloadOffset+size4), integer(payloadOffset+size8)))))
	e.end()
}

// emitPartialSliceGetter generates a checked range lookup for a slice field.
//
// Takes record (*schema.RecordDeclaration) which describes the record and its layout.
// Takes partialView (string) which names the partial record view type.
// Takes name (string) which supplies the exported field name.
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
func (e *emitter) emitPartialSliceGetter(record *schema.RecordDeclaration, partialView, name string, field *schema.FieldDeclaration) {
	section, ok := e.schema.SectionByID(field.TargetSectionID)
	if !ok {
		return
	}
	e.beginPartialViewMethod(name+"Range", partialView, signature(nil, parameters(parameter(uint32ID), parameter(uint32ID), parameter(boolID))))
	sliceVariable, relativeOffset := e.partialEpochPrep(record, field, integer(0), integer(0), trueID)
	e.add(giveBack(invoke(
		selector(wireID, "PartialSliceRange"),
		sliceOf(sliceVariable, integer(relativeOffset), integer(relativeOffset+size8)),
		indexed(selector(viewSection, sectionsID.Name), identifier(e.slotConstant(section))),
	)))
	e.end()
}

// inlineStructView builds a struct view over the bytes of an inline struct.
//
// Takes viewType (string) which names the struct view type.
// Takes structDeclaration (*schema.StructDeclaration) which describes the inline struct
// and its layout.
// Takes sliceVariable (ast.Expr) which identifies the bytes that hold the struct.
// Takes relativeOffset (uint32) which locates the struct in those bytes.
//
// Returns ast.Expr which builds the struct view.
func inlineStructView(viewType string, structDeclaration *schema.StructDeclaration, sliceVariable ast.Expr, relativeOffset uint32) ast.Expr {
	return composite(
		identifier(viewType),
		keyed(
			rawID,
			invoke(
				parenthesised(pointerTo(arrayOf(integer(structDeclaration.Size), byteID))),
				sliceOf(sliceVariable, integer(relativeOffset), integer(relativeOffset+structDeclaration.Size)),
			),
		),
	)
}

// parameterCompatibilityID declares the compatibility ID a partial opener expects.
//
// Returns *ast.Field which declares compatibilityID as a uint64.
func parameterCompatibilityID() *ast.Field {
	return parameter(uint64ID, compatibilityIDParameter.Name)
}

// parameterFingerprint declares the schema fingerprint a partial opener expects.
//
// Returns *ast.Field which declares fingerprint as a 16-byte array.
func parameterFingerprint() *ast.Field {
	return parameter(arrayOf(integer(size16), byteID), fingerprintParameter.Name)
}
