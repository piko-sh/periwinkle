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

const (
	// unionTableMinVariants sets the minimum variant count for emitting a lookup table.
	unionTableMinVariants = 3

	// symbolTagLocal names the local holding a decoded union tag.
	symbolTagLocal = "tag"

	// symbolVerifySite names wire.VerifySite in generated reference checks.
	symbolVerifySite = "VerifySite"

	// symbolCheckOwnedRef names wire.CheckOwnedRef in generated reference checks.
	symbolCheckOwnedRef = "CheckOwnedRef"
)

// unionRecordTableMode describes whether every variant of a union shares one uniform
// record reference check and can use a compact tag-to-slot table.
type unionRecordTableMode uint8

const (
	// unionTableNone indicates the union uses a switch verifier.
	unionTableNone unionRecordTableMode = iota

	// unionTableOwned checks every variant with wire.CheckOwnedRef and an owned cursor.
	unionTableOwned

	// unionTableBoundsOnly checks every variant with wire.CheckOwnedRef and a nil cursor.
	unionTableBoundsOnly

	// unionTableShared checks every variant with wire.CheckSharedRef and a shared cursor.
	unionTableShared
)

// emitStructVerifiers generates checks for inline structs with padding or constrained
// fields.
func (e *emitter) emitStructVerifiers() {
	for index := range e.schema.Structs {
		structDeclaration := &e.schema.Structs[index]
		if !e.structNeedsCheck(structDeclaration) {
			continue
		}
		e.rocqLine("allocates 0 claim=P-CODEGEN-PERF")
		e.rocqLine("codegen boundschecks == 0 claim=P-CODEGEN-PERF")
		e.rocqLine("borrows data claim=P-CODEGEN-PERF")
		e.beginFunction(
			e.internalSymbol("VerifyStruct_"+structDeclaration.Name), nil,
			signature(parameters(parameter(byteSliceType(), dataID.Name), parameter(boolID, "strict")), parameters(parameter(errorID))),
		)
		e.add(set(blankID, token.ASSIGN, strictID))
		e.add(returnIf(binaryExpression(lengthOf(dataID), token.LSS, integer(structDeclaration.Size)), wireErrBoundsViolation))
		e.add(set(rawID, token.DEFINE, invoke(parenthesised(pointerTo(arrayOf(integer(structDeclaration.Size), byteID))), sliceOf(dataID, nil, integer(structDeclaration.Size)))))
		e.add(set(blankID, token.ASSIGN, rawID))
		for padIndex := range structDeclaration.Pads {
			pad := structDeclaration.Pads[padIndex]
			e.emitZeroCheck(rawID.Name, pad.Offset, pad.Length, nonCanonicalError)
		}
		for fieldIndex := range structDeclaration.Fields {
			field := &structDeclaration.Fields[fieldIndex]
			e.emitInlineValueCheck(rawID.Name, &field.Type, field.Offset, field.Size, field.RawIEEE754)
		}
		e.add(giveBack(nilID))
		e.end()
	}
}

// structNeedsCheck identifies struct layouts that require validation.
//
// Takes structDeclaration (*schema.StructDeclaration) which describes the inline struct
// and its fields.
//
// Returns bool which reports whether padding or a field needs checking.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (e *emitter) structNeedsCheck(structDeclaration *schema.StructDeclaration) bool {
	if len(structDeclaration.Pads) > 0 {
		return true
	}
	for index := range structDeclaration.Fields {
		field := &structDeclaration.Fields[index]
		if e.inlineTypeNeedsCheck(&field.Type, field.RawIEEE754) {
			return true
		}
	}
	return false
}

// emitZeroCheck emits a check that every byte in the range is zero.
//
// Takes sliceVariable (string) which names the byte slice being checked.
// Takes offset (uint32) which gives the byte offset within the containing value.
// Takes length (uint32) which counts the bytes to check.
// Takes errorExpression (string) which supplies the error returned for non-zero bytes.
func (e *emitter) emitZeroCheck(sliceVariable string, offset, length uint32, errorExpression string) {
	if length == 0 {
		return
	}
	e.add(returnIf(e.expression(zeroCheckConditionExpression(sliceVariable, offset, length)), e.expression(errorExpression)))
}

// emitInlineValueCheck emits field checks for a fixed byte offset.
//
// Takes sliceVariable (string) which names the byte slice being checked.
// Takes expression (*schema.TypeExpression) which describes the field type.
// Takes offset (uint32) which gives the byte offset within the containing value.
// Takes size (uint32) which gives the encoded width in bytes.
// Takes rawIEEE (bool) which permits every floating-point bit pattern when set.
func (e *emitter) emitInlineValueCheck(sliceVariable string, expression *schema.TypeExpression, offset, size uint32, rawIEEE bool) {
	e.emitInlineValueCheckDepth(sliceVariable, expression, offset, size, rawIEEE, 0)
}

// emitInlineValueCheckDepth emits field checks for a fixed byte offset using bounded
// subslices for fixed arrays so the compiler can prove every read in bounds.
//
// Takes sliceVariable (string) which names the byte slice being checked.
// Takes expression (*schema.TypeExpression) which describes the field type.
// Takes offset (uint32) which gives the byte offset within the containing value.
// Takes size (uint32) which gives the encoded width in bytes.
// Takes rawIEEE (bool) which permits every floating-point bit pattern when set.
// Takes depth (int) which distinguishes nested array loop variables.
func (e *emitter) emitInlineValueCheckDepth(sliceVariable string, expression *schema.TypeExpression, offset, size uint32, rawIEEE bool, depth int) {
	switch expression.Kind {
	case schema.TypeScalar:
		e.emitScalarValueCheck(sliceVariable, expression.Scalar, fmt.Sprintf(decimalFormat, offset), rawIEEE)
	case schema.TypeNamed:
		if enumDeclaration, ok := e.isEnum(expression.Name); ok {
			e.emitEnumValueCheck(sliceVariable, enumDeclaration, fmt.Sprintf(decimalFormat, offset))
			return
		}
		if structDeclaration, ok := e.isStruct(expression.Name); ok && e.structNeedsCheck(structDeclaration) {
			e.add(ifStatement(
				set(
					errID, token.DEFINE,
					invoke(identifier(e.internalSymbol("VerifyStruct_"+structDeclaration.Name)),
						sliceOf(e.expression(sliceVariable), integer(offset), integer(offset+structDeclaration.Size)), strictID),
				),
				errNotNil(), blockOf(giveBack(errID)), nil,
			))
		}
	case schema.TypeArray:
		elementSize := size / expression.ArrayLength
		if e.inlineTypeNeedsCheck(expression.Element, rawIEEE) {
			tailName := "arrayTail"
			if depth > 0 {
				tailName = fmt.Sprintf("arrayTail%d", depth)
			}
			tailID := identifier(tailName)
			e.begin(loop(
				set(tailID, token.DEFINE, sliceOf(e.expression(sliceVariable), integer(offset), integer(offset+size))),
				binaryExpression(lengthOf(tailID), token.GEQ, integer(elementSize)),
				set(tailID, token.ASSIGN, sliceOf(tailID, integer(elementSize), nil)),
				blockOf(),
			))
			e.emitInlineValueCheckDepth(tailName, expression.Element, 0, elementSize, rawIEEE, depth+1)
			e.end()
		}
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
	}
}

// inlineTypeNeedsCheck identifies inline types whose elements need validation.
//
// Takes expression (*schema.TypeExpression) which describes the field type.
// Takes rawIEEE (bool) which permits every floating-point bit pattern when set.
//
// Returns bool which reports whether any element needs a check.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (e *emitter) inlineTypeNeedsCheck(expression *schema.TypeExpression, rawIEEE bool) bool {
	switch expression.Kind {
	case schema.TypeScalar:
		if expression.Scalar == schema.ScalarBool {
			return true
		}
		return expression.Scalar.IsFloat() && !rawIEEE
	case schema.TypeNamed:
		if _, ok := e.isEnum(expression.Name); ok {
			return true
		}
		if structDeclaration, ok := e.isStruct(expression.Name); ok {
			return e.structNeedsCheck(structDeclaration)
		}
		return true
	case schema.TypeArray:
		return e.inlineTypeNeedsCheck(expression.Element, rawIEEE)
	default:
		return false
	}
}

// emitScalarValueCheck emits checks for Boolean and floating-point representations.
//
// Takes sliceVariable (string) which names the byte slice being checked.
// Takes kind (schema.ScalarKind) which identifies the scalar representation.
// Takes offsetExpression (string) which computes the byte offset at run time.
// Takes rawIEEE (bool) which permits every floating-point bit pattern when set.
func (e *emitter) emitScalarValueCheck(sliceVariable string, kind schema.ScalarKind, offsetExpression string, rawIEEE bool) {
	switch kind {
	case schema.ScalarBool:
		e.add(returnIf(binaryExpression(indexed(e.expression(sliceVariable), e.expression(offsetExpression)), token.GTR, integer(1)), wireErrInvalidValue))
	case schema.ScalarF32:
		if !rawIEEE {
			e.add(returnIf(
				unary(
					token.NOT,
					invoke(
						selector(wireID, "IsCanonicalF32Bits"),
						invoke(littleEndianUint32, sliceOf(e.expression(sliceVariable), e.expression(offsetExpression), binaryExpression(e.expression(offsetExpression), token.ADD, integer(size4)))),
					),
				),
				wireErrNonCanonical,
			))
		}
	case schema.ScalarF64:
		if !rawIEEE {
			e.add(returnIf(
				unary(
					token.NOT,
					invoke(
						selector(wireID, "IsCanonicalF64Bits"),
						invoke(littleEndianUint64, sliceOf(e.expression(sliceVariable), e.expression(offsetExpression), binaryExpression(e.expression(offsetExpression), token.ADD, integer(size8)))),
					),
				),
				wireErrNonCanonical,
			))
		}
	case schema.ScalarNone, schema.ScalarU8, schema.ScalarI8, schema.ScalarU16, schema.ScalarI16,
		schema.ScalarU32, schema.ScalarI32, schema.ScalarU64, schema.ScalarI64:
	}
}

// emitEnumValueCheck emits checks for the accepted values of an enumeration.
//
// Takes sliceVariable (string) which names the byte slice being checked.
// Takes declaration (*schema.EnumDeclaration) which describes the enumeration and its
// members.
// Takes offsetExpression (string) which computes the byte offset at run time.
func (e *emitter) emitEnumValueCheck(sliceVariable string, declaration *schema.EnumDeclaration, offsetExpression string) {
	readExpression := readScalarExpression(declaration.Underlying, e.expression(sliceVariable), e.expression(offsetExpression))
	enumName := e.typeReference(declaration.Name)
	if declaration.Open {
		e.add(returnIf(binaryExpression(strictID, token.LAND, unary(token.NOT, invoke(selector(invoke(identifier(enumName), readExpression), symbolValid)))), wireErrInvalidValue))
		return
	}
	e.add(returnIf(unary(token.NOT, invoke(selector(invoke(identifier(enumName), readExpression), symbolValid))), wireErrInvalidValue))
}

// emitUnionVerifiers generates a verifier for each union slot layout.
func (e *emitter) emitUnionVerifiers() {
	for index := range e.schema.Unions {
		declaration := &e.schema.Unions[index]
		if !e.unionFitsSlabs(declaration) {
			continue
		}
		trees, outside := e.unionSites(declaration)
		tableEmitted := false
		if outside || len(trees) == 0 {
			tableEmitted = e.emitOneUnionVerifier(declaration, -1, tableEmitted)
		}
		for _, component := range trees {
			tableEmitted = e.emitOneUnionVerifier(declaration, component, tableEmitted)
		}
	}
}

// schemaHasCyclicComponent looks for recursive components in the resolved schema.
//
// Returns bool which reports whether the schema contains a recursive tree or graph.
func (e *emitter) schemaHasCyclicComponent() bool {
	for index := range e.schema.SCCs {
		if e.schema.SCCs[index].IsCyclic {
			return true
		}
	}
	return false
}

// verifyRecordsTakesLimits reports whether the record verifier needs more than the strict
// flag.
//
// Recursive schemas need depth and graph limits. Slice and map fields need
// MaxSliceLength.
//
// Returns bool which reports whether the record verifiers take *wire.VerifyLimits.
func (e *emitter) verifyRecordsTakesLimits() bool {
	return e.schemaHasCyclicComponent() || e.schemaHasCollectionField() || e.schema.UsesValue
}

// schemaHasCollectionField looks for slice and map fields in any record the root being
// emitted can reach.
//
// Returns bool which reports whether record verification must enforce MaxSliceLength.
func (e *emitter) schemaHasCollectionField() bool {
	for _, index := range e.scopedRecords() {
		if recordHasCollectionField(&e.schema.Records[index]) {
			return true
		}
	}
	return false
}

// schemaUsesOwnedCursor determines whether verification must track owned entries.
//
// Returns bool which reports whether an ownership cursor is required.
func (e *emitter) schemaUsesOwnedCursor() bool {
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		switch section.Kind {
		case wire.SectionKindBlobSlab, wire.SectionKindFixedVector:
			return true
		case wire.SectionKindRecordTable:
			if section.RecordIndex < 0 {
				continue
			}
			record := &e.schema.Records[section.RecordIndex]
			if !record.IsRoot && (record.Graph == schema.GraphOwned || record.Graph == schema.GraphTree) {
				return true
			}
		}
	}
	return false
}

// schemaUsesSharedCursor determines whether verification must track shared records.
//
// Returns bool which reports whether any record needs a shared cursor.
func (e *emitter) schemaUsesSharedCursor() bool {
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		if section.Kind != wire.SectionKindRecordTable || section.RecordIndex < 0 {
			continue
		}
		record := &e.schema.Records[section.RecordIndex]
		if !record.IsRoot && record.Graph == schema.GraphShared && !e.isDAGVertex(record) {
			return true
		}
	}
	return false
}

// rootUsesOwnedCursor checks the selected root for sections that track ownership.
//
// Returns bool which is true for blobs, fixed vectors and owned or tree child tables.
func (e *emitter) rootUsesOwnedCursor() bool {
	for _, index := range e.scopedSections() {
		section := &e.schema.Sections[index]
		switch section.Kind {
		case wire.SectionKindBlobSlab, wire.SectionKindFixedVector:
			return true
		case wire.SectionKindRecordTable:
			if section.RecordIndex < 0 {
				continue
			}
			record := &e.schema.Records[section.RecordIndex]
			if !record.IsRoot && (record.Graph == schema.GraphOwned || record.Graph == schema.GraphTree) {
				return true
			}
		}
	}
	return false
}

// rootUsesSharedCursor checks whether the selected root needs a shared record cursor.
//
// Returns bool which is true for shared child tables outside DAG traversals.
func (e *emitter) rootUsesSharedCursor() bool {
	for _, index := range e.scopedSections() {
		section := &e.schema.Sections[index]
		if section.Kind != wire.SectionKindRecordTable || section.RecordIndex < 0 {
			continue
		}
		record := &e.schema.Records[section.RecordIndex]
		if !record.IsRoot && record.Graph == schema.GraphShared && !e.isDAGVertex(record) {
			return true
		}
	}
	return false
}

// verifyCursorParameters builds the cursor parameter declarations for this schema.
//
// Returns []*ast.Field which declares the required cursor pointers.
func (e *emitter) verifyCursorParameters() []*ast.Field {
	cursorType := pointerTo(arrayOf(identifier(e.symbolSlotCount()), uint64ID))
	var result []*ast.Field
	if e.schemaUsesOwnedCursor() {
		result = append(result, parameter(cursorType, ownedCursorID.Name))
	}
	if e.schemaUsesSharedCursor() {
		result = append(result, parameter(cursorType, sharedCursorID.Name))
	}
	if e.schema.UsesValue {
		result = append(result, parameter(pointerTo(wireValueVerifierType), valueVerifierID.Name))
	}
	return result
}

// verifyCursorArguments passes cursor pointers to a section or nested verifier.
//
// Takes address (bool) which reports whether the cursors are local arrays.
//
// Returns []ast.Expr which passes the required cursors in signature order.
func (e *emitter) verifyCursorArguments(address bool) []ast.Expr {
	cursorArgument := func(cursor *ast.Ident, present bool) ast.Expr {
		if address {
			if !present {
				return nilID
			}
			return unary(token.AND, cursor)
		}
		return cursor
	}
	var result []ast.Expr
	if e.schemaUsesOwnedCursor() {
		result = append(result, cursorArgument(ownedCursorID, e.rootUsesOwnedCursor()))
	}
	if e.schemaUsesSharedCursor() {
		result = append(result, cursorArgument(sharedCursorID, e.rootUsesSharedCursor()))
	}
	if e.schema.UsesValue {
		result = append(result, cursorArgument(valueVerifierID, e.rootUsesValue()))
	}
	return result
}

// uniformUnionRecordMode reports whether all variants of declaration share one uniform
// record-reference verification mode suitable for a tag-to-slot lookup table.
//
// Takes declaration (*schema.UnionDeclaration) which defines the union variants.
// Takes treeComponent (int) which selects the @tree component of the verifier, or -1.
//
// Returns unionRecordTableMode which selects the table check, or unionTableNone.
func (e *emitter) uniformUnionRecordMode(declaration *schema.UnionDeclaration, treeComponent int) unionRecordTableMode {
	if len(declaration.Variants) < unionTableMinVariants {
		return unionTableNone
	}
	inTree := treeComponent >= 0 && e.isTreeComponent(treeComponent)
	mode := unionTableNone
	for index := range declaration.Variants {
		variantMode := e.unionVariantRecordMode(&declaration.Variants[index], treeComponent, inTree)
		if variantMode == unionTableNone {
			return unionTableNone
		}
		if mode == unionTableNone {
			mode = variantMode
		} else if mode != variantMode {
			return unionTableNone
		}
	}
	return mode
}

// unionVariantRecordMode classifies the reference check mode of a single union variant.
//
// Takes variant (*schema.UnionVariant) which declares one union arm.
// Takes treeComponent (int) which selects the enclosing @tree component, or -1.
// Takes inTree (bool) which reports whether treeComponent is a valid tree SCC.
//
// Returns unionRecordTableMode which is unionTableNone for non-record variants.
func (e *emitter) unionVariantRecordMode(variant *schema.UnionVariant, treeComponent int, inTree bool) unionRecordTableMode {
	if variant.PayloadKind != schema.UnionPayloadRecord || variant.Payload == nil {
		return unionTableNone
	}
	target, ok := e.isRecord(variant.Payload.Name)
	if !ok {
		return unionTableNone
	}
	if inTree && target.InCyclicSCC && target.SCCIndex == treeComponent {
		return unionTableBoundsOnly
	}
	if target.Graph == schema.GraphOwned || target.Graph == schema.GraphTree {
		return unionTableOwned
	}
	if target.Graph == schema.GraphShared && !e.isDAGVertex(target) {
		return unionTableShared
	}
	return unionTableBoundsOnly
}

// emitUnionSlotTable declares a compact [maxTag+1]uint16 table mapping each variant tag
// to (slot + 1) so zero marks invalid or sparse tags.
//
// Takes declaration (*schema.UnionDeclaration) which lists the record variants.
//
// Returns string which names the emitted table variable.
func (e *emitter) emitUnionSlotTable(declaration *schema.UnionDeclaration) string {
	tableName := e.internalSymbol("UnionSlots_" + declaration.Name)
	var maxTag uint8
	entries := make([]ast.Expr, 0, len(declaration.Variants))
	for index := range declaration.Variants {
		variant := &declaration.Variants[index]
		if variant.Tag > maxTag {
			maxTag = variant.Tag
		}
		target, ok := e.isRecord(variant.Payload.Name)
		if !ok {
			continue
		}
		targetSection := &e.schema.Sections[target.Slot]
		entries = append(entries, keyed(integer(variant.Tag), binaryExpression(identifier(e.slotConstant(targetSection)), token.ADD, integer(1))))
	}
	e.group(token.VAR)
	e.valueSpecification(tableName, nil, composite(arrayOf(integer(int(maxTag)+1), uint16ID), entries...))
	e.end()
	return tableName
}

// emitOneUnionVerifier emits checks for union padding, tags and payloads.
//
// Takes declaration (*schema.UnionDeclaration) which defines the union variants.
// Takes treeComponent (int) which selects the @tree component whose records hold the
// union, or is -1 for records outside every tree.
// Takes tableEmitted (bool) which reports whether the union's slot table was already
// emitted for another site.
//
// Returns bool which is true when the union's slot table has been emitted.
func (e *emitter) emitOneUnionVerifier(declaration *schema.UnionDeclaration, treeComponent int, tableEmitted bool) bool {
	hasString := unionHasStringVariant(declaration)
	unionName := e.scopedType(declaration.Name)
	tableMode := e.uniformUnionRecordMode(declaration, treeComponent)
	tableName := e.internalSymbol("UnionSlots_" + declaration.Name)
	if tableMode != unionTableNone && !tableEmitted {
		e.emitUnionSlotTable(declaration)
		tableEmitted = true
	}
	e.beginUnionVerifierFunction(declaration, treeComponent, hasString)
	e.add(set(identifier(symbolTagLocal), token.DEFINE, invoke(identifier(unionTagType(unionName)), indexed(slotBytesID, integer(0)))))
	e.add(set(payloadID, token.DEFINE, invoke(littleEndianUint32, sliceOf(slotBytesID, integer(size4), integer(size8)))))
	if tableMode != unionTableNone {
		e.emitTableUnionVerifyBody(unionName, tableName, tableMode)
		e.end()
		return tableEmitted
	}
	e.emitSwitchUnionVerifyBody(declaration, unionName, treeComponent)
	e.end()
	return tableEmitted
}

// beginUnionVerifierFunction opens a union verifier function, marks parameters used, and
// checks zero padding bytes.
//
// Takes declaration (*schema.UnionDeclaration) which defines the union.
// Takes treeComponent (int) which selects the enclosing @tree component, or -1.
// Takes hasString (bool) which appends the seen-strings parameter when true.
func (e *emitter) beginUnionVerifierFunction(declaration *schema.UnionDeclaration, treeComponent int, hasString bool) {
	slotCount := e.symbolSlotCount()
	sectionMetadata := e.symbolSectionMetadata()
	e.beginFunction(
		e.verifyUnionSymbol(declaration, treeComponent), nil,
		signature(
			slices.Concat(
				parameters(
					parameter(byteSliceType(), slotBytesID.Name), parameter(boolID, "optional"), parameter(boolID, "strict"),
					parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))), sectionsID.Name),
				),
				e.verifyCursorParameters(), seenParameterIf(hasString),
			),
			parameters(parameter(errorID)),
		),
	)
	e.add(multiSet(expressions(blankID, blankID), token.ASSIGN, strictID, sectionsID))
	if e.schemaUsesOwnedCursor() {
		e.add(set(blankID, token.ASSIGN, ownedCursorID))
	}
	if e.schemaUsesSharedCursor() {
		e.add(set(blankID, token.ASSIGN, sharedCursorID))
	}
	if hasString {
		e.add(set(blankID, token.ASSIGN, seenID))
	}
	e.add(returnIf(
		binaryExpression(
			binaryExpression(
				binaryExpression(indexed(slotBytesID, integer(1)), token.NEQ, integer(0)), token.LOR,
				binaryExpression(indexed(slotBytesID, integer(2)), token.NEQ, integer(0)),
			),
			token.LOR, binaryExpression(indexed(slotBytesID, integer(unionPaddingEnd)), token.NEQ, integer(0)),
		),
		wireErrNonCanonical,
	))
}

// emitSwitchUnionVerifyBody emits a switch-based union verifier over all declared arms.
//
// Takes declaration (*schema.UnionDeclaration) which lists the union variants.
// Takes unionName (string) which names the scoped union type.
// Takes treeComponent (int) which selects the enclosing @tree component, or -1.
func (e *emitter) emitSwitchUnionVerifyBody(declaration *schema.UnionDeclaration, unionName string, treeComponent int) {
	e.begin(switchOn(nil, identifier(symbolTagLocal)))
	e.cases(identifier(unionTagConstant(unionName, "None")))
	e.add(returnIf(unary(token.NOT, identifier("optional")), wireErrInvalidValue))
	e.add(returnIf(binaryExpression(payloadID, token.NEQ, integer(0)), wireErrNonCanonical))
	e.add(giveBack(nilID))
	for index := range declaration.Variants {
		variant := &declaration.Variants[index]
		e.cases(identifier(unionTagConstant(unionName, variant.Name)))
		e.emitUnionVariantVerifyBody(variant, treeComponent)
	}
	e.cases()
	e.add(giveBack(wireErrInvalidValue))
	e.end()
}

// emitTableUnionVerifyBody emits a constant-time tag-to-slot union check for uniform
// record-only unions.
//
// Takes unionName (string) which names the scoped union type.
// Takes tableName (string) which names the [maxTag+1]uint16 lookup table.
// Takes mode (unionRecordTableMode) which selects the ownership check helper.
func (e *emitter) emitTableUnionVerifyBody(unionName, tableName string, mode unionRecordTableMode) {
	e.begin(when(binaryExpression(identifier(symbolTagLocal), token.EQL, identifier(unionTagConstant(unionName, "None")))))
	e.add(returnIf(unary(token.NOT, identifier("optional")), wireErrInvalidValue))
	e.add(returnIf(binaryExpression(payloadID, token.NEQ, integer(0)), wireErrNonCanonical))
	e.add(giveBack(nilID))
	e.end()
	e.add(returnIf(binaryExpression(invoke(intID, identifier(symbolTagLocal)), token.GEQ, lengthOf(identifier(tableName))), wireErrInvalidValue))
	encodedSlotID := identifier("encodedSlot")
	e.add(set(encodedSlotID, token.DEFINE, indexed(identifier(tableName), identifier(symbolTagLocal))))
	e.add(returnIf(binaryExpression(encodedSlotID, token.EQL, integer(0)), wireErrInvalidValue))
	e.add(set(slotID, token.DEFINE, binaryExpression(encodedSlotID, token.SUB, integer(1))))
	count := selector(indexed(sectionsID, slotID), metaCount)
	emptySite := composite(selector(wireID, symbolVerifySite))
	switch mode {
	case unionTableOwned:
		e.add(giveBack(invoke(selector(wireID, symbolCheckOwnedRef), payloadID, count, unary(token.AND, indexed(ownedCursorID, slotID)), falseID, strictID, emptySite)))
	case unionTableShared:
		e.add(giveBack(invoke(selector(wireID, "CheckSharedRef"), payloadID, count, unary(token.AND, indexed(sharedCursorID, slotID)), falseID, strictID, emptySite)))
	case unionTableBoundsOnly:
		e.add(giveBack(invoke(selector(wireID, symbolCheckOwnedRef), payloadID, count, nilID, falseID, strictID, emptySite)))
	case unionTableNone:
	}
}

// emitUnionVariantVerifyBody checks the payload of one union variant.
//
// Within a cyclic tree component, references to the anchor follow breadth-first order.
// Other members claim owned records in walk order. External references to the tree claim
// the next owned slot.
//
// Takes variant (*schema.UnionVariant) which describes the active union payload.
// Takes treeComponent (int) which selects the @tree component of the verifier, or -1.
func (e *emitter) emitUnionVariantVerifyBody(variant *schema.UnionVariant, treeComponent int) {
	switch variant.PayloadKind {
	case schema.UnionPayloadUnit:
		e.add(returnIf(binaryExpression(payloadID, token.NEQ, integer(0)), wireErrNonCanonical))
		e.add(giveBack(nilID))
	case schema.UnionPayloadScalar:
		e.emitUnionScalarVerify(variant.Payload.Scalar)
	case schema.UnionPayloadEnum:
		enumDeclaration, ok := e.isEnum(variant.Payload.Name)
		if !ok {
			e.fail("missing union payload enum " + variant.Payload.Name)
			return
		}
		enumName := e.typeReference(enumDeclaration.Name)
		switch variant.PayloadSize {
		case size1:
			e.add(returnIf(binaryExpression(payloadID, token.GTR, literalOf(token.INT, "0xFF")), wireErrNonCanonical))
		case size2:
			e.add(returnIf(binaryExpression(payloadID, token.GTR, literalOf(token.INT, "0xFFFF")), wireErrNonCanonical))
		}
		if enumDeclaration.Open {
			e.add(returnIf(binaryExpression(strictID, token.LAND, unary(token.NOT, invoke(selector(invoke(identifier(enumName), payloadID), symbolValid)))), wireErrInvalidValue))
		} else {
			e.add(returnIf(unary(token.NOT, invoke(selector(invoke(identifier(enumName), payloadID), symbolValid))), wireErrInvalidValue))
		}
		e.add(giveBack(nilID))
	case schema.UnionPayloadString:
		stringSection := &e.schema.Sections[e.stringSlot]
		count := selector(indexed(sectionsID, identifier(e.slotConstant(stringSection))), metaCount)
		e.add(giveBack(invoke(selector(wireID, "CheckStringRef"), payloadID, count, seenID, composite(selector(wireID, "VerifySite")))))
	case schema.UnionPayloadBytes:
		blobSection := &e.schema.Sections[e.blobSlot]
		slot := e.slotConstant(blobSection)
		e.add(giveBack(invoke(
			selector(wireID, "CheckBlobRef"),
			payloadID, selector(indexed(sectionsID, identifier(slot)), metaCount),
			unary(token.AND, indexed(ownedCursorID, identifier(slot))), strictID, composite(selector(wireID, "VerifySite")),
		)))
	case schema.UnionPayloadRecord:
		target, ok := e.isRecord(variant.Payload.Name)
		if !ok {
			e.fail("missing union payload record " + variant.Payload.Name)
			return
		}
		e.emitReferenceCheck("payload", target, false, target.InCyclicSCC && target.SCCIndex == treeComponent && e.isTreeComponent(treeComponent))
	case schema.UnionPayloadValue:
		blobSlot := e.slotConstant(&e.schema.Sections[e.blobSlot])
		nextCursorID := identifier("pwkValueBlobCursor")
		e.add(multiSet(
			expressions(nextCursorID, errID), token.DEFINE,
			invoke(selector(valueVerifierID, "VerifyRef"), payloadID, indexed(ownedCursorID, identifier(blobSlot))),
		))
		e.add(returnIf(errNotNil(), errID))
		e.add(set(indexed(ownedCursorID, identifier(blobSlot)), token.ASSIGN, nextCursorID))
		e.add(giveBack(nilID))
	}
}

// verifyUnionSymbol names the union verifier for records in treeComponent.
//
// Takes declaration (*schema.UnionDeclaration) which declares the union.
// Takes treeComponent (int) which selects the @tree component of the verifier, or -1.
//
// Returns string which is pwkVerifyUnion_<U>, or pwkVerifyUnion_<U>_InTree_<Anchor>
// inside a tree.
func (e *emitter) verifyUnionSymbol(declaration *schema.UnionDeclaration, treeComponent int) string {
	if treeComponent < 0 {
		return e.internalSymbol("VerifyUnion_" + declaration.Name)
	}
	return e.internalSymbol("VerifyUnion_" + declaration.Name + inTreeInfix + e.schema.Records[e.schema.SCCs[treeComponent].AnchorRecord].Name)
}

// emitUnionScalarVerify checks unused payload bytes and the scalar representation.
//
// Takes kind (schema.ScalarKind) which identifies the scalar representation.
func (e *emitter) emitUnionScalarVerify(kind schema.ScalarKind) {
	switch kind {
	case schema.ScalarBool:
		e.add(returnIf(binaryExpression(payloadID, token.GTR, integer(1)), wireErrInvalidValue))
	case schema.ScalarU8, schema.ScalarI8:
		e.add(returnIf(binaryExpression(payloadID, token.GTR, literalOf(token.INT, "0xFF")), wireErrNonCanonical))
	case schema.ScalarU16, schema.ScalarI16:
		e.add(returnIf(binaryExpression(payloadID, token.GTR, literalOf(token.INT, "0xFFFF")), wireErrNonCanonical))
	case schema.ScalarF32:
		e.add(returnIf(unary(token.NOT, invoke(selector(wireID, "IsCanonicalF32Bits"), payloadID)), wireErrNonCanonical))
	case schema.ScalarNone, schema.ScalarU32, schema.ScalarI32, schema.ScalarU64, schema.ScalarI64, schema.ScalarF64:
	}
	e.add(giveBack(nilID))
}

// emitReferenceCheck emits reference bounds and ownership checks.
//
// Within a cyclic tree component, the tree verifier checks ownership in walk order, so
// only bounds need checking here.
//
// Takes referenceExpression (string) which supplies the one-based record reference.
// Takes target (*schema.RecordDeclaration) which identifies the referenced record type.
// Takes optional (bool) which permits an absent reference.
// Takes isSameTreeEdge (bool) which reports whether the tree walk checks the reference.
func (e *emitter) emitReferenceCheck(referenceExpression string, target *schema.RecordDeclaration, optional, isSameTreeEdge bool) {
	targetSection := &e.schema.Sections[target.Slot]
	slot := e.slotConstant(targetSection)
	count := selector(indexed(sectionsID, identifier(slot)), metaCount)
	optionalExpr := falseID
	if optional {
		optionalExpr = trueID
	}
	emptySite := composite(selector(wireID, symbolVerifySite))
	referenceValue := e.expression(referenceExpression)
	switch {
	case !isSameTreeEdge && (target.Graph == schema.GraphOwned || target.Graph == schema.GraphTree):
		cursor := unary(token.AND, indexed(ownedCursorID, identifier(slot)))
		e.add(giveBack(invoke(selector(wireID, symbolCheckOwnedRef), referenceValue, count, cursor, optionalExpr, strictID, emptySite)))
	case !isSameTreeEdge && target.Graph == schema.GraphShared && !e.isDAGVertex(target):
		cursor := unary(token.AND, indexed(sharedCursorID, identifier(slot)))
		e.add(giveBack(invoke(selector(wireID, "CheckSharedRef"), referenceValue, count, cursor, optionalExpr, strictID, emptySite)))
	default:
		e.add(giveBack(invoke(selector(wireID, symbolCheckOwnedRef), referenceValue, count, nilID, optionalExpr, strictID, emptySite)))
	}
}

// recordHasStringReference identifies record fields that may contain string references.
//
// Takes record (*schema.RecordDeclaration) which identifies the record and its fields.
//
// Returns bool which reports whether the record contains strings directly or through
// unions.
func (e *emitter) recordHasStringReference(record *schema.RecordDeclaration) bool {
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated {
			continue
		}
		if field.Type.Kind == schema.TypeString {
			return true
		}
		if field.Type.Kind == schema.TypeNamed {
			if unionDeclaration, ok := e.isUnion(field.Type.Name); ok && unionHasStringVariant(unionDeclaration) {
				return true
			}
		}
	}
	return false
}

// seenParameterIf declares the string bitmap for verifiers that need it.
//
// Takes needed (bool) which reports whether the verifier tracks string references.
//
// Returns []*ast.Field which declares the bitmap parameter when needed.
func seenParameterIf(needed bool) []*ast.Field {
	if needed {
		return parameters(parameter(uint64SliceType(), seenID.Name))
	}
	return nil
}

// recordHasCollectionField looks for slice and map fields in one record.
//
// Takes record (*schema.RecordDeclaration) which identifies the record and its fields.
//
// Returns bool which reports whether the record verifier takes a maxSliceLength
// parameter.
func recordHasCollectionField(record *schema.RecordDeclaration) bool {
	for index := range record.Fields {
		switch record.Fields[index].Type.Kind {
		case schema.TypeSlice, schema.TypeMap:
			return true
		case schema.TypeScalar, schema.TypeString, schema.TypeBytes, schema.TypeArray, schema.TypeNamed, schema.TypeValue:
		}
	}
	return false
}

// maxSliceLengthArgumentIf passes the slice length limit to verifiers that need it.
//
// Takes needed (bool) which reports whether the callee declares maxSliceLength.
//
// Returns []ast.Expr which holds the maxSliceLength argument or is empty.
func maxSliceLengthArgumentIf(needed bool) []ast.Expr {
	if !needed {
		return nil
	}
	return expressions(maxSliceLengthID)
}

// maxSliceLengthParameterIf declares the slice length limit for verifiers that need it.
//
// Takes needed (bool) which reports whether the verifier checks slice or map fields.
//
// Returns []*ast.Field which holds the maxSliceLength parameter or is empty.
func maxSliceLengthParameterIf(needed bool) []*ast.Field {
	if !needed {
		return nil
	}
	return parameters(parameter(uint32ID, maxSliceLengthID.Name))
}
