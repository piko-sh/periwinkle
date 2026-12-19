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
	// trustedFullSuffix ends the name of Open<Root>TrustedFull.
	trustedFullSuffix = "TrustedFull"

	// skipIdentitySuffix identifies the opener that skips schema identity checks.
	skipIdentitySuffix = "SkipIdentity"

	// trustedFullSymbol names the shared body of the Open<Root>TrustedFull variants.
	trustedFullSymbol = "OpenTrustedFull"
)

// emitTrustedRoot generates a view that borrows only the root record.
//
// Takes root (string) which names the scoped root type.
func (e *emitter) emitTrustedRoot(root string) {
	viewName := root + "TrustedView"
	view := identifier(viewName)
	width := integer(e.root.Epoch0Stride)
	record := identifier("record")
	singleEpoch := len(e.root.Epochs) == 1

	e.beginType(viewName, structOf(nil), false)
	if singleEpoch {
		e.member(parameter(pointerTo(arrayOf(width, byteID)), rawID.Name))
	} else {
		e.member(parameter(byteSliceType(), rawID.Name))
	}
	e.end()

	e.rocqLine("allocates 0 claim=P-CODEGEN-PERF")
	if singleEpoch {
		e.beginFunction(openPrefix+root+"Trusted", nil, signature(
			parameters(parameterBuffer()), parameters(parameter(view, "view"), parameter(errorID, errID.Name)),
		))
		e.add(local(token.VAR, record.Name, byteSliceType()))
		e.begin(ifStatement(
			multiSet(expressions(record, errID), token.ASSIGN, invoke(selector(wireID, "TrustedRootRecord"), bufferID, identifier(rootSectionIDConstant(root)), width)),
			binaryExpression(errID, token.EQL, nilID), blockOf(), nil,
		))
		e.add(set(selector(identifier("view"), rawID.Name), token.ASSIGN, invoke(parenthesised(pointerTo(arrayOf(width, byteID))), record)))
		e.end()
		e.add(giveBack())
	} else {
		e.beginFunction(openPrefix+root+"Trusted", nil, signature(
			parameters(parameterBuffer()), parameters(parameter(view), parameter(errorID)),
		))
		e.add(multiSet(expressions(record, errID), token.DEFINE,
			invoke(selector(wireID, "TrustedRootRecord"), bufferID, identifier(rootSectionIDConstant(root)), width)))
		e.add(giveBack(composite(view, keyed(rawID, record)), errID))
	}
	e.end()

	receiver := viewReceiver(viewName, false)
	for index := range e.root.Fields {
		field := &e.root.Fields[index]
		if !field.Deprecated {
			e.emitTrustedField(field, receiver)
		}
	}
	e.emitTrustedFullOpen(root)
}

// emitTrustedFullOpen generates full borrowed views for trusted frames.
//
// Open<Root>TrustedFull checks the unsalted schema identity. The SkipIdentity variant
// omits that check. Both check bounds and references before exposing the view to prevent
// accessor panics. They skip checksum, UTF-8 and strict canonical checks.
//
// Takes root (string) which names the scoped root type.
func (e *emitter) emitTrustedFullOpen(root string) {
	results := parameters(parameter(identifier(root+viewSuffix)), parameter(errorID))
	for _, variant := range []struct {
		check  *ast.Ident
		suffix string
	}{{check: trueID, suffix: ""}, {check: falseID, suffix: skipIdentitySuffix}} {
		e.beginFunction(openPrefix+root+trustedFullSuffix+variant.suffix, nil, signature(parameters(parameterBuffer(), parameterLimits()), results))
		e.add(giveBack(invoke(identifier(e.trustedFullFunctionName()), bufferID, limitsID, variant.check)))
		e.end()
	}
	e.emitTrustedFullBody(root)
}

// trustedFullFunctionName identifies the helper shared by both trusted full openers.
//
// Returns string which names the helper for this root and revision.
func (e *emitter) trustedFullFunctionName() string {
	if e.scope.typeSuffix == "" {
		return "pwk" + trustedFullSymbol + e.rootName
	}
	return e.rootHelperName(e.internalSymbol(trustedFullSymbol))
}

// emitTrustedFullBody generates the body that the Open<Root>TrustedFull variants share.
//
// Takes root (string) which names the scoped root type.
func (e *emitter) emitTrustedFullBody(root string) {
	fullView := identifier(root + viewSuffix)
	sectionSpecs := sliceOf(identifier(e.internalSymbol("SectionSpecs")), nil, nil)
	trustedLimitsID := identifier("trustedLimits")
	checkIdentityID := identifier("checkIdentity")
	if e.fixedLeafView() {
		e.rocqLine("allocates 0 claim=P-CODEGEN-PERF")
	}
	e.beginFunction(
		e.trustedFullFunctionName(), nil,
		signature(
			parameters(parameterBuffer(), parameterLimits(), parameter(boolID, checkIdentityID.Name)),
			parameters(parameter(fullView), parameter(errorID)),
		),
	)
	e.add(local(token.VAR, viewID.Name, fullView))
	sectionsReference := e.rootDocSelect(viewID, sectionsID.Name)
	if e.fixedLeafView() {
		e.add(local(token.VAR, sectionsID.Name, arrayOf(identifier(e.symbolSlotCount()), identifier(e.symbolSectionMetadata()))))
		sectionsReference = sectionsID
	}
	identity := composite(selector(wireID, "TrustedIdentity"),
		keyed(identifier("CompatibilityID"), identifier(expectedCompatibilityConstant(root))),
		keyed(identifier("Fingerprint"), identifier(expectedFingerprintVariable(root))),
		keyed(identifier("Check"), checkIdentityID),
	)
	trustedResult := trustedLimitsID
	if e.fixedLeafView() {
		trustedResult = blankID
	}
	e.add(multiSet(expressions(trustedResult, errID), token.DEFINE, invoke(
		selector(wireID, "OpenTrustedFrame"), bufferID, sectionSpecs, identifier(rootSectionIDConstant(root)), sliceOf(sectionsReference, nil, nil),
		e.limitsArgument(), identity,
	)))
	e.add(returnIf(errNotNil(), composite(fullView), errID))
	if e.fixedLeafView() {
		e.emitFixedLeafViewInitialisation(sectionsID)
		e.add(giveBack(viewID, nilID))
		e.end()
		return
	}
	if e.rootHasStrings() {
		e.emitTrustedSlabInit(e.stringSlot, fullView, "string", "VerifyStringSlab", trustedLimitsID)
	}
	if e.rootHasBlobs() {
		e.emitTrustedSlabInit(e.blobSlot, fullView, "blob", "VerifyBlobSlab", trustedLimitsID)
	}
	e.emitTrustedRecordsCheck(fullView, sectionsReference, trustedLimitsID)
	e.emitTrustedFullViewInitialisation(sectionsReference, trustedLimitsID)
	e.add(giveBack(viewID, nilID))
	e.end()
}

// emitTrustedFullViewInitialisation binds the view to its frame and root record.
//
// Takes sectionsReference (ast.Expr) which selects the populated section table.
// Takes trustedLimitsID (*ast.Ident) which supplies the view's depth limit.
func (e *emitter) emitTrustedFullViewInitialisation(sectionsReference ast.Expr, trustedLimitsID *ast.Ident) {
	e.add(set(e.rootDocSelect(viewID, bufferID.Name), token.ASSIGN, bufferID))
	rootSection := &e.schema.Sections[e.root.Slot]
	e.add(set(identifier(symbolRootMetadata), token.DEFINE, indexed(sectionsReference, identifier(e.slotConstant(rootSection)))))
	e.add(set(identifier(symbolRootOffset), token.DEFINE, asUint64(selector(identifier(symbolRootMetadata), metaOffset))))
	e.add(set(
		selector(viewID, rawID.Name), token.ASSIGN,
		invoke(
			parenthesised(pointerTo(arrayOf(integer(e.root.Epoch0Stride), byteID))),
			sliceOf(bufferID, identifier(symbolRootOffset), binaryExpression(identifier(symbolRootOffset), token.ADD, integer(e.root.Epoch0Stride))),
		),
	))
	e.add(set(e.rootDocSelect(viewID, maxDepthID.Name), token.ASSIGN, selector(trustedLimitsID, "MaxDepth")))
	if e.schema.UsesValue {
		e.add(evaluate(invoke(e.rootDocSelect(viewID, symbolInitValues))))
	}
}

// emitTrustedRecordsCheck runs the generated record checks in compatible mode over the
// trusted directory, so slice, map, child record and dynamic value references are known
// to stay inside their sections before the view is returned.
//
// Takes fullView (*ast.Ident) which names the returned root view type.
// Takes sectionsReference (ast.Expr) which selects the filled section table.
// Takes trustedLimitsID (*ast.Ident) which names the compatible-mode limits local.
func (e *emitter) emitTrustedRecordsCheck(fullView *ast.Ident, sectionsReference ast.Expr, trustedLimitsID *ast.Ident) {
	var modeArgument ast.Expr = falseID
	if e.verifyRecordsTakesLimits() {
		modeArgument = unary(token.AND, trustedLimitsID)
	}
	arguments := expressions(bufferID, modeArgument, unary(token.AND, sectionsReference))
	if e.rootHasStrings() {
		arguments = append(arguments, nilID)
	}
	arguments = append(arguments, nilID)
	e.add(ifStatement(
		set(errID, token.DEFINE, invoke(identifier(e.verifyRecordsFunctionName()), arguments...)),
		errNotNil(), blockOf(giveBack(composite(fullView), errID)), nil,
	))
}

// emitTrustedSlabInit checks one slab's offset table and populates the view's offsets and
// data slices.
//
// Accessors and decoders read slab offsets without further checks, so the offset table
// must be sound even when string contents are not checked for UTF-8.
//
// Takes slot (uint16) which selects the slab slot in sections.
// Takes fullView (*ast.Ident) which names the returned root view type.
// Takes prefix (string) which selects "string" or "blob".
// Takes verifier (string) which names the wire slab check.
// Takes trustedLimitsID (*ast.Ident) which names the compatible-mode limits local.
func (e *emitter) emitTrustedSlabInit(slot uint16, fullView *ast.Ident, prefix, verifier string, trustedLimitsID *ast.Ident) {
	section := &e.schema.Sections[slot]
	metaID := identifier(prefix + "Meta")
	offsetsID := identifier(prefix + "Offsets")
	dataID := identifier(prefix + "Data")
	slabOffsetID := identifier(prefix + "SlabOffset")
	lookup := indexed(e.rootDocSelect(viewID, sectionsID.Name), identifier(e.slotConstant(section)))
	e.begin(ifStatement(set(metaID, token.DEFINE, lookup), selector(metaID, symbolPresent), blockOf(), nil))
	e.add(set(slabOffsetID, token.DEFINE, asUint64(selector(metaID, metaOffset))))
	e.add(ifStatement(
		set(errID, token.DEFINE, invoke(
			selector(wireID, verifier),
			sliceOf(bufferID, slabOffsetID, binaryExpression(slabOffsetID, token.ADD, asUint64(selector(metaID, metaByteLength)))),
			selector(metaID, metaCount), selector(metaID, metaFlags), unary(token.AND, trustedLimitsID),
		)),
		errNotNil(), blockOf(giveBack(composite(fullView), errID)), nil,
	))
	offsets16Field := e.rootDocSelect(viewID, prefix+"Offsets16")
	e.add(set(offsets16Field, token.ASSIGN, binaryExpression(binaryExpression(selector(metaID, metaFlags), token.AND, wireSectionFlagOffsets16), token.NEQ, integer(0))))
	e.add(multiSet(
		expressions(offsetsID, dataID, okID), token.DEFINE,
		invoke(selector(wireID, "TrustedSlabSlices"), bufferID, metaID, offsets16Field),
	))
	e.add(returnIf(unary(token.NOT, okID), composite(fullView), selector(wireID, "ErrBoundsViolation")))
	e.add(set(e.rootDocSelect(viewID, prefix+"Offsets"), token.ASSIGN, offsetsID))
	e.add(set(e.rootDocSelect(viewID, prefix+"Data"), token.ASSIGN, dataID))
	e.end()
}

// emitTrustedField generates accessors that read only the root record's own bytes.
//
// Takes field (*schema.FieldDeclaration) which describes the root field.
// Takes receiver ([]*ast.Field) which declares the view receiver.
func (e *emitter) emitTrustedField(field *schema.FieldDeclaration, receiver []*ast.Field) {
	switch field.Type.Kind {
	case schema.TypeScalar:
		e.emitScalarFieldGetter(e.root, field, receiver, false)
	case schema.TypeArray:
		e.emitArrayFieldGetter(e.root, field, receiver, false)
	case schema.TypeSlice, schema.TypeMap:
		e.emitCollectionLength(e.root, field, receiver, false)
	case schema.TypeString, schema.TypeBytes:
		if field.Layout.HasBitmask {
			e.emitBitmaskHasMethod(e.root, field, receiver, false)
		}
		if e.scope.surface.accessor(AccessorReference) {
			name := goName(field.Name) + field.ReferenceMethodSuffix()
			e.emitSlabReferenceGetter(e.root, field, receiver, name, false)
		}
	case schema.TypeValue:
		if field.Layout.HasBitmask {
			e.emitBitmaskHasMethod(e.root, field, receiver, false)
		}
	case schema.TypeNamed:
		if enum, ok := e.isEnum(field.Type.Name); ok {
			e.emitEnumFieldGetter(e.root, field, enum, receiver, false)
		} else if inline, ok := e.isStruct(field.Type.Name); ok {
			e.emitInlineStructFieldGetter(e.root, field, inline, receiver, false)
		}
	}
}
