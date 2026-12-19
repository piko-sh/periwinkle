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
	"strings"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

const (
	// verifyHeaderFingerprintOffset locates the schema fingerprint in a full header.
	verifyHeaderFingerprintOffset = 32

	// verifyHeaderCompatibilityOffset locates the compatibility ID in the header.
	verifyHeaderCompatibilityOffset = 16

	// symbolCheckOrphanStrings names the wire helper checking unreferenced strings.
	symbolCheckOrphanStrings = "CheckOrphanStrings"
)

// verifySlabNames selects the generated names used to check one slab.
type verifySlabNames struct {
	// sectionID identifies the slab in diagnostics.
	sectionID ast.Expr

	// metadata names the local that holds the slab directory entry.
	metadata *ast.Ident

	// offset names the local that holds the slab start offset.
	offset *ast.Ident

	// verifier names the wire function that checks the slab.
	verifier string

	// message describes a failed check in diagnostics.
	message string
}

// emitVerifyHeader emits header and checksum checks before schema validation.
//
// Takes slotCount (string) which names the length of the section table.
// Takes sectionMetadata (string) which names the section layout type.
func (e *emitter) emitVerifyHeader(slotCount string, sectionMetadata string) {
	e.beginFunction(
		e.verifyFunctionName(), nil,
		signature(
			parameters(
				parameterBuffer(), parameterLimitsPointer(), e.parameterIdentityPointer(), parameterDiagnostic(),
			),
			parameters(parameter(errorID)),
		),
	)
	fallbackLimits := identifier("fallbackLimits")
	activeLimits := identifier("activeLimits")
	e.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	e.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, e.limitsArgument(), unary(token.AND, fallbackLimits))))
	e.add(local(token.VAR, headerID.Name, wireHeader))
	e.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	e.begin(when(errNotNil()))
	e.add(returnIf(
		invoke(selector(identifier("errors"), "Is"), errID, selector(wireID, "ErrChecksumMismatch")),
		verificationFailure(selector(wireID, "PhaseChecksum"), integer(0), integer(headerChecksumOffset), integer(0), quoted("checksum validation failed"), errID),
	))
	e.add(giveBack(verificationFailure(wirePhaseHeader, integer(0), integer(0), integer(0), quoted("header validation failed"), errID)))
	e.end()
	e.add(local(token.VAR, sectionsID.Name, arrayOf(identifier(slotCount), identifier(sectionMetadata))))
	e.add(giveBack(invoke(identifier(e.verifyWithHeaderFunctionName()), bufferID, unary(token.AND, headerID), activeLimits, identityID, unary(token.AND, sectionsID), diagnosticID)))
	e.end()
}

// emitSchemaIdentity checks the compatibility ID before the schema fingerprint.
//
// A supplied identity provides both expected values. Strict mode and RequireFingerprint
// check the fingerprint on full headers. Header validation handles short headers, which
// carry no fingerprint.
//
// Takes root (string) which names the root record in generated Go.
func (e *emitter) emitSchemaIdentity(root string) {
	identityPresent := binaryExpression(identityID, token.NEQ, nilID)
	expectedCompatibility := identifier("expectedCompatibility")
	e.add(set(expectedCompatibility, token.DEFINE, identifier("Expected"+root+symbolSchemaCompatibilityID)))
	e.add(ifStatement(
		nil, identityPresent,
		blockOf(set(expectedCompatibility, token.ASSIGN, selector(identityID, symbolSchemaCompatibilityID))),
		nil,
	))
	e.add(returnIf(
		binaryExpression(selector(headerID, symbolSchemaCompatibilityID), token.NEQ, expectedCompatibility),
		verificationFailure(
			wirePhaseHeader, integer(0), integer(verifyHeaderCompatibilityOffset), integer(0), quoted("schema compatibility ID mismatch"),
			wireErrSchemaMismatch,
		),
	))
	expectedFingerprint := identifier("expectedFingerprint")
	fullHeader := binaryExpression(binaryExpression(selector(headerID, "Flags"), token.AND, wireFlagShortHeader), token.EQL, integer(0))
	e.begin(when(binaryExpression(exactSchemaRequired(), token.LAND, fullHeader)))
	e.add(set(expectedFingerprint, token.DEFINE, identifier("Expected"+root+symbolSchemaFingerprint)))
	e.add(ifStatement(
		nil, identityPresent,
		blockOf(set(expectedFingerprint, token.ASSIGN, selector(identityID, symbolSchemaFingerprint))),
		nil,
	))
	e.add(returnIf(
		binaryExpression(selector(headerID, symbolSchemaFingerprint), token.NEQ, expectedFingerprint),
		verificationFailure(wirePhaseHeader, integer(0), integer(verifyHeaderFingerprintOffset), integer(0), quoted("schema fingerprint mismatch"), wireErrSchemaMismatch),
	))
	e.end()
}

// emitSeenStringsWordCheck emits string reference checks using a single bitmap word.
//
// Takes modeParameter (*ast.Field) which declares the verification policy parameter.
// Takes slotCount (string) which names the length of the section table.
// Takes sectionMetadata (string) which names the section layout type.
// Takes verifyRecordsFunction (string) which names the helper that checks records and
// vectors.
// Takes modeArgument (ast.Expr) which passes the verification policy to the verifier.
func (e *emitter) emitSeenStringsWordCheck(modeParameter *ast.Field, slotCount string, sectionMetadata string, verifyRecordsFunction string, modeArgument ast.Expr) {
	e.emitVerifyRecordsSeenStringsRocqDirectives()
	e.beginFunction(
		e.verifyRecordsSeenStringsWordFunctionName(), nil,
		signature(
			parameters(
				parameterBuffer(), modeParameter,
				parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))), sectionsID.Name),
				parameter(identifier(sectionMetadata), stringMetadataID.Name), parameterDiagnostic(),
			),
			parameters(parameter(errorID)),
		),
	)
	e.add(local(token.VAR, stackBitsID.Name, arrayOf(integer(1), uint64ID)))
	e.add(ifStatement(
		set(errID, token.DEFINE, invoke(identifier(verifyRecordsFunction), bufferID, modeArgument, sectionsID, sliceOf(stackBitsID, nil, nil), diagnosticID)), errNotNil(),
		blockOf(giveBack(errID)), nil,
	))
	e.add(giveBack(invoke(selector(wireID, symbolCheckOrphanStrings), sliceOf(stackBitsID, nil, nil), stringMetadataID, diagnosticID)))
	e.end()
}

// emitSeenStringsMediumCheck emits string reference checks with a fixed stack bitmap.
//
// Takes modeParameter (*ast.Field) which declares the verification policy parameter.
// Takes slotCount (string) which names the length of the section table.
// Takes sectionMetadata (string) which names the section layout type.
// Takes verifyRecordsFunction (string) which names the helper that checks records and
// vectors.
// Takes modeArgument (ast.Expr) which passes the verification policy to the verifier.
func (e *emitter) emitSeenStringsMediumCheck(modeParameter *ast.Field, slotCount string, sectionMetadata string, verifyRecordsFunction string, modeArgument ast.Expr) {
	e.emitVerifyRecordsSeenStringsRocqDirectives()
	e.directive(noInlineDirective)
	e.beginFunction(
		e.verifyRecordsSeenStringsMediumFunctionName(), nil,
		signature(
			parameters(
				parameterBuffer(), modeParameter,
				parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))), sectionsID.Name),
				parameter(identifier(sectionMetadata), stringMetadataID.Name), parameterDiagnostic(),
			),
			parameters(parameter(errorID)),
		),
	)
	e.add(local(token.VAR, stackBitsID.Name, arrayOf(integer(smallStringCount), uint64ID)))
	e.add(set(
		seenID, token.DEFINE,
		sliceOf(
			stackBitsID, nil,
			binaryExpression(parenthesised(binaryExpression(asUint64(selector(stringMetadataID, metaCount)), token.SHR, integer(bitmapShift))), token.ADD, integer(1)),
		),
	))
	e.add(ifStatement(set(errID, token.DEFINE, invoke(identifier(verifyRecordsFunction), bufferID, modeArgument, sectionsID, seenID, diagnosticID)), errNotNil(),
		blockOf(giveBack(errID)), nil))
	e.add(giveBack(invoke(selector(wireID, symbolCheckOrphanStrings), seenID, stringMetadataID, diagnosticID)))
	e.end()
}

// emitVerifier builds the frame verifier and its schema-specific checks.
func (e *emitter) emitVerifier() {
	e.emitVerifyHelpers()
	e.forEachRoot(e.emitVerifyDirectory)
	e.emitStructVerifiers()
	e.emitUnionVerifiers()
	e.emitRecordAndVectorVerifiers()
	e.emitCyclicComponentVerifiers()
	e.forEachRoot(e.emitVerifyOrchestrator)
}

// emitVerifyHelpers builds lookups and section layout tables for the section directory.
func (e *emitter) emitVerifyHelpers() {
	if e.scope.surface.partialViews() {
		e.emitSlotLookup()
	}
	e.emitSectionSpecs()
}

// emitSectionSpecs generates the section layout table for wire.VerifyDirectory.
//
// Verification matches sections in ascending ID order. Generation rejects slots that are
// out of order or use duplicate IDs.
func (e *emitter) emitSectionSpecs() {
	elements := make([]ast.Expr, 0, len(e.schema.Sections))
	previousID := -1
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		if int(section.Slot) != index || int(section.SectionID) <= previousID {
			e.fail("section slots must list strictly ascending section IDs")
			return
		}
		previousID = int(section.SectionID)
		fields := []ast.Expr{keyed(identifier(sectionIDField), identifier(e.sectionIDConstant(section))), keyed(identifier(sectionKindField), sectionKindExpression(section.Kind))}
		switch section.Kind {
		case wire.SectionKindFixedVector:
			fields = append(fields, keyed(identifier("Stride"), integer(section.Stride)))
		case wire.SectionKindRecordTable:
			if section.RecordIndex < 0 {
				fields = append(fields, keyed(identifier("Stride"), integer(section.Stride)), keyed(identifier("Strides"), composite(uint32SliceType(), integer(section.Stride))))
				break
			}
			record := &e.schema.Records[section.RecordIndex]
			strides := make([]ast.Expr, len(record.Epochs))
			for epochIndex := range record.Epochs {
				strides[epochIndex] = integer(record.Epochs[epochIndex].EndOffset)
			}
			fields = append(fields, keyed(identifier("Stride"), integer(record.KnownStride)), keyed(identifier("Strides"), composite(uint32SliceType(), strides...)))
		}
		elements = append(elements, composite(nil, fields...))
	}
	e.group(token.VAR)
	e.valueSpecification(e.internalSymbol("SectionSpecs"), nil, composite(arrayOf(identifier(e.symbolSlotCount()), selector(wireID, "SectionSpec")), elements...))
	e.end()
}

// emitSlotLookup maps wire section IDs to indices in the verified directory.
//
// Dense IDs use an inlinable range check because every ID equals its slot. Gaps need
// individual cases, so a sparse lookup can exceed the compiler's inlining budget.
func (e *emitter) emitSlotLookup() {
	dense := true
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		if int(section.SectionID) != index || int(section.Slot) != index {
			dense = false
			break
		}
	}
	e.rocqLine("nopanic claim=P-WIRE-DIR")
	e.rocqLine("allocates 0 claim=P-CODEGEN-PERF")
	e.rocqLine("ensures result.1 ==> result.0 < %s claim=P-WIRE-DIR", e.symbolSlotCount())
	if dense {
		e.rocqInlineWithCallers(e.internalSymbol(symbolSlotForID))
	}
	e.beginFunction(e.internalSymbol(symbolSlotForID), nil, signature(parameters(parameter(uint16ID, "id")), parameters(parameter(uint16ID), parameter(boolID))))
	if dense {
		e.add(returnIf(binaryExpression(identifierID, token.LSS, identifier(e.symbolSlotCount())), identifierID, trueID))
		e.add(giveBack(integer(0), falseID))
		e.end()
		return
	}
	e.begin(switchOn(nil, identifierID))
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		e.cases(identifier(e.sectionIDConstant(section)))
		e.add(giveBack(identifier(e.slotConstant(section)), trueID))
	}
	e.cases()
	e.add(giveBack(integer(0), falseID))
	e.end()
	e.end()
}

// emitVerifyDirectory emits directory validation for full and partial readers.
func (e *emitter) emitVerifyDirectory() {
	slotCount := e.symbolSlotCount()
	sectionMetadata := e.symbolSectionMetadata()

	e.beginFunction(
		e.rootSectionsFunctionName(), nil,
		signature(
			parameters(
				parameterBuffer(), parameter(uint16ID, sectionCountID.Name), parameterLimitsPointer(),
				parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))), sectionsID.Name), parameterDiagnostic(),
			),
			parameters(parameter(errorID)),
		),
	)
	if e.fixedRoot() {
		e.emitFixedDirectoryCheck()
	}
	e.add(ifStatement(
		set(errID, token.DEFINE, invoke(
			selector(wireID, "VerifyDirectory"), bufferID, sectionCountID, limitsID,
			sliceOf(identifier(e.internalSymbol("SectionSpecs")), nil, nil), sliceOf(sectionsID, nil, nil), diagnosticID,
		)),
		errNotNil(), blockOf(giveBack(errID)), nil,
	))
	e.emitVerifyDirectoryRootChecks()
	if e.multiRoot() {
		e.emitVerifyRootSections()
	}
	e.add(giveBack(nilID))
	e.end()
}

// emitFixedDirectoryCheck recognises fixed roots with either header size, with or without
// a directory.
//
// Other layouts need the full checks for compatible strides and diagnostics.
func (e *emitter) emitFixedDirectoryCheck() {
	table, size := e.fixedFrameDescriptor()
	flags := invoke(littleEndianUint16, sliceOf(bufferID, integer(headerFlagsOffset), integer(headerFlagsOffset+size2)))
	flagsVar := identifier("frameFlags")
	e.add(set(flagsVar, token.DEFINE, flags))
	shortHeader := binaryExpression(binaryExpression(flagsVar, token.AND, wireFlagShortHeader), token.NEQ, integer(0))
	fullHeader := binaryExpression(binaryExpression(flagsVar, token.AND, wireFlagShortHeader), token.EQL, integer(0))
	compact := binaryExpression(binaryExpression(flagsVar, token.AND, selector(wireID, "FlagCompactRoot")), token.NEQ, integer(0))

	word0, word1 := e.fixedDirectoryWords(table)
	dirFullMatch := binaryExpression(
		fullHeader, token.LAND,
		binaryExpression(
			binaryExpression(invoke(littleEndianUint64, sliceOf(bufferID, wireHeaderSize, integer(wire.HeaderSize+size8))), token.EQL, hexInteger(word0)),
			token.LAND,
			binaryExpression(invoke(littleEndianUint64, sliceOf(bufferID, integer(wire.HeaderSize+size8), integer(wire.HeaderSize+size16))), token.EQL, hexInteger(word1)),
		),
	)
	e.emitFixedDirectoryMatch(table, size, 1, dirFullMatch)

	compactTable := table
	compactTable.ByteOffset = wire.HeaderSize
	e.emitFixedDirectoryMatch(compactTable, wire.HeaderSize+uint64(table.RecordStride), 0, binaryExpression(fullHeader, token.LAND, compact))

	shortTable, shortSize := e.fixedShortFrameDescriptor()
	shortWord0, shortWord1 := e.fixedDirectoryWords(shortTable)
	dirShortMatch := binaryExpression(
		shortHeader, token.LAND,
		binaryExpression(
			binaryExpression(invoke(littleEndianUint64, sliceOf(bufferID, wireShortHeaderSize, integer(wire.ShortHeaderSize+size8))), token.EQL, hexInteger(shortWord0)),
			token.LAND,
			binaryExpression(invoke(littleEndianUint64, sliceOf(bufferID, integer(wire.ShortHeaderSize+size8), integer(wire.ShortHeaderSize+size16))), token.EQL, hexInteger(shortWord1)),
		),
	)
	e.emitFixedDirectoryMatch(shortTable, shortSize, 1, dirShortMatch)

	shortCompactTable := shortTable
	shortCompactTable.ByteOffset = wire.ShortHeaderSize
	e.emitFixedDirectoryMatch(shortCompactTable, wire.ShortHeaderSize+uint64(table.RecordStride), 0, binaryExpression(shortHeader, token.LAND, compact))
}

// emitFixedDirectoryMatch fills in the root metadata when the frame fits the layout.
//
// Takes table (wire.SectionDescriptor) which describes the single root record.
// Takes size (uint64) which gives the expected frame length.
// Takes count (uint16) which counts explicit directory entries.
// Takes layout (ast.Expr) which checks the directory bytes or the compact flag.
func (e *emitter) emitFixedDirectoryMatch(table wire.SectionDescriptor, size uint64, count uint16, layout ast.Expr) {
	section := &e.schema.Sections[e.root.Slot]
	match := binaryExpression(sectionCountID, token.EQL, integer(count))
	for _, condition := range expressions(
		binaryExpression(lengthOf(bufferID), token.EQL, integer(size)),
		binaryExpression(selector(limitsID, "MaxRecordStride"), token.GEQ, integer(table.RecordStride)),
		binaryExpression(selector(limitsID, "MaxRecordsTotal"), token.GEQ, integer(table.RecordCount)),
		layout,
	) {
		match = binaryExpression(match, token.LAND, condition)
	}
	e.begin(when(match))
	e.add(set(indexed(sectionsID, identifier(e.slotConstant(section))), token.ASSIGN, composite(
		identifier(e.symbolSectionMetadata()),
		keyed(identifier(metaOffset), integer(table.ByteOffset)), keyed(identifier(metaByteLength), integer(table.ByteLength)),
		keyed(identifier(metaCount), integer(table.RecordCount)), keyed(identifier(metaStride), integer(table.RecordStride)),
		keyed(identifier(symbolPresent), trueID),
	)))
	e.add(giveBack(nilID))
	e.end()
}

// emitVerifyRootSections rejects unreachable sections in strict mode.
func (e *emitter) emitVerifyRootSections() {
	var unreachable []ast.Expr
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		if e.sectionInScope(section) {
			continue
		}
		unreachable = append(unreachable, identifier(e.slotConstant(section)))
	}
	if len(unreachable) > 0 {
		e.emitUnreachableSectionCheck(unreachable, &e.schema.Sections[e.root.Slot])
	}
}

// emitUnreachableSectionCheck generates a strict-mode check for sections the root cannot
// reach.
//
// A loop over the slots keeps the generated code linear in the section count.
//
// Takes unreachable ([]ast.Expr) which lists the slot constants of the sections the root
// cannot reach.
// Takes rootSection (*schema.ResolvedSection) which identifies the root in diagnostics.
func (e *emitter) emitUnreachableSectionCheck(unreachable []ast.Expr, rootSection *schema.ResolvedSection) {
	slotID := identifier("slot")
	e.begin(when(binaryExpression(limitsMode, token.EQL, wireVerifyStrictCanonical)))
	e.begin(rangeLoop(blankID, slotID, composite(arrayOf(&ast.Ellipsis{}, uint16ID), unreachable...), blockOf()))
	e.add(returnIf(
		selector(indexed(sectionsID, slotID), symbolPresent),
		verificationFailure(
			wirePhaseDirectory, identifier(e.sectionIDConstant(rootSection)), integer(0), integer(0),
			quoted("section unreachable from the root"), wireErrNonCanonical,
		),
	))
	e.end()
	e.end()
}

// emitVerifyDirectoryRootChecks emits the checks for the presence and count of the root
// record.
func (e *emitter) emitVerifyDirectoryRootChecks() {
	rootSection := &e.schema.Sections[e.root.Slot]
	e.add(returnIf(
		binaryExpression(
			unary(token.NOT, selector(indexed(sectionsID, identifier(e.slotConstant(rootSection))), symbolPresent)), token.LOR,
			binaryExpression(selector(indexed(sectionsID, identifier(e.slotConstant(rootSection))), metaCount), token.EQL, integer(0)),
		),
		verificationFailure(
			wirePhaseDirectory, identifier(e.sectionIDConstant(rootSection)), integer(0), integer(0), quoted("missing root section"),
			wireErrInvalidDirectory,
		),
	))
	if e.multiRoot() || !e.root.InCyclicSCC {
		e.add(returnIf(
			binaryExpression(selector(indexed(sectionsID, identifier(e.slotConstant(rootSection))), metaCount), token.NEQ, integer(1)),
			verificationFailure(
				wirePhaseDirectory, identifier(e.sectionIDConstant(rootSection)), integer(0), integer(0),
				quoted("non-recursive root count must equal 1"), wireErrNonCanonical,
			),
		))
	}
}

// emitVerifyOrchestrator generates the calls that verify a complete frame in wire order.
func (e *emitter) emitVerifyOrchestrator() {
	root := e.rootName
	e.emitVerifyRecordsCore()
	if e.rootHasStrings() {
		e.emitVerifyRecordsSeenStringsTiers()
	}
	slotCount := e.symbolSlotCount()
	sectionMetadata := e.symbolSectionMetadata()

	e.emitVerifyHeader(slotCount, sectionMetadata)

	e.beginFunction(
		e.verifyWithHeaderFunctionName(), nil,
		signature(
			parameters(
				parameterBuffer(), parameterHeader(), parameterLimitsPointer(), e.parameterIdentityPointer(),
				parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))), sectionsID.Name), parameterDiagnostic(),
			),
			parameters(parameter(errorID)),
		),
	)
	e.emitSchemaIdentity(root)
	if e.scope.typeSuffix != "" {
		e.add(giveBack(invoke(identifier(e.verifyBodyFunctionName()), bufferID, headerID, limitsID, sectionsID, diagnosticID)))
		e.end()

		e.emitVerifyBodyRocqDirectives()
		e.beginFunction(
			e.verifyBodyFunctionName(), nil,
			signature(
				parameters(parameterBuffer(), parameterHeader(), parameterLimitsPointer(),
					parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))), sectionsID.Name), parameterDiagnostic()),
				parameters(parameter(errorID)),
			),
		)
		e.add(returnIf(
			binaryExpression(selector(headerID, symbolRootSectionID), token.NEQ, identifier("Root"+root+"SectionID")),
			verificationFailure(
				wirePhaseHeader, selector(headerID, symbolRootSectionID), integer(headerRootOffset), integer(0), quoted("root section ID mismatch"),
				wireErrInvalidDirectory,
			),
		))
		e.emitVerifyPostHeaderBody()
		e.end()

		return
	}
	e.add(returnIf(
		binaryExpression(selector(headerID, symbolRootSectionID), token.NEQ, identifier("Root"+root+"SectionID")),
		verificationFailure(
			wirePhaseHeader, selector(headerID, symbolRootSectionID), integer(headerRootOffset), integer(0), quoted("root section ID mismatch"),
			wireErrInvalidDirectory,
		),
	))
	e.emitVerifyPostHeaderBody()
	e.end()
}

// emitVerifyPostHeaderBody emits directory, slab and record checks after header
// validation.
func (e *emitter) emitVerifyPostHeaderBody() {
	e.add(ifStatement(
		set(errID, token.DEFINE, invoke(identifier(e.rootSectionsFunctionName()), bufferID, selector(headerID, "SectionCount"), limitsID, sectionsID, diagnosticID)),
		errNotNil(), blockOf(giveBack(errID)), nil,
	))
	if e.rootHasStrings() {
		e.emitSlabVerify(&e.schema.Sections[e.stringSlot], verifySlabNames{
			metadata: stringSectionMetadataID, offset: stringSlabOffsetID, verifier: "VerifyStringSlab",
			sectionID: wireSectionIDStringSlab, message: "string slab verification failed",
		})
	}
	if e.rootHasBlobs() {
		e.emitSlabVerify(&e.schema.Sections[e.blobSlot], verifySlabNames{
			metadata: blobSectionMetadataID, offset: blobSlabOffsetID, verifier: "VerifyBlobSlab",
			sectionID: selector(wireID, "SectionIDBlobSlab"), message: "blob slab verification failed",
		})
	}
	e.emitVerifyRecordsDispatch()
}

// emitSlabVerify emits the bounds, length and UTF-8 checks for one present slab.
//
// Takes section (*schema.ResolvedSection) which describes the slab in the directory.
// Takes names (verifySlabNames) which selects the generated locals, the wire checker and
// the diagnostic.
func (e *emitter) emitSlabVerify(section *schema.ResolvedSection, names verifySlabNames) {
	e.begin(ifStatement(set(names.metadata, token.DEFINE, indexed(sectionsID, identifier(e.slotConstant(section)))), selector(names.metadata, symbolPresent), blockOf(), nil))
	e.add(set(names.offset, token.DEFINE, asUint64(selector(names.metadata, metaOffset))))
	e.begin(ifStatement(
		set(
			errID, token.DEFINE,
			invoke(
				selector(wireID, names.verifier),
				sliceOf(bufferID, names.offset, binaryExpression(names.offset, token.ADD, asUint64(selector(names.metadata, metaByteLength)))),
				selector(names.metadata, metaCount), selector(names.metadata, metaFlags), limitsID,
			),
		),
		errNotNil(), blockOf(), nil,
	))
	e.add(giveBack(verificationFailure(selector(wireID, "PhaseSlabs"), names.sectionID, names.offset, integer(0), quoted(names.message), errID)))
	e.end()
	e.end()
}

// emitVerifyRecordsDispatch selects string tracking storage by the number of strings in
// the frame.
func (e *emitter) emitVerifyRecordsDispatch() {
	verifyRecordsFunction := e.verifyRecordsFunctionName()
	strictMode := binaryExpression(limitsMode, token.EQL, wireVerifyStrictCanonical)
	strictArgument := trueID
	var modeArgument ast.Expr = strictMode
	if e.verifyRecordsTakesLimits() {
		strictArgument = limitsID
		modeArgument = limitsID
	}
	if !e.rootHasStrings() {
		e.add(giveBack(invoke(identifier(verifyRecordsFunction), bufferID, modeArgument, sectionsID, diagnosticID)))
		return
	}
	stringSection := &e.schema.Sections[e.stringSlot]
	stringSlotName := e.slotConstant(stringSection)
	e.begin(when(strictMode))
	e.begin(ifStatement(
		set(stringMetadataID, token.DEFINE, indexed(sectionsID, identifier(stringSlotName))),
		binaryExpression(selector(stringMetadataID, symbolPresent), token.LAND, binaryExpression(selector(stringMetadataID, metaCount), token.GTR, integer(0))), blockOf(), nil,
	))
	e.begin(when(binaryExpression(selector(stringMetadataID, metaCount), token.LSS, integer(bitmapWordBits))))
	e.add(giveBack(invoke(identifier(e.verifyRecordsSeenStringsWordFunctionName()), bufferID, strictArgument, sectionsID, stringMetadataID, diagnosticID)))
	e.end()
	e.begin(when(binaryExpression(selector(stringMetadataID, metaCount), token.LSS, integer(smallStringCount))))
	e.add(giveBack(invoke(identifier(e.verifyRecordsSeenStringsSmallFunctionName()), bufferID, strictArgument, sectionsID, stringMetadataID, diagnosticID)))
	e.end()
	e.begin(when(binaryExpression(selector(stringMetadataID, metaCount), token.LSS, selector(wireID, "StackStringBitsetMax"))))
	e.add(giveBack(invoke(identifier(e.verifyRecordsSeenStringsMediumFunctionName()), bufferID, strictArgument, sectionsID, stringMetadataID, diagnosticID)))
	e.end()
	e.add(giveBack(invoke(identifier(e.verifyRecordsSeenStringsHeapFunctionName()), bufferID, limitsID, sectionsID, stringMetadataID, diagnosticID)))
	e.end()
	e.end()
	e.add(giveBack(invoke(identifier(verifyRecordsFunction), bufferID, modeArgument, sectionsID, nilID, diagnosticID)))
}

// emitVerifyRecordsCore emits record, vector, ownership and graph checks.
func (e *emitter) emitVerifyRecordsCore() {
	slotCount := e.symbolSlotCount()
	sectionMetadata := e.symbolSectionMetadata()
	takesLimits := e.verifyRecordsTakesLimits()
	hasStrings := e.rootHasStrings()
	ownedMaskName, sharedMaskName := e.emitCursorCompletenessMasks()
	modeParameter := parameter(boolID, strictID.Name)
	if takesLimits {
		modeParameter = parameterLimitsPointer()
	}
	e.beginFunction(
		e.verifyRecordsFunctionName(), nil,
		signature(
			slices.Concat(
				parameters(parameterBuffer(), modeParameter, parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))), sectionsID.Name)),
				seenParameterIf(hasStrings), parameters(parameterDiagnostic()),
			),
			parameters(parameter(errorID)),
		),
	)
	if hasStrings {
		e.add(set(blankID, token.ASSIGN, seenID))
	}
	if takesLimits {
		e.add(set(strictID, token.DEFINE, binaryExpression(limitsMode, token.EQL, wireVerifyStrictCanonical)))
		e.add(set(blankID, token.ASSIGN, strictID))
	}
	if e.schemaHasCollectionField() {
		e.add(set(maxSliceLengthID, token.DEFINE, selector(limitsID, "MaxSliceLength")))
	}
	if e.rootUsesOwnedCursor() {
		e.add(local(token.VAR, "ownedCursor", arrayOf(identifier(slotCount), uint64ID)))
		e.add(set(blankID, token.ASSIGN, ownedCursorID))
	}
	if e.rootUsesSharedCursor() {
		e.add(local(token.VAR, "sharedCursor", arrayOf(identifier(slotCount), uint64ID)))
		e.add(set(blankID, token.ASSIGN, sharedCursorID))
	}
	e.emitValueVerifierInit()
	e.emitSectionVerifierCallsInDependencyOrder()
	e.emitValueVerifierFinish()
	e.emitCursorCompletenessChecks(ownedMaskName, sharedMaskName)
	e.emitCyclicComponentVerifyCalls()
	e.add(giveBack(nilID))
	e.end()
}

// emitVerifyRecordsSeenStringsTiers generates strict string checks for each stack bitmap
// size.
func (e *emitter) emitVerifyRecordsSeenStringsTiers() {
	slotCount := e.symbolSlotCount()
	sectionMetadata := e.symbolSectionMetadata()
	verifyRecordsFunction := e.verifyRecordsFunctionName()
	modeParameter := parameter(boolID, strictID.Name)
	modeArgument := strictID
	if e.verifyRecordsTakesLimits() {
		modeParameter = parameterLimitsPointer()
		modeArgument = limitsID
	}

	e.emitSeenStringsWordCheck(modeParameter, slotCount, sectionMetadata, verifyRecordsFunction, modeArgument)

	e.emitVerifyRecordsSeenStringsRocqDirectives()
	e.directive(noInlineDirective)
	e.beginFunction(
		e.verifyRecordsSeenStringsSmallFunctionName(), nil,
		signature(
			parameters(
				parameterBuffer(), modeParameter,
				parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))), sectionsID.Name),
				parameter(identifier(sectionMetadata), stringMetadataID.Name), parameterDiagnostic(),
			),
			parameters(parameter(errorID)),
		),
	)
	e.add(local(token.VAR, stackBitsID.Name, arrayOf(integer(size16), uint64ID)))
	e.add(set(seenID, token.DEFINE, sliceOf(stackBitsID, nil, nil)))
	e.add(ifStatement(set(errID, token.DEFINE, invoke(identifier(verifyRecordsFunction), bufferID, modeArgument, sectionsID, seenID, diagnosticID)), errNotNil(),
		blockOf(giveBack(errID)), nil))
	e.add(giveBack(invoke(selector(wireID, symbolCheckOrphanStrings), seenID, stringMetadataID, diagnosticID)))
	e.end()

	e.emitSeenStringsMediumCheck(modeParameter, slotCount, sectionMetadata, verifyRecordsFunction, modeArgument)

	e.emitVerifyRecordsSeenStringsHeap(slotCount, sectionMetadata, verifyRecordsFunction)
}

// emitVerifyRecordsSeenStringsHeap generates a scratch or heap bitmap for large string
// tables.
//
// Takes slotCount (string) which names the length of the section table.
// Takes sectionMetadata (string) which names the section layout type.
// Takes verifyRecordsFunction (string) which names the helper that checks records and
// vectors.
func (e *emitter) emitVerifyRecordsSeenStringsHeap(slotCount, sectionMetadata, verifyRecordsFunction string) {
	heapModeArgument := trueID
	if e.verifyRecordsTakesLimits() {
		heapModeArgument = limitsID
	}
	e.directive(noInlineDirective)
	e.beginFunction(
		e.verifyRecordsSeenStringsHeapFunctionName(), nil,
		signature(
			parameters(
				parameterBuffer(), parameterLimitsPointer(), parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))),
					sectionsID.Name), parameter(identifier(sectionMetadata), stringMetadataID.Name),
				parameterDiagnostic(),
			),
			parameters(parameter(errorID)),
		),
	)
	e.add(local(token.VAR, "seen", uint64SliceType()))
	e.begin(when(binaryExpression(selector(limitsID, "Scratch"), token.NEQ, nilID)))
	e.add(set(seenID, token.ASSIGN, invoke(selector(selector(limitsID, "Scratch"), "EnsureBits"), binaryExpression(selector(stringMetadataID, metaCount), token.ADD, integer(1)))))
	e.otherwise(nil)
	e.add(set(
		seenID, token.ASSIGN,
		invoke(
			makeID, uint64SliceType(),
			binaryExpression(parenthesised(binaryExpression(asUint64(selector(stringMetadataID, metaCount)), token.SHR, integer(bitmapShift))), token.ADD, integer(1)),
		),
	))
	e.end()
	e.add(ifStatement(set(errID, token.DEFINE, invoke(identifier(verifyRecordsFunction), bufferID, heapModeArgument, sectionsID, seenID, diagnosticID)),
		errNotNil(), blockOf(giveBack(errID)), nil))
	e.add(giveBack(invoke(selector(wireID, symbolCheckOrphanStrings), seenID, stringMetadataID, diagnosticID)))
	e.end()
}

// verifyDAGColdHelpers lists the graph helpers that may allocate verification storage.
//
// Returns []string which names the graph allocation paths in schema order.
func (e *emitter) verifyDAGColdHelpers() []string {
	var helpers []string
	for index := range e.schema.SCCs {
		component := &e.schema.SCCs[index]
		if !component.IsCyclic {
			continue
		}
		anchor := &e.schema.Records[component.AnchorRecord]
		switch component.AnchorGraph {
		case schema.GraphDAG:
			helpers = append(helpers, e.dagHelperName("", anchor.Name))
		case schema.GraphTree:
			helpers = append(helpers, e.internalSymbol("VerifyTree_"+anchor.Name))
		case schema.GraphOwned, schema.GraphShared:
		}
	}
	return helpers
}

// verifyBodyColdHelpers lists cold fallback helpers reachable from VerifyBody.
//
// Returns []string which names the fallback paths for string and graph storage.
func (e *emitter) verifyBodyColdHelpers() []string {
	var helpers []string
	if e.rootHasStrings() {
		helpers = append(helpers, e.verifyRecordsSeenStringsHeapFunctionName())
	}
	helpers = append(helpers, e.verifyDAGColdHelpers()...)
	return helpers
}

// emitVerificationAllocationDirective records allocation exceptions for the generated
// verifier.
//
// Takes includeIndirect (bool) which permits allocations through indirect calls.
// Takes coldHelpers ([]string) which names the fallback helpers that may allocate.
func (e *emitter) emitVerificationAllocationDirective(includeIndirect bool, coldHelpers []string) {
	if !e.scope.emitRocqDirectives {
		return
	}
	hasDAG := len(e.verifyDAGColdHelpers()) > 0
	exceptClause := ""
	switch {
	case includeIndirect && hasDAG:
		exceptClause = " except=growth,indirect"
	case includeIndirect:
		exceptClause = " except=indirect"
	case hasDAG:
		exceptClause = " except=growth"
	}
	viaClause := ""
	if len(coldHelpers) > 0 {
		viaClause = " via=" + strings.Join(coldHelpers, ",")
	}
	e.rocqLine("allocates 0%s%s claim=P-CODEGEN-PERF", exceptClause, viaClause)
}

// emitVerifyBodyRocqDirectives emits the requested RocqHopper directives for the
// verification body.
func (e *emitter) emitVerifyBodyRocqDirectives() {
	e.emitVerificationAllocationDirective(true, e.verifyBodyColdHelpers())
	e.rocqLine("no-narrowing claim=P-CODEGEN-PERF")
	e.rocqLine("borrows buffer claim=P-CODEGEN-PERF")
}

// emitOpenBodyRocqDirectives emits the requested RocqHopper directives for the view
// constructor.
func (e *emitter) emitOpenBodyRocqDirectives() {
	e.emitVerificationAllocationDirective(true, e.verifyBodyColdHelpers())
	e.rocqLine("no-narrowing claim=P-CODEGEN-PERF")
	e.rocqLine("borrows result.0 from=buffer claim=P-CODEGEN-PERF")
}

// emitVerifyRecordsSeenStringsRocqDirectives emits allocation directives for checks that
// use stack bitmaps.
func (e *emitter) emitVerifyRecordsSeenStringsRocqDirectives() {
	e.emitVerificationAllocationDirective(false, e.verifyDAGColdHelpers())
	e.rocqLine("no-narrowing claim=P-CODEGEN-PERF")
	e.rocqLine("borrows buffer claim=P-CODEGEN-PERF")
}

// emitSectionVerifierCallsInDependencyOrder calls record and vector checks in dependency
// order.
func (e *emitter) emitSectionVerifierCallsInDependencyOrder() {
	for _, sectionID := range e.scopedVerifyOrder() {
		section, ok := e.schema.SectionByID(sectionID)
		if !ok {
			continue
		}
		e.emitSectionVerifierCall(section)
	}
}

// emitSectionVerifierCall emits a call to the verifier for one section.
//
// Takes section (*schema.ResolvedSection) which describes the resolved directory entry.
func (e *emitter) emitSectionVerifierCall(section *schema.ResolvedSection) {
	cursorArguments := e.verifyCursorArguments(true)
	switch section.Kind {
	case wire.SectionKindRecordTable:
		if section.RecordIndex < 0 {
			return
		}
		record := &e.schema.Records[section.RecordIndex]
		if record.IsSCCAnchor && record.Graph == schema.GraphTree {
			e.emitTreeExternalCountInitialisation(record, section)
		}
		if !e.recordNeedsVerify(record) {
			return
		}
		e.add(ifStatement(
			set(
				errID, token.DEFINE,
				invoke(
					identifier(e.internalSymbol("VerifyRecord_"+record.Name)),
					slices.Concat(expressions(bufferID, strictID), maxSliceLengthArgumentIf(recordHasCollectionField(record)), expressions(sectionsID), cursorArguments,
						seenArgumentIf(e.hasString && e.recordHasStringReference(record)), expressions(diagnosticID))...,
				),
			),
			errNotNil(), blockOf(giveBack(errID)), nil,
		))
	case wire.SectionKindFixedVector:
		if !e.fixedVectorNeedsVerify(section) {
			return
		}
		e.add(ifStatement(
			set(
				errID, token.DEFINE,
				invoke(
					identifier(e.internalSymbol("VerifyVector_"+section.Name)),
					slices.Concat(expressions(bufferID, strictID, sectionsID), cursorArguments,
						seenArgumentIf(e.hasString && e.fixedVectorHasStringReference(section)), expressions(diagnosticID))...,
				),
			),
			errNotNil(), blockOf(giveBack(errID)), nil,
		))
	}
}

// emitTreeExternalCountInitialisation captures the number of external references to a
// tree.
//
// Takes record (*schema.RecordDeclaration) which identifies the record and its fields.
// Takes section (*schema.ResolvedSection) which describes the resolved directory entry.
func (e *emitter) emitTreeExternalCountInitialisation(record *schema.RecordDeclaration, section *schema.ResolvedSection) {
	if record.IsRoot {
		e.add(set(identifier("externalCount_"+record.Name), token.DEFINE, asUint64(integer(1))))
		return
	}
	e.add(set(identifier("externalCount_"+record.Name), token.DEFINE, indexed(ownedCursorID, identifier(e.slotConstant(section)))))
}

// emitCursorCompletenessMasks declares static slot masks for owned and shared cursor
// completeness checks on the active root.
//
// Returns ownedMask (string) which names the owned slot mask var, or is empty when none.
// Returns sharedMask (string) which names the shared slot mask var, or is empty when
// none.
func (e *emitter) emitCursorCompletenessMasks() (ownedMask, sharedMask string) {
	var ownedEntries, sharedEntries []ast.Expr
	for _, index := range e.scopedSections() {
		section := &e.schema.Sections[index]
		slot := identifier(e.slotConstant(section))
		owned, shared := e.sectionCursorMaskFlags(section)
		if owned {
			ownedEntries = append(ownedEntries, keyed(slot, trueID))
		} else if shared {
			sharedEntries = append(sharedEntries, keyed(slot, trueID))
		}
	}
	slotCount := identifier(e.symbolSlotCount())
	if len(ownedEntries) > 0 {
		ownedMask = e.internalSymbol("OwnedSlots_" + e.rootName)
		e.group(token.VAR)
		e.valueSpecification(ownedMask, nil, composite(arrayOf(slotCount, boolID), ownedEntries...))
		e.end()
	}
	if len(sharedEntries) > 0 {
		sharedMask = e.internalSymbol("SharedSlots_" + e.rootName)
		e.group(token.VAR)
		e.valueSpecification(sharedMask, nil, composite(arrayOf(slotCount, boolID), sharedEntries...))
		e.end()
	}
	return ownedMask, sharedMask
}

// sectionCursorMaskFlags reports whether section needs an owned or shared cursor check.
//
// Takes section (*schema.ResolvedSection) which describes one directory section.
//
// Returns owned (bool) which is true for sequentially claimed sections.
// Returns shared (bool) which is true for non-DAG shared record tables.
func (e *emitter) sectionCursorMaskFlags(section *schema.ResolvedSection) (owned, shared bool) {
	switch section.Kind {
	case wire.SectionKindBlobSlab, wire.SectionKindFixedVector:
		return true, false
	case wire.SectionKindRecordTable:
		if section.RecordIndex < 0 {
			return false, false
		}
		record := &e.schema.Records[section.RecordIndex]
		if record.IsRoot {
			return false, false
		}
		if record.Graph == schema.GraphOwned && !e.isTreeIntermediate(record) {
			return true, false
		}
		if record.Graph == schema.GraphShared && !e.isDAGVertex(record) {
			return false, true
		}
	}
	return false, false
}

// emitCursorCompletenessChecks rejects unclaimed records, vector entries and blobs in
// strict mode.
//
// Takes ownedMask (string) which names the owned slot mask var, or is empty when unused.
// Takes sharedMask (string) which names the shared slot mask var, or is empty when
// unused.
func (e *emitter) emitCursorCompletenessChecks(ownedMask, sharedMask string) {
	specsSlice := sliceOf(identifier(e.internalSymbol("SectionSpecs")), nil, nil)
	if ownedMask != "" {
		e.add(ifStatement(
			set(
				errID, token.DEFINE,
				invoke(
					selector(wireID, "VerifyOwnedCursors"),
					strictID, specsSlice, sliceOf(identifier(ownedMask), nil, nil),
					sliceOf(sectionsID, nil, nil), sliceOf(ownedCursorID, nil, nil), diagnosticID,
				),
			),
			errNotNil(), blockOf(giveBack(errID)), nil,
		))
	}
	if sharedMask != "" {
		e.add(ifStatement(
			set(
				errID, token.DEFINE,
				invoke(
					selector(wireID, "VerifySharedCursors"),
					strictID, specsSlice, sliceOf(identifier(sharedMask), nil, nil),
					sliceOf(sectionsID, nil, nil), sliceOf(sharedCursorID, nil, nil), diagnosticID,
				),
			),
			errNotNil(), blockOf(giveBack(errID)), nil,
		))
	}
}

// emitCyclicComponentVerifyCalls calls the verifiers for recursive trees and directed
// graphs.
func (e *emitter) emitCyclicComponentVerifyCalls() {
	for _, index := range e.scopedCyclicComponents() {
		component := &e.schema.SCCs[index]
		anchor := &e.schema.Records[component.AnchorRecord]
		switch component.AnchorGraph {
		case schema.GraphTree:
			e.add(ifStatement(
				set(errID, token.DEFINE, invoke(identifier(e.internalSymbol("VerifyTree_"+anchor.Name)), bufferID, limitsID, sectionsID, identifier("externalCount_"+anchor.Name), diagnosticID)),
				errNotNil(), blockOf(giveBack(errID)), nil,
			))
		case schema.GraphDAG:
			e.add(ifStatement(
				set(errID, token.DEFINE, invoke(identifier(e.dagHelperName("", anchor.Name)), bufferID, limitsID, sectionsID, diagnosticID)), errNotNil(),
				blockOf(giveBack(errID)), nil,
			))
		case schema.GraphOwned, schema.GraphShared:
		}
	}
}

// sectionKindExpression names a section kind constant from the wire package.
//
// Takes kind (uint8) which is the section kind.
//
// Returns ast.Expr which selects the wire constant, or the number for an unknown kind.
func sectionKindExpression(kind uint8) ast.Expr {
	switch kind {
	case wire.SectionKindRecordTable:
		return selector(wireID, "SectionKindRecordTable")
	case wire.SectionKindStringSlab:
		return selector(wireID, "SectionKindStringSlab")
	case wire.SectionKindBlobSlab:
		return selector(wireID, "SectionKindBlobSlab")
	case wire.SectionKindFixedVector:
		return selector(wireID, "SectionKindFixedVector")
	default:
		return integer(kind)
	}
}

// zeroCheckConditionExpression builds a condition that detects non-zero bytes in a fixed
// range.
//
// The range must be non-empty and its end must fit in a uint32.
//
// Takes sliceVariable (string) which names the byte slice being checked.
// Takes offset (uint32) which gives the byte offset within the containing value.
// Takes length (uint32) which counts the bytes to check.
//
// Returns string which tests whether any byte in the range is non-zero.
func zeroCheckConditionExpression(sliceVariable string, offset, length uint32) string {
	const size3 uint32 = 3
	switch {
	case length == size1:
		return fmt.Sprintf("%s[%d] != 0", sliceVariable, offset)
	case length == size2:
		return fmt.Sprintf("binary.LittleEndian.Uint16(%s[%d:%d]) != 0", sliceVariable, offset, offset+size2)
	case length == size3:
		return fmt.Sprintf("(binary.LittleEndian.Uint16(%s[%d:%d])|binary.LittleEndian.Uint16(%s[%d:%d])) != 0",
			sliceVariable, offset, offset+size2, sliceVariable, offset+size1, offset+size3)
	case length == size4:
		return fmt.Sprintf("binary.LittleEndian.Uint32(%s[%d:%d]) != 0", sliceVariable, offset, offset+size4)
	case length < size8:
		return fmt.Sprintf("(binary.LittleEndian.Uint32(%s[%d:%d])|binary.LittleEndian.Uint32(%s[%d:%d])) != 0",
			sliceVariable, offset, offset+size4, sliceVariable, offset+length-size4, offset+length)
	case length == size8:
		return fmt.Sprintf("binary.LittleEndian.Uint64(%s[%d:%d]) != 0", sliceVariable, offset, offset+size8)
	case length <= size16:
		return fmt.Sprintf("(binary.LittleEndian.Uint64(%s[%d:%d])|binary.LittleEndian.Uint64(%s[%d:%d])) != 0",
			sliceVariable, offset, offset+size8, sliceVariable, offset+length-size8, offset+length)
	default:
		return fmt.Sprintf("!wire.AllZero(%s[%d:%d])", sliceVariable, offset, offset+length)
	}
}

// seenArgumentIf selects the optional string bitmap argument.
//
// Takes needed (bool) which reports whether the verifier tracks string references.
//
// Returns []ast.Expr which contains the bitmap argument when needed.
func seenArgumentIf(needed bool) []ast.Expr {
	if needed {
		return expressions(seenID)
	}
	return nil
}

// unionHasStringVariant reports whether declaration has any string payload variant.
//
// Takes declaration (*schema.UnionDeclaration) which defines the union variants.
//
// Returns bool which reports whether any variant carries a string.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func unionHasStringVariant(declaration *schema.UnionDeclaration) bool {
	if declaration == nil {
		return false
	}
	for index := range declaration.Variants {
		if declaration.Variants[index].PayloadKind == schema.UnionPayloadString {
			return true
		}
	}
	return false
}
