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
	"encoding/binary"
	"go/ast"
	"go/token"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

const (
	// maxPrefillRootStride limits the wire stride of roots eligible for prefilling.
	maxPrefillRootStride = 64
)

// fixedFramePrefix holds the constant 64-bit header and directory words for an unsalted
// compatible fixed-root frame.
type fixedFramePrefix struct {
	// magicVersionFlags holds bytes 0..7 (magic, format version and zero flags).
	magicVersionFlags uint64

	// lengthCountRoot stores the frame length, section count and root ID.
	lengthCountRoot uint64

	// compatibilityID holds bytes 16..23 (schema compatibility ID).
	compatibilityID uint64

	// checksumReserved holds bytes 24..31 (zero CRC32C and zero reserved bytes).
	checksumReserved uint64

	// directoryLow holds bytes 48..55 (first half of the root section descriptor).
	directoryLow uint64

	// directoryHigh holds bytes 56..63 (second half of the root section descriptor).
	directoryHigh uint64
}

// fixedFrameDescriptor lays out the root as the only record in the frame with a 48-byte
// header.
//
// Returns wire.SectionDescriptor which identifies the root table and its extent.
// Returns uint64 which counts the frame bytes or is zero if the layout exceeds v1.
func (e *emitter) fixedFrameDescriptor() (wire.SectionDescriptor, uint64) {
	table := []wire.SectionDescriptor{{
		ID: e.schema.Sections[e.root.Slot].SectionID, Kind: wire.SectionKindRecordTable, Flags: 0,
		RecordCount: 1, RecordStride: e.root.KnownStride, ByteLength: e.root.KnownStride, ByteOffset: 0,
	}}
	size, err := wire.LayoutFrame(table, []uint16{0}, []uint32{0}, 0)
	if err != nil {
		return wire.SectionDescriptor{}, 0
	}
	return table[0], size
}

// fixedShortFrameDescriptor lays out the root as the only record in the frame with a
// 24-byte short header.
//
// Returns wire.SectionDescriptor which identifies the root table and its extent.
// Returns uint64 which counts the frame bytes or is zero if the layout exceeds v1.
func (e *emitter) fixedShortFrameDescriptor() (wire.SectionDescriptor, uint64) {
	table := []wire.SectionDescriptor{{
		ID: e.schema.Sections[e.root.Slot].SectionID, Kind: wire.SectionKindRecordTable, Flags: 0,
		RecordCount: 1, RecordStride: e.root.KnownStride, ByteLength: e.root.KnownStride, ByteOffset: 0,
	}}
	size, err := wire.LayoutFrameWithFlags(wire.FlagShortHeader, table, []uint16{0}, []uint32{0}, 0)
	if err != nil {
		return wire.SectionDescriptor{}, 0
	}
	return table[0], size
}

// fixedDirectoryWords encodes a fixed root's 16-byte descriptor as two little-endian
// words.
//
// Takes table (wire.SectionDescriptor) which describes the only section in the frame.
//
// Returns low (uint64) which holds bytes 0..7 of the encoded descriptor.
// Returns high (uint64) which holds bytes 8..15 of the encoded descriptor.
func (e *emitter) fixedDirectoryWords(table wire.SectionDescriptor) (low, high uint64) {
	headerFlags := uint16(0)
	headerSize := uint32(wire.HeaderSize)
	if table.ByteOffset == wire.ShortHeaderSize+wire.SectionDescriptorSize {
		headerFlags = wire.FlagShortHeader
		headerSize = wire.ShortHeaderSize
	}
	prefix := make([]byte, table.ByteOffset)
	header := wire.Header{
		SchemaCompatibilityID: 0,
		TotalByteLength:       0,
		PayloadCRC32C:         0,
		FormatVersion:         wire.FormatVersionV1,
		Flags:                 headerFlags,
		SectionCount:          1,
		RootSectionID:         table.ID,
		SchemaFingerprint:     [size16]byte{},
	}
	if err := wire.WriteFrameDirectory(prefix, header, []wire.SectionDescriptor{table}); err != nil {
		e.fail("cannot encode the fixed root directory")
		return 0, 0
	}
	descriptor := prefix[headerSize:]
	return binary.LittleEndian.Uint64(descriptor[0:size8]), binary.LittleEndian.Uint64(descriptor[size8:size16])
}

// fixedHeaderTemplate builds an unsalted frame prefix for a fixed root.
//
// Takes compact (bool) which omits the section directory when true.
// Takes shortHeader (bool) which selects the 24-byte header without a fingerprint.
//
// Returns *ast.BasicLit which holds the prefix or an empty string if generation fails.
func (e *emitter) fixedHeaderTemplate(compact, shortHeader bool) *ast.BasicLit {
	var table wire.SectionDescriptor
	var totalSize uint64
	var headerFlags uint16
	headerSize := uint32(wire.HeaderSize)
	if shortHeader {
		table, totalSize = e.fixedShortFrameDescriptor()
		headerFlags |= wire.FlagShortHeader
		headerSize = wire.ShortHeaderSize
	} else {
		table, totalSize = e.fixedFrameDescriptor()
	}
	sectionCount := uint16(1)
	prefixLength := table.ByteOffset
	if compact {
		headerFlags |= wire.FlagCompactRoot
		sectionCount = 0
		prefixLength = headerSize
		totalSize = uint64(headerSize) + uint64(table.RecordStride)
	}
	if totalSize > wire.MaxWireBytesV1 {
		e.fail("fixed root frame exceeds v1 size limit")
		return quoted("")
	}
	header := wire.Header{
		SchemaCompatibilityID: e.schema.CompatibilityID,
		TotalByteLength:       uint32(totalSize),
		PayloadCRC32C:         0,
		FormatVersion:         wire.FormatVersionV1,
		Flags:                 headerFlags,
		SectionCount:          sectionCount,
		RootSectionID:         table.ID,
		SchemaFingerprint:     e.schema.Fingerprint,
	}
	if shortHeader {
		header.SchemaFingerprint = [size16]byte{}
	}
	prefix := make([]byte, prefixLength)
	if compact {
		wire.WriteFrameHeaderUnchecked(prefix, &header)
	} else if err := wire.WriteFrameDirectory(prefix, header, []wire.SectionDescriptor{table}); err != nil {
		e.fail("cannot encode the fixed root template")
		return quoted("")
	}
	return quoted(string(prefix))
}

// fixedRoot reports whether one record holds the entire frame payload.
//
// Returns bool which reports whether the root needs no other sections or planning.
func (e *emitter) fixedRoot() bool {
	if !isDirectRoot(e.root) || len(e.scopedRecords()) != 1 {
		return false
	}
	for index := range e.root.Fields {
		field := &e.root.Fields[index]
		switch field.Type.Kind {
		case schema.TypeScalar, schema.TypeArray:
		case schema.TypeNamed:
			_, isEnum := e.isEnum(field.Type.Name)
			_, isStruct := e.isStruct(field.Type.Name)
			if !isEnum && !isStruct {
				return false
			}
		case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
			return false
		}
	}
	table, size := e.fixedFrameDescriptor()
	return size != 0 && table.RecordStride != 0
}

// emitEncoderWithOptions builds the convenience method that applies encoding options.
//
// Fixed roots bypass the option loop for zero or one non-nil option because the loop can
// take as long as writing a small record.
//
// Takes root (string) which names the root Go type.
func (e *emitter) emitEncoderWithOptions(root string) {
	e.beginFunction(
		"Encode", parameters(parameter(pointerTo(identifier(root+encoderSuffix)), encoderReceiverID.Name)),
		signature(
			parameters(parameterDestination(), parameter(pointerTo(identifier(root)), "root"), parameter(variadic(selector(wireID, "EncodeOption")), "options")),
			parameters(parameter(byteSliceType()), parameter(errorID)),
		),
	)
	resolved := identifier("resolvedOptions")
	encode := func(options ast.Expr) ast.Expr {
		return invoke(selector(encoderReceiverID, "EncodeWithOptions"), destinationID, rootID, options)
	}
	e.add(local(token.VAR, resolved.Name, wireEncodeOptions))
	apply := set(resolved, token.ASSIGN, spreadCall(selector(wireID, "ApplyEncodeOptions"), optionsID))
	if e.fixedRoot() {
		first := indexed(optionsID, integer(0))
		e.add(returnIf(binaryExpression(lengthOf(optionsID), token.EQL, integer(0)), encode(resolved)))
		e.add(returnIf(binaryExpression(
			binaryExpression(lengthOf(optionsID), token.EQL, integer(1)), token.LAND,
			binaryExpression(first, token.NEQ, nilID),
		), encode(invoke(first, resolved))))
		e.add(apply)
	} else {
		e.add(ifStatement(nil, binaryExpression(lengthOf(optionsID), token.GTR, integer(0)), blockOf(apply), nil))
	}
	e.add(giveBack(encode(resolved)))
	e.end()
}

// appendRootParameters adds the root and string references the writer reads directly.
//
// Takes fields ([]*ast.Field) which lists the preceding parameters.
// Takes rootStringSlotCount (int) which counts slots for the root and its tables.
//
// Returns []*ast.Field which includes the parameters required by the root.
func (e *emitter) appendRootParameters(fields []*ast.Field, rootStringSlotCount int) []*ast.Field {
	if isDirectRoot(e.root) {
		fields = append(fields, parameter(pointerTo(identifier(e.rootName)), rootID.Name))
	}
	if rootStringSlotCount > 0 {
		references := pointerTo(arrayOf(integer(rootStringSlotCount), uint32ID))
		fields = append(fields, parameter(references, rootStringReferencesID.Name))
	}
	return fields
}

// emitEncoderWriteFrame emits frame layout, payload writes and checksum handling.
func (e *emitter) emitEncoderWriteFrame() {
	root := e.rootName
	fixed := e.fixedRoot()
	rootStringSlotCount := e.stringSlots[e.root.Name].end
	blobField := e.prefillBlobField()
	inputs := e.appendRootParameters(parameters(parameterDestination()), rootStringSlotCount)
	if e.scope.surface.saltedIdentity() {
		inputs = append(inputs, e.parameterIdentityPointer())
	}
	inputs = append(inputs, parameter(wireEncodeOptions, optionsID.Name))

	coldHelpers := "wire.GrowFrameOutput"
	if e.scope.surface.saltedIdentity() {
		coldHelpers += ",wire." + symbolSaltedHeaderIDs
	}
	writeStrings := e.rootHasStrings() && !fixed
	writeBlobs := e.rootHasBlobs() && !fixed
	if writeStrings {
		coldHelpers += "," + e.sharedSymbol("StringSlabError")
	}
	if blobField != "" {
		coldHelpers += ",wire.GrowFrameWithBlob"
	}
	e.rocqLine("allocates 0 except=indirect via=%s claim=P-CODEGEN-PERF", coldHelpers)
	e.rocqLine("no-narrowing claim=P-CODEGEN-PERF")
	e.rocqLine("ensures result.1 == nil ==> ((len(result.0) - len(destination)) & 7) == 0 claim=P-CODEGEN-PERF")
	e.beginFunction(
		"pwkWriteFrame", encoderReceiver(root+encoderSuffix),
		signature(inputs, parameters(parameter(byteSliceType()), parameter(errorID))),
	)
	e.add(returnIf(
		binaryExpression(selector(optionsID, "ShortHeader"), token.LAND, selector(optionsID, "Checksum")),
		nilID, wireErrUnsupportedFlags,
	))
	if !e.scope.surface.saltedIdentity() {
		e.add(returnIf(
			binaryExpression(lengthOf(selector(optionsID, symbolFingerprintSalt)), token.GTR, integer(0)),
			nilID, wireErrUnsupportedFlags,
		))
	}
	if fixed {
		e.emitFixedFrameLayout()
	} else {
		e.emitVariableFrameLayout()
	}
	e.emitAllocateFrameOutput(blobField, writeBlobs, fixed)
	e.emitFrameWriteHeaderAndDirectory(fixed)
	if writeStrings {
		e.emitFrameWriteStringSlab()
	}
	if writeBlobs {
		e.emitFrameInitialiseBlobWriter()
	}
	e.emitFrameCallWrite(rootStringSlotCount, writeBlobs, fixed)
	e.emitFrameChecksum()
	e.add(giveBack(destinationID, nilID))
	e.end()

	if e.scope.emitSharedHelpers {
		e.emitSharedFrameHelpers()
	}
}

// emitFixedFrameLayout places one record after the header or the aligned directory.
func (e *emitter) emitFixedFrameLayout() {
	table, size := e.fixedFrameDescriptor()
	shortTable, shortSize := e.fixedShortFrameDescriptor()
	rootOffsetID := identifier("rootOffset")
	e.add(set(rootOffsetID, token.DEFINE, asUint32(integer(table.ByteOffset))))
	e.add(set(totalLengthID, token.DEFINE, asUint64(integer(size))))
	e.begin(when(selector(optionsID, "ShortHeader")))
	e.begin(when(selector(optionsID, "CompactRoot")))
	e.add(set(rootOffsetID, token.ASSIGN, wireShortHeaderSize))
	e.add(set(totalLengthID, token.ASSIGN, binaryExpression(wireShortHeaderSize, token.ADD, integer(table.RecordStride))))
	e.otherwise(nil)
	e.add(set(rootOffsetID, token.ASSIGN, integer(shortTable.ByteOffset)))
	e.add(set(totalLengthID, token.ASSIGN, integer(shortSize)))
	e.end()
	e.otherwise(when(selector(optionsID, "CompactRoot")))
	e.add(set(rootOffsetID, token.ASSIGN, wireHeaderSize))
	e.add(set(totalLengthID, token.ASSIGN, binaryExpression(wireHeaderSize, token.ADD, integer(table.RecordStride))))
	e.end()
	e.add(local(token.VAR, errID.Name, errorID))
}

// emitVariableFrameLayout lays out the input sections and rejects frames larger than the
// v1 limit.
func (e *emitter) emitVariableFrameLayout() {
	slotCount := e.symbolSlotCount()
	e.add(local(token.VAR, "descriptors", arrayOf(identifier(slotCount), wireSectionDescriptor)))
	e.add(local(token.VAR, descriptorSlotsID.Name, arrayOf(identifier(slotCount), uint16ID)))
	e.add(local(token.VAR, "sectionOffsets", arrayOf(identifier(slotCount), uint32ID)))
	e.add(local(token.VAR, "sectionCount", uint16ID))
	e.add(local(token.VAR, flagsID.Name, uint16ID))
	e.add(ifStatement(nil, selector(optionsID, "Checksum"), blockOf(set(flagsID, token.OR_ASSIGN, selector(wireID, "FlagHasChecksum"))), nil))
	e.add(ifStatement(nil, selector(optionsID, "ShortHeader"), blockOf(set(flagsID, token.OR_ASSIGN, wireFlagShortHeader)), nil))
	e.emitFrameCollectDescriptors()
	e.add(multiSet(
		expressions(totalLengthID, errID), token.DEFINE,
		invoke(
			wireLayoutFrameWithFlags, flagsID, sliceOf(descriptorsID, nil, sectionCountID), sliceOf(descriptorSlotsID, nil, sectionCountID),
			sliceOf(sectionOffsetID, nil, nil), lengthOf(destinationID),
		),
	))
	e.add(returnIf(errNotNil(), nilID, errID))
	e.add(returnIf(binaryExpression(totalLengthID, token.GTR, wireMaxWireBytesV1), nilID, wireErrLimitExceeded))
	e.emitFrameMaxBytesCheck()
}

// emitFrameChecksum stores the CRC32C of the whole frame in the header when the caller
// asks for a checksum.
func (e *emitter) emitFrameChecksum() {
	e.begin(when(selector(optionsID, "Checksum")))
	e.add(set(identifier("checksum"), token.DEFINE, invoke(selector(wireID, "ComputeCRC32C"), outputID)))
	e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(outputID, integer(headerChecksumOffset), integer(headerChecksumEnd)), identifier("checksum"))))
	e.end()
}

// emitSharedFrameHelpers emits the cold helpers that every frame writer of a package
// shares.
func (e *emitter) emitSharedFrameHelpers() {
	if e.hasString {
		e.emitSharedStringSlabErrorHelper()
	}
}

// prefillBlobField selects the single direct blob of a small, simple root.
//
// Returns string which names the Go blob field or is empty for an ineligible root.
func (e *emitter) prefillBlobField() string {
	if !e.hasBlob || !isDirectRoot(e.root) || e.root.KnownStride > maxPrefillRootStride {
		return ""
	}
	var name string
	for index := range e.root.Fields {
		field := &e.root.Fields[index]
		if field.Deprecated {
			continue
		}
		if field.Type.Optional || field.Nullable {
			return ""
		}
		switch field.Type.Kind {
		case schema.TypeScalar, schema.TypeString:
		case schema.TypeBytes:
			if name != "" {
				return ""
			}
			name = goName(field.Name)
		default:
			return ""
		}
	}
	return name
}

// emitAllocateFrameOutput reserves the whole frame before writing its sections.
//
// Takes blobField (string) which names an eligible Go blob field or is empty.
// Takes writeBlobs (bool) which selects a blob writer for the frame.
// Takes fixed (bool) which reports whether the writer overwrites the whole prefix.
func (e *emitter) emitAllocateFrameOutput(blobField string, writeBlobs, fixed bool) {
	e.add(set(startLengthID, token.DEFINE, lengthOf(destinationID)))
	e.add(set(needID, token.DEFINE, invoke(intID, totalLengthID)))
	e.add(local(token.VAR, "output", byteSliceType()))
	e.begin(when(binaryExpression(binaryExpression(invoke(identifier("cap"), destinationID), token.SUB, startLengthID), token.LSS, needID)))
	if blobField == "" {
		e.emitGrowFrameOutput()
	} else {
		e.emitGrowFrameWithBlob(blobField)
	}
	e.otherwise(nil)
	e.add(set(destinationID, token.ASSIGN, sliceOf(destinationID, nil, binaryExpression(startLengthID, token.ADD, needID))))
	e.add(set(outputID, token.ASSIGN, sliceOf(destinationID, startLengthID, nil)))
	if fixed {
		if !e.recordSupportsPadOnlyZeroing(e.root) {
			start := binaryExpression(needID, token.SUB, integer(e.root.KnownStride))
			e.add(evaluate(invoke(clearID, sliceOf(outputID, start, nil))))
		}
	} else if e.rootSupportsPadOnlyZeroing() {
		e.emitClearSectionAlignmentGaps()
	} else if writeBlobs {
		e.emitClearReusedFrame()
	} else {
		e.add(evaluate(invoke(clearID, outputID)))
	}
	e.end()
}

// emitClearSectionAlignmentGaps clears up to seven bytes of padding after each section in
// a reused frame.
func (e *emitter) emitClearSectionAlignmentGaps() {
	descriptorID := identifier("descriptor")
	gapEndID := identifier("sectionEnd")
	padID := identifier("sectionPad")
	e.begin(rangeLoop(blankID, descriptorID, sliceOf(descriptorsID, nil, sectionCountID), blockOf()))
	e.add(set(gapEndID, token.DEFINE, binaryExpression(asUint64(selector(descriptorID, "ByteOffset")), token.ADD, asUint64(selector(descriptorID, "ByteLength")))))
	alignmentMask := integer(alignment8 - 1)
	padExpression := binaryExpression(
		parenthesised(binaryExpression(integer(alignment8), token.SUB, parenthesised(binaryExpression(gapEndID, token.AND, alignmentMask)))),
		token.AND, alignmentMask,
	)
	e.add(ifStatement(
		set(padID, token.DEFINE, padExpression),
		binaryExpression(padID, token.GTR, integer(0)),
		blockOf(evaluate(invoke(clearID, sliceOf(outputID, gapEndID, binaryExpression(gapEndID, token.ADD, padID))))),
		nil,
	))
	e.end()
}

// emitGrowFrameOutput grows the destination and returns any length error.
func (e *emitter) emitGrowFrameOutput() {
	e.add(multiSet(expressions(destinationID, errID), token.ASSIGN, invoke(selector(wireID, "GrowFrameOutput"), destinationID, startLengthID, totalLengthID)))
	e.add(returnIf(errNotNil(), nilID, errID))
	e.add(set(outputID, token.ASSIGN, sliceOf(destinationID, startLengthID, nil)))
}

// emitGrowFrameWithBlob copies the blob while growing the destination when possible.
//
// BlobWriter.Append still writes the offsets and validates the layout.
//
// Takes blobField (string) which names the root's eligible Go blob field.
func (e *emitter) emitGrowFrameWithBlob(blobField string) {
	blob := identifier("prefilledBlob")
	prefilledRoot := identifier("prefilledRoot")
	slot := e.slotConstant(&e.schema.Sections[e.blobSlot])
	e.add(multiSet(expressions(grownID, blob), token.DEFINE, invoke(
		selector(wireID, "GrowFrameWithBlob"), destinationID, needID,
		indexed(sectionOffsetID, identifier(slot)), selector(rootID, blobField),
	)))
	e.begin(when(binaryExpression(grownID, token.EQL, nilID)))
	e.emitGrowFrameOutput()
	e.otherwise(nil)
	e.add(set(destinationID, token.ASSIGN, grownID))
	e.add(set(outputID, token.ASSIGN, sliceOf(destinationID, startLengthID, nil)))
	e.add(set(prefilledRoot, token.DEFINE, pointerTo(rootID)))
	e.add(set(selector(prefilledRoot, blobField), token.ASSIGN, blob))
	e.add(set(rootID, token.ASSIGN, unary(token.AND, prefilledRoot)))
	e.end()
}

// emitClearReusedFrame clears the reused bytes outside the blob slab.
//
// BlobWriter.Finish checks that the writer replaced every byte inside the slab. The
// surrounding regions include alignment padding that must remain zero.
func (e *emitter) emitClearReusedFrame() {
	slot := e.slotConstant(&e.schema.Sections[e.blobSlot])
	e.begin(when(binaryExpression(encoderBlobCount, token.GTR, integer(0))))
	e.add(set(blobSlabOffsetID, token.DEFINE, asUint64(indexed(sectionOffsetID, identifier(slot)))))
	blobLengthID := identifier("blobSlabLength")
	e.add(multiSet(expressions(blobLengthID, blankID), token.DEFINE, invoke(wireCompactSlabLength, encoderBlobCount, encoderBlobBytes)))
	end := binaryExpression(blobSlabOffsetID, token.ADD, blobLengthID)
	e.add(evaluate(invoke(clearID, sliceOf(outputID, nil, blobSlabOffsetID))))
	e.add(evaluate(invoke(clearID, sliceOf(outputID, end, nil))))
	e.otherwise(nil)
	e.add(evaluate(invoke(clearID, outputID)))
	e.end()
}

// emitFrameWriteHeaderAndDirectory writes the header and any section descriptors.
//
// Takes fixed (bool) which selects the fixed-root header writer.
func (e *emitter) emitFrameWriteHeaderAndDirectory(fixed bool) {
	if fixed {
		e.emitFixedFrameWriteHeaderAndDirectory()
		return
	}
	root := e.rootName
	fingerprint := identifier("fingerprint")
	compatibilityID := identifier("compatibilityID")
	e.add(set(fingerprint, token.DEFINE, identifier(expectedFingerprintVariable(root))))
	e.add(set(compatibilityID, token.DEFINE, identifier(expectedCompatibilityConstant(root))))
	if e.scope.surface.saltedIdentity() {
		e.add(ifStatement(
			nil, binaryExpression(identityID, token.NEQ, nilID),
			blockOf(multiSet(
				expressions(fingerprint, compatibilityID), token.ASSIGN, selector(identityID, symbolSchemaFingerprint), selector(identityID, symbolSchemaCompatibilityID),
			)),
			ifStatement(
				nil, binaryExpression(lengthOf(selector(optionsID, "FingerprintSalt")), token.GTR, integer(0)),
				blockOf(multiSet(
					expressions(fingerprint, compatibilityID), token.ASSIGN,
					invoke(
						selector(wireID, symbolSaltedHeaderIDs), identifier(e.internalSymbol("CanonicalAST")), identifier(e.internalSymbol("LineageAST")),
						selector(optionsID, "FingerprintSalt"),
					),
				)),
				nil,
			),
		))
	}
	e.begin(set(identifier("header"), token.DEFINE, composite(wireHeader)))
	e.element(keyed(identifier(symbolSchemaCompatibilityID), identifier("compatibilityID")))
	e.element(keyed(identifier("TotalByteLength"), asUint32(totalLengthID)))
	e.element(keyed(identifier("PayloadCRC32C"), integer(0)))
	e.element(keyed(identifier("FormatVersion"), selector(wireID, "FormatVersionV1")))
	e.element(keyed(identifier("Flags"), flagsID))
	e.element(keyed(identifier("SectionCount"), sectionCountID))
	e.element(keyed(identifier(symbolRootSectionID), identifier(rootSectionIDConstant(root))))
	e.element(keyed(identifier(symbolSchemaFingerprint), identifier("fingerprint")))
	e.end()
	e.add(ifStatement(
		set(errID, token.ASSIGN, invoke(selector(wireID, "WriteFrameDirectory"), outputID, identifier("header"), sliceOf(descriptorsID, nil, sectionCountID))),
		errNotNil(), blockOf(giveBack(nilID, errID)), nil,
	))
}

// emitFixedFrameWriteHeaderAndDirectory writes the fixed root prefix from a template
// unless the caller supplies a salt or identity.
func (e *emitter) emitFixedFrameWriteHeaderAndDirectory() {
	if !e.scope.surface.saltedIdentity() {
		e.emitFixedUnsaltedHeaderCopy()
		return
	}
	unsalted := binaryExpression(
		binaryExpression(identityID, token.EQL, nilID), token.LAND,
		binaryExpression(lengthOf(selector(optionsID, symbolFingerprintSalt)), token.EQL, integer(0)),
	)
	e.begin(when(unsalted))
	e.emitFixedUnsaltedHeaderCopy()
	e.otherwise(nil)
	e.emitFixedSaltedHeaderWrite()
	e.end()
}

// emitFixedUnsaltedHeaderCopy copies the default prefix for the selected header and
// directory layout.
func (e *emitter) emitFixedUnsaltedHeaderCopy() {
	e.begin(when(selector(optionsID, symbolShortHeader)))
	e.begin(when(selector(optionsID, symbolCompactRoot)))
	e.add(evaluate(invoke(identifier(symbolCopyBuiltin), outputID, e.fixedHeaderTemplate(true, true))))
	e.otherwise(nil)
	e.add(evaluate(invoke(identifier(symbolCopyBuiltin), outputID, e.fixedHeaderTemplate(false, true))))
	e.end()
	e.otherwise(nil)
	e.begin(when(selector(optionsID, symbolCompactRoot)))
	e.add(evaluate(invoke(identifier(symbolCopyBuiltin), outputID, e.fixedHeaderTemplate(true, false))))
	e.otherwise(nil)
	e.add(evaluate(invoke(identifier(symbolCopyBuiltin), outputID, e.fixedHeaderTemplate(false, false))))
	e.end()
	e.add(ifStatement(
		nil, selector(optionsID, symbolChecksum),
		blockOf(set(indexed(outputID, integer(headerFlagsOffset)), token.OR_ASSIGN, invoke(byteID, selector(wireID, "FlagHasChecksum")))),
		nil,
	))
	e.end()
}

// emitFixedSaltedHeaderWrite writes a fixed root prefix using the supplied identity or a
// salted schema digest.
func (e *emitter) emitFixedSaltedHeaderWrite() {
	root := e.rootName
	fingerprint := identifier("fingerprint")
	compatibilityID := identifier("compatibilityID")
	e.add(local(token.VAR, fingerprint.Name, arrayOf(integer(size16), byteID)))
	e.add(local(token.VAR, compatibilityID.Name, uint64ID))
	e.add(ifStatement(
		nil, binaryExpression(identityID, token.NEQ, nilID),
		blockOf(multiSet(
			expressions(fingerprint, compatibilityID), token.ASSIGN, selector(identityID, symbolSchemaFingerprint), selector(identityID, symbolSchemaCompatibilityID),
		)),
		blockOf(multiSet(
			expressions(fingerprint, compatibilityID), token.ASSIGN,
			invoke(
				selector(wireID, symbolSaltedHeaderIDs), identifier(e.internalSymbol("CanonicalAST")), identifier(e.internalSymbol("LineageAST")),
				selector(optionsID, symbolFingerprintSalt),
			),
		)),
	))
	e.add(local(token.VAR, flagsID.Name, uint16ID))
	e.add(local(token.VAR, sectionCountID.Name, uint16ID, integer(1)))
	e.add(ifStatement(nil, selector(optionsID, symbolShortHeader), blockOf(set(flagsID, token.OR_ASSIGN, wireFlagShortHeader)), nil))
	e.add(ifStatement(nil, selector(optionsID, symbolCompactRoot), blockOf(
		set(flagsID, token.OR_ASSIGN, selector(wireID, "FlagCompactRoot")),
		set(sectionCountID, token.ASSIGN, integer(0)),
	), nil))
	e.add(ifStatement(nil, selector(optionsID, symbolChecksum), blockOf(set(flagsID, token.OR_ASSIGN, selector(wireID, "FlagHasChecksum"))), nil))
	e.begin(set(headerID, token.DEFINE, composite(wireHeader)))
	e.element(keyed(identifier(symbolSchemaCompatibilityID), compatibilityID))
	e.element(keyed(identifier("TotalByteLength"), asUint32(totalLengthID)))
	e.element(keyed(identifier("PayloadCRC32C"), integer(0)))
	e.element(keyed(identifier("FormatVersion"), selector(wireID, "FormatVersionV1")))
	e.element(keyed(identifier("Flags"), flagsID))
	e.element(keyed(identifier("SectionCount"), sectionCountID))
	e.element(keyed(identifier(symbolRootSectionID), identifier(rootSectionIDConstant(root))))
	e.element(keyed(identifier(symbolSchemaFingerprint), fingerprint))
	e.end()
	e.add(evaluate(invoke(wireWriteFrameHeaderUnchecked, outputID, unary(token.AND, headerID))))
	table, size := e.fixedFrameDescriptor()
	if size == 0 {
		e.fail("fixed root frame exceeds v1 size limit")
		return
	}
	word0, word1 := e.fixedDirectoryWords(table)
	shortTable, shortSize := e.fixedShortFrameDescriptor()
	if shortSize == 0 {
		e.fail("fixed short root frame exceeds v1 size limit")
		return
	}
	shortWord0, shortWord1 := e.fixedDirectoryWords(shortTable)
	e.begin(when(binaryExpression(sectionCountID, token.NEQ, integer(0))))
	e.begin(when(selector(optionsID, symbolShortHeader)))
	e.add(evaluate(invoke(littleEndianPutUint64, sliceOf(outputID, wireShortHeaderSize, integer(wire.ShortHeaderSize+size8)), hexInteger(shortWord0))))
	e.add(evaluate(invoke(littleEndianPutUint64, sliceOf(outputID, integer(wire.ShortHeaderSize+size8), integer(wire.ShortHeaderSize+size16)), hexInteger(shortWord1))))
	e.otherwise(nil)
	e.add(evaluate(invoke(littleEndianPutUint64, sliceOf(outputID, wireHeaderSize, integer(wire.HeaderSize+size8)), hexInteger(word0))))
	e.add(evaluate(invoke(littleEndianPutUint64, sliceOf(outputID, integer(wire.HeaderSize+size8), integer(wire.HeaderSize+size16)), hexInteger(word1))))
	e.end()
	e.end()
}

// emitFrameWriteStringSlab writes the string slab through wire.StringTable.WriteSlab.
func (e *emitter) emitFrameWriteStringSlab() {
	stringSection := &e.schema.Sections[e.stringSlot]
	slot := e.slotConstant(stringSection)
	e.begin(when(binaryExpression(stringCountID, token.GTR, integer(0))))
	e.add(set(offsetID, token.DEFINE, asUint64(indexed(sectionOffsetID, identifier(slot)))))
	e.add(ifStatement(
		set(errID, token.DEFINE, invoke(
			selector(encoderStringTable, "WriteSlab"),
			sliceOf(outputID, offsetID, binaryExpression(offsetID, token.ADD, invoke(selector(encoderStringTable, "SlabLength")))),
		)),
		errNotNil(), blockOf(giveBack(nilID, invoke(identifier(e.sharedSymbol("StringSlabError")), unary(token.AND, encoderStringTable), errID))), nil,
	))
	e.end()
}

// emitSharedStringSlabErrorHelper generates a helper that identifies the rejected string
// in a wire.InvalidUTF8Error.
func (e *emitter) emitSharedStringSlabErrorHelper() {
	e.directive(noInlineDirective)
	e.beginFunction(
		e.sharedSymbol("StringSlabError"), nil,
		signature(parameters(parameter(pointerTo(selector(wireID, "StringTable")), "table"), parameter(errorID, errID.Name)), parameters(parameter(errorID))),
	)
	e.add(giveBack(invoke(selector(identifier("table"), "DescribeError"), errID)))
	e.end()
}

// emitFrameInitialiseBlobWriter points a wire.BlobWriter at the reserved blob slab.
func (e *emitter) emitFrameInitialiseBlobWriter() {
	blobSection := &e.schema.Sections[e.blobSlot]
	slot := e.slotConstant(blobSection)
	e.add(local(token.VAR, "blobWriter", selector(wireID, "BlobWriter")))
	e.begin(when(binaryExpression(encoderBlobCount, token.GTR, integer(0))))
	e.add(set(blobSlabOffsetID, token.DEFINE, asUint64(indexed(sectionOffsetID, identifier(slot)))))
	blobLengthID := identifier("blobSlabLength")
	blobFlagsID := identifier("blobSlabFlags")
	e.add(multiSet(expressions(blobLengthID, blobFlagsID), token.DEFINE, invoke(wireCompactSlabLength, encoderBlobCount, encoderBlobBytes)))
	e.add(evaluate(invoke(
		selector(blobWriterID, "ResetWithFlags"),
		sliceOf(outputID, blobSlabOffsetID, binaryExpression(blobSlabOffsetID, token.ADD, blobLengthID)),
		encoderBlobCount, blobFlagsID,
	)))
	e.end()
}

// emitFrameCallWrite passes the output buffer and section offsets to the payload writer.
//
// Takes rootStringSlotCount (int) which counts slots for the root and its tables.
// Takes writeBlobs (bool) which selects a blob writer for this root.
// Takes fixed (bool) which calls the root record writer directly without pwkWrite.
func (e *emitter) emitFrameCallWrite(rootStringSlotCount int, writeBlobs, fixed bool) {
	if fixed {
		call := invoke(selector(encoderReceiverID, recordWriteMethodPrefix+e.root.Name), outputID, identifier("rootOffset"), rootID)
		if e.recordWriteCanFail(e.root) {
			e.add(ifStatement(set(errID, token.ASSIGN, call), errNotNil(), blockOf(giveBack(nilID, errID)), nil))
		} else {
			e.add(evaluate(call))
		}
		return
	}
	arguments := expressions(outputID, unary(token.AND, sectionOffsetID))
	if isDirectRoot(e.root) {
		arguments = append(arguments, rootID)
	}
	if rootStringSlotCount > 0 {
		arguments = append(arguments, rootStringReferencesID)
	}
	if writeBlobs {
		arguments = append(arguments, unary(token.AND, blobWriterID))
	} else if e.hasBlob {
		arguments = append(arguments, nilID)
	}
	write := invoke(selector(encoderReceiverID, "pwkWrite"), arguments...)
	e.add(ifStatement(set(errID, token.DEFINE, write), errNotNil(), blockOf(giveBack(nilID, errID)), nil))
	if writeBlobs {
		finish := invoke(selector(blobWriterID, "Finish"))
		e.add(ifStatement(set(errID, token.DEFINE, finish), errNotNil(), blockOf(giveBack(nilID, errID)), nil))
	}
}

// emitFrameCollectDescriptors appends wire.SectionDescriptor entries in ascending
// SectionID order.
func (e *emitter) emitFrameCollectDescriptors() {
	if e.schema.UsesValue {
		e.add(set(encoderBlobCount, token.ADD_ASSIGN, selector(selector(encoderReceiverID, symbolValueCounts), "Blobs")))
		e.add(set(encoderBlobBytes, token.ADD_ASSIGN, selector(selector(encoderReceiverID, symbolValueCounts), "BlobBytes")))
		e.add(returnIf(binaryExpression(encoderBlobBytes, token.GTR, wireMaxWireBytesV1), nilID, wireErrLimitExceeded))
	}
	stringSection, blobSection := e.scopedSlabSections()
	hasSlabs := stringSection != nil || blobSection != nil
	writtenID := identifier("written")
	if stringSection != nil {
		e.add(set(stringCountID, token.DEFINE, invoke(selector(encoderStringTable, "Len"))))
	}
	if hasSlabs {
		e.add(set(writtenID, token.DEFINE, integer(0)))
		e.add(local(token.VAR, errID.Name, errorID))
		e.emitFrameSlabDescriptors(stringSection, blobSection, writtenID)
	}
	e.emitFrameTableDescriptors(hasSlabs, writtenID)
}

// scopedSlabSections locates the string and blob slab sections reachable from the current
// root.
//
// Returns stringSection (*schema.ResolvedSection) which is the string slab or nil.
// Returns blobSection (*schema.ResolvedSection) which is the blob slab or nil.
func (e *emitter) scopedSlabSections() (stringSection, blobSection *schema.ResolvedSection) {
	for _, index := range e.scopedSections() {
		section := &e.schema.Sections[index]
		switch section.Kind {
		case wire.SectionKindStringSlab:
			stringSection = section
		case wire.SectionKindBlobSlab:
			blobSection = section
		}
	}
	return stringSection, blobSection
}

// emitFrameSlabDescriptors prepends descriptors for non-empty string and blob slabs.
//
// Takes stringSection (*schema.ResolvedSection) which is the string slab or nil.
// Takes blobSection (*schema.ResolvedSection) which is the blob slab or nil.
// Takes writtenID (*ast.Ident) which tracks the count of emitted slab descriptors.
func (e *emitter) emitFrameSlabDescriptors(stringSection, blobSection *schema.ResolvedSection, writtenID *ast.Ident) {
	if stringSection != nil {
		e.begin(when(binaryExpression(stringCountID, token.GTR, integer(0))))
		e.emitAppendSlabCall(writtenID, asUint64(stringCountID), invoke(selector(encoderStringTable, "SlabLength")),
			wireSectionIDStringSlab, e.slotConstant(stringSection), selector(wireID, "SectionKindStringSlab"),
			invoke(selector(encoderStringTable, "SlabFlags")))
		e.end()
	}
	if blobSection != nil {
		blobFlagsID := identifier("blobSlabFlags")
		e.begin(when(binaryExpression(encoderBlobCount, token.GTR, integer(0))))
		e.add(multiSet(expressions(byteLengthID, blobFlagsID), token.DEFINE, invoke(wireCompactSlabLength, encoderBlobCount, encoderBlobBytes)))
		e.emitAppendSlabCall(writtenID, encoderBlobCount, byteLengthID,
			selector(wireID, "SectionIDBlobSlab"), e.slotConstant(blobSection), selector(wireID, "SectionKindBlobSlab"),
			blobFlagsID)
		e.end()
	}
}

// emitAppendSlabCall emits one wire.AppendSlabDescriptor call and checks its error.
//
// Takes writtenID (*ast.Ident) which tracks the count of emitted slab descriptors.
// Takes count (ast.Expr) which supplies the slab entry count.
// Takes length (ast.Expr) which supplies the slab byte length.
// Takes sectionID (ast.Expr) which supplies the wire slab section ID.
// Takes slot (string) which names the schema slot constant.
// Takes kind (ast.Expr) which supplies the wire section kind constant.
// Takes flags (ast.Expr) which supplies the compact slab flags.
func (e *emitter) emitAppendSlabCall(writtenID *ast.Ident, count, length, sectionID ast.Expr, slot string, kind, flags ast.Expr) {
	e.add(multiSet(
		expressions(writtenID, errID), token.ASSIGN,
		invoke(
			selector(wireID, "AppendSlabDescriptor"),
			sliceOf(descriptorsID, nil, nil), sliceOf(descriptorSlotsID, nil, nil), writtenID,
			composite(
				selector(wireID, "SlabDescriptorSpec"),
				keyed(identifier("Count"), count),
				keyed(identifier(metaByteLength), length),
				keyed(identifier(sectionIDField), sectionID),
				keyed(identifier("Slot"), identifier(slot)),
				keyed(identifier(sectionKindField), kind),
				keyed(identifier(metaFlags), flags),
			),
		),
	))
	e.add(returnIf(errNotNil(), nilID, errID))
}

// emitFrameTableDescriptors collects per-slot counts and calls
// wire.BuildFrameDescriptors.
//
// Takes hasSlabs (bool) which reports whether slab descriptors occupy the prefix.
// Takes writtenID (*ast.Ident) which gives the number of slab descriptors written.
func (e *emitter) emitFrameTableDescriptors(hasSlabs bool, writtenID *ast.Ident) {
	countsID := identifier("counts")
	if e.schemaHasFixedVectors() {
		e.add(set(countsID, token.DEFINE, selector(encoderReceiverID, "vectorCounts")))
	} else {
		e.add(local(token.VAR, countsID.Name, arrayOf(identifier(e.symbolSlotCount()), uint64ID)))
	}
	for _, index := range e.scopedSections() {
		section := &e.schema.Sections[index]
		if section.Kind != wire.SectionKindRecordTable {
			continue
		}
		e.emitRecordTableDescriptorCount(countsID, section)
	}
	tableCountID := identifier("tableCount")
	var descriptorTail, slotTail ast.Expr
	if hasSlabs {
		descriptorTail = sliceOf(descriptorsID, writtenID, nil)
		slotTail = sliceOf(descriptorSlotsID, writtenID, nil)
	} else {
		descriptorTail = sliceOf(descriptorsID, nil, nil)
		slotTail = sliceOf(descriptorSlotsID, nil, nil)
	}
	e.add(multiSet(
		expressions(tableCountID, errID), token.DEFINE,
		invoke(
			selector(wireID, "BuildFrameDescriptors"),
			sliceOf(identifier(e.internalSymbol("SectionSpecs")), nil, nil),
			sliceOf(countsID, nil, nil), descriptorTail, slotTail,
		),
	))
	e.add(returnIf(errNotNil(), nilID, errID))
	totalCount := ast.Expr(tableCountID)
	if hasSlabs {
		totalCount = binaryExpression(writtenID, token.ADD, tableCountID)
	}
	totalSectionsID := identifier("totalSections")
	e.add(set(totalSectionsID, token.DEFINE, totalCount))
	e.add(returnIf(
		binaryExpression(
			binaryExpression(totalSectionsID, token.LSS, integer(0)),
			token.LOR,
			binaryExpression(totalSectionsID, token.GTR, lengthOf(descriptorsID)),
		),
		nilID, selector(wireID, "ErrInvalidDirectory"),
	))
	e.add(set(sectionCountID, token.ASSIGN, invoke(uint16ID, totalSectionsID)))
}

// emitRecordTableDescriptorCount populates countsID[slot] for one record table section.
//
// Takes countsID (*ast.Ident) which names the per-slot counts array.
// Takes section (*schema.ResolvedSection) which describes the record table section.
func (e *emitter) emitRecordTableDescriptorCount(countsID *ast.Ident, section *schema.ResolvedSection) {
	slot := e.slotConstant(section)
	if section.RecordIndex < 0 {
		if !e.schema.UsesValue {
			return
		}
		switch section.SectionID {
		case e.schema.ValueNodeSectionID:
			e.add(set(indexed(countsID, identifier(slot)), token.ASSIGN, selector(selector(encoderReceiverID, symbolValueCounts), symbolValueNodesField)))
		case e.schema.ValueMapSectionID:
			e.add(set(indexed(countsID, identifier(slot)), token.ASSIGN, selector(selector(encoderReceiverID, symbolValueCounts), symbolValueMapEntriesField)))
		}
		return
	}
	record := &e.schema.Records[section.RecordIndex]
	if isDirectRoot(record) {
		e.add(set(indexed(countsID, identifier(slot)), token.ASSIGN, integer(1)))
		return
	}
	e.add(set(indexed(countsID, identifier(slot)), token.ASSIGN, asUint64(lengthOf(e.rootRecordSource(record)))))
}

// fixedScalarRootFastPath reports whether compatible opens and verifications of the root
// can validate a default 48-byte header, 16-byte directory and single record inline.
//
// Returns bool which is true for single-epoch fixed roots with no bitmask or complex
// array checks that fit within default verification limits.
func (e *emitter) fixedScalarRootFastPath() bool {
	if !e.fixedRoot() || len(e.root.Epochs) != 1 || e.root.Epochs[0].BitmaskSize != 0 {
		return false
	}
	table, size := e.fixedFrameDescriptor()
	if size == 0 || size > wire.DefaultMaxBytes ||
		table.RecordStride == 0 || table.RecordStride > wire.DefaultMaxRecordStride ||
		table.ByteOffset != wire.HeaderSize+wire.SectionDescriptorSize {
		return false
	}
	for index := range e.root.Fields {
		if !e.fixedScalarRootFieldEligible(&e.root.Fields[index]) {
			return false
		}
	}
	return true
}

// fixedScalarRootFieldEligible reports whether a root field can be validated inline on
// the fixed-root fast path.
//
// Takes field (*schema.FieldDeclaration) which declares the field to inspect.
//
// Returns bool which is true when the field needs no complex inline validation.
func (e *emitter) fixedScalarRootFieldEligible(field *schema.FieldDeclaration) bool {
	if field.Deprecated {
		return true
	}
	switch field.Type.Kind {
	case schema.TypeScalar:
		return true
	case schema.TypeArray:
		return !e.inlineTypeNeedsCheck(&field.Type, field.RawIEEE754)
	case schema.TypeNamed:
		_, isEnum := e.isEnum(field.Type.Name)
		_, isStruct := e.isStruct(field.Type.Name)
		return isEnum || isStruct
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
		return false
	}
	return false
}

// fixedFramePrefixWords encodes six words for an unsalted fixed-root frame.
//
// Compatible mode skips the schema fingerprint in bytes 32..47.
//
// Returns size (uint64) which gives the exact frame length in bytes.
// Returns stride (uint32) which gives the root record stride in bytes.
// Returns words (fixedFramePrefix) which holds header bytes 0..31 and directory bytes
// 48..63.
// Returns ok (bool) which is false if the prefix cannot be encoded.
func (e *emitter) fixedFramePrefixWords() (size uint64, stride uint32, words fixedFramePrefix, ok bool) {
	table, totalSize := e.fixedFrameDescriptor()
	if totalSize == 0 || totalSize > wire.MaxWireBytesV1 || table.ByteOffset != wire.HeaderSize+wire.SectionDescriptorSize {
		return 0, 0, fixedFramePrefix{}, false
	}
	header := wire.Header{
		SchemaCompatibilityID: e.schema.CompatibilityID,
		TotalByteLength:       uint32(totalSize),
		PayloadCRC32C:         0,
		FormatVersion:         wire.FormatVersionV1,
		Flags:                 0,
		SectionCount:          1,
		RootSectionID:         table.ID,
		SchemaFingerprint:     [size16]byte{},
	}
	prefix := make([]byte, table.ByteOffset)
	if err := wire.WriteFrameDirectory(prefix, header, []wire.SectionDescriptor{table}); err != nil {
		e.fail("cannot encode the fixed root fast-path prefix")
		return 0, 0, fixedFramePrefix{}, false
	}
	words = fixedFramePrefix{
		magicVersionFlags: binary.LittleEndian.Uint64(prefix[0:size8]),
		lengthCountRoot:   binary.LittleEndian.Uint64(prefix[size8:size16]),
		compatibilityID:   binary.LittleEndian.Uint64(prefix[size16 : size16+size8]),
		checksumReserved:  binary.LittleEndian.Uint64(prefix[size16+size8 : wire.HeaderSize-size16]),
		directoryLow:      binary.LittleEndian.Uint64(prefix[wire.HeaderSize : wire.HeaderSize+size8]),
		directoryHigh:     binary.LittleEndian.Uint64(prefix[wire.HeaderSize+size8 : wire.HeaderSize+size16]),
	}
	return totalSize, table.RecordStride, words, true
}

// emitFixedScalarRootFastPath emits an inline prefix and record check that returns early
// on valid default-format frames and falls through to the full path on any mismatch.
//
// Takes returnStatement (ast.Stmt) which returns the opened view or nil error.
func (e *emitter) emitFixedScalarRootFastPath(returnStatement ast.Stmt) {
	size, stride, words, ok := e.fixedFramePrefixWords()
	if !ok {
		return
	}
	frameID := identifier("frame")
	e.begin(when(fixedScalarRootLimitsGuard(size, stride)))
	e.add(set(frameID, token.DEFINE, invoke(parenthesised(pointerTo(arrayOf(integer(size), byteID))), bufferID)))
	e.begin(when(fixedFramePrefixMatch(frameID, words)))
	recordStart := uint64(wire.HeaderSize + wire.SectionDescriptorSize)
	e.add(set(
		rawID, token.DEFINE,
		invoke(
			parenthesised(pointerTo(arrayOf(integer(stride), byteID))),
			sliceOf(frameID, integer(recordStart), integer(recordStart+uint64(stride))),
		),
	))
	if condition := e.fixedRootRecordValidExpression(); condition != nil {
		e.add(ifStatement(nil, condition, blockOf(returnStatement), nil))
	} else {
		e.add(set(blankID, token.ASSIGN, rawID))
		e.add(returnStatement)
	}
	e.end()
	e.end()
}

// fixedRootRecordValidExpression builds a boolean condition that holds when all padding
// bytes are zero and every compatible-mode field check passes on raw.
//
// Returns ast.Expr which checks raw or is nil when the record needs no checks.
func (e *emitter) fixedRootRecordValidExpression() ast.Expr {
	var valid ast.Expr
	addCheck := func(check ast.Expr) {
		if check == nil {
			return
		}
		if valid == nil {
			valid = check
			return
		}
		valid = binaryExpression(valid, token.LAND, check)
	}
	for _, pad := range e.root.Epochs[0].Pads {
		addCheck(allZeroConditionExpression(rawID, pad.Offset, pad.Length))
	}
	for index := range e.root.Fields {
		field := &e.root.Fields[index]
		if field.Deprecated {
			continue
		}
		addCheck(e.fixedRootFieldValidExpression(field))
	}
	return valid
}

// fixedRootFieldValidExpression builds the compatible-mode check for one live field of a
// fixed scalar root.
//
// Takes field (*schema.FieldDeclaration) which declares the field to check.
//
// Returns ast.Expr which is true when the encoded value is valid, or nil if no check is
// required.
func (e *emitter) fixedRootFieldValidExpression(field *schema.FieldDeclaration) ast.Expr {
	offset := field.Layout.Offset
	if field.Type.Kind == schema.TypeScalar {
		return fixedRootScalarValidExpression(field.Type.Scalar, offset, field.RawIEEE754)
	}
	if field.Type.Kind != schema.TypeNamed {
		return nil
	}
	if enumDeclaration, ok := e.isEnum(field.Type.Name); ok {
		if enumDeclaration.Open {
			return nil
		}
		readValue := readScalarConstantOffset(enumDeclaration.Underlying, rawID, offset)
		return invoke(selector(invoke(identifier(e.typeReference(enumDeclaration.Name)), readValue), symbolValid))
	}
	if structDeclaration, ok := e.isStruct(field.Type.Name); ok && e.structNeedsCheck(structDeclaration) {
		return binaryExpression(
			invoke(
				identifier(e.internalSymbol("VerifyStruct_"+structDeclaration.Name)),
				sliceOf(rawID, integer(offset), integer(offset+structDeclaration.Size)), falseID,
			),
			token.EQL, nilID,
		)
	}
	return nil
}

// fixedRootScalarValidExpression builds the compatible-mode check for one scalar field.
//
// Takes kind (schema.ScalarKind) which selects the scalar representation.
// Takes offset (uint32) which gives the field offset in raw.
// Takes rawIEEE (bool) which skips canonical float checks when set.
//
// Returns ast.Expr which tests validity or is nil when all bit patterns are valid.
func fixedRootScalarValidExpression(kind schema.ScalarKind, offset uint32, rawIEEE bool) ast.Expr {
	switch kind {
	case schema.ScalarBool:
		return binaryExpression(indexed(rawID, integer(offset)), token.LEQ, integer(1))
	case schema.ScalarF32:
		if !rawIEEE {
			return invoke(selector(wireID, "IsCanonicalF32Bits"), invoke(littleEndianUint32, sliceOf(rawID, integer(offset), integer(offset+size4))))
		}
	case schema.ScalarF64:
		if !rawIEEE {
			return invoke(selector(wireID, "IsCanonicalF64Bits"), invoke(littleEndianUint64, sliceOf(rawID, integer(offset), integer(offset+size8))))
		}
	case schema.ScalarNone, schema.ScalarU8, schema.ScalarI8, schema.ScalarU16, schema.ScalarI16,
		schema.ScalarU32, schema.ScalarI32, schema.ScalarU64, schema.ScalarI64:
	}
	return nil
}

// fixedScalarRootLimitsGuard builds the fast-path length and limits guard expression.
//
// Takes size (uint64) which gives the expected frame length in bytes.
// Takes stride (uint32) which gives the expected root record stride in bytes.
//
// Returns ast.Expr which tests buffer length and compatible limits.
func fixedScalarRootLimitsGuard(size uint64, stride uint32) ast.Expr {
	limitsCompatible := binaryExpression(
		binaryExpression(
			binaryExpression(
				binaryExpression(selector(limitsID, "Mode"), token.EQL, selector(wireID, "VerifyCompatible")),
				token.LAND, unary(token.NOT, selector(limitsID, "RequireChecksum")),
			),
			token.LAND, unary(token.NOT, selector(limitsID, "RequireFingerprint")),
		),
		token.LAND,
		binaryExpression(
			binaryExpression(
				binaryExpression(selector(limitsID, "MaxBytes"), token.GEQ, integer(size)),
				token.LAND, binaryExpression(selector(limitsID, "MaxSections"), token.GEQ, integer(1)),
			),
			token.LAND,
			binaryExpression(
				binaryExpression(selector(limitsID, "MaxRecordStride"), token.GEQ, integer(stride)),
				token.LAND, binaryExpression(selector(limitsID, "MaxRecordsTotal"), token.GEQ, integer(1)),
			),
		),
	)
	return binaryExpression(
		binaryExpression(lengthOf(bufferID), token.EQL, integer(size)),
		token.LAND,
		parenthesised(binaryExpression(binaryExpression(limitsID, token.EQL, nilID), token.LOR, parenthesised(limitsCompatible))),
	)
}

// fixedFramePrefixMatch compares the header and directory except for the fingerprint.
//
// Takes frameID (*ast.Ident) which names the fixed-size frame pointer.
// Takes words (fixedFramePrefix) which supplies the expected header and directory words.
//
// Returns ast.Expr which is true when header and directory match the default layout.
func fixedFramePrefixMatch(frameID *ast.Ident, words fixedFramePrefix) ast.Expr {
	return binaryExpression(
		binaryExpression(
			binaryExpression(
				binaryExpression(invoke(littleEndianUint64, sliceOf(frameID, integer(0), integer(size8))), token.EQL, hexInteger(words.magicVersionFlags)),
				token.LAND,
				binaryExpression(invoke(littleEndianUint64, sliceOf(frameID, integer(size8), integer(size16))), token.EQL, hexInteger(words.lengthCountRoot)),
			),
			token.LAND,
			binaryExpression(
				binaryExpression(invoke(littleEndianUint64, sliceOf(frameID, integer(size16), integer(size16+size8))), token.EQL, hexInteger(words.compatibilityID)),
				token.LAND,
				binaryExpression(invoke(littleEndianUint64, sliceOf(frameID, integer(size16+size8), integer(wire.HeaderSize-size16))), token.EQL, integer(words.checksumReserved)),
			),
		),
		token.LAND,
		binaryExpression(
			binaryExpression(invoke(littleEndianUint64, sliceOf(frameID, integer(wire.HeaderSize), integer(wire.HeaderSize+size8))), token.EQL, hexInteger(words.directoryLow)),
			token.LAND,
			binaryExpression(invoke(littleEndianUint64, sliceOf(frameID, integer(wire.HeaderSize+size8), integer(wire.HeaderSize+size16))), token.EQL, hexInteger(words.directoryHigh)),
		),
	)
}

// allZeroConditionExpression builds a condition that holds when every byte in a fixed
// range is zero.
//
// Takes source (ast.Expr) which selects the byte array or slice being checked.
// Takes offset (uint32) which gives the starting byte offset.
// Takes length (uint32) which counts the bytes to check.
//
// Returns ast.Expr which tests whether the range contains only zero bytes.
func allZeroConditionExpression(source ast.Expr, offset, length uint32) ast.Expr {
	const size3 uint32 = 3
	switch {
	case length == 0:
		return nil
	case length == size1:
		return binaryExpression(indexed(source, integer(offset)), token.EQL, integer(0))
	case length == size2:
		return binaryExpression(invoke(littleEndianUint16, sliceOf(source, integer(offset), integer(offset+size2))), token.EQL, integer(0))
	case length == size3:
		return binaryExpression(
			parenthesised(binaryExpression(
				invoke(littleEndianUint16, sliceOf(source, integer(offset), integer(offset+size2))),
				token.OR,
				invoke(littleEndianUint16, sliceOf(source, integer(offset+size1), integer(offset+size3))),
			)),
			token.EQL, integer(0),
		)
	case length == size4:
		return binaryExpression(invoke(littleEndianUint32, sliceOf(source, integer(offset), integer(offset+size4))), token.EQL, integer(0))
	case length < size8:
		return binaryExpression(
			parenthesised(binaryExpression(
				invoke(littleEndianUint32, sliceOf(source, integer(offset), integer(offset+size4))),
				token.OR,
				invoke(littleEndianUint32, sliceOf(source, integer(offset+length-size4), integer(offset+length))),
			)),
			token.EQL, integer(0),
		)
	case length == size8:
		return binaryExpression(invoke(littleEndianUint64, sliceOf(source, integer(offset), integer(offset+size8))), token.EQL, integer(0))
	case length <= size16:
		return binaryExpression(
			parenthesised(binaryExpression(
				invoke(littleEndianUint64, sliceOf(source, integer(offset), integer(offset+size8))),
				token.OR,
				invoke(littleEndianUint64, sliceOf(source, integer(offset+length-size8), integer(offset+length))),
			)),
			token.EQL, integer(0),
		)
	default:
		return invoke(selector(wireID, "AllZero"), sliceOf(source, integer(offset), integer(offset+length)))
	}
}

// isDirectRoot reports whether record is the root and not part of a cyclic component.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
//
// Returns bool which reports whether the root can bypass the record queue.
func isDirectRoot(record *schema.RecordDeclaration) bool {
	return record.IsRoot && !record.InCyclicSCC
}
