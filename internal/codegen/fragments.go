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
)

const (
	// unionPaddingEnd indexes the last reserved byte before the union payload.
	unionPaddingEnd = 3

	// bitmapShift converts a bit index to a word index.
	bitmapShift = 6

	// bitmapWordBits counts the bits in a verification word.
	bitmapWordBits = 1 << bitmapShift

	// bitmapMask selects the bit within a verification word.
	bitmapMask = bitmapWordBits - 1

	// decimalRadix formats decimal numbers.
	decimalRadix = 10

	// headerFlagsOffset locates the low byte of the frame flags.
	//
	// The header offsets repeat unexported constants of wire/header.go, and
	// TestHeaderOffsetsMatchWire fails when the two disagree.
	headerFlagsOffset = 6

	// headerRootOffset locates the root section identifier in the header.
	headerRootOffset = 14

	// headerChecksumOffset locates the frame checksum in the full header.
	headerChecksumOffset = 24

	// headerChecksumEnd marks the first byte after the frame checksum.
	headerChecksumEnd = 28

	// smallStringCount bounds the small string bitmap in bits.
	smallStringCount = 1024

	// closeObjectRune ends a JSON object.
	closeObjectRune = "'}'"

	// noInlineDirective keeps a generated helper out of its callers.
	noInlineDirective = "//go:noinline"

	// symbolClone identifies slices.Clone and the suffix of frame-copying openers.
	symbolClone = "Clone"

	// symbolDecode names the method that converts a view into an owned Go value.
	symbolDecode = "Decode"

	// symbolRootSectionID names the header field that identifies the root section.
	symbolRootSectionID = "RootSectionID"

	// symbolSchemaCompatibilityID names the compatibility ID in a header or schema identity.
	symbolSchemaCompatibilityID = "SchemaCompatibilityID"

	// symbolSchemaFingerprint names the fingerprint in a header or schema identity.
	symbolSchemaFingerprint = "SchemaFingerprint"

	// symbolStringBytes names the accessor that borrows string bytes from the frame.
	symbolStringBytes = "StringBytes"

	// symbolValid names the method that checks membership in a declared set.
	symbolValid = "Valid"

	// symbolPresent names wire.SectionMeta.Present in generated code.
	symbolPresent = "Present"

	// sectionIDField names the ID field shared by wire.SectionDescriptor and
	// wire.SectionSpec.
	sectionIDField = "ID"

	// sectionKindField names the Kind field shared by wire.SectionDescriptor and
	// wire.SectionSpec.
	sectionKindField = "Kind"

	// metaOffset names wire.SectionMeta.Offset in generated code.
	metaOffset = "Offset"

	// metaByteLength names the ByteLength field of wire.SectionMeta and
	// wire.SlabDescriptorSpec in generated code.
	metaByteLength = "ByteLength"

	// metaCount names wire.SectionMeta.Count in generated code.
	metaCount = "Count"

	// metaStride names wire.SectionMeta.Stride in generated code.
	metaStride = "Stride"

	// metaFlags names wire.SectionMeta.Flags in generated code.
	metaFlags = "Flags"

	// symbolRootOffset names the byte offset of the root record.
	symbolRootOffset = "rootOffset"

	// symbolRootMetadata names the root section's verified metadata.
	symbolRootMetadata = "rootMetadata"

	// symbolShortHeader names the ShortHeader option field.
	symbolShortHeader = "ShortHeader"

	// symbolCompactRoot names the CompactRoot option field.
	symbolCompactRoot = "CompactRoot"

	// symbolChecksum names the Checksum option field.
	symbolChecksum = "Checksum"

	// symbolSaltedHeaderIDs names the helper that hashes a salt with the schema.
	symbolSaltedHeaderIDs = "SaltedHeaderIDs"

	// symbolFingerprintSalt names the FingerprintSalt option field.
	symbolFingerprintSalt = "FingerprintSalt"

	// symbolActiveLimits names the normalised limits used for verification.
	symbolActiveLimits = "activeLimits"

	// symbolFallbackLimits names the storage for a normalised copy of the caller's limits.
	symbolFallbackLimits = "fallbackLimits"

	// symbolWithIdentity ends the names of functions that take a schema identity.
	symbolWithIdentity = "WithIdentity"

	// symbolBlobBytes names the blob slab byte accessor method.
	symbolBlobBytes = "BlobBytes"

	// symbolBlobOffsets names the blob offset table field.
	symbolBlobOffsets = "blobOffsets"

	// symbolBlobData names the blob payload slice field.
	symbolBlobData = "blobData"

	// symbolStringOffsets names the string offset table field.
	symbolStringOffsets = "stringOffsets"

	// symbolStringData names the string payload slice field.
	symbolStringData = "stringData"

	// symbolStringArena names the string arena field on decode contexts.
	symbolStringArena = "stringArena"

	// symbolBlobs names the blob arena field on reusable decoders.
	symbolBlobs = "blobs"

	// symbolDecoderSuffix ends reusable decoder type names.
	symbolDecoderSuffix = "Decoder"

	// symbolCopyBuiltin names the built-in copy function.
	symbolCopyBuiltin = "copy"

	// symbolVisitParam names the DAG walker callback parameter.
	symbolVisitParam = "visit"

	// symbolNewPrefix starts constructor function names.
	symbolNewPrefix = "New"

	// symbolDoc names the shared document field on non-fixed views in a multi-root schema.
	symbolDoc = "doc"

	// symbolChargeString names the decode context method that charges a detached string copy
	// against the slab-sized budget.
	symbolChargeString = "pwkChargeString"

	// symbolDetachString names the cold path of symbolChargeString.
	symbolDetachString = "pwkDetachString"

	// symbolDetachedStringBytes names the decode context field counting bytes copied for
	// detached strings.
	symbolDetachedStringBytes = "stringBytes"

	// symbolPeriwinkleDecodeString names the internal string decoder.
	symbolPeriwinkleDecodeString = "pwkDecodeString"

	// symbolPeriwinkleDecode names the union decoder that shares a decode context.
	symbolPeriwinkleDecode = "pwkDecode"

	// uint16Mask extracts the low 16-bit offset from a packed 32-bit offset pair.
	uint16Mask = 0xffff

	// symbolReset names the generated Reset method.
	symbolReset = "Reset"

	// expectedPrefix starts the names of the expected schema identity values.
	expectedPrefix = "Expected"

	// openPrefix starts the names of the generated Open entry points.
	openPrefix = "Open"

	// directorySuffix ends the names of the checked directory and its opener.
	directorySuffix = "Directory"

	// encoderSuffix ends the name of a generated encoder type.
	encoderSuffix = "Encoder"

	// queuePrefix starts the encoder field that queues the records of one type.
	queuePrefix = "queue_"

	// stringReferencesPrefix starts the encoder field that holds the string references of
	// one record type.
	stringReferencesPrefix = "stringReferences_"

	// treeReferencePrefix starts the encoder map from a tree node to its index.
	treeReferencePrefix = "treeNodeIndex_"

	// treeMapsPrefix starts the encoder set of the maps whose values are nodes of one tree,
	// keyed by wire.MapIdentity.
	treeMapsPrefix = "treeMaps_"

	// treeOwnedReferencePrefix starts the name of each encoder slice of owned tree
	// references in walk order.
	treeOwnedReferencePrefix = "treeOwnedReferences_"

	// recordPlanMethodPrefix starts the name of a per-record plan method.
	recordPlanMethodPrefix = "pwkPlanRecord_"

	// vectorPlanMethodPrefix starts the name of a per-vector plan method.
	vectorPlanMethodPrefix = "pwkPlanVector_"

	// unionItemName names the current []Union element during planning.
	unionItemName = "unionItem"

	// recordWriteMethodPrefix starts the name of a per-record write method.
	recordWriteMethodPrefix = "pwkWriteRecord_"

	// encodeUnionPrefix starts the name of a union payload writer.
	encodeUnionPrefix = "pwkEncodeUnion_"

	// mapEntryTreeIndex names the queued map entry field that keeps a @tree value's
	// breadth-first index.
	mapEntryTreeIndex = "treeIndex"

	// checkEncodedSymbol names the helper that applies wire.WithEncodeLimits to the encoded
	// frame.
	checkEncodedSymbol = "CheckEncoded"

	// inTreeInfix joins a union helper name to the @tree anchor whose records use it.
	inTreeInfix = "_InTree_"

	// vectorBlobsPrefix starts the encoder field that queues blob vectors.
	vectorBlobsPrefix = "vectorBlobs_"

	// vectorUnionsPrefix starts the encoder field that queues union vectors.
	vectorUnionsPrefix = "vectorUnions_"

	// dagRootsPrefix starts the encoder field that lists DAG traversal roots.
	dagRootsPrefix = "dagRoots_"

	// dagPointersPrefix starts the encoder field that lists interned DAG pointers.
	dagPointersPrefix = "dagPointers_"

	// dagPostPrefix starts the encoder field that holds a DAG post order.
	dagPostPrefix = "dagPostorder_"

	// dagIDPrefix starts the encoder map from a DAG pointer to its vertex ID.
	dagIDPrefix = "dagVertexID_"

	// dagGraphPrefix starts the encoder field that holds a DAG traversal graph.
	dagGraphPrefix = "dagGraph_"

	// dagReferencePrefix prefixes maps from DAG pointers to record indices.
	dagReferencePrefix = "dagReference_"
)

var (
	// wireVerifyLimits selects VerifyLimits in generated code.
	wireVerifyLimits = selector(wireID, "VerifyLimits")

	// wireVerifyDiagnostic selects VerifyDiagnostic in generated code.
	wireVerifyDiagnostic = selector(wireID, "VerifyDiagnostic")

	// wireOpenHeaderInto selects the header reader that skips checksum verification.
	wireOpenHeaderInto = selector(wireID, "OpenHeaderInto")

	// wireResolveVerifyLimits selects the helper that applies verification defaults.
	wireResolveVerifyLimits = selector(wireID, "ResolveVerifyLimits")

	// wireShortHeaderSize selects the size of a header without a fingerprint.
	wireShortHeaderSize = selector(wireID, "ShortHeaderSize")

	// wireFlagShortHeader selects the flag for a header without a fingerprint.
	wireFlagShortHeader = selector(wireID, "FlagShortHeader")

	// wireSectionFlagOffsets16 selects the flag for slabs with 16-bit offsets.
	wireSectionFlagOffsets16 = selector(wireID, "SectionFlagOffsets16")

	// wireWriteFrameHeaderUnchecked selects the writer for a prevalidated header.
	wireWriteFrameHeaderUnchecked = selector(wireID, "WriteFrameHeaderUnchecked")

	// wireLayoutFrameWithFlags selects the layout helper that accounts for header flags.
	wireLayoutFrameWithFlags = selector(wireID, "LayoutFrameWithFlags")

	// wireCompactSlabLength selects the helper that computes slab size and offset width.
	wireCompactSlabLength = selector(wireID, "CompactSlabLength")

	// wireErrUnsupportedFlags selects the error for unsupported flag combinations.
	wireErrUnsupportedFlags = selector(wireID, "ErrUnsupportedFlags")

	// wireHeader selects Header in generated code.
	wireHeader = selector(wireID, "Header")

	// wireErrInvalidDirectory selects ErrInvalidDirectory in generated code.
	wireErrInvalidDirectory = selector(wireID, "ErrInvalidDirectory")

	// wireEncodeOptions selects EncodeOptions in generated code.
	wireEncodeOptions = selector(wireID, "EncodeOptions")

	// contextArenas selects the flag for decoding into reusable arenas.
	contextArenas = selector(decodeContextID, "arenas")

	// contextStringArena selects the decoder's shared string data.
	contextStringArena = selector(decodeContextID, "stringArena")

	// contextBlobArena selects the decoder's shared blob data.
	contextBlobArena = selector(decodeContextID, "blobArena")

	// viewRaw selects raw in generated code.
	viewRaw = selector(viewReceiverID, "raw")

	// viewTag selects tag in generated code.
	viewTag = selector(viewReceiverID, "tag")

	// viewPayload selects payload in generated code.
	viewPayload = selector(viewReceiverID, "payload")

	// viewDocument selects document in generated code.
	viewDocument = selector(viewReceiverID, "document")

	// wireBytesToStringPinned selects BytesToStringPinned in generated code.
	wireBytesToStringPinned = selector(wireID, "BytesToStringPinned")

	// viewSections selects sections in generated code.
	viewSections = selector(viewReceiverID, "sections")

	// littleEndianUint64 selects Uint64 in generated code.
	littleEndianUint64 = selector(littleEndian, "Uint64")

	// littleEndianUint32 selects Uint32 in generated code.
	littleEndianUint32 = selector(littleEndian, "Uint32")

	// littleEndianUint16 selects the reader for a little-endian 16-bit word.
	littleEndianUint16 = selector(littleEndian, "Uint16")

	// wireSectionDescriptor selects SectionDescriptor in generated code.
	wireSectionDescriptor = selector(wireID, "SectionDescriptor")

	// limitsMode selects Mode in generated code.
	limitsMode = selector(limitsID, "Mode")

	// limitsRequireFingerprint selects RequireFingerprint in generated code.
	limitsRequireFingerprint = selector(limitsID, "RequireFingerprint")

	// wireVerifyStrictCanonical selects VerifyStrictCanonical in generated code.
	wireVerifyStrictCanonical = selector(wireID, "VerifyStrictCanonical")

	// wireErrSchemaMismatch selects ErrSchemaMismatch in generated code.
	wireErrSchemaMismatch = selector(wireID, "ErrSchemaMismatch")

	// viewSection selects section in generated code.
	viewSection = selector(viewReceiverID, "section")

	// littleEndianPutUint32 selects PutUint32 in generated code.
	littleEndianPutUint32 = selector(littleEndian, "PutUint32")

	// littleEndianPutUint64 selects the writer for a little-endian 64-bit word.
	littleEndianPutUint64 = selector(littleEndian, "PutUint64")

	// encoderStringTable selects the encoder's wire.StringTable in generated code.
	encoderStringTable = selector(encoderReceiverID, "stringTable")

	// encoderBlobCount selects blobCount in generated code.
	encoderBlobCount = selector(encoderReceiverID, "blobCount")

	// encoderBlobBytes selects blobBytes in generated code.
	encoderBlobBytes = selector(encoderReceiverID, "blobBytes")

	// encoderInUse selects the flag that stays set until the encoder resets.
	encoderInUse = selector(encoderReceiverID, "inUse")

	// encoderMapKeys selects mapKeys in generated code.
	encoderMapKeys = selector(encoderReceiverID, "mapKeys")

	// wireErrInvalidValue selects ErrInvalidValue in generated code.
	wireErrInvalidValue = selector(wireID, "ErrInvalidValue")

	// wireHeaderSize selects HeaderSize in generated code.
	wireHeaderSize = selector(wireID, "HeaderSize")

	// wireSectionDescriptorSize selects SectionDescriptorSize in generated code.
	wireSectionDescriptorSize = selector(wireID, "SectionDescriptorSize")

	// wireMaxWireBytesV1 selects MaxWireBytesV1 in generated code.
	wireMaxWireBytesV1 = selector(wireID, "MaxWireBytesV1")

	// wireErrLimitExceeded selects ErrLimitExceeded in generated code.
	wireErrLimitExceeded = selector(wireID, "ErrLimitExceeded")

	// wireSectionIDStringSlab selects SectionIDStringSlab in generated code.
	wireSectionIDStringSlab = selector(wireID, "SectionIDStringSlab")

	// viewDecode selects pwkDecode in generated code.
	viewDecode = selector(viewReceiverID, "pwkDecode")

	// wirePhaseRecords selects PhaseRecords in generated code.
	wirePhaseRecords = selector(wireID, "PhaseRecords")

	// wireErrNonCanonical selects ErrNonCanonical in generated code.
	wireErrNonCanonical = selector(wireID, "ErrNonCanonical")

	// wireErrBoundsViolation selects ErrBoundsViolation in generated code.
	wireErrBoundsViolation = selector(wireID, "ErrBoundsViolation")

	// wireErrUnsorted selects ErrUnsorted in generated code.
	wireErrUnsorted = selector(wireID, "ErrUnsorted")

	// wireDefaultMaxJSONBytes selects DefaultMaxJSONBytes in generated code.
	wireDefaultMaxJSONBytes = selector(wireID, "DefaultMaxJSONBytes")

	// limitsMaxDepth selects MaxDepth in generated code.
	limitsMaxDepth = selector(limitsID, "MaxDepth")

	// wirePhaseHeader selects PhaseHeader in generated code.
	wirePhaseHeader = selector(wireID, "PhaseHeader")

	// wireErrCycleOrDAGBomb selects ErrCycleOrDAGBomb in generated code.
	wireErrCycleOrDAGBomb = selector(wireID, "ErrCycleOrDAGBomb")

	// encoderInternStringID selects StringTable.Intern to apply the UTF-8 policy.
	encoderInternStringID = selector(encoderStringTable, "Intern")

	// encoderInternKeyStringID selects StringTable.InternKey to reject invalid UTF-8 in map
	// and @sorted_by keys.
	encoderInternKeyStringID = selector(encoderStringTable, "InternKey")

	// wirePhaseDirectory selects PhaseDirectory in generated code.
	wirePhaseDirectory = selector(wireID, "PhaseDirectory")
)

// parameterBuffer declares buffer in a generated signature.
//
// Returns *ast.Field which declares the buffer parameter.
func parameterBuffer() *ast.Field { return parameter(byteSliceType(), bufferID.Name) }

// parameterLimits declares a pointer to wire.VerifyLimits in the generated signature.
//
// Returns *ast.Field which declares the limits parameter.
func parameterLimits() *ast.Field { return parameter(pointerTo(wireVerifyLimits), "limits") }

// parameterSalt declares salt in a generated signature.
//
// Returns *ast.Field which declares the salt parameter.
func parameterSalt() *ast.Field { return parameter(variadic(byteSliceType()), "salt") }

// parameterDestination declares destination in a generated signature.
//
// Returns *ast.Field which declares the destination parameter.
func parameterDestination() *ast.Field { return parameter(byteSliceType(), destinationID.Name) }

// parameterHeader declares header in a generated signature.
//
// Returns *ast.Field which declares the header parameter.
func parameterHeader() *ast.Field { return parameter(pointerTo(wireHeader), "header") }

// parameterLimitsPointer declares limits in a generated signature.
//
// Returns *ast.Field which declares the limits parameter.
func parameterLimitsPointer() *ast.Field { return parameter(pointerTo(wireVerifyLimits), "limits") }

// exactSchemaRequired tests whether the limits demand the exact schema fingerprint.
//
// Any mode other than VerifyCompatible demands it, as does RequireFingerprint.
//
// Returns ast.Expr which is true when a compatibility ID match alone is not enough.
func exactSchemaRequired() ast.Expr {
	return binaryExpression(binaryExpression(limitsMode, token.NEQ, selector(wireID, "VerifyCompatible")), token.LOR, limitsRequireFingerprint)
}

// parameterIndex declares index in a generated signature.
//
// Returns *ast.Field which declares the index parameter.
func parameterIndex() *ast.Field { return parameter(uint32ID, indexID.Name) }

// parameterReference declares reference in a generated signature.
//
// Returns *ast.Field which declares the reference parameter.
func parameterReference() *ast.Field { return parameter(uint32ID, "reference") }

// parameterIntIndex declares index in a generated signature.
//
// Returns *ast.Field which declares the index parameter.
func parameterIntIndex() *ast.Field { return parameter(intID, indexID.Name) }

// parameterDiagnostic declares diagnostic in a generated signature.
//
// Returns *ast.Field which declares the diagnostic parameter.
func parameterDiagnostic() *ast.Field {
	return parameter(pointerTo(wireVerifyDiagnostic), "diagnostic")
}

// parameterMaxBytes declares maxBytes in a generated signature.
//
// Returns *ast.Field which declares the maxBytes parameter.
func parameterMaxBytes() *ast.Field { return parameter(intID, "maxBytes") }

// when starts an if statement with an empty body.
//
// Takes test (ast.Expr) which controls entry into the block.
//
// Returns *ast.IfStmt which provides a block for the conditional body.
func when(test ast.Expr) *ast.IfStmt { return ifStatement(nil, test, blockOf(), nil) }

// returnIf builds a conditional return.
//
// Takes test (ast.Expr) which controls entry into the block.
// Takes results (...ast.Expr) which lists the expressions to return.
//
// Returns *ast.IfStmt which returns the results when the test is true.
func returnIf(test ast.Expr, results ...ast.Expr) *ast.IfStmt {
	return ifStatement(nil, test, blockOf(giveBack(results...)), nil)
}

// verificationFailure builds a wire.FailVerify diagnostic call with the failing location.
//
// Takes phase (ast.Expr) which identifies the verification stage.
// Takes section (ast.Expr) which describes the wire section.
// Takes offset (ast.Expr) which supplies the byte offset expression.
// Takes index (ast.Expr) which selects an element.
// Takes message (ast.Expr) which supplies the diagnostic text.
// Takes reason (ast.Expr) which supplies the underlying error.
//
// Returns ast.Expr which calls wire.FailVerify.
func verificationFailure(phase, section, offset, index, message, reason ast.Expr) ast.Expr {
	return invoke(selector(wireID, "FailVerify"), diagnosticID, phase, section, offset, index, message, reason)
}

// verifySiteExpression builds a wire.VerifySite literal for one record field check.
//
// Takes sectionID (string) which names the containing section ID constant.
// Takes offset (uint32) which gives the field offset within the record.
//
// Returns ast.Expr which constructs a wire.VerifySite value.
func verifySiteExpression(sectionID string, offset uint32) ast.Expr {
	return composite(
		selector(wireID, "VerifySite"),
		keyed(identifier("Diagnostic"), diagnosticID),
		keyed(identifier("ByteOffset"), binaryExpression(recordOffsetID, token.ADD, integer(offset))),
		keyed(identifier("RecordIndex"), recordIndexID),
		keyed(identifier("SectionID"), identifier(sectionID)),
	)
}
