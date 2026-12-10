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

var (
	// valueFieldName names the payload field.
	valueFieldName = identifier("Value")

	// leftID names the first value in a generated sort comparator.
	leftID = identifier("left")

	// rightID names the second value in a generated sort comparator.
	rightID = identifier("right")

	// armID names the selected union arm.
	armID = identifier("arm")

	// blobMetadataID names the blob section metadata.
	blobMetadataID = identifier("blobMetadata")

	// blobOffsetID names the offset into the blob section.
	blobOffsetID = identifier("blobOffset")

	// currentOffsetID names the byte offset being read.
	currentOffsetID = identifier("currentOffset")

	// decoderID names the decoder that owns the reusable storage.
	decoderID = identifier("decoder")

	// decodeContextID names the state shared across a decode.
	decodeContextID = identifier("decodeContext")

	// descriptorSlotsID names the slot for each emitted descriptor.
	descriptorSlotsID = identifier("descriptorSlots")

	// encoderID names the encoder instance.
	encoderID = identifier("encoder")

	// endID names the end of a byte or index range.
	endID = identifier("end")

	// externalCountID names the number of incoming references from outside a tree.
	externalCountID = identifier("externalCount")

	// grownID names the replacement destination buffer.
	grownID = identifier("grown")

	// initialCapacityID names the initial buffer capacity.
	initialCapacityID = identifier("initialCapacity")

	// maxJSONBytesID names the limit on bytes appended by JSON inspection.
	maxJSONBytesID = identifier("maxJSONBytes")

	// needID names the number of bytes required for a frame.
	needID = identifier("need")

	// nextID names the value that the next step returns.
	nextID = identifier("next")

	// endOffsetID names the end of the offset table.
	endOffsetID = identifier("endOffset")

	// previousOffsetID names the end offset of the previous slab entry.
	previousOffsetID = identifier("previousOffset")

	// revisionReceiverID names the receiver of the generated revision methods.
	revisionReceiverID = identifier("r")

	// dagRootID names one queued DAG traversal root in the encoder.
	dagRootID = identifier("dagRoot")

	// recordEpoch0ID names the bytes of the first epoch of a record.
	recordEpoch0ID = identifier("recordEpoch0")

	// rootStringReferencesID names the string identifiers in the root record.
	rootStringReferencesID = identifier("rootStringReferences")

	// stringSlabOffsetID names the offset of the string slab in the frame.
	stringSlabOffsetID = identifier("stringSlabOffset")

	// sliceIndexID names the current slice index.
	sliceIndexID = identifier("sliceIndex")

	// sliceID names the elements of a slice field.
	sliceID = identifier("slice")

	// slotBytesID names the bytes containing a union tag and payload.
	slotBytesID = identifier("slotBytes")

	// stackBitsID names the stack storage for a small bitset.
	stackBitsID = identifier("stackBits")

	// stringEntryCountID names the number of entries in the string slab.
	stringEntryCountID = identifier("stringEntryCount")

	// stringCountID names the number of strings a record refers to.
	stringCountID = identifier("stringCount")

	// stringOffsetID names the offset of one string in the string slab.
	stringOffsetID = identifier("stringOffset")

	// stringSlotsID names the fixed-size view of one record's string identifiers.
	stringSlotsID = identifier("stringSlots")

	// stringReferencesID names the string identifiers in encoding order.
	stringReferencesID = identifier("stringReferences")

	// targetSectionIdentifierID names the directory ID of the referenced section.
	targetSectionIdentifierID = identifier("targetSectionID")

	// yieldID names the callback supplied to an iterator.
	yieldID = identifier("yield")

	// blankID names the blank identifier.
	blankID = identifier("_")

	// identityID names the precomputed schema identity.
	identityID = identifier("identity")

	// compatibilityIDParameter names the compatibility ID a partial opener expects.
	compatibilityIDParameter = identifier("compatibilityID")

	// fingerprintParameter names the schema fingerprint a partial opener expects.
	fingerprintParameter = identifier("fingerprint")

	// activeSaltID names the salt selected for schema hashes.
	activeSaltID = identifier("activeSalt")

	// appendID names the built-in append function.
	appendID = identifier("append")

	// blobItemID names one queued blob in a blob vector write loop.
	blobItemID = identifier("blob")

	// rawBytesID names the borrowed bytes of a string before conversion.
	rawBytesID = identifier("rawBytes")

	// blobSlabOffsetID names the offset of the blob slab in the frame.
	blobSlabOffsetID = identifier("blobSlabOffset")

	// binaryID names the encoding/binary package.
	binaryID = identifier("binary")

	// byteLengthID names the declared section length in bytes.
	byteLengthID = identifier("byteLength")

	// blobWriterID names the blob offset and data writer.
	blobWriterID = identifier("blobWriter")

	// blobSectionMetadataID names the blob section metadata.
	blobSectionMetadataID = identifier("blobSectionMetadata")

	// boolID names the bool type.
	boolID = identifier("bool")

	// bufferID names the wire frame.
	bufferID = identifier("buffer")

	// byteID names the byte type.
	byteID = identifier("byte")

	// decodeContextReceiverID names the receiver of the decode context methods.
	decodeContextReceiverID = identifier("c")

	// childID names the view of a child record.
	childID = identifier("child")

	// clearID names the built-in clear function.
	clearID = identifier("clear")

	// countID names the number of elements in a collection.
	countID = identifier("count")

	// currentID names the value being visited.
	currentID = identifier("current")

	// cursorID names the write position in the output.
	cursorID = identifier("cursor")

	// dataID names the bytes of a slab.
	dataID = identifier("data")

	// depthID names the current nesting depth.
	depthID = identifier("depth")

	// descriptorsID names the section descriptors in directory order.
	descriptorsID = identifier("descriptors")

	// diagnosticID names the optional verification diagnostic.
	diagnosticID = identifier("diagnostic")

	// documentID names the verified document.
	documentID = identifier("document")

	// destinationID names the destination buffer.
	destinationID = identifier("destination")

	// destinationVectorID names the output bytes of a fixed vector.
	destinationVectorID = identifier("destinationVector")

	// encoderReceiverID names the receiver of the generated encoder methods.
	encoderReceiverID = identifier("e")

	// elementOffsetID names the byte offset of one vector element.
	elementOffsetID = identifier("elementOffset")

	// elementIndexID names the current element index.
	elementIndexID = identifier("elementIndex")

	// elementID names one element of a collection.
	elementID = identifier("element")

	// entryID names one map entry.
	entryID = identifier("entry")

	// errID names the error result.
	errID = identifier("err")

	// errorID names the error type.
	errorID = identifier("error")

	// existsID names whether a map lookup found its key.
	existsID = identifier("exists")

	// falseID names the constant false.
	falseID = identifier("false")

	// flagsID names the flags in the encoded frame header.
	flagsID = identifier("flags")

	// headerID names the decoded frame header.
	headerID = identifier("header")

	// highID names the upper bound of a binary search.
	highID = identifier("high")

	// postorderIndexID names the position in the encoder's DAG postorder.
	postorderIndexID = identifier("postorderIndex")

	// identifierID names the identifier of a DAG vertex.
	identifierID = identifier("id")

	// indexID names the current position in a collection.
	indexID = identifier("index")

	// intID names the int type.
	intID = identifier("int")

	// itemID names one queued item.
	itemID = identifier("item")

	// elementPositionID names the position of an element inside one slice.
	elementPositionID = identifier("elementPosition")

	// decodedKeyID names a map key after decoding.
	decodedKeyID = identifier("decodedKey")

	// keyID names a map or sort key.
	keyID = identifier("key")

	// kindID names the kind of a DAG root entry.
	kindID = identifier("kind")

	// lengthID names the built-in len function.
	lengthID = identifier("len")

	// limitsID names the verification policy and resource limits.
	limitsID = identifier("limits")

	// lowID names the lower bound of a binary search.
	lowID = identifier("low")

	// targetMapID names the map that a decode fills.
	targetMapID = identifier("targetMap")

	// makeID names the built-in make function.
	makeID = identifier("make")

	// maxBytesID names the most bytes that JSON inspection may append.
	maxBytesID = identifier("maxBytes")

	// maxDepthID names the maximum permitted nesting depth.
	maxDepthID = identifier("maxDepth")

	// maxSliceLengthID names the maximum permitted slice or map element count.
	maxSliceLengthID = identifier("maxSliceLength")

	// maxTotalID names the largest output length that JSON inspection allows.
	maxTotalID = identifier("maxTotal")

	// metadataID names the metadata of one section.
	metadataID = identifier("metadata")

	// middleID names the midpoint of a search interval.
	middleID = identifier("middle")

	// elementCountID names the number of elements written for a collection field.
	elementCountID = identifier("elementCount")

	// newID names the built-in new function.
	newID = identifier("new")

	// nilID names the constant nil.
	nilID = identifier("nil")

	// offsetID names a byte offset in the frame.
	offsetID = identifier("offset")

	// okID names whether a lookup or check succeeded.
	okID = identifier("ok")

	// openErrID names the error returned when opening a frame.
	openErrID = identifier("openErr")

	// optionsID names the encode or verify options.
	optionsID = identifier("options")

	// outputID names the value that a decode fills.
	outputID = identifier("output")

	// ownedCursorID names the next unclaimed entry in each owned section.
	ownedCursorID = identifier("ownedCursor")

	// pointerID names a pointer to a queued node.
	pointerID = identifier("pointer")

	// pairID names one key and value pair.
	pairID = identifier("pair")

	// payloadID names the payload of a union slot.
	payloadID = identifier("payload")

	// rawID names the record or payload bytes held by a view.
	rawID = identifier("raw")

	// rawReferenceID names the string identifier assigned before sorting.
	rawReferenceID = identifier("rawReference")

	// recordID names the bytes of one record.
	recordID = identifier("record")

	// recordIndexID names the index of the current record.
	recordIndexID = identifier("recordIndex")

	// recordOffsetID names the record offset in the frame.
	recordOffsetID = identifier("recordOffset")

	// referenceID names a one-based slab or record reference.
	referenceID = identifier("reference")

	// revisionID names the selected schema revision.
	revisionID = identifier("revision")

	// rootID names the root record.
	rootID = identifier("root")

	// sectionViewReceiverID names the receiver of the generated section view methods.
	sectionViewReceiverID = identifier("s")

	// sliceCountID names the number of elements in a slice field.
	sliceCountID = identifier("sliceCount")

	// sliceStartID names the first element of a slice field.
	sliceStartID = identifier("sliceStart")

	// saltID names the optional suffix for schema hashes.
	saltID = identifier("salt")

	// sectionIdentifier names the view of one section.
	sectionIdentifier = identifier("section")

	// sectionCountID names the directory entry count.
	sectionCountID = identifier("sectionCount")

	// sectionOffsetID names the byte offset of each section.
	sectionOffsetID = identifier("sectionOffsets")

	// sectionsID names the section metadata indexed by slot.
	sectionsID = identifier("sections")

	// seedID names the initial frame for a generated test.
	seedID = identifier("seed")

	// seenID names the seen-strings bitmap.
	seenID = identifier("seen")

	// sharedCursorID names the next unseen shared record in each section.
	sharedCursorID = identifier("sharedCursor")

	// slicesID names the slices package.
	slicesID = identifier("slices")

	// slotID names the directory slot of a section.
	slotID = identifier("slot")

	// stringSectionMetadataID names the string section metadata.
	stringSectionMetadataID = identifier("stringSectionMetadata")

	// startID names the first index of a range.
	startID = identifier("start")

	// startLengthID names the prefix length before appending.
	startLengthID = identifier("startLength")

	// stringMetadataID names the string section metadata.
	stringMetadataID = identifier("stringMetadata")

	// stringPositionID names the index of the next string identifier.
	stringPositionID = identifier("stringPosition")

	// treeOwnedID names the references a @tree walk claimed for one table or vector.
	treeOwnedID = identifier("treeOwned")

	// treeOwnedPositionID names the index of the next reference in treeOwned.
	treeOwnedPositionID = identifier("treeOwnedPosition")

	// stringRankID names the mapping from original identifiers to sorted references.
	stringRankID = identifier("stringRank")

	// strictID names the flag for canonical verification.
	strictID = identifier("strict")

	// strideID names the distance between successive records.
	strideID = identifier("stride")

	// stringID names the string type.
	stringID = identifier("string")

	// enumReceiverID names the receiver of the generated enum methods.
	enumReceiverID = identifier("t")

	// testID names the *testing.T parameter of a generated test.
	testID = identifier("t")

	// fuzzID names the *testing.F parameter of a generated fuzz test.
	fuzzID = identifier("f")

	// matcherID names the revision matcher in a generated lineage test.
	matcherID = identifier("matcher")

	// targetMetadataID names the metadata of the section a reference points into.
	targetMetadataID = identifier("targetMetadata")

	// tableID names the records of one table.
	tableID = identifier("table")

	// testingID names the testing package.
	testingID = identifier("testing")

	// topID names the entry taken from the top of a stack.
	topID = identifier("top")

	// totalLengthID names the complete frame length in bytes.
	totalLengthID = identifier("totalLength")

	// trueID names the constant true.
	trueID = identifier("true")

	// uint16ID names the uint16 type.
	uint16ID = identifier("uint16")

	// uint32ID names the uint32 type.
	uint32ID = identifier("uint32")

	// uint64ID names the uint64 type.
	uint64ID = identifier("uint64")

	// uint8ID names the uint8 type.
	uint8ID = identifier("uint8")

	// upcasterID names the provider of revision conversions.
	upcasterID = identifier("upcaster")

	// unionValueID names the value held by a union.
	unionValueID = identifier("unionValue")

	// viewReceiverID names the receiver of the generated view methods.
	viewReceiverID = identifier("v")

	// valueID names the value being encoded or decoded.
	valueID = identifier("value")

	// validID names a valid frame in a generated test.
	validID = identifier("valid")

	// vectorID names the entries of a fixed vector.
	vectorID = identifier("vector")

	// vectorOffsetID names the vector offset in the frame.
	vectorOffsetID = identifier("vectorOffset")

	// vertexID names a zero-based vertex in the graph traversal.
	vertexID = identifier("vertex")

	// viewID names a generated view.
	viewID = identifier("view")

	// wireID names the wire package.
	wireID = identifier("wire")

	// littleEndian selects LittleEndian in generated code.
	littleEndian = selector(binaryID, "LittleEndian")
)

// byteSliceType builds the []byte type.
//
// Returns *ast.ArrayType which represents the generated slice type.
func byteSliceType() *ast.ArrayType { return arrayOf(nil, byteID) }

// uint32SliceType builds the []uint32 type.
//
// Returns *ast.ArrayType which represents the generated slice type.
func uint32SliceType() *ast.ArrayType { return arrayOf(nil, uint32ID) }

// uint64SliceType builds the []uint64 type.
//
// Returns *ast.ArrayType which represents the generated slice type.
func uint64SliceType() *ast.ArrayType { return arrayOf(nil, uint64ID) }

// stringSliceType builds the []string type.
//
// Returns *ast.ArrayType which represents the generated slice type.
func stringSliceType() *ast.ArrayType { return arrayOf(nil, stringID) }

// errNotNil tests the generated error against nil.
//
// Returns *ast.BinaryExpr which compares err with nil.
func errNotNil() *ast.BinaryExpr { return binaryExpression(errID, token.NEQ, nilID) }

// lengthOf builds a call to len.
//
// Takes value (ast.Expr) which supplies the operand.
//
// Returns *ast.CallExpr which computes the operand length.
func lengthOf(value ast.Expr) *ast.CallExpr { return invoke(lengthID, value) }

// asUint64 converts an expression to uint64.
//
// Takes value (ast.Expr) which supplies the operand.
//
// Returns *ast.CallExpr which performs the unsigned conversion.
func asUint64(value ast.Expr) *ast.CallExpr { return invoke(uint64ID, value) }

// asUint32 converts an expression to uint32.
//
// Takes value (ast.Expr) which supplies the operand.
//
// Returns *ast.CallExpr which performs the unsigned conversion.
func asUint32(value ast.Expr) *ast.CallExpr { return invoke(uint32ID, value) }
