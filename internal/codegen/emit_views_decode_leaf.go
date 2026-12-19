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

// emitDecoderType generates a reusable decoder for the selected root.
//
// Fixed roots need no decoder state. For other roots, Reset drops references to decoded
// data and releases oversized arrays. A decoder with strings keeps its string mode across
// resets. Changing modes discards cached strings to avoid reading an expired frame.
//
// Takes decodeContext (string) which names the generated context type.
// Takes arenas ([]decodeArena) which lists the arenas the decoder owns.
func (e *emitter) emitDecoderType(decodeContext string, arenas []decodeArena) {
	decoderName := e.rootName + symbolDecoderSuffix
	decoder := identifier("d")
	receiver := parameters(parameter(pointerTo(identifier(decoderName)), decoder.Name))
	if e.fixedLeafView() {
		e.beginType(decoderName, structOf(nil), false)
		e.end()
		e.function(symbolReset, receiver, signature(nil, nil), blockOf())
		return
	}
	hasStrings := e.rootHasStrings()
	hasBlobs := e.rootHasBlobs()
	e.beginType(decoderName, structOf(nil), false)
	if hasBlobs {
		e.member(parameter(indexed(selector(wireID, "DecodeArena"), byteID), symbolBlobs))
	}
	for _, arena := range arenas {
		e.member(parameter(indexed(selector(wireID, "DecodeArena"), e.expression(arena.elementType)), arena.name))
	}
	e.member(parameter(identifier(decodeContext), "context"))
	if hasStrings {
		e.member(parameter(selector(wireID, "StringMode"), "strings"))
	}
	e.end()

	context := selector(decoder, "context")
	if hasStrings {
		mode := identifier("mode")
		stringMode := selector(decoder, "strings")
		e.beginFunction("SetStrings", receiver, signature(parameters(parameter(selector(wireID, "StringMode"), mode.Name)), nil))
		e.add(ifStatement(nil, binaryExpression(stringMode, token.NEQ, mode),
			blockOf(set(selector(context, symbolStringArena), token.ASSIGN, quoted(""))), nil))
		e.add(set(stringMode, token.ASSIGN, mode))
		e.end()
	}
	e.beginFunction(symbolReset, receiver, signature(nil, nil))
	e.add(set(context, token.ASSIGN, composite(identifier(decodeContext))))
	if hasBlobs {
		e.add(evaluate(invoke(selector(selector(decoder, symbolBlobs), symbolReset))))
	}
	for _, arena := range arenas {
		e.add(evaluate(invoke(selector(selector(decoder, arena.name), symbolReset))))
	}
	e.end()
}

// emitDecodeIntoSlabs selects the string and blob data for one DecodeInto call.
//
// Roots without strings always copy blobs. With wire.PinStrings, blobs borrow the frame
// and strings borrow it only in default builds. In copy mode, the decoder reuses a
// matching string table and overwrites its blob arena.
//
// Takes document (ast.Expr) which selects the root view.
// Takes decoder (ast.Expr) which supplies the storage and copy policy.
func (e *emitter) emitDecodeIntoSlabs(document, decoder ast.Expr) {
	if e.fixedRoot() {
		return
	}
	hasStrings := e.rootHasStrings()
	hasBlobs := e.rootHasBlobs()
	pinned := binaryExpression(selector(decoder, "strings"), token.EQL, selector(wireID, "PinStrings"))
	if hasStrings {
		data := selector(document, symbolStringData)
		copied := invoke(stringID, data)
		e.begin(when(binaryExpression(pinned, token.LAND, unary(token.NOT, selector(wireID, "SafeBuild")))))
		e.add(set(contextStringArena, token.ASSIGN, invoke(wireBytesToStringPinned, data)))
		e.otherwise(when(binaryExpression(contextStringArena, token.NEQ, copied)))
		e.add(set(contextStringArena, token.ASSIGN, copied))
		e.end()
	}
	if hasBlobs {
		data := selector(document, symbolBlobData)
		if hasStrings {
			e.begin(when(pinned))
			e.add(set(contextBlobArena, token.ASSIGN, data))
			e.otherwise(nil)
			e.add(set(contextBlobArena, token.ASSIGN, invoke(selector(selector(decoder, symbolBlobs), "Copy"), data)))
			e.end()
		} else {
			e.add(set(contextBlobArena, token.ASSIGN, invoke(selector(selector(decoder, symbolBlobs), "Copy"), data)))
		}
	}
}

// emitFixedLeafRootDecode generates Decode for a root whose fields fit in the record.
//
// Takes record (*schema.RecordDeclaration) which describes the root layout.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes recordName (string) which names the decoded root type.
func (e *emitter) emitFixedLeafRootDecode(record *schema.RecordDeclaration, receiver []*ast.Field, recordName string) {
	if recordFullyOverwritten(record) {
		e.beginFunction(symbolDecode, receiver, signature(nil, parameters(parameter(identifier(recordName), outputID.Name))))
		for index := range record.Fields {
			field := &record.Fields[index]
			if field.Deprecated {
				continue
			}
			name := goName(field.Name)
			value := invoke(selector(viewReceiverID, name))
			if field.Type.Kind == schema.TypeNamed {
				if _, ok := e.isStruct(field.Type.Name); ok {
					value = invoke(selector(value, symbolDecode))
				}
			}
			e.add(set(selector(outputID, name), token.ASSIGN, value))
		}
		e.add(giveBack(outputID))
		e.end()
		return
	}
	e.beginFunction(symbolDecode, receiver, signature(nil, parameters(parameter(identifier(recordName)))))
	e.add(local(token.VAR, outputID.Name, identifier(recordName)))
	e.add(evaluate(invoke(selector(viewReceiverID, symbolDecodeInto), unary(token.AND, outputID), nilID)))
	e.add(giveBack(outputID))
	e.end()
}

// emitFixedLeafRootDecodeInto generates DecodeInto for a fixed root.
//
// The method needs no decoder state. It clears the destination first when some fields may
// be absent.
//
// Takes record (*schema.RecordDeclaration) which describes the root layout.
// Takes receiver ([]*ast.Field) which declares the view receiver.
// Takes recordName (string) which names the decoded root type.
func (e *emitter) emitFixedLeafRootDecodeInto(record *schema.RecordDeclaration, receiver []*ast.Field, recordName string) {
	decoderName := e.rootName + symbolDecoderSuffix
	e.beginFunction(symbolDecodeInto, receiver, signature(
		parameters(parameter(pointerTo(identifier(recordName)), "destination"), parameter(pointerTo(identifier(decoderName)), decoderID.Name)), nil,
	))
	e.add(set(blankID, token.ASSIGN, decoderID))
	if !recordFullyOverwritten(record) {
		e.add(set(pointerTo(destinationID), token.ASSIGN, composite(identifier(recordName))))
	}
	e.add(set(outputID, token.DEFINE, destinationID))
	e.emitRecordDecodeEpochs(record, nil, true, nil)
	e.end()
}

// isSimpleLeafChildRecord checks whether a table can be decoded directly without creating
// a view per record.
//
// Takes record (*schema.RecordDeclaration) which describes the child table.
//
// Returns bool which is true for eligible single-epoch records with only required scalar,
// enum or string fields.
func (e *emitter) isSimpleLeafChildRecord(record *schema.RecordDeclaration) bool {
	if record == nil || record.Epoch0Stride == 0 || isCyclicRoot(record) || !recordFullyOverwritten(record) {
		return false
	}
	liveFields := 0
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated {
			continue
		}
		liveFields++
		switch field.Type.Kind {
		case schema.TypeScalar, schema.TypeString:
		case schema.TypeNamed:
			if _, ok := e.isEnum(field.Type.Name); !ok {
				return false
			}
		default:
			return false
		}
	}
	return liveFields > 0
}

// emitHoistedLeafTableLoop generates a direct table decoder that selects the string
// offset width once per table.
//
// Takes arena (decodeArena) which identifies the table and its decoded storage.
// Takes document (ast.Expr) which supplies verified frame and slab data.
func (e *emitter) emitHoistedLeafTableLoop(arena decodeArena, document ast.Expr) {
	record := arena.owner
	recordHasStrings := e.recordHasStringReference(record)
	e.begin(ifStatement(set(tableID, token.DEFINE, selector(decodeContextID, arena.name)), binaryExpression(lengthOf(tableID), token.GTR, integer(0)), blockOf(), nil))
	e.add(set(sectionIdentifier, token.DEFINE, unary(token.AND, indexed(selector(document, sectionsID.Name), identifier(e.slotConstant(arena.section))))))
	tableBytesID := identifier("tableBytes")
	e.add(set(tableBytesID, token.DEFINE, sliceOf(
		selector(document, bufferID.Name),
		asUint64(selector(sectionIdentifier, metaOffset)),
		binaryExpression(asUint64(selector(sectionIdentifier, metaOffset)), token.ADD, asUint64(selector(sectionIdentifier, metaByteLength))),
	)))
	e.add(set(strideID, token.DEFINE, asUint64(selector(sectionIdentifier, metaStride))))
	if recordHasStrings {
		e.add(set(identifier(symbolStringOffsets), token.DEFINE, selector(document, symbolStringOffsets)))
		e.add(set(identifier(symbolStringArena), token.DEFINE, contextStringArena))
		e.begin(when(selector(document, "stringOffsets16")))
		e.emitHoistedLeafStrideDispatch(record, tableBytesID, true)
		e.otherwise(nil)
		e.emitHoistedLeafStrideDispatch(record, tableBytesID, false)
		e.end()
	} else {
		e.emitHoistedLeafStrideDispatch(record, tableBytesID, false)
	}
	e.end()
}

// emitHoistedLeafStrideDispatch specialises the common epoch-0 stride so the inner loop
// advances tableBytes without per-record stride bounds checks.
//
// Takes record (*schema.RecordDeclaration) which describes the fields to read.
// Takes tableBytesID (*ast.Ident) which names the table bytes.
// Takes offsets16 (bool) which selects 16-bit string offsets instead of 32-bit offsets.
func (e *emitter) emitHoistedLeafStrideDispatch(record *schema.RecordDeclaration, tableBytesID *ast.Ident, offsets16 bool) {
	exactStride := binaryExpression(
		binaryExpression(strideID, token.EQL, integer(record.Epoch0Stride)),
		token.LAND,
		binaryExpression(asUint64(lengthOf(tableBytesID)), token.GEQ, binaryExpression(asUint64(lengthOf(tableID)), token.MUL, integer(record.Epoch0Stride))),
	)
	e.begin(when(exactStride))
	e.emitHoistedLeafRecordFixedStrideLoop(record, tableBytesID, offsets16)
	e.otherwise(nil)
	e.emitHoistedLeafRecordInnerLoop(record, tableBytesID, offsets16)
	e.end()
}

// emitHoistedLeafRecordFixedStrideLoop generates a loop that advances tableBytes by
// Epoch0Stride per record.
//
// Takes record (*schema.RecordDeclaration) which describes the fields to read.
// Takes tableBytesID (*ast.Ident) which names the table bytes.
// Takes offsets16 (bool) which selects 16-bit string offsets instead of 32-bit offsets.
func (e *emitter) emitHoistedLeafRecordFixedStrideLoop(record *schema.RecordDeclaration, tableBytesID *ast.Ident, offsets16 bool) {
	e.begin(rangeLoop(indexID, nil, tableID, blockOf()))
	e.add(ifStatement(nil, binaryExpression(lengthOf(tableBytesID), token.LSS, integer(record.Epoch0Stride)), blockOf(branchTo(token.BREAK)), nil))
	e.add(set(
		rawID, token.DEFINE,
		invoke(parenthesised(pointerTo(arrayOf(integer(record.Epoch0Stride), byteID))), sliceOf(tableBytesID, nil, integer(record.Epoch0Stride))),
	))
	e.add(set(tableBytesID, token.ASSIGN, sliceOf(tableBytesID, integer(record.Epoch0Stride), nil)))
	entryID := identifier("entry")
	e.add(set(entryID, token.DEFINE, unary(token.AND, indexed(tableID, indexID))))
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		if field.Deprecated {
			continue
		}
		e.emitHoistedLeafFieldAssignment(field, entryID, offsets16)
	}
	e.end()
}

// emitHoistedLeafRecordInnerLoop generates a loop that reads records at the verified
// stride.
//
// Takes record (*schema.RecordDeclaration) which describes the fields to read.
// Takes tableBytesID (*ast.Ident) which names the table bytes.
// Takes offsets16 (bool) which selects 16-bit string offsets instead of 32-bit offsets.
func (e *emitter) emitHoistedLeafRecordInnerLoop(record *schema.RecordDeclaration, tableBytesID *ast.Ident, offsets16 bool) {
	e.add(set(offsetID, token.DEFINE, asUint64(integer(0))))
	e.begin(rangeLoop(indexID, nil, tableID, blockOf()))
	e.add(set(
		rawID, token.DEFINE,
		invoke(parenthesised(pointerTo(arrayOf(integer(record.Epoch0Stride), byteID))), sliceOf(tableBytesID, offsetID, binaryExpression(offsetID, token.ADD, integer(record.Epoch0Stride)))),
	))
	entryID := identifier("entry")
	e.add(set(entryID, token.DEFINE, unary(token.AND, indexed(tableID, indexID))))
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		if field.Deprecated {
			continue
		}
		e.emitHoistedLeafFieldAssignment(field, entryID, offsets16)
	}
	e.add(set(offsetID, token.ADD_ASSIGN, strideID))
	e.end()
}

// hasLeafStringHelper reports whether any simple leaf child record decodes a string
// field.
//
// Returns bool which is true when pwkDecodeString16 and pwkDecodeString32 are needed.
func (e *emitter) hasLeafStringHelper() bool {
	if !e.hasString {
		return false
	}
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if !record.Synthetic && !isDirectRoot(record) && e.isSimpleLeafChildRecord(record) && e.recordHasStringReference(record) {
			return true
		}
	}
	return false
}

// emitLeafStringDecodeHelpers emits compact, inlineable 16-bit and 32-bit string slab
// decoders shared by hoisted leaf table loops.
func (e *emitter) emitLeafStringDecodeHelpers() {
	offsetsParam := identifier(symbolStringOffsets)
	arenaParam := identifier(symbolStringArena)
	positionID := identifier("pos")

	e.beginFunction(
		e.internalSymbol("DecodeString16"), nil,
		signature(
			parameters(parameter(byteSliceType(), offsetsParam.Name), parameter(stringID, arenaParam.Name), parameter(uint32ID, referenceID.Name)),
			parameters(parameter(stringID)),
		),
	)
	e.add(returnIf(binaryExpression(referenceID, token.EQL, integer(0)), quoted("")))
	e.add(set(positionID, token.DEFINE, binaryExpression(parenthesised(binaryExpression(referenceID, token.SUB, integer(1))), token.MUL, integer(size2))))
	e.add(set(pairID, token.DEFINE, invoke(littleEndianUint32, sliceOf(offsetsParam, positionID, binaryExpression(positionID, token.ADD, integer(size4))))))
	e.add(giveBack(sliceOf(arenaParam, invoke(uint16ID, pairID), invoke(uint16ID, binaryExpression(pairID, token.SHR, integer(size16))))))
	e.end()

	e.beginFunction(
		e.internalSymbol("DecodeString32"), nil,
		signature(
			parameters(parameter(byteSliceType(), offsetsParam.Name), parameter(stringID, arenaParam.Name), parameter(uint32ID, referenceID.Name)),
			parameters(parameter(stringID)),
		),
	)
	e.add(returnIf(binaryExpression(referenceID, token.EQL, integer(0)), quoted("")))
	e.add(set(positionID, token.DEFINE, binaryExpression(parenthesised(binaryExpression(referenceID, token.SUB, integer(1))), token.MUL, integer(size4))))
	e.add(set(pairID, token.DEFINE, invoke(littleEndianUint64, sliceOf(offsetsParam, positionID, binaryExpression(positionID, token.ADD, integer(size8))))))
	e.add(giveBack(sliceOf(arenaParam, asUint32(pairID), binaryExpression(pairID, token.SHR, integer(floatBits32)))))
	e.end()
}

// emitHoistedLeafFieldAssignment decodes one scalar, enum or string into a table entry.
//
// Takes field (*schema.FieldDeclaration) which supplies the type and byte offset.
// Takes entryID (*ast.Ident) which names the destination record.
// Takes offsets16 (bool) which selects 16-bit string offsets instead of 32-bit offsets.
func (e *emitter) emitHoistedLeafFieldAssignment(field *schema.FieldDeclaration, entryID *ast.Ident, offsets16 bool) {
	target := selector(entryID, goName(field.Name))
	switch field.Type.Kind {
	case schema.TypeScalar:
		e.add(set(target, token.ASSIGN, readScalarConstantOffset(field.Type.Scalar, rawID, field.Layout.Offset)))
	case schema.TypeNamed:
		enumDeclaration, ok := e.isEnum(field.Type.Name)
		if !ok {
			e.fail("missing enum declaration " + field.Type.Name)
			return
		}
		enumName := e.typeReference(enumDeclaration.Name)
		e.add(set(target, token.ASSIGN, invoke(identifier(enumName), readScalarConstantOffset(enumDeclaration.Underlying, rawID, field.Layout.Offset))))
	case schema.TypeString:
		readRef := invoke(littleEndianUint32, sliceOf(rawID, integer(field.Layout.Offset), integer(field.Layout.Offset+size4)))
		helper := e.internalSymbol("DecodeString32")
		if offsets16 {
			helper = e.internalSymbol("DecodeString16")
		}
		e.add(set(target, token.ASSIGN, invoke(identifier(helper), identifier(symbolStringOffsets), identifier(symbolStringArena), readRef)))
	case schema.TypeBytes, schema.TypeArray, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
	}
}

// recordOverwritesAllFields checks whether pwkFill assigns every live field of a direct
// root, including nil for empty slices, without needing a preceding struct clear.
//
// Takes record (*schema.RecordDeclaration) which supplies the layout to check.
//
// Returns bool which is true for a single-epoch record with no bitmask, optional or map
// fields.
func recordOverwritesAllFields(record *schema.RecordDeclaration) bool {
	if record == nil || len(record.Epochs) != 1 {
		return false
	}
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated {
			continue
		}
		if field.Layout.HasBitmask || field.Type.Optional || field.Type.Kind == schema.TypeMap {
			return false
		}
	}
	return true
}

// recordFullyOverwritten checks whether decoding assigns every live field.
//
// Takes record (*schema.RecordDeclaration) which supplies the layout to check.
//
// Returns bool which is true for a single epoch without live presence bits, optional
// fields, slices or maps.
func recordFullyOverwritten(record *schema.RecordDeclaration) bool {
	if record == nil || len(record.Epochs) != 1 {
		return false
	}
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated {
			continue
		}
		if field.Layout.HasBitmask || field.Type.Optional {
			return false
		}
		if field.Type.Kind == schema.TypeSlice || field.Type.Kind == schema.TypeMap {
			return false
		}
	}
	return true
}
