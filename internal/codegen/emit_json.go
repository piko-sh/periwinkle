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

const (
	// jsonMinimumInitialCapacity sets the minimum initial capacity estimate in bytes.
	jsonMinimumInitialCapacity = 512

	// jsonInitialCapacityOverhead accounts for the JSON envelope.
	jsonInitialCapacityOverhead = 192

	// jsonMarshalMethod names the json.Marshaler method on a root view.
	jsonMarshalMethod = "MarshalJSON"

	// jsonAppendMethod names the bounded JSON writer on a root view.
	jsonAppendMethod = "AppendJSON"

	// jsonAppendLimitsMethod names the byte- and depth-limited JSON writer.
	jsonAppendLimitsMethod = "AppendJSONLimits"

	// jsonFrameMethod names the internal view helper that builds a wire.JSONFrame.
	jsonFrameMethod = "pwkJSONFrame"

	// jsonSchemaSymbol names the static wire.JSONSchema variable before scoping.
	jsonSchemaSymbol = "JSONSchema"

	// jsonEnvelopePrefixSymbol names the precomputed JSON envelope prefix constant.
	jsonEnvelopePrefixSymbol = "JSONEnvelopePrefix"

	// jsonSymbol ends the exported JSON inspection names.
	jsonSymbol = "JSON"

	// jsonFieldName names the Name field on wire.JSON*Spec structs.
	jsonFieldName = "Name"

	// jsonTypeSpecName names wire.JSONTypeSpec in generated descriptors.
	jsonTypeSpecName = "JSONTypeSpec"

	// jsonKindFieldName names the Kind field on wire.JSONTypeSpec.
	jsonKindFieldName = "Kind"

	// jsonTargetIndexFieldName names the TargetIndex field on wire.JSONTypeSpec.
	jsonTargetIndexFieldName = "TargetIndex"
)

var (
	// jsonKindNames maps each wire.JSONKind to the name of its constant in package wire.
	jsonKindNames = [...]string{
		wire.JSONKindUnit:   "JSONKindUnit",
		wire.JSONKindBool:   "JSONKindBool",
		wire.JSONKindU8:     "JSONKindU8",
		wire.JSONKindI8:     "JSONKindI8",
		wire.JSONKindU16:    "JSONKindU16",
		wire.JSONKindI16:    "JSONKindI16",
		wire.JSONKindU32:    "JSONKindU32",
		wire.JSONKindI32:    "JSONKindI32",
		wire.JSONKindU64:    "JSONKindU64",
		wire.JSONKindI64:    "JSONKindI64",
		wire.JSONKindF32:    "JSONKindF32",
		wire.JSONKindF64:    "JSONKindF64",
		wire.JSONKindString: "JSONKindString",
		wire.JSONKindBytes:  "JSONKindBytes",
		wire.JSONKindEnum:   "JSONKindEnum",
		wire.JSONKindStruct: "JSONKindStruct",
		wire.JSONKindUnion:  "JSONKindUnion",
		wire.JSONKindRecord: "JSONKindRecord",
		wire.JSONKindArray:  "JSONKindArray",
		wire.JSONKindSlice:  "JSONKindSlice",
		wire.JSONKindMap:    "JSONKindMap",
		wire.JSONKindValue:  "JSONKindValue",
	}
)

// jsonEmitter renders reflection-free RFC 8259 JSON encoders and inspectors backed by
// static wire.JSONSchema descriptors.
type jsonEmitter struct {
	*syntax

	// emitRocqDirectives enables RocqHopper directives in generated JSON helpers.
	emitRocqDirectives bool
}

// formatFile formats the complete JSON helper file.
//
// Takes packageName (string) which names the generated Go package.
//
// Returns []byte which contains formatted Go source on success.
// Returns error which reports cancellation, output limits or invalid generated syntax.
func (j *jsonEmitter) formatFile(packageName string) ([]byte, error) {
	return j.render(packageName, j.emitRocqDirectives, false)
}

// emitRevisionMethods emits the static JSON schema table and root view JSON methods for
// one revision.
//
// Takes generator (*emitter) which supplies the layout and revision-specific names.
//
// Returns map[string]uint16 which maps each record name to its index in the revision's
// wire.JSONSchema.Records slice.
func (j *jsonEmitter) emitRevisionMethods(generator *emitter) map[string]uint16 {
	jsonSchema, recordIndices, err := BuildJSONSchema(generator.schema, generator.scope.typeSuffix)
	if err != nil {
		if j.err == nil {
			j.err = fmt.Errorf("build JSON schema for %s: %w", generator.rootName, err)
		}
		return nil
	}
	j.emitJSONSchemaVar(generator, &jsonSchema)

	if generator.multiRoot() {
		generator.forEachRoot(func() {
			j.emitRootJSONMethods(generator, recordIndices[generator.root.Name])
		})
	} else {
		j.emitRootJSONMethods(generator, recordIndices[generator.root.Name])
	}
	return recordIndices
}

// emitJSONSchemaVar declares the static wire.JSONSchema variable for generator.
//
// Takes generator (*emitter) which supplies the schema and revision prefix.
// Takes jsonSchema (*wire.JSONSchema) which supplies the descriptors to render.
func (j *jsonEmitter) emitJSONSchemaVar(generator *emitter, jsonSchema *wire.JSONSchema) {
	fields := []ast.Expr{
		keyed(identifier("Records"), composite(arrayOf(nil, selector(wireID, "JSONRecordSpec")), jsonRecordsExprs(generator, jsonSchema.Records)...)),
	}
	if len(jsonSchema.Structs) > 0 {
		fields = append(fields, keyed(identifier("Structs"), composite(arrayOf(nil, selector(wireID, "JSONStructSpec")), jsonStructsExprs(generator, jsonSchema.Structs)...)))
	}
	if len(jsonSchema.Unions) > 0 {
		fields = append(fields, keyed(identifier("Unions"), composite(arrayOf(nil, selector(wireID, "JSONUnionSpec")), jsonUnionsExprs(generator, jsonSchema.Unions)...)))
	}
	if len(jsonSchema.Enums) > 0 {
		fields = append(fields, keyed(identifier("Enums"), composite(arrayOf(nil, selector(wireID, "JSONEnumSpec")), jsonEnumsExprs(jsonSchema.Enums)...)))
	}
	if len(jsonSchema.Types) > 0 {
		types := make([]ast.Expr, len(jsonSchema.Types))
		for index := range jsonSchema.Types {
			types[index] = jsonTypeSpecExpr(generator, &jsonSchema.Types[index], false)
		}
		fields = append(fields, keyed(identifier("Types"), composite(arrayOf(nil, selector(wireID, jsonTypeSpecName)), types...)))
	}

	j.group(token.VAR)
	j.valueSpecification(generator.internalSymbol(jsonSchemaSymbol), nil, composite(selector(wireID, "JSONSchema"), fields...))
	j.end()
}

// emitRootJSONMethods generates MarshalJSON, AppendJSON, AppendJSONLimits and
// pwkJSONFrame on the root view being emitted.
//
// Takes generator (*emitter) which supplies the layout and revision-specific names.
// Takes rootRecordIndex (uint16) which indexes generator.root in wire.JSONSchema.Records.
func (j *jsonEmitter) emitRootJSONMethods(generator *emitter, rootRecordIndex uint16) {
	viewName := generator.rootName + viewSuffix
	schemaVar := identifier(generator.internalSymbol(jsonSchemaSymbol))

	j.beginFunction(jsonMarshalMethod, parameters(parameter(identifier(viewName), viewReceiverID.Name)), signature(nil, parameters(parameter(byteSliceType()), parameter(errorID))))
	j.add(giveBack(invoke(selector(viewReceiverID, jsonAppendMethod), nilID, wireDefaultMaxJSONBytes)))
	j.end()

	j.beginFunction(
		jsonAppendMethod, parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name)),
		signature(parameters(parameterDestination(), parameterMaxBytes()), parameters(parameter(byteSliceType()), parameter(errorID))),
	)
	j.add(returnIf(binaryExpression(viewReceiverID, token.EQL, nilID), nilID, wireErrInvalidValue))
	var viewMaxDepth ast.Expr = integer(0)
	if !generator.fixedLeafView() {
		viewMaxDepth = generator.rootDocSelect(viewReceiverID, maxDepthID.Name)
	}
	j.add(giveBack(invoke(selector(viewReceiverID, jsonAppendLimitsMethod), destinationID, maxBytesID, viewMaxDepth)))
	j.end()

	j.emitRootJSONFrameHelper(generator, viewName)

	j.beginFunction(
		jsonAppendLimitsMethod, parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name)),
		signature(
			parameters(parameterDestination(), parameterMaxBytes(), parameter(uint32ID, maxDepthID.Name)),
			parameters(parameter(byteSliceType()), parameter(errorID)),
		),
	)
	j.add(returnIf(binaryExpression(binaryExpression(viewReceiverID, token.EQL, nilID), token.LOR, binaryExpression(viewRaw, token.EQL, nilID)), nilID, wireErrInvalidValue))
	frameID := identifier("frame")
	j.add(set(frameID, token.DEFINE, invoke(selector(viewReceiverID, jsonFrameMethod))))
	if isCyclicRoot(generator.root) {
		j.add(giveBack(invoke(
			selector(wireID, "AppendJSONRecordFromSchema"),
			unary(token.AND, schemaVar), unary(token.AND, frameID),
			integer(rootRecordIndex), selector(viewReceiverID, indexID.Name),
			destinationID, maxBytesID, maxDepthID,
		)))
	} else {
		j.add(giveBack(invoke(
			selector(wireID, "AppendJSONFromSchema"),
			unary(token.AND, schemaVar), unary(token.AND, frameID),
			integer(rootRecordIndex), destinationID, maxBytesID, maxDepthID,
		)))
	}
	j.end()
}

// emitRootJSONFrameHelper emits pwkJSONFrame which borrows the verified frame and slab
// slices from a root view into a wire.JSONFrame.
//
// Takes generator (*emitter) which supplies the layout and slab slots.
// Takes viewName (string) which names the root view receiver type.
func (j *jsonEmitter) emitRootJSONFrameHelper(generator *emitter, viewName string) {
	j.beginFunction(
		jsonFrameMethod, parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name)),
		signature(nil, parameters(parameter(selector(wireID, "JSONFrame")))),
	)
	if generator.fixedLeafView() {
		rawBytesID := identifier("rawBytes")
		if len(generator.root.Epochs) == 1 {
			j.add(set(rawBytesID, token.DEFINE, sliceOf(viewRaw, nil, nil)))
		} else {
			j.add(set(rawBytesID, token.DEFINE, viewRaw))
		}
		j.add(set(sectionsID, token.DEFINE, invoke(makeID, arrayOf(nil, selector(wireID, "SectionMeta")), identifier(generator.symbolSlotCount()))))
		rootSlot := generator.slotConstant(&generator.schema.Sections[generator.root.Slot])
		j.add(set(
			indexed(sectionsID, identifier(rootSlot)), token.ASSIGN,
			composite(
				selector(wireID, "SectionMeta"),
				keyed(identifier(metaByteLength), asUint32(lengthOf(rawBytesID))),
				keyed(identifier(metaCount), integer(1)),
				keyed(identifier(metaStride), asUint32(lengthOf(rawBytesID))),
				keyed(identifier(symbolPresent), trueID),
			),
		))
		j.add(giveBack(composite(
			selector(wireID, "JSONFrame"),
			keyed(identifier("Buffer"), rawBytesID),
			keyed(identifier("Sections"), sectionsID),
		)))
		j.end()
		return
	}
	doc := generator.rootDocumentExpression()
	fields := []ast.Expr{
		keyed(identifier("Buffer"), selector(doc, bufferID.Name)),
		keyed(identifier("Sections"), sliceOf(selector(doc, sectionsID.Name), nil, nil)),
	}
	if generator.hasString {
		stringSlot := generator.slotConstant(&generator.schema.Sections[generator.stringSlot])
		fields = append(
			fields,
			keyed(identifier("StringOffsets"), selector(doc, symbolStringOffsets)),
			keyed(identifier("StringData"), selector(doc, symbolStringData)),
			keyed(identifier("StringCount"), selector(indexed(selector(doc, sectionsID.Name), identifier(stringSlot)), metaCount)),
			keyed(identifier("StringOffsets16"), selector(doc, "stringOffsets16")),
		)
	}
	if generator.hasBlob {
		blobSlot := generator.slotConstant(&generator.schema.Sections[generator.blobSlot])
		fields = append(
			fields,
			keyed(identifier("BlobOffsets"), selector(doc, symbolBlobOffsets)),
			keyed(identifier("BlobData"), selector(doc, symbolBlobData)),
			keyed(identifier("BlobCount"), selector(indexed(selector(doc, sectionsID.Name), identifier(blobSlot)), metaCount)),
			keyed(identifier("BlobOffsets16"), selector(doc, "blobOffsets16")),
		)
	}
	j.add(giveBack(composite(selector(wireID, "JSONFrame"), fields...)))
	j.end()
}

// emitInspectEntryWrappers generates inspection functions with default and explicit
// limits.
//
// Takes root (string) which names the root record in generated Go.
func (j *jsonEmitter) emitInspectEntryWrappers(root string) {
	j.beginFunction(jsonInspectFunction(root), nil, signature(parameters(parameterBuffer(), parameterLimits(), parameterSalt()), parameters(parameter(byteSliceType()), parameter(errorID))))
	j.add(giveBack(spreadCall(identifier(jsonAppendInspectFunction(root)), nilID, bufferID, limitsID, wireDefaultMaxJSONBytes, saltID)))
	j.end()

	if j.emitRocqDirectives {
		j.rocqLine("ensures maxJSONBytes > 0 && result.1 == nil ==> len(result.0) <= maxJSONBytes claim=P-LINEAGE-CANONICAL")
	}
	j.beginFunction(
		jsonInspectFunction(root)+"WithLimit", nil,
		signature(parameters(parameterBuffer(), parameterLimits(), parameter(intID, maxJSONBytesID.Name), parameterSalt()), parameters(parameter(byteSliceType()), parameter(errorID))),
	)
	j.add(giveBack(spreadCall(identifier(jsonAppendInspectFunction(root)), nilID, bufferID, limitsID, maxJSONBytesID, saltID)))
	j.end()
}

// emitJSONInspectGrowAndCapacity bounds initial capacity and includes the prefix in the
// total limit.
//
// Only appended bytes count against the requested JSON limit.
func (j *jsonEmitter) emitJSONInspectGrowAndCapacity() {
	j.add(set(startLengthID, token.DEFINE, lengthOf(destinationID)))
	j.add(set(maxTotalID, token.DEFINE, selector(identifier("math"), "MaxInt")))
	j.begin(when(binaryExpression(maxJSONBytesID, token.LEQ, binaryExpression(maxTotalID, token.SUB, startLengthID))))
	j.add(set(maxTotalID, token.ASSIGN, binaryExpression(startLengthID, token.ADD, maxJSONBytesID)))
	j.end()
	j.add(set(
		identifier("estimate"), token.DEFINE,
		binaryExpression(
			binaryExpression(asUint64(lengthOf(bufferID)), token.ADD, asUint64(binaryExpression(lengthOf(bufferID), token.SHR, integer(1)))), token.ADD,
			integer(jsonInitialCapacityOverhead),
		),
	))
	j.add(set(
		initialCapacityID, token.DEFINE,
		invoke(intID, invoke(identifier("min"), invoke(identifier("max"), identifier("estimate"), integer(jsonMinimumInitialCapacity)),
			asUint64(binaryExpression(maxTotalID, token.SUB, startLengthID)))),
	))
	j.begin(when(binaryExpression(destinationID, token.EQL, nilID)))
	j.add(set(destinationID, token.ASSIGN, invoke(makeID, byteSliceType(), integer(0), initialCapacityID)))
	j.otherwise(when(binaryExpression(binaryExpression(invoke(identifier("cap"), destinationID), token.SUB, startLengthID), token.LSS, initialCapacityID)))
	j.add(set(destinationID, token.ASSIGN, invoke(selector(slicesID, "Grow"), destinationID, initialCapacityID)))
	j.end()
}

// emitInspectEnvelopeAndPayload appends the JSON envelope and the root payload.
//
// Takes rootSymbol (string) which names the root symbol for expected identity constants.
// Takes revision (string) which names the schema revision label.
// Takes envelopeConstant (string) which names the precomputed JSON prefix.
// Takes schemaVar (string) which names the revision's static wire.JSONSchema variable.
// Takes rootRecordIndex (uint16) which indexes the root in wire.JSONSchema.Records.
func (j *jsonEmitter) emitInspectEnvelopeAndPayload(
	rootSymbol, revision, envelopeConstant, schemaVar string, rootRecordIndex uint16,
) {
	j.emitJSONInspectGrowAndCapacity()
	j.begin(when(binaryExpression(
		binaryExpression(selector(headerID, symbolSchemaFingerprint), token.EQL, identifier(expectedFingerprintVariable(rootSymbol))), token.LAND,
		binaryExpression(selector(headerID, symbolSchemaCompatibilityID), token.EQL, identifier(expectedCompatibilityConstant(rootSymbol))),
	)))
	j.add(set(destinationID, token.ASSIGN, spreadCall(appendID, destinationID, j.expression(envelopeConstant))))
	j.otherwise(nil)
	j.add(set(destinationID, token.ASSIGN, invoke(selector(wireID, "AppendJSONEnvelopePrefix"), destinationID, quoted(revision), unary(token.AND, headerID))))
	j.end()
	frameID := identifier("frame")
	j.add(set(frameID, token.DEFINE, invoke(selector(viewID, jsonFrameMethod))))
	j.add(multiSet(
		expressions(destinationID, errID), token.ASSIGN,
		invoke(
			selector(wireID, "AppendJSONFromSchema"),
			unary(token.AND, identifier(schemaVar)), unary(token.AND, frameID),
			integer(rootRecordIndex), destinationID, maxTotalID, selector(identifier(symbolActiveLimits), "MaxDepth"),
		),
	))
	j.begin(when(errNotNil()))
	j.add(giveBack(nilID, errID))
	j.end()
	j.add(set(destinationID, token.ASSIGN, invoke(appendID, destinationID, literalOf(token.CHAR, closeObjectRune))))
	j.begin(when(binaryExpression(lengthOf(destinationID), token.GTR, maxTotalID)))
	j.add(giveBack(nilID, wireErrLimitExceeded))
	j.end()
	j.add(giveBack(destinationID, nilID))
}

// emitLineageInspectCases dispatches JSON inspection to the selected revision.
//
// Takes l (*lineageEmitter) which supplies the ordered schema revisions.
// Takes recordIndices ([]map[string]uint16) which maps record names to indices per
// revision.
func (j *jsonEmitter) emitLineageInspectCases(l *lineageEmitter, recordIndices []map[string]uint16) {
	root := l.rootName
	for index := range l.revisions {
		suffix := l.revisionSuffix(index)
		prefix := l.revisionInternalPrefix(index)
		j.cases(j.expression(l.revisionConstant(suffix)))
		j.add(multiSet(
			expressions(viewID, openErrID), token.DEFINE,
			invoke(identifier(l.emitters[index].openBodyFunctionName()), bufferID, unary(token.AND, headerID), identifier(symbolActiveLimits)),
		))
		j.begin(when(binaryExpression(openErrID, token.NEQ, nilID)))
		j.add(giveBack(nilID, openErrID))
		j.end()
		j.emitInspectEnvelopeAndPayload(
			root+suffix, suffix, prefix+jsonEnvelopePrefixSymbol,
			l.emitters[index].internalSymbol(jsonSchemaSymbol),
			recordIndices[index][l.emitters[index].root.Name],
		)
	}
}

// emitLineageRootInspect emits Inspect<Root>JSON, Inspect<Root>JSONWithLimit and
// AppendInspect<Root>JSON for one root in a lineage.
//
// Takes l (*lineageEmitter) which supplies the ordered schema revisions.
// Takes root (string) which names the root record.
// Takes recordIndices ([]map[string]uint16) which maps record names to schema indices.
// Takes checkRootID (bool) which enforces header.RootSectionID in multi-root lineages.
func (j *jsonEmitter) emitLineageRootInspect(l *lineageEmitter, root string, recordIndices []map[string]uint16, checkRootID bool) {
	j.emitInspectEntryWrappers(root)

	activeLimits := j.beginAppendInspect(root, l.limitsArgument(root))
	j.add(set(activeSaltID, token.DEFINE, invoke(identifier(l.sharedSymbol("ActiveSalt")), saltID)))
	j.begin(switchOn(nil, invoke(identifier(l.sharedSymbol("MatchRevision")), unary(token.AND, headerID), activeLimits, activeSaltID)))
	if checkRootID {
		j.emitMultiRootLineageInspectCases(l, root, recordIndices)
	} else {
		j.emitLineageInspectCases(l, recordIndices)
	}
	j.cases()
	j.add(giveBack(nilID, wireErrSchemaMismatch))
	j.end()
	j.end()
}

// emitMultiRootLineageInspectCases dispatches JSON inspection for one root in a
// multi-root lineage, verifying header.RootSectionID per revision.
//
// Takes l (*lineageEmitter) which supplies the ordered schema revisions.
// Takes root (string) which names the target root record.
// Takes recordIndices ([]map[string]uint16) which maps record names to indices per
// revision.
func (j *jsonEmitter) emitMultiRootLineageInspectCases(l *lineageEmitter, root string, recordIndices []map[string]uint16) {
	for _, index := range l.rootRevisionIndices(root) {
		suffix := l.revisionSuffix(index)
		prefix := l.revisionInternalPrefix(index)
		j.cases(j.expression(l.revisionConstant(suffix)))
		j.begin(when(binaryExpression(selector(headerID, symbolRootSectionID), token.NEQ, identifier("Root"+root+suffix+"SectionID"))))
		j.add(giveBack(nilID, wireErrInvalidDirectory))
		j.end()
		j.add(multiSet(
			expressions(viewID, openErrID), token.DEFINE,
			invoke(identifier(l.rootOpenBodyName(index, root)), bufferID, unary(token.AND, headerID), identifier(symbolActiveLimits)),
		))
		j.begin(when(binaryExpression(openErrID, token.NEQ, nilID)))
		j.add(giveBack(nilID, openErrID))
		j.end()
		j.emitInspectEnvelopeAndPayload(
			root+suffix, suffix, prefix+jsonEnvelopePrefixSymbol,
			l.emitters[index].internalSymbol(jsonSchemaSymbol),
			recordIndices[index][root],
		)
	}
}

// emitInspectJSON generates the inspection entry point for a single schema.
//
// Takes root (string) which names the root record in generated Go.
// Takes generator (*emitter) which supplies the layout and revision-specific names.
// Takes envelopeConstant (string) which names the precomputed JSON prefix for the schema.
// Takes schemaVar (string) which names the revision's static wire.JSONSchema variable.
// Takes rootRecordIndex (uint16) which indexes the root in wire.JSONSchema.Records.
func (j *jsonEmitter) emitInspectJSON(root string, generator *emitter, envelopeConstant, schemaVar string, rootRecordIndex uint16) {
	activeLimits := j.beginAppendInspect(root, generator.limitsArgument())
	j.add(local(token.VAR, identityID.Name, pointerTo(identifier(generator.identityTypeName()))))
	j.begin(when(binaryExpression(binaryExpression(lengthOf(saltID), token.GTR, integer(0)), token.LAND, binaryExpression(lengthOf(indexed(saltID, integer(0))), token.GTR, integer(0)))))
	j.add(set(identityID, token.ASSIGN, invoke(newID, invoke(identifier("New"+generator.identityTypeName()), indexed(saltID, integer(0))))))
	j.end()
	j.add(local(token.VAR, viewID.Name, identifier(root+viewSuffix)))
	j.add(set(errID, token.ASSIGN, invoke(
		identifier(generator.openWithHeaderFunctionName()), bufferID, unary(token.AND, headerID), activeLimits, identityID, unary(token.AND, viewID),
	)))
	j.begin(when(errNotNil()))
	j.add(giveBack(nilID, errID))
	j.end()
	j.emitInspectEnvelopeAndPayload(root, "V1", envelopeConstant, schemaVar, rootRecordIndex)
	j.end()
}

// beginAppendInspect starts the generated AppendInspect<Root>JSON function.
//
// Takes root (string) which names the root record in generated Go.
// Takes limits (ast.Expr) which uses the root's default when the caller passes nil.
//
// Returns *ast.Ident which names the active verification limits.
func (j *jsonEmitter) beginAppendInspect(root string, limits ast.Expr) *ast.Ident {
	if j.emitRocqDirectives {
		j.rocqLine("ensures maxJSONBytes > 0 && result.1 == nil ==> len(result.0) - len(destination) <= maxJSONBytes claim=P-LINEAGE-CANONICAL")
	}
	j.beginFunction(
		jsonAppendInspectFunction(root), nil,
		signature(
			parameters(parameter(byteSliceType(), destinationID.Name, bufferID.Name), parameterLimits(), parameter(intID, maxJSONBytesID.Name), parameterSalt()),
			parameters(parameter(byteSliceType()), parameter(errorID)),
		),
	)
	return j.emitInspectPrelude(limits)
}

// emitInspectPrelude generates the limit, salt and header checks for JSON inspection.
//
// Takes limits (ast.Expr) which uses the root's default when the caller passes nil.
//
// Returns *ast.Ident which names the active verification limits.
func (j *jsonEmitter) emitInspectPrelude(limits ast.Expr) *ast.Ident {
	j.begin(when(binaryExpression(maxJSONBytesID, token.LEQ, integer(0))))
	j.add(set(maxJSONBytesID, token.ASSIGN, wireDefaultMaxJSONBytes))
	j.end()
	j.add(returnIf(binaryExpression(lengthOf(saltID), token.GTR, integer(1)), nilID, wireErrInvalidValue))
	fallbackLimits := identifier(symbolFallbackLimits)
	activeLimits := identifier(symbolActiveLimits)
	j.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	j.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, limits, unary(token.AND, fallbackLimits))))
	j.add(local(token.VAR, headerID.Name, wireHeader))
	j.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	j.begin(when(errNotNil()))
	j.add(giveBack(nilID, errID))
	j.end()
	return activeLimits
}

// jsonRecordsExprs renders wire.JSONRecordSpec descriptors as Go AST literals.
//
// Takes generator (*emitter) which resolves section slot constant names.
// Takes records ([]wire.JSONRecordSpec) which holds the descriptors to render.
//
// Returns []ast.Expr which holds one composite literal per record.
func jsonRecordsExprs(generator *emitter, records []wire.JSONRecordSpec) []ast.Expr {
	result := make([]ast.Expr, 0, len(records))
	for index := range records {
		record := &records[index]
		slot := generator.slotConstant(&generator.schema.Sections[record.Slot])
		entries := []ast.Expr{
			keyed(identifier("Slot"), identifier(slot)),
			keyed(identifier("Cycle"), signedInteger(int(record.Cycle))),
		}
		if len(record.Fields) > 0 {
			entries = append([]ast.Expr{keyed(identifier("Fields"), composite(arrayOf(nil, selector(wireID, "JSONFieldSpec")), jsonFieldsExprs(generator, record.Fields)...))}, entries...)
		}
		if record.IsDepthNode {
			entries = append(entries, keyed(identifier("IsDepthNode"), trueID))
		}
		result = append(result, composite(nil, entries...))
	}
	return result
}

// jsonFieldsExprs renders wire.JSONFieldSpec descriptors as Go AST literals.
//
// Takes generator (*emitter) which resolves section slot constant names.
// Takes fields ([]wire.JSONFieldSpec) which holds the field descriptors to render.
//
// Returns []ast.Expr which holds one composite literal per field.
func jsonFieldsExprs(generator *emitter, fields []wire.JSONFieldSpec) []ast.Expr {
	result := make([]ast.Expr, 0, len(fields))
	for index := range fields {
		field := &fields[index]
		entries := []ast.Expr{
			keyed(identifier(jsonFieldName), quoted(field.Name)),
			keyed(identifier("Type"), jsonTypeSpecExpr(generator, &field.Type, true)),
		}
		if field.Offset > 0 {
			entries = append(entries, keyed(identifier("Offset"), integer(field.Offset)))
		}
		if field.EpochEnd > 0 {
			entries = append(entries, keyed(identifier("EpochEnd"), integer(field.EpochEnd)))
		}
		if field.HasBitmask {
			entries = append(
				entries,
				keyed(identifier("BitmaskOffset"), integer(field.BitmaskOffset)),
				keyed(identifier("BitmaskSize"), integer(field.BitmaskSize)),
				keyed(identifier("BitmaskBit"), integer(field.BitmaskBit)),
				keyed(identifier("HasBitmask"), trueID),
			)
		}
		result = append(result, composite(nil, entries...))
	}
	return result
}

// jsonStructsExprs renders wire.JSONStructSpec descriptors as Go AST literals.
//
// Takes generator (*emitter) which resolves nested type descriptors.
// Takes structs ([]wire.JSONStructSpec) which holds the struct descriptors to render.
//
// Returns []ast.Expr which holds one composite literal per struct.
func jsonStructsExprs(generator *emitter, structs []wire.JSONStructSpec) []ast.Expr {
	result := make([]ast.Expr, 0, len(structs))
	for index := range structs {
		declaration := &structs[index]
		entries := []ast.Expr{keyed(identifier("Size"), integer(declaration.Size))}
		if len(declaration.Fields) > 0 {
			entries = append([]ast.Expr{keyed(identifier("Fields"), composite(arrayOf(nil, selector(wireID, "JSONFieldSpec")), jsonFieldsExprs(generator, declaration.Fields)...))}, entries...)
		}
		result = append(result, composite(nil, entries...))
	}
	return result
}

// jsonUnionsExprs renders wire.JSONUnionSpec descriptors as Go AST literals.
//
// Takes generator (*emitter) which resolves nested type descriptors.
// Takes unions ([]wire.JSONUnionSpec) which holds the union descriptors to render.
//
// Returns []ast.Expr which holds one composite literal per union.
func jsonUnionsExprs(generator *emitter, unions []wire.JSONUnionSpec) []ast.Expr {
	result := make([]ast.Expr, 0, len(unions))
	for index := range unions {
		declaration := &unions[index]
		variants := make([]ast.Expr, 0, len(declaration.Variants))
		for variantIndex := range declaration.Variants {
			variant := &declaration.Variants[variantIndex]
			entries := []ast.Expr{
				keyed(identifier(jsonFieldName), quoted(variant.Name)),
				keyed(identifier("Tag"), integer(variant.Tag)),
			}
			if variant.Payload.Kind != wire.JSONKindUnit {
				entries = append(entries, keyed(identifier("Payload"), jsonTypeSpecExpr(generator, &variant.Payload, true)))
			}
			variants = append(variants, composite(nil, entries...))
		}
		result = append(result, composite(
			nil,
			keyed(identifier("Variants"), composite(arrayOf(nil, selector(wireID, "JSONUnionVariantSpec")), variants...)),
			keyed(identifier("Cycle"), signedInteger(int(declaration.Cycle))),
		))
	}
	return result
}

// jsonEnumsExprs renders wire.JSONEnumSpec descriptors as Go AST literals.
//
// Takes enums ([]wire.JSONEnumSpec) which holds the enum descriptors to render.
//
// Returns []ast.Expr which holds one composite literal per enum.
func jsonEnumsExprs(enums []wire.JSONEnumSpec) []ast.Expr {
	result := make([]ast.Expr, 0, len(enums))
	for index := range enums {
		declaration := &enums[index]
		entries := make([]ast.Expr, 0, len(declaration.Entries))
		for entryIndex := range declaration.Entries {
			item := &declaration.Entries[entryIndex]
			entries = append(entries, composite(
				nil,
				keyed(identifier(jsonFieldName), quoted(item.Name)),
				keyed(identifier("Value"), integer(item.Value)),
			))
		}
		result = append(result, composite(
			nil,
			keyed(identifier(jsonFieldName), quoted(declaration.Name)),
			keyed(identifier("Entries"), composite(arrayOf(nil, selector(wireID, "JSONEnumEntry")), entries...)),
			keyed(identifier("Underlying"), jsonKindExpr(declaration.Underlying)),
		))
	}
	return result
}

// jsonTypeSpecExpr renders one wire.JSONTypeSpec as a Go AST composite literal.
//
// Takes generator (*emitter) which resolves section slot constant names.
// Takes spec (*wire.JSONTypeSpec) which supplies the descriptor fields.
// Takes typed (bool) which includes the wire.JSONTypeSpec type name when true.
//
// Returns ast.Expr which builds the descriptor literal.
func jsonTypeSpecExpr(generator *emitter, spec *wire.JSONTypeSpec, typed bool) ast.Expr {
	entries := []ast.Expr{keyed(identifier(jsonKindFieldName), jsonKindExpr(spec.Kind))}
	switch spec.Kind {
	case wire.JSONKindArray:
		entries = append(
			entries,
			keyed(identifier("ArrayLen"), integer(spec.ArrayLen)),
			keyed(identifier("ElemStride"), integer(spec.ElemStride)),
			keyed(identifier(jsonTargetIndexFieldName), integer(spec.TargetIndex)),
		)
	case wire.JSONKindSlice:
		slot := generator.slotConstant(&generator.schema.Sections[spec.TargetSlot])
		entries = append(
			entries,
			keyed(identifier(jsonTargetIndexFieldName), integer(spec.TargetIndex)),
			keyed(identifier("TargetSlot"), identifier(slot)),
		)
		if spec.IsRefVector {
			entries = append(entries, keyed(identifier("IsRefVector"), trueID))
		}
	case wire.JSONKindMap:
		slot := generator.slotConstant(&generator.schema.Sections[spec.TargetSlot])
		entries = append(
			entries,
			keyed(identifier(jsonTargetIndexFieldName), integer(spec.TargetIndex)),
			keyed(identifier("TargetSlot"), identifier(slot)),
		)
	case wire.JSONKindEnum, wire.JSONKindStruct, wire.JSONKindUnion:
		entries = append(entries, keyed(identifier(jsonTargetIndexFieldName), integer(spec.TargetIndex)))
	case wire.JSONKindRecord:
		entries = append(entries, keyed(identifier(jsonTargetIndexFieldName), integer(spec.TargetIndex)))
		if spec.Optional {
			entries = append(entries, keyed(identifier("Optional"), trueID))
		}
	case wire.JSONKindValue:
		nodeSlot := generator.slotConstant(&generator.schema.Sections[spec.TargetIndex])
		mapSlot := generator.slotConstant(&generator.schema.Sections[spec.TargetSlot])
		entries = append(
			entries,
			keyed(identifier(jsonTargetIndexFieldName), identifier(nodeSlot)),
			keyed(identifier("TargetSlot"), identifier(mapSlot)),
		)
		if spec.Optional {
			entries = append(entries, keyed(identifier("Optional"), trueID))
		}
	default:
	}
	if spec.DefaultBits != 0 {
		entries = append(entries, keyed(identifier("DefaultBits"), integer(spec.DefaultBits)))
	}
	if spec.DefaultString != "" {
		entries = append(entries, keyed(identifier("DefaultString"), quoted(spec.DefaultString)))
	}
	if typed {
		return composite(selector(wireID, jsonTypeSpecName), entries...)
	}
	return composite(nil, entries...)
}

// jsonKindExpr maps a runtime wire.JSONKind value to its Go selector expression.
//
// Takes kind (wire.JSONKind) which identifies the JSON representation kind.
//
// Returns ast.Expr which selects the matching wire.JSONKind* constant.
func jsonKindExpr(kind wire.JSONKind) ast.Expr {
	if int(kind) < len(jsonKindNames) && jsonKindNames[kind] != "" {
		return selector(wireID, jsonKindNames[kind])
	}
	return selector(wireID, jsonKindNames[wire.JSONKindUnit])
}

// emitSingleSchemaJSONFile generates JSON helpers for a single schema.
//
// Takes generator (*emitter) which supplies the layout and revision-specific names.
//
// Returns []byte which contains the formatted Go source for this schema.
// Returns error which reports cancellation, output limits or invalid generated syntax.
func emitSingleSchemaJSONFile(generator *emitter) ([]byte, error) {
	root := generator.rootName
	envelopeConstant := generator.internalSymbol("JSONEnvelopePrefix")
	schemaVar := generator.internalSymbol(jsonSchemaSymbol)

	writer := &jsonEmitter{
		syntax:             newSyntax(generator.output, generator.scope.emitRocqDirectives),
		emitRocqDirectives: generator.scope.emitRocqDirectives,
	}
	writer.group(token.CONST)
	writer.valueSpecification(envelopeConstant, nil, quoted(formatJSONEnvelopePrefix("V1", generator.schema)))
	writer.end()

	recordIndices := writer.emitRevisionMethods(generator)
	if generator.multiRoot() {
		generator.forEachRoot(func() {
			writer.emitInspectEntryWrappers(generator.rootName)
			writer.emitInspectJSON(generator.rootName, generator, envelopeConstant, schemaVar, recordIndices[generator.root.Name])
		})
	} else {
		writer.emitInspectEntryWrappers(root)
		writer.emitInspectJSON(root, generator, envelopeConstant, schemaVar, recordIndices[generator.root.Name])
	}

	return writer.formatFile(generator.packageName)
}

// emitLineageJSONFile generates JSON helpers for every revision in a lineage.
//
// Takes l (*lineageEmitter) which supplies the ordered schema revisions.
//
// Returns []byte which contains the formatted Go source for the lineage.
// Returns error which reports cancellation, output limits or invalid generated syntax.
func emitLineageJSONFile(l *lineageEmitter) ([]byte, error) {
	root := l.rootName

	writer := &jsonEmitter{
		syntax:             newSyntax(l.output, l.emitRocqDirectives),
		emitRocqDirectives: l.emitRocqDirectives,
	}
	writer.group(token.CONST)
	for index := range l.revisions {
		suffix := l.revisionSuffix(index)
		prefix := l.revisionInternalPrefix(index)
		writer.valueSpecification(prefix+jsonEnvelopePrefixSymbol, nil, quoted(formatJSONEnvelopePrefix(suffix, l.revisions[index].Schema)))
	}
	writer.end()

	recordIndices := make([]map[string]uint16, len(l.emitters))
	for index := range l.emitters {
		recordIndices[index] = writer.emitRevisionMethods(l.emitters[index])
	}
	if l.multiRoot {
		for _, latestRoot := range l.latestRevision().Schema.RootRecords() {
			writer.emitLineageRootInspect(l, latestRoot.Name, recordIndices, true)
		}
		return writer.formatFile(l.packageName)
	}
	writer.emitLineageRootInspect(l, root, recordIndices, false)
	return writer.formatFile(l.packageName)
}

// formatJSONEnvelopePrefix formats the JSON envelope up to the root payload.
//
// Takes revision (string) which supplies the label for the schema revision.
// Takes definition (*schema.Schema) which supplies the resolved schema identifiers.
//
// Returns string which contains the revision and schema identifiers before the payload.
func formatJSONEnvelopePrefix(revision string, definition *schema.Schema) string {
	return fmt.Sprintf(`{"revision":%q,"schemaCompatibilityID":"0x%016x","schemaFingerprint":"%x","payload":`, revision, definition.CompatibilityID, definition.Fingerprint)
}

// jsonInspectFunction names the exported JSON inspector for a root.
//
// Takes root (string) which names the root record in generated Go.
//
// Returns string which names the generated function.
func jsonInspectFunction(root string) string {
	return lineageAPIInspect + root + jsonSymbol
}

// jsonAppendInspectFunction names the exported JSON inspector that appends to a buffer.
//
// Takes root (string) which names the root record in generated Go.
//
// Returns string which names the generated function.
func jsonAppendInspectFunction(root string) string {
	return "Append" + jsonInspectFunction(root)
}
