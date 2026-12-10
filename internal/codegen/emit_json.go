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
	"math"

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
	builder := newJSONSchemaBuilder(generator)
	j.emitJSONSchemaVar(generator, builder)

	if generator.multiRoot() {
		generator.forEachRoot(func() {
			j.emitRootJSONMethods(generator, builder.recordIndex[generator.root.Name])
		})
	} else {
		j.emitRootJSONMethods(generator, builder.recordIndex[generator.root.Name])
	}
	return builder.recordIndex
}

// emitJSONSchemaVar declares the static wire.JSONSchema variable for generator.
//
// Takes generator (*emitter) which supplies the schema and revision prefix.
// Takes builder (*jsonSchemaBuilder) which encodes records, structs, unions and enums.
func (j *jsonEmitter) emitJSONSchemaVar(generator *emitter, builder *jsonSchemaBuilder) {
	records := builder.buildRecords()
	structs := builder.buildStructs()
	unions := builder.buildUnions()
	enums := builder.buildEnums()

	fields := []ast.Expr{
		keyed(identifier("Records"), composite(arrayOf(nil, selector(wireID, "JSONRecordSpec")), records...)),
	}
	if len(structs) > 0 {
		fields = append(fields, keyed(identifier("Structs"), composite(arrayOf(nil, selector(wireID, "JSONStructSpec")), structs...)))
	}
	if len(unions) > 0 {
		fields = append(fields, keyed(identifier("Unions"), composite(arrayOf(nil, selector(wireID, "JSONUnionSpec")), unions...)))
	}
	if len(enums) > 0 {
		fields = append(fields, keyed(identifier("Enums"), composite(arrayOf(nil, selector(wireID, "JSONEnumSpec")), enums...)))
	}
	if len(builder.types) > 0 {
		fields = append(fields, keyed(identifier("Types"), composite(arrayOf(nil, selector(wireID, jsonTypeSpecName)), builder.types...)))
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
			root+suffix, suffix, prefix+"JSONEnvelopePrefix",
			l.emitters[index].internalSymbol(jsonSchemaSymbol),
			recordIndices[index][l.emitters[index].root.Name],
		)
	}
}

// jsonSchemaBuilder constructs the static wire.JSONSchema literal for one revision.
type jsonSchemaBuilder struct {
	// generator supplies the resolved schema and scoped symbol names.
	generator *emitter

	// recordIndex maps each schema record name (including synthetic maps) to its
	// JSONSchema.Records index.
	recordIndex map[string]uint16

	// structIndex maps each schema struct name to its JSONSchema.Structs index.
	structIndex map[string]uint16

	// unionIndex maps each emitted union name to its JSONSchema.Unions index.
	unionIndex map[string]uint16

	// enumIndex maps each schema enum name to its JSONSchema.Enums index.
	enumIndex map[string]uint16

	// types accumulates nested element wire.JSONTypeSpec entries referenced by arrays and
	// slices.
	types []ast.Expr
}

// newJSONSchemaBuilder builds the lookup tables mapping schema declaration names to
// indices in wire.JSONSchema.
//
// Takes generator (*emitter) which supplies the resolved schema.
//
// Returns *jsonSchemaBuilder ready to build descriptors.
func newJSONSchemaBuilder(generator *emitter) *jsonSchemaBuilder {
	records := make(map[string]uint16, len(generator.schema.Records))
	for index := range generator.schema.Records {
		records[generator.schema.Records[index].Name] = uint16(index)
	}
	structs := make(map[string]uint16, len(generator.schema.Structs))
	for index := range generator.schema.Structs {
		structs[generator.schema.Structs[index].Name] = uint16(index)
	}
	unions := make(map[string]uint16, len(generator.schema.Unions))
	unionCount := uint16(0)
	for index := range generator.schema.Unions {
		declaration := &generator.schema.Unions[index]
		if generator.unionFitsSlabs(declaration) {
			unions[declaration.Name] = unionCount
			unionCount++
		}
	}
	enums := make(map[string]uint16, len(generator.schema.Enums))
	for index := range generator.schema.Enums {
		enums[generator.schema.Enums[index].Name] = uint16(index)
	}
	return &jsonSchemaBuilder{
		generator:   generator,
		recordIndex: records,
		structIndex: structs,
		unionIndex:  unions,
		enumIndex:   enums,
		types:       nil,
	}
}

// buildRecords constructs the wire.JSONRecordSpec slice for every record in the schema.
//
// Returns []ast.Expr which holds one composite literal per schema record.
func (b *jsonSchemaBuilder) buildRecords() []ast.Expr {
	records := make([]ast.Expr, 0, len(b.generator.schema.Records))
	for index := range b.generator.schema.Records {
		record := &b.generator.schema.Records[index]
		fields := b.buildRecordFields(record)
		slot := b.generator.slotConstant(&b.generator.schema.Sections[record.Slot])
		entries := []ast.Expr{
			keyed(identifier("Slot"), identifier(slot)),
			keyed(identifier("Cycle"), signedInteger(recordCycle(record))),
		}
		if len(fields) > 0 {
			entries = append([]ast.Expr{keyed(identifier("Fields"), composite(arrayOf(nil, selector(wireID, "JSONFieldSpec")), fields...))}, entries...)
		}
		if isJSONDepthNode(record) {
			entries = append(entries, keyed(identifier("IsDepthNode"), trueID))
		}
		records = append(records, composite(nil, entries...))
	}
	return records
}

// buildRecordFields encodes all non-deprecated fields of record in declaration order.
//
// Takes record (*schema.RecordDeclaration) which supplies the fields and epochs.
//
// Returns []ast.Expr which holds one wire.JSONFieldSpec literal per live field.
func (b *jsonSchemaBuilder) buildRecordFields(record *schema.RecordDeclaration) []ast.Expr {
	fields := make([]ast.Expr, 0, len(record.Fields))
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		if field.Deprecated {
			continue
		}
		entries := []ast.Expr{
			keyed(identifier(jsonFieldName), quoted(field.Name)),
			keyed(identifier("Type"), b.buildFieldTypeSpec(field)),
		}
		if field.Layout.Offset > 0 {
			entries = append(entries, keyed(identifier("Offset"), integer(field.Layout.Offset)))
		}
		if field.Since > 0 {
			entries = append(entries, keyed(identifier("EpochEnd"), integer(record.Epochs[field.Since].EndOffset)))
		}
		if field.Layout.HasBitmask {
			epoch := &record.Epochs[field.Since]
			entries = append(
				entries,
				keyed(identifier("BitmaskOffset"), integer(epoch.BitmaskOffset)),
				keyed(identifier("BitmaskSize"), integer(epoch.BitmaskSize)),
				keyed(identifier("BitmaskBit"), integer(field.Layout.BitmaskBit)),
				keyed(identifier("HasBitmask"), trueID),
			)
		}
		fields = append(fields, composite(nil, entries...))
	}
	return fields
}

// buildStructs constructs the wire.JSONStructSpec slice for every inline struct.
//
// Returns []ast.Expr which holds one composite literal per schema struct.
func (b *jsonSchemaBuilder) buildStructs() []ast.Expr {
	structs := make([]ast.Expr, 0, len(b.generator.schema.Structs))
	for index := range b.generator.schema.Structs {
		structDecl := &b.generator.schema.Structs[index]
		fields := make([]ast.Expr, 0, len(structDecl.Fields))
		for fieldIndex := range structDecl.Fields {
			field := &structDecl.Fields[fieldIndex]
			entries := []ast.Expr{
				keyed(identifier(jsonFieldName), quoted(field.Name)),
				keyed(identifier("Type"), b.buildTypeSpec(&field.Type, 0, "")),
			}
			if field.Offset > 0 {
				entries = append(entries, keyed(identifier("Offset"), integer(field.Offset)))
			}
			fields = append(fields, composite(nil, entries...))
		}
		entries := []ast.Expr{keyed(identifier("Size"), integer(structDecl.Size))}
		if len(fields) > 0 {
			entries = append([]ast.Expr{keyed(identifier("Fields"), composite(arrayOf(nil, selector(wireID, "JSONFieldSpec")), fields...))}, entries...)
		}
		structs = append(structs, composite(nil, entries...))
	}
	return structs
}

// buildUnions constructs the wire.JSONUnionSpec slice for every emitted union.
//
// Returns []ast.Expr which holds one composite literal per emitted schema union.
func (b *jsonSchemaBuilder) buildUnions() []ast.Expr {
	unions := make([]ast.Expr, 0, len(b.unionIndex))
	for index := range b.generator.schema.Unions {
		declaration := &b.generator.schema.Unions[index]
		if !b.generator.unionFitsSlabs(declaration) {
			continue
		}
		variants := make([]ast.Expr, 0, len(declaration.Variants))
		for variantIndex := range declaration.Variants {
			variant := &declaration.Variants[variantIndex]
			entries := []ast.Expr{
				keyed(identifier(jsonFieldName), quoted(variant.Name)),
				keyed(identifier("Tag"), integer(variant.Tag)),
			}
			if variant.PayloadKind != schema.UnionPayloadUnit {
				entries = append(entries, keyed(identifier("Payload"), b.buildUnionPayloadSpec(variant)))
			}
			variants = append(variants, composite(nil, entries...))
		}
		unions = append(unions, composite(
			nil,
			keyed(identifier("Variants"), composite(arrayOf(nil, selector(wireID, "JSONUnionVariantSpec")), variants...)),
			keyed(identifier("Cycle"), signedInteger(b.generator.unionCycle(declaration))),
		))
	}
	return unions
}

// buildEnums constructs the wire.JSONEnumSpec slice for every schema enumeration.
//
// Returns []ast.Expr which holds one composite literal per schema enum.
func (b *jsonSchemaBuilder) buildEnums() []ast.Expr {
	enums := make([]ast.Expr, 0, len(b.generator.schema.Enums))
	for index := range b.generator.schema.Enums {
		declaration := &b.generator.schema.Enums[index]
		entries := make([]ast.Expr, 0, len(declaration.Values))
		for valueIndex := range declaration.Values {
			item := &declaration.Values[valueIndex]
			entries = append(entries, composite(
				nil,
				keyed(identifier(jsonFieldName), quoted(item.Name)),
				keyed(identifier("Value"), integer(signedBits(item.Value, declaration.Underlying))),
			))
		}
		enums = append(enums, composite(
			nil,
			keyed(identifier(jsonFieldName), quoted(b.generator.scopedType(declaration.Name))),
			keyed(identifier("Entries"), composite(arrayOf(nil, selector(wireID, "JSONEnumEntry")), entries...)),
			keyed(identifier("Underlying"), jsonScalarKindExpr(declaration.Underlying)),
		))
	}
	return enums
}

// buildFieldTypeSpec builds the wire.JSONTypeSpec for one record field, including epoch
// default values and target section slots.
//
// Takes field (*schema.FieldDeclaration) which declares the record field.
//
// Returns ast.Expr which builds a wire.JSONTypeSpec composite literal.
func (b *jsonSchemaBuilder) buildFieldTypeSpec(field *schema.FieldDeclaration) ast.Expr {
	switch field.Type.Kind {
	case schema.TypeSlice:
		section, ok := b.generator.schema.SectionByID(field.TargetSectionID)
		if !ok {
			b.generator.fail("missing slice section for " + field.Name)
			return composite(selector(wireID, jsonTypeSpecName))
		}
		elementIndex := b.appendTypeSpec(field.Type.Element)
		entries := []ast.Expr{
			keyed(identifier(jsonKindFieldName), selector(wireID, "JSONKindSlice")),
			keyed(identifier(jsonTargetIndexFieldName), integer(elementIndex)),
			keyed(identifier("TargetSlot"), identifier(b.generator.slotConstant(section))),
		}
		if section.IsReferenceVector {
			entries = append(entries, keyed(identifier("IsRefVector"), trueID))
		}
		return composite(selector(wireID, jsonTypeSpecName), entries...)
	case schema.TypeMap:
		mapRecord, ok := b.generator.isRecord(field.DesugaredRecord)
		if !ok {
			b.generator.fail("missing desugared map record " + field.DesugaredRecord)
			return composite(selector(wireID, jsonTypeSpecName))
		}
		slot := b.generator.slotConstant(&b.generator.schema.Sections[mapRecord.Slot])
		return composite(
			selector(wireID, jsonTypeSpecName),
			keyed(identifier(jsonKindFieldName), selector(wireID, "JSONKindMap")),
			keyed(identifier(jsonTargetIndexFieldName), integer(b.recordIndex[mapRecord.Name])),
			keyed(identifier("TargetSlot"), identifier(slot)),
		)
	default:
		defaultBits, defaultString := b.fieldDefault(field)
		return b.buildTypeSpec(&field.Type, defaultBits, defaultString)
	}
}

// buildTypeSpec builds a wire.JSONTypeSpec composite literal for expression.
//
// Takes expression (*schema.TypeExpression) which describes the wire value type.
// Takes defaultBits (uint64) which holds the raw default bits for an epoch scalar or
// enum.
// Takes defaultString (string) which holds the default string for an epoch string field.
//
// Returns ast.Expr which builds a wire.JSONTypeSpec composite literal.
func (b *jsonSchemaBuilder) buildTypeSpec(expression *schema.TypeExpression, defaultBits uint64, defaultString string) ast.Expr {
	var entries []ast.Expr
	switch expression.Kind {
	case schema.TypeScalar:
		entries = append(entries, keyed(identifier(jsonKindFieldName), jsonScalarKindExpr(expression.Scalar)))
	case schema.TypeString:
		entries = append(entries, keyed(identifier(jsonKindFieldName), selector(wireID, "JSONKindString")))
	case schema.TypeBytes:
		entries = append(entries, keyed(identifier(jsonKindFieldName), selector(wireID, "JSONKindBytes")))
	case schema.TypeArray:
		elementIndex := b.appendTypeSpec(expression.Element)
		elemStride := inlineWireSize(b.generator, expression.Element)
		entries = append(
			entries,
			keyed(identifier(jsonKindFieldName), selector(wireID, "JSONKindArray")),
			keyed(identifier("ArrayLen"), integer(expression.ArrayLength)),
			keyed(identifier("ElemStride"), integer(elemStride)),
			keyed(identifier(jsonTargetIndexFieldName), integer(elementIndex)),
		)
	case schema.TypeNamed:
		entries = b.appendNamedTypeSpec(entries, expression)
	case schema.TypeSlice, schema.TypeMap:
	}
	if defaultBits != 0 {
		entries = append(entries, keyed(identifier("DefaultBits"), integer(defaultBits)))
	}
	if defaultString != "" {
		entries = append(entries, keyed(identifier("DefaultString"), quoted(defaultString)))
	}
	return composite(selector(wireID, jsonTypeSpecName), entries...)
}

// appendNamedTypeSpec adds Kind, TargetIndex and Optional entries for a named type.
//
// Takes entries ([]ast.Expr) which holds existing keyed fields.
// Takes expression (*schema.TypeExpression) which names an enum, struct, union or record.
//
// Returns []ast.Expr which holds entries extended with the named type fields.
func (b *jsonSchemaBuilder) appendNamedTypeSpec(entries []ast.Expr, expression *schema.TypeExpression) []ast.Expr {
	if enumIdx, ok := b.enumIndex[expression.Name]; ok {
		return append(entries, keyed(identifier(jsonKindFieldName), selector(wireID, "JSONKindEnum")), keyed(identifier(jsonTargetIndexFieldName), integer(enumIdx)))
	}
	if structIdx, ok := b.structIndex[expression.Name]; ok {
		return append(entries, keyed(identifier(jsonKindFieldName), selector(wireID, "JSONKindStruct")), keyed(identifier(jsonTargetIndexFieldName), integer(structIdx)))
	}
	if unionIdx, ok := b.unionIndex[expression.Name]; ok {
		return append(entries, keyed(identifier(jsonKindFieldName), selector(wireID, "JSONKindUnion")), keyed(identifier(jsonTargetIndexFieldName), integer(unionIdx)))
	}
	if recordIdx, ok := b.recordIndex[expression.Name]; ok {
		entries = append(entries, keyed(identifier(jsonKindFieldName), selector(wireID, "JSONKindRecord")), keyed(identifier(jsonTargetIndexFieldName), integer(recordIdx)))
		if expression.Optional {
			entries = append(entries, keyed(identifier("Optional"), trueID))
		}
		return entries
	}
	b.generator.fail("unknown JSON named type " + expression.Name)
	return entries
}

// buildUnionPayloadSpec builds the wire.JSONTypeSpec for a non-unit union variant.
//
// Takes variant (*schema.UnionVariant) which describes the variant payload.
//
// Returns ast.Expr which builds a wire.JSONTypeSpec composite literal.
func (b *jsonSchemaBuilder) buildUnionPayloadSpec(variant *schema.UnionVariant) ast.Expr {
	switch variant.PayloadKind {
	case schema.UnionPayloadScalar:
		return composite(selector(wireID, jsonTypeSpecName), keyed(identifier(jsonKindFieldName), jsonScalarKindExpr(variant.Payload.Scalar)))
	case schema.UnionPayloadEnum:
		return composite(
			selector(wireID, jsonTypeSpecName),
			keyed(identifier(jsonKindFieldName), selector(wireID, "JSONKindEnum")),
			keyed(identifier(jsonTargetIndexFieldName), integer(b.enumIndex[variant.Payload.Name])),
		)
	case schema.UnionPayloadString:
		return composite(selector(wireID, jsonTypeSpecName), keyed(identifier(jsonKindFieldName), selector(wireID, "JSONKindString")))
	case schema.UnionPayloadBytes:
		return composite(selector(wireID, jsonTypeSpecName), keyed(identifier(jsonKindFieldName), selector(wireID, "JSONKindBytes")))
	case schema.UnionPayloadRecord:
		return composite(
			selector(wireID, jsonTypeSpecName),
			keyed(identifier(jsonKindFieldName), selector(wireID, "JSONKindRecord")),
			keyed(identifier(jsonTargetIndexFieldName), integer(b.recordIndex[variant.Payload.Name])),
		)
	case schema.UnionPayloadUnit:
	}
	return composite(selector(wireID, jsonTypeSpecName))
}

// appendTypeSpec appends a nested element wire.JSONTypeSpec to b.types and returns its
// index.
//
// Takes expression (*schema.TypeExpression) which describes the element type.
//
// Returns uint16 which indexes the appended element in wire.JSONSchema.Types.
func (b *jsonSchemaBuilder) appendTypeSpec(expression *schema.TypeExpression) uint16 {
	spec := b.buildTypeSpec(expression, 0, "")
	if lit, ok := spec.(*ast.CompositeLit); ok {
		lit.Type = nil
	}
	index := safeUint16(len(b.types))
	b.types = append(b.types, spec)
	return index
}

// fieldDefault extracts the raw default bits or default string for an epoch field.
//
// Takes field (*schema.FieldDeclaration) which declares the field and its default value.
//
// Returns bits (uint64) which holds the zero-extended scalar or enum default bit pattern.
// Returns text (string) which holds the default string value.
func (b *jsonSchemaBuilder) fieldDefault(field *schema.FieldDeclaration) (bits uint64, text string) {
	literal := field.Default
	switch literal.Kind {
	case schema.DefaultBool:
		if literal.BoolValue {
			return 1, ""
		}
		return 0, ""
	case schema.DefaultInt:
		return signedBits(literal.IntValue, field.Type.Scalar), ""
	case schema.DefaultUint:
		return maskScalarBits(literal.UintValue, field.Type.Scalar), ""
	case schema.DefaultFloat:
		return floatDefaultBits(field.Type.Scalar, literal.FloatValue, field.RawIEEE754), ""
	case schema.DefaultEnum:
		if enumDecl, ok := b.generator.isEnum(field.Type.Name); ok {
			for index := range enumDecl.Values {
				if enumDecl.Values[index].Name == literal.EnumValue {
					return signedBits(enumDecl.Values[index].Value, enumDecl.Underlying), ""
				}
			}
		}
		return 0, ""
	case schema.DefaultString:
		return 0, literal.StringValue
	case schema.DefaultNone:
		return 0, ""
	}
	return 0, ""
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
			emitInspectJSON(writer, generator.rootName, generator, envelopeConstant, schemaVar, recordIndices[generator.root.Name])
		})
	} else {
		writer.emitInspectEntryWrappers(root)
		emitInspectJSON(writer, root, generator, envelopeConstant, schemaVar, recordIndices[generator.root.Name])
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
		writer.valueSpecification(prefix+"JSONEnvelopePrefix", nil, quoted(formatJSONEnvelopePrefix(suffix, l.revisions[index].Schema)))
	}
	writer.end()

	recordIndices := make([]map[string]uint16, len(l.emitters))
	for index := range l.emitters {
		recordIndices[index] = writer.emitRevisionMethods(l.emitters[index])
	}
	writer.emitInspectEntryWrappers(root)

	if writer.emitRocqDirectives {
		writer.rocqLine("ensures maxJSONBytes > 0 && result.1 == nil ==> len(result.0) - len(destination) <= maxJSONBytes claim=P-LINEAGE-CANONICAL")
	}
	writer.beginFunction(
		jsonAppendInspectFunction(root), nil,
		signature(
			parameters(parameter(byteSliceType(), destinationID.Name, bufferID.Name), parameterLimits(), parameter(intID, maxJSONBytesID.Name), parameterSalt()),
			parameters(parameter(byteSliceType()), parameter(errorID)),
		),
	)
	writer.begin(when(binaryExpression(maxJSONBytesID, token.LEQ, integer(0))))
	writer.add(set(maxJSONBytesID, token.ASSIGN, wireDefaultMaxJSONBytes))
	writer.end()
	writer.add(returnIf(binaryExpression(lengthOf(saltID), token.GTR, integer(1)), nilID, wireErrInvalidValue))
	fallbackLimits := identifier(symbolFallbackLimits)
	activeLimits := identifier(symbolActiveLimits)
	writer.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	writer.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, limitsID, unary(token.AND, fallbackLimits))))
	writer.add(local(token.VAR, headerID.Name, wireHeader))
	writer.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	writer.begin(when(errNotNil()))
	writer.add(giveBack(nilID, errID))
	writer.end()
	writer.add(set(activeSaltID, token.DEFINE, invoke(identifier(l.sharedSymbol("ActiveSalt")), saltID)))
	writer.begin(switchOn(nil, invoke(identifier(l.sharedSymbol("MatchRevision")), unary(token.AND, headerID), activeLimits, activeSaltID)))
	writer.emitLineageInspectCases(l, recordIndices)
	writer.cases()
	writer.add(giveBack(nilID, wireErrSchemaMismatch))
	writer.end()
	writer.end()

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

// emitInspectJSON generates the inspection entry point for a single schema.
//
// Takes writer (*jsonEmitter) which receives the generated JSON inspection declarations.
// Takes root (string) which names the root record in generated Go.
// Takes generator (*emitter) which supplies the layout and revision-specific names.
// Takes envelopeConstant (string) which names the precomputed JSON prefix for the schema.
// Takes schemaVar (string) which names the revision's static wire.JSONSchema variable.
// Takes rootRecordIndex (uint16) which indexes the root in wire.JSONSchema.Records.
func emitInspectJSON(writer *jsonEmitter, root string, generator *emitter, envelopeConstant, schemaVar string, rootRecordIndex uint16) {
	if writer.emitRocqDirectives {
		writer.rocqLine("ensures maxJSONBytes > 0 && result.1 == nil ==> len(result.0) - len(destination) <= maxJSONBytes claim=P-LINEAGE-CANONICAL")
	}
	writer.beginFunction(
		jsonAppendInspectFunction(root), nil,
		signature(
			parameters(parameter(byteSliceType(), destinationID.Name, bufferID.Name), parameterLimits(), parameter(intID, maxJSONBytesID.Name), parameterSalt()),
			parameters(parameter(byteSliceType()), parameter(errorID)),
		),
	)
	writer.begin(when(binaryExpression(maxJSONBytesID, token.LEQ, integer(0))))
	writer.add(set(maxJSONBytesID, token.ASSIGN, wireDefaultMaxJSONBytes))
	writer.end()
	writer.add(returnIf(binaryExpression(lengthOf(saltID), token.GTR, integer(1)), nilID, wireErrInvalidValue))
	fallbackLimits := identifier(symbolFallbackLimits)
	activeLimits := identifier(symbolActiveLimits)
	writer.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	writer.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, limitsID, unary(token.AND, fallbackLimits))))
	writer.add(local(token.VAR, headerID.Name, wireHeader))
	writer.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	writer.begin(when(errNotNil()))
	writer.add(giveBack(nilID, errID))
	writer.end()
	writer.add(local(token.VAR, identityID.Name, pointerTo(identifier(generator.identityTypeName()))))
	writer.begin(when(binaryExpression(binaryExpression(lengthOf(saltID), token.GTR, integer(0)), token.LAND, binaryExpression(lengthOf(indexed(saltID, integer(0))), token.GTR, integer(0)))))
	computedID := identifier("computedIdentity")
	writer.add(set(computedID, token.DEFINE, invoke(identifier("New"+generator.identityTypeName()), indexed(saltID, integer(0)))))
	writer.add(set(identityID, token.ASSIGN, unary(token.AND, computedID)))
	writer.end()
	writer.add(local(token.VAR, viewID.Name, identifier(root+viewSuffix)))
	writer.add(set(errID, token.ASSIGN, invoke(
		identifier(generator.openWithHeaderFunctionName()), bufferID, unary(token.AND, headerID), activeLimits, identityID, unary(token.AND, viewID),
	)))
	writer.begin(when(errNotNil()))
	writer.add(giveBack(nilID, errID))
	writer.end()
	writer.emitInspectEnvelopeAndPayload(root, "V1", envelopeConstant, schemaVar, rootRecordIndex)
	writer.end()
}

// jsonScalarKindExpr maps a schema scalar kind to its wire.JSONKind constant.
//
// Takes kind (schema.ScalarKind) which identifies the scalar representation.
//
// Returns ast.Expr which selects wire.JSONKind*.
func jsonScalarKindExpr(kind schema.ScalarKind) ast.Expr {
	switch kind {
	case schema.ScalarBool:
		return selector(wireID, "JSONKindBool")
	case schema.ScalarU8:
		return selector(wireID, "JSONKindU8")
	case schema.ScalarI8:
		return selector(wireID, "JSONKindI8")
	case schema.ScalarU16:
		return selector(wireID, "JSONKindU16")
	case schema.ScalarI16:
		return selector(wireID, "JSONKindI16")
	case schema.ScalarU32:
		return selector(wireID, "JSONKindU32")
	case schema.ScalarI32:
		return selector(wireID, "JSONKindI32")
	case schema.ScalarU64:
		return selector(wireID, "JSONKindU64")
	case schema.ScalarI64:
		return selector(wireID, "JSONKindI64")
	case schema.ScalarF32:
		return selector(wireID, "JSONKindF32")
	case schema.ScalarF64:
		return selector(wireID, "JSONKindF64")
	case schema.ScalarNone:
	}
	return selector(wireID, "JSONKindUnit")
}

// signedBits returns the zero-extended two's complement wire bit pattern for value.
//
// Takes value (int64) which holds the signed integer or enum value.
// Takes kind (schema.ScalarKind) which selects the wire width.
//
// Returns uint64 which holds value's masked wire bits.
func signedBits(value int64, kind schema.ScalarKind) uint64 {
	return maskScalarBits(uint64(value), kind) //nolint:gosec // G115: intentional two's complement wire bit pattern
}

// safeUint16 clamps a slice length to uint16 without overflow.
//
// Takes value (int) which holds a non-negative slice length.
//
// Returns uint16 which holds value clamped to [0, math.MaxUint16].
func safeUint16(value int) uint16 {
	return uint16(min(max(value, 0), math.MaxUint16))
}

// maskScalarBits zero-extends raw scalar bits to the wire width of kind.
//
// Takes bits (uint64) which holds the raw integer bit pattern.
// Takes kind (schema.ScalarKind) which selects the wire width.
//
// Returns uint64 which holds bits masked to the wire width of kind.
func maskScalarBits(bits uint64, kind schema.ScalarKind) uint64 {
	const (
		mask8  uint64 = 0xff
		mask16 uint64 = 0xffff
		mask32 uint64 = 0xffffffff
	)
	switch kind {
	case schema.ScalarBool, schema.ScalarU8, schema.ScalarI8:
		return bits & mask8
	case schema.ScalarU16, schema.ScalarI16:
		return bits & mask16
	case schema.ScalarU32, schema.ScalarI32, schema.ScalarF32:
		return bits & mask32
	case schema.ScalarU64, schema.ScalarI64, schema.ScalarF64, schema.ScalarNone:
		return bits
	}
	return bits
}

// floatDefaultBits encodes a floating-point schema default as raw IEEE 754 bits.
//
// Takes kind (schema.ScalarKind) which selects float32 or float64.
// Takes value (float64) which supplies the default value.
// Takes rawIEEE (bool) which preserves raw NaN/negative-zero bit patterns.
//
// Returns uint64 which holds the wire bit pattern of value.
func floatDefaultBits(kind schema.ScalarKind, value float64, rawIEEE bool) uint64 {
	if kind == schema.ScalarF32 {
		if rawIEEE {
			return uint64(math.Float32bits(float32(value)))
		}
		return uint64(wire.CanonicalF32Bits(float32(value)))
	}
	if rawIEEE {
		return math.Float64bits(value)
	}
	return wire.CanonicalF64Bits(value)
}

// inlineWireSize computes the wire byte width of an inline array element type.
//
// Takes generator (*emitter) which resolves named enum and struct declarations.
// Takes expression (*schema.TypeExpression) which describes the inline element.
//
// Returns uint32 which gives the wire byte width of one element.
func inlineWireSize(generator *emitter, expression *schema.TypeExpression) uint32 {
	if expression == nil {
		return 0
	}
	switch expression.Kind {
	case schema.TypeScalar:
		return expression.Scalar.Size()
	case schema.TypeArray:
		return expression.ArrayLength * inlineWireSize(generator, expression.Element)
	case schema.TypeNamed:
		if enumDecl, ok := generator.isEnum(expression.Name); ok {
			return enumDecl.Underlying.Size()
		}
		if structDecl, ok := generator.isStruct(expression.Name); ok {
			return structDecl.Size
		}
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap:
	}
	return 0
}

// signedInteger builds a signed integer literal AST expression (supporting negative
// values via unary minus).
//
// Takes value (int) which supplies the signed integer.
//
// Returns ast.Expr which represents value in Go syntax.
func signedInteger(value int) ast.Expr {
	if value < 0 {
		return unary(token.SUB, integer(-value))
	}
	return integer(value)
}
