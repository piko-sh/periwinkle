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
	// maxRetainedEncoderElements caps each scratch slice's capacity after a failed or
	// oversized encode.
	maxRetainedEncoderElements = 1 << 16

	// symbolResetSlice names wire.ResetSlice in generated Reset methods.
	symbolResetSlice = "ResetSlice"

	// symbolLimitsField names EncodeOptions.Limits in generated encoders.
	symbolLimitsField = "Limits"
)

// schemaHasFixedVectors reports whether the schema declares any fixed-width vector
// section.
//
// Returns bool which is true when at least one section is a fixed vector.
func (e *emitter) schemaHasFixedVectors() bool {
	for index := range e.schema.Sections {
		if e.schema.Sections[index].Kind == wire.SectionKindFixedVector {
			return true
		}
	}
	return false
}

// anyVariableRoot reports whether any root in the schema needs a variable frame layout.
//
// Returns bool which is true when at least one root is not a fixed root.
func (e *emitter) anyVariableRoot() bool {
	if !e.multiRoot() {
		return !e.fixedRoot()
	}
	savedRoot, savedName := e.root, e.rootName
	variable := false
	for _, root := range e.roots {
		e.root = root
		e.rootName = e.scopedType(root.Name)
		if !e.fixedRoot() {
			variable = true
			break
		}
	}
	e.root, e.rootName = savedRoot, savedName
	return variable
}

// emitEncoder declares the reusable encoders and their shared helpers.
func (e *emitter) emitEncoder() {
	if !e.scope.surface.verifier() && e.anyVariableRoot() {
		e.emitSectionSpecs()
	}
	if e.scope.emitSharedHelpers && schemaHasCyclicDAG(e.schema) {
		e.group(token.CONST)
		e.valueSpecification(e.symbolDAGFinishedBit(), uint32ID, literalOf(token.INT, "0x80000000"))
		e.end()
	}
	e.directRecordSlices = e.findDirectRecordSlices()
	e.stringSlots = e.planStringSlots()
	e.emitSyntheticMapEntryTypes()
	e.emitDAGRootEntryTypes()
	encoderStruct := e.emitEncoderStruct()
	e.emitEncoderReset()
	e.emitEncoderHelpers()
	if e.multiRoot() || !e.fixedRoot() {
		e.emitEncoderReleaseOversized(encoderStruct)
		e.emitEncoderPlan()
	}
	e.emitEncoderWrite()
	if e.multiRoot() {
		e.forEachRoot(e.emitRootEncoder)
		return
	}
	e.emitEncoderWriteFrame()
	e.emitEncoderMainMethod()
	if e.scope.surface.builder() {
		e.emitBuilder()
	}
}

// emitRootEncoder emits one root's encoder and builder in a multi-root schema.
//
// A fixed root needs no queues or slab buffers from the shared encoder.
func (e *emitter) emitRootEncoder() {
	encoderType := e.rootName + encoderSuffix
	if e.fixedRoot() {
		e.beginType(encoderType, structOf(nil), false)
		if e.scope.surface.verifyOnEncode() {
			e.member(parameter(pointerTo(wireVerifyLimits), limitsID.Name))
		}
		e.end()
		e.function(symbolReset, encoderReceiver(encoderType), signature(nil, nil), blockOf())
		e.emitWriteRecord(encoderType, e.root)
	} else {
		e.beginType(encoderType, structOf(nil), false)
		e.member(parameter(identifier(e.encoderCoreType())))
		e.end()
		if e.recordNeedsPlan(e.root) {
			e.emitPlanRecord(encoderType, e.root)
		}
		e.emitPlanEntry(encoderType)
		e.emitWriteRecord(encoderType, e.root)
		e.emitWriteOrchestrator(encoderType)
	}
	emitSharedHelpers := e.scope.emitSharedHelpers
	e.scope.emitSharedHelpers = emitSharedHelpers && e.root == e.roots[0]
	e.emitEncoderWriteFrame()
	e.scope.emitSharedHelpers = emitSharedHelpers
	e.emitEncoderMainMethod()
	if e.scope.surface.builder() {
		e.emitBuilder()
	}
}

// recordFixedStringCount counts non-deprecated string and string-bearing union fields.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
//
// Returns int which counts fixed string slots in the record.
func (e *emitter) recordFixedStringCount(record *schema.RecordDeclaration) int {
	if !e.hasString {
		return 0
	}
	count := 0
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated {
			continue
		}
		if field.Type.Kind == schema.TypeString {
			count++
			continue
		}
		if field.Type.Kind == schema.TypeNamed {
			if unionDeclaration, ok := e.isUnion(field.Type.Name); ok && unionHasStringVariant(unionDeclaration) {
				count++
			}
		}
	}
	return count
}

// writeFixedStringCount counts the string references a writer can read as a fixed array.
//
// Optional strings, string-bearing unions and string slices make the count variable. The
// writer also uses a cursor for fewer than two references.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
//
// Returns int which counts the references per record.
// Returns bool which is true when the write step can read them through one fixed-size
// array.
func (e *emitter) writeFixedStringCount(record *schema.RecordDeclaration) (int, bool) {
	if !e.hasString {
		return 0, false
	}
	count := 0
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated {
			continue
		}
		if e.fieldReadsVaryingStrings(field) {
			return 0, false
		}
		if field.Type.Kind == schema.TypeString {
			count++
		}
	}
	return count, count > 1
}

// fieldReadsVaryingStrings reports whether the write step reads a number of string
// references for field that depends on its value.
//
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
//
// Returns bool which is true for optional strings, string-bearing unions and string
// slices.
func (e *emitter) fieldReadsVaryingStrings(field *schema.FieldDeclaration) bool {
	switch field.Type.Kind {
	case schema.TypeString:
		return field.Layout.HasBitmask
	case schema.TypeNamed:
		unionDeclaration, ok := e.isUnion(field.Type.Name)
		return ok && unionHasStringVariant(unionDeclaration)
	case schema.TypeSlice:
		return field.Type.Element != nil && field.Type.Element.Kind == schema.TypeString
	default:
		return false
	}
}

// recordUsesStringReferencesSlice checks whether the encoder needs scratch storage for
// string references.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
//
// Returns bool which reports whether the encoder needs a string reference slice.
func (e *emitter) recordUsesStringReferencesSlice(record *schema.RecordDeclaration) bool {
	if !e.hasString {
		return false
	}
	if isDirectRoot(record) {
		return recordHasSliceOf(record, schema.TypeString)
	}
	return e.recordFixedStringCount(record) > 0 || recordHasSliceOf(record, schema.TypeString)
}

// schemaUsesDAGMapKeys reports whether DAG traversal needs sorted map keys.
//
// Returns bool which reports whether graph traversal needs a key buffer.
func (e *emitter) schemaUsesDAGMapKeys() bool {
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if record.Synthetic && record.InCyclicSCC && e.schema.SCCs[record.SCCIndex].AnchorGraph == schema.GraphDAG {
			return true
		}
	}
	return false
}

// schemaHasEncoderOwnedCursor reports whether the encoder tracks owned slices in order.
//
// Returns bool which reports whether encoding needs owned record cursors.
func (e *emitter) schemaHasEncoderOwnedCursor() bool {
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		if section.Kind == wire.SectionKindFixedVector {
			return true
		}
		if section.Kind == wire.SectionKindRecordTable && section.RecordIndex >= 0 {
			record := &e.schema.Records[section.RecordIndex]
			if !record.IsRoot && (record.Graph == schema.GraphOwned || record.Graph == schema.GraphTree) {
				return true
			}
		}
	}
	return false
}

// emitSyntheticMapEntryTypes emits unexported key/value entry structs for synthetic maps.
func (e *emitter) emitSyntheticMapEntryTypes() {
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if !record.Synthetic {
			continue
		}
		valueField := &record.Fields[1]
		valueType, valueSize, valueAlignment, valuePointer := e.dtoMapValueType(&valueField.Type)
		if valueField.Type.Kind == schema.TypeNamed {
			if target, ok := e.isRecord(valueField.Type.Name); ok && target.Graph != schema.GraphDAG && target.Graph != schema.GraphShared {
				valueSize, valueAlignment, valuePointer = e.goRecordMetrics(target)
			}
		}
		specifications := []goFieldSpecification{
			{name: "key", typeName: "string", declarationIndex: 0, size: size16, alignment: alignment8, pointerBytes: size8},
			{name: "value", typeName: valueType, declarationIndex: 1, size: valueSize, alignment: valueAlignment, pointerBytes: valuePointer},
		}
		if e.mapEntryIsTreeEdge(record) {
			specifications = append(specifications, goFieldSpecification{
				name: mapEntryTreeIndex, typeName: "uint32", declarationIndex: 2, size: size4, alignment: alignment4, pointerBytes: 0,
			})
		}
		sortGoFieldSpecifications(specifications)
		e.beginType(e.internalSymbol("MapEntry_"+record.Name), structOf(nil), false)
		for _, specification := range specifications {
			e.member(parameter(e.expression(specification.typeName), specification.name))
		}
		e.end()
	}
}

// mapEntryIsTreeEdge reports whether a map value is a required tree edge.
//
// The queue can move as it grows, so the writer needs the breadth-first index stored in
// the entry.
//
// Takes record (*schema.RecordDeclaration) which is the synthetic map record.
//
// Returns bool which reports whether the entry carries a treeIndex field.
func (e *emitter) mapEntryIsTreeEdge(record *schema.RecordDeclaration) bool {
	if !record.Synthetic || len(record.Fields) < 2 {
		return false
	}
	valueField := &record.Fields[1]
	if valueField.Type.Kind != schema.TypeNamed || valueField.Type.Optional {
		return false
	}
	target, ok := e.isRecord(valueField.Type.Name)
	return ok && isTreeEdge(record, target)
}

// treeHasMapNodes reports whether any map in a tree stores nodes by value.
//
// Each queued node is a copy, so repeated visits can only be detected by map identity.
//
// Takes anchor (*schema.RecordDeclaration) which is the anchor of the tree.
//
// Returns bool which reports whether such a map exists.
func (e *emitter) treeHasMapNodes(anchor *schema.RecordDeclaration) bool {
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if record.SCCIndex == anchor.SCCIndex && e.mapEntryIsTreeEdge(record) {
			return true
		}
	}
	return false
}

// emitDAGRootEntryTypes emits unexported external root entry types for cyclic @dag
// components.
func (e *emitter) emitDAGRootEntryTypes() {
	for index := range e.schema.SCCs {
		component := &e.schema.SCCs[index]
		if !component.IsCyclic || component.AnchorGraph != schema.GraphDAG {
			continue
		}
		vertices := e.dagVertexRecords(component)
		anchor := vertices[0]
		e.beginType(e.internalSymbol("DAGRoot_"+anchor.Name), structOf(nil), false)
		for _, record := range vertices {
			e.member(parameter(pointerTo(identifier(e.scopedType(record.Name))), "pointer_"+record.Name))
		}
		e.member(parameter(uint8ID, "kind"))
		e.end()
	}
}

// emitEncoderStruct groups pointer fields to shorten the region scanned by the GC.
//
// The value writer ends in only a few bytes without pointers, so it comes before the
// string table, whose pointer-free tail is large.
//
// Returns *ast.StructType which holds the declared encoder fields.
func (e *emitter) emitEncoderStruct() *ast.StructType {
	encoderStruct := structOf(nil)
	e.beginType(e.encoderCoreType(), encoderStruct, false)
	if !e.multiRoot() && e.fixedRoot() {
		if e.scope.surface.verifyOnEncode() {
			e.member(parameter(pointerTo(wireVerifyLimits), limitsID.Name))
		}
		e.end()
		return encoderStruct
	}
	if e.scope.surface.verifyOnEncode() {
		e.member(parameter(pointerTo(wireVerifyLimits), limitsID.Name))
		if e.encoderUsesPlanLimits() {
			e.member(parameter(pointerTo(wireVerifyLimits), planLimitsField))
		}
	}
	e.emitEncoderMapFields()
	e.emitEncoderQueueFields()
	e.emitEncoderCyclicComponentSliceFields()
	e.emitEncoderFixedVectorSliceFields()
	e.emitEncoderTreeOwnedFields()
	if e.schemaUsesDAGMapKeys() {
		e.member(parameter(stringSliceType(), "mapKeys"))
	}
	if e.schema.UsesValue {
		e.member(parameter(wireValueWriterType, symbolValueWriter))
	}
	if e.hasString {
		e.member(parameter(selector(wireID, "StringTable"), encoderStringTable.Sel.Name))
	}
	if e.hasBlob {
		e.member(parameter(uint64ID, "blobBytes"))
		e.member(parameter(uint64ID, "blobCount"))
	}
	if e.schema.UsesValue {
		e.member(parameter(wireValueCountsType, symbolValueCounts))
	}
	e.emitEncoderFixedVectorCountFields()
	if slots := e.maxRootStringSlots(); slots > 0 {
		e.member(parameter(arrayOf(integer(slots), uint32ID), rootStringReferencesID.Name))
	}
	e.member(parameter(boolID, encoderInUse.Sel.Name))
	e.end()
	return encoderStruct
}

// emitEncoderMapFields emits reusable map fields for @shared, @tree, and @dag records.
func (e *emitter) emitEncoderMapFields() {
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if record.Synthetic {
			continue
		}
		if record.Graph == schema.GraphShared && !e.isDAGVertex(record) {
			e.member(parameter(mapOf(pointerTo(identifier(e.scopedType(record.Name))), uint32ID), "sharedReference_"+record.Name))
		}
		if record.IsSCCAnchor && record.Graph == schema.GraphTree {
			e.emitTreeEncoderMapFields(record)
		}
	}
	for index := range e.schema.SCCs {
		component := &e.schema.SCCs[index]
		if !component.IsCyclic || component.AnchorGraph != schema.GraphDAG {
			continue
		}
		for _, record := range e.dagVertexRecords(component) {
			scopedRecord := e.scopedType(record.Name)
			e.member(parameter(mapOf(pointerTo(identifier(scopedRecord)), uint32ID), dagIDPrefix+record.Name))
			e.member(parameter(mapOf(pointerTo(identifier(scopedRecord)), uint32ID), dagReferencePrefix+record.Name))
		}
	}
}

// emitEncoderQueueFields emits per-record pending queues and string reference slices.
func (e *emitter) emitEncoderQueueFields() {
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if !isDirectRoot(record) && e.directRecordSlices[record.Name] == nil {
			if record.Synthetic {
				e.member(parameter(arrayOf(nil, identifier(e.internalSymbol("MapEntry_"+record.Name))), queuePrefix+record.Name))
			} else {
				e.member(parameter(arrayOf(nil, pointerTo(identifier(e.scopedType(record.Name)))), queuePrefix+record.Name))
			}
		}
		if e.recordUsesStringReferencesSlice(record) {
			e.member(parameter(uint32SliceType(), stringReferencesPrefix+record.Name))
		}
	}
}

// emitEncoderCyclicComponentSliceFields emits reusable depth-first scratch slices for
// cyclic @dag components.
func (e *emitter) emitEncoderCyclicComponentSliceFields() {
	for index := range e.schema.SCCs {
		component := &e.schema.SCCs[index]
		if !component.IsCyclic || component.AnchorGraph != schema.GraphDAG {
			continue
		}
		vertices := e.dagVertexRecords(component)
		anchor := vertices[0]
		e.member(parameter(arrayOf(nil, identifier(e.internalSymbol("DAGRoot_"+anchor.Name))), dagRootsPrefix+anchor.Name))
		e.member(parameter(selector(wireID, "DAGEncodeGraph"), dagGraphPrefix+anchor.Name))
		for _, record := range vertices {
			scopedRecord := e.scopedType(record.Name)
			e.member(parameter(arrayOf(nil, pointerTo(identifier(scopedRecord))), dagPointersPrefix+record.Name))
			e.member(parameter(arrayOf(nil, pointerTo(identifier(scopedRecord))), dagPostPrefix+record.Name))
		}
	}
}

// emitEncoderFixedVectorSliceFields declares queues for sorted references, blobs, sorted
// structs and unions.
func (e *emitter) emitEncoderFixedVectorSliceFields() {
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		if section.Kind != wire.SectionKindFixedVector || section.ElementType == nil {
			continue
		}
		if target := e.sortedReferenceTarget(section); target != nil {
			e.member(parameter(arrayOf(nil, pointerTo(identifier(e.scopedType(target.Name)))), sortedReferencesPrefix+section.Name))
			continue
		}
		if section.ElementType.Kind == schema.TypeBytes {
			e.member(parameter(arrayOf(nil, byteSliceType()), vectorBlobsPrefix+section.Name))
			continue
		}
		if section.ElementType.Kind == schema.TypeValue {
			e.member(parameter(arrayOf(nil, selector(wireID, "Value")), vectorValuesPrefix+section.Name))
			continue
		}
		if section.ElementType.Kind == schema.TypeNamed {
			e.emitNamedFixedVectorSliceField(section)
		}
	}
}

// emitNamedFixedVectorSliceField declares encoder scratch slices for sorted structs and
// unions stored in a fixed vector.
//
// Takes section (*schema.ResolvedSection) which describes the fixed vector.
func (e *emitter) emitNamedFixedVectorSliceField(section *schema.ResolvedSection) {
	if structDeclaration, found := e.isStruct(section.ElementType.Name); found && structDeclaration.SortedBy != "" && structDeclaration.SortedByFieldIndex >= 0 {
		e.member(parameter(arrayOf(nil, identifier(e.scopedType(structDeclaration.Name))), sortedStructsPrefix+section.Name))
		return
	}
	unionDeclaration, found := e.isUnion(section.ElementType.Name)
	if !found {
		return
	}
	e.member(parameter(arrayOf(nil, identifier(e.scopedType(unionDeclaration.Name))), vectorUnionsPrefix+section.Name))
	if e.hasString && unionHasStringVariant(unionDeclaration) {
		e.member(parameter(uint32SliceType(), "vecStrRefs_"+section.Name))
	}
}

// emitEncoderTreeOwnedFields declares the slices of tree references in walk order for
// each table and union vector.
func (e *emitter) emitEncoderTreeOwnedFields() {
	for index := range e.schema.Records {
		if record := &e.schema.Records[index]; e.recordHasTreeOwnedClaims(record) {
			e.member(parameter(uint32SliceType(), treeOwnedReferencePrefix+record.Name))
		}
	}
	for index := range e.schema.Sections {
		if section := &e.schema.Sections[index]; e.sectionHasTreeOwnedClaims(section) {
			e.member(parameter(uint32SliceType(), treeOwnedReferencePrefix+section.Name))
		}
	}
}

// emitEncoderFixedVectorCountFields declares element counters for fixed-width vectors.
func (e *emitter) emitEncoderFixedVectorCountFields() {
	if e.schemaHasFixedVectors() {
		e.member(parameter(arrayOf(identifier(e.symbolSlotCount()), uint64ID), "vectorCounts"))
	}
}

// emitEncoderReset generates a reset that releases input references and retains scratch
// capacity.
//
// An encoder for a single fixed root has no state to reset.
func (e *emitter) emitEncoderReset() {
	e.beginFunction(symbolReset, parameters(parameter(pointerTo(identifier(e.encoderCoreType())), encoderReceiverID.Name)), signature(nil, nil))
	if !e.multiRoot() && e.fixedRoot() {
		e.end()
		return
	}
	e.add(set(encoderInUse, token.ASSIGN, falseID))
	if e.hasString {
		e.add(evaluate(invoke(selector(encoderStringTable, symbolReset))))
	}
	if e.hasBlob {
		e.add(set(encoderBlobCount, token.ASSIGN, integer(0)))
		e.add(set(encoderBlobBytes, token.ASSIGN, integer(0)))
	}
	if e.schema.UsesValue {
		e.add(set(selector(encoderReceiverID, symbolValueCounts), token.ASSIGN, composite(wireValueCountsType)))
		e.add(evaluate(invoke(selector(selector(encoderReceiverID, symbolValueWriter), symbolReset))))
	}
	e.emitResetRecordQueues()
	e.emitResetDAGState()
	e.emitResetFixedVectors()
	if e.schemaUsesDAGMapKeys() {
		e.add(evaluate(invoke(selector(wireID, symbolResetSlice), unary(token.AND, encoderMapKeys))))
	}
	e.end()
}

// emitTreeEncoderMapFields declares maps that detect repeated visits to tree nodes and
// maps of nodes.
//
// Takes anchor (*schema.RecordDeclaration) which is the anchor of the tree.
func (e *emitter) emitTreeEncoderMapFields(anchor *schema.RecordDeclaration) {
	e.member(parameter(mapOf(pointerTo(identifier(e.scopedType(anchor.Name))), uint32ID), treeReferencePrefix+anchor.Name))
	if e.treeHasMapNodes(anchor) {
		e.member(parameter(mapOf(identifier("uintptr"), boolID), treeMapsPrefix+anchor.Name))
	}
}

// emitClearEncoderMap emits a statement that clears the encoder map field name when it
// holds entries.
//
// Takes name (string) which names the encoder field.
func (e *emitter) emitClearEncoderMap(name string) {
	e.add(ifStatement(
		nil, binaryExpression(lengthOf(selector(encoderReceiverID, name)), token.GTR, integer(0)),
		blockOf(evaluate(invoke(clearID, selector(encoderReceiverID, name)))), nil,
	))
}

// emitResetRecordQueues emits Reset statements for record queues and @shared/@tree maps.
func (e *emitter) emitResetRecordQueues() {
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if !isDirectRoot(record) && e.directRecordSlices[record.Name] == nil {
			e.add(evaluate(invoke(selector(wireID, symbolResetSlice), unary(token.AND, selector(encoderReceiverID, queuePrefix+record.Name)))))
		}
		if e.recordUsesStringReferencesSlice(record) {
			e.add(set(selector(encoderReceiverID, stringReferencesPrefix+record.Name), token.ASSIGN, sliceOf(selector(encoderReceiverID, stringReferencesPrefix+record.Name), nil, integer(0))))
		}
		if e.recordHasTreeOwnedClaims(record) {
			e.add(set(selector(encoderReceiverID, treeOwnedReferencePrefix+record.Name), token.ASSIGN, sliceOf(selector(encoderReceiverID, treeOwnedReferencePrefix+record.Name), nil, integer(0))))
		}
		if !record.Synthetic && record.Graph == schema.GraphShared && !e.isDAGVertex(record) {
			e.emitClearEncoderMap("sharedReference_" + record.Name)
		}
		if !record.Synthetic && record.IsSCCAnchor && record.Graph == schema.GraphTree {
			e.emitClearTreeEncoderMaps(record)
		}
	}
}

// emitClearTreeEncoderMaps emits Reset statements for the maps that
// emitTreeEncoderMapFields declares.
//
// Takes anchor (*schema.RecordDeclaration) which is the anchor of the tree.
func (e *emitter) emitClearTreeEncoderMaps(anchor *schema.RecordDeclaration) {
	e.emitClearEncoderMap(treeReferencePrefix + anchor.Name)
	if e.treeHasMapNodes(anchor) {
		e.emitClearEncoderMap(treeMapsPrefix + anchor.Name)
	}
}

// emitResetDAGState emits Reset statements for cyclic @dag component scratch buffers and
// maps.
func (e *emitter) emitResetDAGState() {
	for index := range e.schema.SCCs {
		component := &e.schema.SCCs[index]
		if !component.IsCyclic || component.AnchorGraph != schema.GraphDAG {
			continue
		}
		vertices := e.dagVertexRecords(component)
		anchor := vertices[0]
		e.add(evaluate(invoke(selector(wireID, symbolResetSlice), unary(token.AND, selector(encoderReceiverID, dagRootsPrefix+anchor.Name)))))
		e.add(evaluate(invoke(selector(selector(encoderReceiverID, dagGraphPrefix+anchor.Name), symbolReset))))
		for _, record := range vertices {
			e.emitClearEncoderMap(dagIDPrefix + record.Name)
			e.emitClearEncoderMap(dagReferencePrefix + record.Name)
			e.add(evaluate(invoke(selector(wireID, symbolResetSlice), unary(token.AND, selector(encoderReceiverID, dagPointersPrefix+record.Name)))))
			e.add(evaluate(invoke(selector(wireID, symbolResetSlice), unary(token.AND, selector(encoderReceiverID, dagPostPrefix+record.Name)))))
		}
	}
}

// emitResetFixedVectors resets element counts and clears deferred vector queues.
func (e *emitter) emitResetFixedVectors() {
	if e.schemaHasFixedVectors() {
		e.add(evaluate(invoke(clearID, sliceOf(selector(encoderReceiverID, "vectorCounts"), nil, nil))))
	}
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		if section.Kind != wire.SectionKindFixedVector || section.ElementType == nil {
			continue
		}
		switch {
		case e.sortedReferenceTarget(section) != nil:
			e.emitClearVectorQueue(sortedReferencesPrefix + section.Name)
		case section.ElementType.Kind == schema.TypeBytes:
			e.emitClearVectorQueue(vectorBlobsPrefix + section.Name)
		case section.ElementType.Kind == schema.TypeValue:
			e.emitClearVectorQueue(vectorValuesPrefix + section.Name)
		case section.ElementType.Kind == schema.TypeNamed:
			if structDeclaration, found := e.isStruct(section.ElementType.Name); found && structDeclaration.SortedBy != "" && structDeclaration.SortedByFieldIndex >= 0 {
				e.emitClearVectorQueue(sortedStructsPrefix + section.Name)
			} else {
				e.emitResetUnionVector(section)
			}
		}
	}
}

// emitClearVectorQueue releases references while retaining the queue capacity.
//
// Takes field (string) which identifies the encoder queue.
func (e *emitter) emitClearVectorQueue(field string) {
	e.add(evaluate(invoke(selector(wireID, symbolResetSlice), unary(token.AND, selector(encoderReceiverID, field)))))
}

// emitResetUnionVector clears queued union values and their string references.
//
// Takes section (*schema.ResolvedSection) which describes the vector's element type.
func (e *emitter) emitResetUnionVector(section *schema.ResolvedSection) {
	unionDeclaration, found := e.isUnion(section.ElementType.Name)
	if !found {
		return
	}
	e.emitClearVectorQueue(vectorUnionsPrefix + section.Name)
	if e.hasString && unionHasStringVariant(unionDeclaration) {
		queue := selector(encoderReceiverID, "vecStrRefs_"+section.Name)
		e.add(set(queue, token.ASSIGN, sliceOf(queue, nil, integer(0))))
	}
	if e.sectionHasTreeOwnedClaims(section) {
		positions := selector(encoderReceiverID, treeOwnedReferencePrefix+section.Name)
		e.add(set(positions, token.ASSIGN, sliceOf(positions, nil, integer(0))))
	}
}

// emitEncoderHelpers generates the inline struct encoders.
func (e *emitter) emitEncoderHelpers() {
	for index := range e.schema.Structs {
		e.emitEncodeStructHelper(&e.schema.Structs[index])
	}
}

// emitEncodeStructHelper generates an encoder for an inline struct.
//
// Takes structDeclaration (*schema.StructDeclaration) which describes the inline struct.
func (e *emitter) emitEncodeStructHelper(structDeclaration *schema.StructDeclaration) {
	e.beginFunction(
		e.internalSymbol("EncodeStruct_"+structDeclaration.Name), nil,
		signature(parameters(parameterDestination(), parameter(identifier(e.scopedType(structDeclaration.Name)), "value")), parameters(parameter(errorID))),
	)
	e.add(set(blankID, token.ASSIGN, valueID))
	e.add(set(rawID, token.DEFINE, invoke(parenthesised(pointerTo(arrayOf(integer(structDeclaration.Size), byteID))), sliceOf(destinationID, nil, integer(structDeclaration.Size)))))
	for fieldIndex := range structDeclaration.Fields {
		field := &structDeclaration.Fields[fieldIndex]
		e.emitWriteInlineExpression(rawID.Name, &field.Type, fmt.Sprintf("%d", field.Offset), field.Size, "value."+goName(field.Name), field.RawIEEE754)
	}
	e.add(giveBack(nilID))
	e.end()
}

// emitWriteInlineExpression emits statements writing an inline value into
// destinationExpression.
//
// Takes destinationExpression (string) which names the destination slice.
// Takes expression (*schema.TypeExpression) which describes the schema type.
// Takes offsetExpression (string) which computes the byte offset.
// Takes size (uint32) which gives the wire width in bytes.
// Takes valueExpression (string) which names the expression to encode.
// Takes rawIEEE (bool) which preserves floating-point bit patterns.
func (e *emitter) emitWriteInlineExpression(destinationExpression string, expression *schema.TypeExpression, offsetExpression string, size uint32, valueExpression string, rawIEEE bool) {
	switch expression.Kind {
	case schema.TypeScalar:
		e.writeScalarStatement(expression.Scalar, destinationExpression, offsetExpression, valueExpression, rawIEEE)
	case schema.TypeNamed:
		if enumDeclaration, ok := e.isEnum(expression.Name); ok {
			e.add(returnIf(unary(token.NOT, invoke(selector(parenthesised(e.expression(valueExpression)), symbolValid))), wireErrInvalidValue))
			e.writeScalarStatement(enumDeclaration.Underlying, destinationExpression, offsetExpression, fmt.Sprintf("%s(%s)", enumDeclaration.Underlying.GoType(), valueExpression), false)
			return
		}
		if structDeclaration, ok := e.isStruct(expression.Name); ok {
			e.add(ifStatement(
				set(
					errID, token.DEFINE,
					invoke(
						identifier(e.internalSymbol("EncodeStruct_"+structDeclaration.Name)),
						sliceOf(e.expression(destinationExpression), e.expression(offsetExpression), binaryExpression(e.expression(offsetExpression), token.ADD, integer(structDeclaration.Size))),
						e.expression(valueExpression),
					),
				),
				errNotNil(), blockOf(giveBack(errID)), nil,
			))
		}
	case schema.TypeArray:
		if expression.Element.Kind == schema.TypeScalar && expression.Element.Scalar == schema.ScalarU8 {
			e.add(evaluate(invoke(
				identifier("copy"),
				sliceOf(e.expression(destinationExpression), e.expression(offsetExpression), binaryExpression(e.expression(offsetExpression), token.ADD, integer(expression.ArrayLength))),
				sliceOf(parenthesised(e.expression(valueExpression)), nil, nil),
			)))
			return
		}
		level := 0
		for expression.Kind == schema.TypeArray && (expression.Element.Kind != schema.TypeScalar || expression.Element.Scalar != schema.ScalarU8) {
			index := fmt.Sprintf("index%d", level)
			nextOffset := fmt.Sprintf("offset%d", level)
			size /= expression.ArrayLength
			e.begin(rangeLoop(e.expression(index), nil, integer(expression.ArrayLength), blockOf()))
			e.add(set(
				e.expression(nextOffset), token.DEFINE,
				binaryExpression(asUint32(e.expression(offsetExpression)), token.ADD, binaryExpression(asUint32(e.expression(index)), token.MUL, integer(size))),
			))
			valueExpression = "(" + valueExpression + ")[" + index + "]"
			offsetExpression = nextOffset
			expression = expression.Element
			level++
		}
		e.emitWriteInlineExpression(destinationExpression, expression, offsetExpression, size, valueExpression, rawIEEE)
		for range level {
			e.end()
		}
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
	}
}

// emitEncoderMainMethod emits EncodeWithOptions, EncodeWithIdentity and variadic Encode
// on <Root>Encoder.
func (e *emitter) emitEncoderMainMethod() {
	root := e.rootName
	if e.scope.surface.verifyOnEncode() {
		e.emitCheckEncoded()
		e.emitEncoderLimitsMethods(root)
	}
	fixed := e.fixedRoot()
	salted := e.scope.surface.saltedIdentity()
	if fixed && !salted {
		e.emitEncoderCoreMethod("EncodeWithOptions", false, false)
		e.emitEncoderWithOptions(root)
		return
	}
	e.emitEncoderCoreMethod("pwkEncode", salted, !fixed)
	e.emitEncoderForwardingMethod("EncodeWithOptions", nil, nilID, true, salted, !fixed)
	if salted {
		e.emitEncoderForwardingMethod("EncodeWithIdentity", parameter(identifier(e.identityTypeName()), identityID.Name), unary(token.AND, identityID), true, true, !fixed)
	}
	if !fixed {
		e.emitEncoderForwardingMethod("pwkEncodeOnce", nil, nilID, false, salted, true)
	}
	e.emitEncoderWithOptions(root)
}

// emitEncoderLimitsMethods emits SetLimits and New<Root>EncoderWithLimits on
// <Root>Encoder.
//
// Takes root (string) which names the root Go type.
func (e *emitter) emitEncoderLimitsMethods(root string) {
	encoderType := root + encoderSuffix
	receiver := encoderReceiver(encoderType)
	e.beginFunction("SetLimits", receiver, signature(parameters(parameterLimits()), nil))
	e.begin(when(binaryExpression(limitsID, token.EQL, nilID)))
	e.add(set(selector(encoderReceiverID, limitsID.Name), token.ASSIGN, nilID))
	e.add(giveBack())
	e.end()
	e.add(set(selector(encoderReceiverID, limitsID.Name), token.ASSIGN, invoke(newID, unary(token.MUL, limitsID))))
	e.end()

	e.beginFunction(
		"New"+encoderType+"WithLimits", nil,
		signature(parameters(parameterLimits()), parameters(parameter(pointerTo(identifier(encoderType))))),
	)
	e.add(set(encoderID, token.DEFINE, unary(token.AND, composite(identifier(encoderType)))))
	e.add(evaluate(invoke(selector(encoderID, "SetLimits"), limitsID)))
	e.add(giveBack(encoderID))
	e.end()
}

// emitCheckEncoded checks a newly encoded frame against the requested reader limits.
func (e *emitter) emitCheckEncoded() {
	e.directive(noInlineDirective)
	inputs := parameters(parameter(byteSliceType(), "frame"))
	if e.scope.surface.saltedIdentity() {
		inputs = append(inputs, parameter(pointerTo(identifier(e.identityTypeName())), identityID.Name))
	}
	inputs = append(inputs, parameter(pointerTo(wireEncodeOptions), optionsID.Name))
	e.beginFunction(
		e.checkEncodedFunctionName(), nil,
		signature(inputs, parameters(parameter(errorID))),
	)
	if e.encoderPresetDefault() {
		e.add(local(token.VAR, limitsID.Name, wireVerifyLimits))
		e.begin(when(binaryExpression(selector(optionsID, symbolLimitsField), token.NEQ, nilID)))
		e.add(set(limitsID, token.ASSIGN, unary(token.MUL, selector(optionsID, symbolLimitsField))))
		e.otherwise(nil)
		e.add(set(limitsID, token.ASSIGN, invoke(selector(wireID, "DefaultVerifyLimits"))))
		e.end()
	} else {
		e.add(set(limitsID, token.DEFINE, unary(token.MUL, selector(optionsID, symbolLimitsField))))
	}
	if e.scope.surface.saltedIdentity() {
		e.begin(when(binaryExpression(binaryExpression(identityID, token.EQL, nilID), token.LAND, binaryExpression(lengthOf(selector(optionsID, "FingerprintSalt")), token.GTR, integer(0)))))
		e.add(set(identityID, token.ASSIGN, invoke(newID, invoke(identifier("New"+e.identityTypeName()), selector(optionsID, "FingerprintSalt")))))
		e.end()
		e.add(giveBack(invoke(identifier(e.verifyFunctionName()), identifier("frame"), unary(token.AND, limitsID), identityID, nilID)))
	} else {
		e.add(giveBack(invoke(identifier(e.verifyFunctionName()), identifier("frame"), unary(token.AND, limitsID), nilID, nilID)))
	}
	e.end()
}

// emitEncodeLimitsCheck generates the final check that discards a frame on failure.
//
// The check runs when the caller or encoder supplies limits or the schema enables
// verification by default.
//
// Takes identityArgument (ast.Expr) which supplies the identity pointer or nil.
func (e *emitter) emitEncodeLimitsCheck(identityArgument ast.Expr) {
	if !e.scope.surface.verifyOnEncode() {
		return
	}
	arguments := expressions(sliceOf(outputID, lengthOf(destinationID), nil))
	if e.scope.surface.saltedIdentity() {
		arguments = append(arguments, identityArgument)
	}
	arguments = append(arguments, unary(token.AND, optionsID))
	checkStatement := ifStatement(
		set(errID, token.ASSIGN, invoke(identifier(e.checkEncodedFunctionName()), arguments...)),
		errNotNil(), blockOf(set(outputID, token.ASSIGN, nilID)), nil,
	)
	var condition ast.Expr = binaryExpression(errID, token.EQL, nilID)
	if !e.encoderPresetDefault() {
		condition = binaryExpression(condition, token.LAND, binaryExpression(selector(optionsID, symbolLimitsField), token.NEQ, nilID))
	}
	e.add(ifStatement(nil, condition, blockOf(checkStatement), nil))
}

// checkEncodedFunctionName returns the name of the root's pwkCheckEncoded helper.
//
// Returns string which is unique per root, as verifyFunctionName is.
func (e *emitter) checkEncodedFunctionName() string {
	if e.scope.typeSuffix == "" {
		return "pwk" + checkEncodedSymbol + e.rootName
	}
	return e.rootHelperName(e.internalSymbol(checkEncodedSymbol))
}

// emitEncoderForwardingMethod emits a thin public or internal entry point that forwards
// to pwkEncode.
//
// Takes name (string) which names the generated method.
// Takes identityParameter (*ast.Field) which declares the identity parameter or is nil.
// Takes identityArgument (ast.Expr) which passes the identity pointer or nil to
// pwkEncode.
// Takes reusable (bool) which selects scratch-buffer cleanup for the call.
// Takes hasIdentity (bool) which reports whether pwkEncode accepts an identity pointer.
// Takes hasReusable (bool) which reports whether pwkEncode accepts a reusable flag.
func (e *emitter) emitEncoderForwardingMethod(
	name string,
	identityParameter *ast.Field,
	identityArgument ast.Expr,
	reusable, hasIdentity, hasReusable bool,
) {
	root := e.rootName
	methodParameters := parameters(parameterDestination(), parameter(pointerTo(identifier(root)), "root"))
	if identityParameter != nil {
		methodParameters = append(methodParameters, identityParameter)
	}
	methodParameters = append(methodParameters, parameter(wireEncodeOptions, "options"))
	arguments := expressions(destinationID, rootID)
	if hasIdentity {
		arguments = append(arguments, identityArgument)
	}
	arguments = append(arguments, optionsID)
	if hasReusable {
		if reusable {
			arguments = append(arguments, trueID)
		} else {
			arguments = append(arguments, falseID)
		}
	}
	if name == "pwkEncodeOnce" {
		e.directive(noInlineDirective)
	}
	e.beginFunction(
		name, parameters(parameter(pointerTo(identifier(root+encoderSuffix)), encoderReceiverID.Name)),
		signature(methodParameters, parameters(parameter(byteSliceType()), parameter(errorID))),
	)
	e.add(giveBack(invoke(selector(encoderReceiverID, "pwkEncode"), arguments...)))
	e.end()
}

// emitEncoderCoreMethod generates the shared encoder entry body.
//
// A nil root returns ErrInvalidValue before any reset. For a reusable encoder with
// variable data, a panic leaves the encoder busy until Reset or the next call with a
// non-nil root. Otherwise the encoder clears input references on return. Errors and
// frames larger than DefaultMaxBytes also release oversized buffers.
//
// Takes name (string) which names the generated method.
// Takes hasIdentity (bool) which includes an identity pointer parameter when true.
// Takes hasReusable (bool) which includes a reusable flag parameter when true.
func (e *emitter) emitEncoderCoreMethod(name string, hasIdentity, hasReusable bool) {
	root := e.rootName
	rootStringSlotCount := e.stringSlots[e.root.Name].end
	methodParameters := parameters(parameterDestination(), parameter(pointerTo(identifier(root)), "root"))
	if hasIdentity {
		methodParameters = append(methodParameters, parameter(pointerTo(identifier(e.identityTypeName())), identityID.Name))
	}
	methodParameters = append(methodParameters, parameter(wireEncodeOptions, "options"))
	reusableID := identifier("reusable")
	if hasReusable {
		methodParameters = append(methodParameters, parameter(boolID, reusableID.Name))
	}

	e.beginFunction(
		name, parameters(parameter(pointerTo(identifier(root+encoderSuffix)), encoderReceiverID.Name)),
		signature(methodParameters, parameters(parameter(byteSliceType()), parameter(errorID))),
	)
	e.add(returnIf(binaryExpression(rootID, token.EQL, nilID), nilID, wireErrInvalidValue))
	e.emitEncoderLimitsPrologue()
	fixed := e.fixedRoot()
	if !fixed && hasReusable {
		e.begin(when(reusableID))
		e.add(ifStatement(nil, encoderInUse, blockOf(evaluate(invoke(selector(encoderReceiverID, symbolReset)))), nil))
		e.add(set(encoderInUse, token.ASSIGN, trueID))
		e.end()
	}
	if !fixed {
		e.emitEncoderPreparation(rootStringSlotCount, reusableID)
	}
	arguments := expressions(destinationID)
	if isDirectRoot(e.root) {
		arguments = append(arguments, rootID)
	}
	if rootStringSlotCount > 0 {
		arguments = append(arguments, e.rootStringReferencesArgument(rootStringSlotCount))
	}
	var identityArgument ast.Expr = nilID
	if hasIdentity {
		identityArgument = identityID
		arguments = append(arguments, identityArgument)
	}
	arguments = append(arguments, optionsID)
	e.add(multiSet(
		expressions(outputID, errID), token.DEFINE,
		invoke(selector(encoderReceiverID, "pwkWriteFrame"), arguments...),
	))
	e.emitEncodeLimitsCheck(identityArgument)
	if !fixed && hasReusable {
		e.emitEncoderReusableCleanup(reusableID)
	}
	e.add(giveBack(outputID, errID))
	e.end()
}

// emitEncoderLimitsPrologue selects the encoder's limits and required frame features.
//
// Per-call limits take precedence over encoder limits. The package default applies only
// with verify_on_encode_default. Without verification support, the encoder rejects
// explicit limits with wire.ErrUnsupportedFlags.
func (e *emitter) emitEncoderLimitsPrologue() {
	if !e.scope.surface.verifyOnEncode() {
		e.add(returnIf(binaryExpression(selector(optionsID, symbolLimitsField), token.NEQ, nilID), nilID, wireErrUnsupportedFlags))
		return
	}
	var encoderLimits ast.Expr = selector(encoderReceiverID, limitsID.Name)
	if e.encoderPresetDefault() {
		encoderLimits = invoke(selector(identifier(e.limitsPresetName()), presetResolveMethod), encoderLimits)
	}
	e.add(evaluate(invoke(selector(wireID, "PrepareEncodeOptions"), unary(token.AND, optionsID), encoderLimits)))
}

// emitEncoderReusableCleanup resets scratch buffers and releases oversized allocations
// after encoding on a reusable encoder.
//
// Takes reusableID (*ast.Ident) which gates cleanup on reusable calls.
func (e *emitter) emitEncoderReusableCleanup(reusableID *ast.Ident) {
	e.begin(when(reusableID))
	e.add(evaluate(invoke(selector(encoderReceiverID, symbolReset))))
	e.begin(when(binaryExpression(
		errNotNil(), token.LOR,
		binaryExpression(binaryExpression(lengthOf(outputID), token.SUB, lengthOf(destinationID)), token.GTR, invoke(intID, selector(wireID, "DefaultMaxBytes"))),
	)))
	e.add(evaluate(invoke(selector(encoderReceiverID, "releaseOversized"))))
	e.end()
	e.end()
}

// emitEncoderPreparation plans variable sections and finalises string references.
//
// Takes rootStringSlotCount (int) which counts slots for the root and its tables.
// Takes reusableID (*ast.Ident) which gates scratch cleanup on planning failure.
func (e *emitter) emitEncoderPreparation(rootStringSlotCount int, reusableID *ast.Ident) {
	if e.rootHasStrings() {
		e.add(evaluate(invoke(selector(encoderStringTable, "SetPolicy"), selector(optionsID, "InvalidUTF8"))))
	}
	arguments := expressions(rootID)
	if rootStringSlotCount > 0 {
		arguments = append(arguments, e.rootStringReferencesArgument(rootStringSlotCount))
	}
	errorBody := blockOf(
		ifStatement(
			nil, reusableID,
			blockOf(
				evaluate(invoke(selector(encoderReceiverID, symbolReset))),
				evaluate(invoke(selector(encoderReceiverID, "releaseOversized"))),
			),
			nil,
		),
		giveBack(nilID, errID),
	)
	if e.scope.surface.verifyOnEncode() && e.encoderUsesPlanLimits() {
		planLimits := selector(encoderReceiverID, planLimitsField)
		e.add(set(planLimits, token.ASSIGN, selector(optionsID, symbolLimitsField)))
		e.add(set(errID, token.DEFINE, invoke(selector(encoderReceiverID, "pwkPlan"), arguments...)))
		e.add(set(planLimits, token.ASSIGN, nilID))
		e.add(ifStatement(nil, errNotNil(), errorBody, nil))
	} else {
		e.add(ifStatement(
			set(errID, token.DEFINE, invoke(selector(encoderReceiverID, "pwkPlan"), arguments...)), errNotNil(),
			errorBody, nil,
		))
	}
	if e.rootHasStrings() {
		e.add(evaluate(invoke(selector(encoderStringTable, "Finalise"))))
	}
}

// emitEncoderReleaseOversized generates the method that drops oversized scratch buffers
// after Reset.
//
// The method also discards all maps when a queue or string table releases storage. Maps
// grow with the queues but do not expose their capacity.
//
// Takes encoderStruct (*ast.StructType) which lists the encoder fields to inspect.
func (e *emitter) emitEncoderReleaseOversized(encoderStruct *ast.StructType) {
	sliceFields, mapFields, graphFields := encoderScratchFields(encoderStruct)
	e.rocqLine("allocates 0 claim=P-CODEGEN-PERF")
	e.directive(noInlineDirective)
	e.beginFunction("releaseOversized", parameters(parameter(pointerTo(identifier(e.encoderCoreType())), encoderReceiverID.Name)), signature(nil, nil))
	if len(sliceFields) == 0 && len(graphFields) == 0 && !e.hasString {
		e.end()
		return
	}
	released := identifier("released")
	switch {
	case e.hasString:
		e.add(set(released, token.DEFINE, invoke(selector(encoderStringTable, "ReleaseOversized"))))
	case len(mapFields) > 0:
		e.add(set(released, token.DEFINE, falseID))
	}
	tracksRelease := e.hasString || len(mapFields) > 0
	var releasedArgument ast.Expr = nilID
	if tracksRelease {
		releasedArgument = unary(token.AND, released)
	}
	for _, name := range sliceFields {
		e.add(evaluate(invoke(
			selector(wireID, "ReleaseOversizedSlice"),
			unary(token.AND, selector(encoderReceiverID, name)),
			integer(maxRetainedEncoderElements), releasedArgument,
		)))
	}
	for _, name := range graphFields {
		e.add(evaluate(invoke(
			selector(selector(encoderReceiverID, name), "ReleaseOversized"),
			integer(maxRetainedEncoderElements), releasedArgument,
		)))
	}
	if !tracksRelease {
		e.end()
		return
	}
	e.begin(when(released))
	if e.hasString {
		e.add(evaluate(invoke(selector(encoderStringTable, "ReleaseIndex"))))
	}
	for _, name := range mapFields {
		e.add(set(selector(encoderReceiverID, name), token.ASSIGN, nilID))
	}
	e.end()
	e.end()
}

// encoderScratchFields lists the slice, map and DAG graph fields of an encoder struct.
//
// Takes encoderStruct (*ast.StructType) which lists the encoder fields.
//
// Returns sliceFields ([]string) which names the slice fields in declaration order.
// Returns mapFields ([]string) which names the map fields in declaration order.
// Returns graphFields ([]string) which names the DAGEncodeGraph fields in declaration
// order.
func encoderScratchFields(encoderStruct *ast.StructType) (sliceFields, mapFields, graphFields []string) {
	for _, field := range encoderStruct.Fields.List {
		for _, name := range field.Names {
			switch fieldType := field.Type.(type) {
			case *ast.ArrayType:
				if fieldType.Len == nil {
					sliceFields = append(sliceFields, name.Name)
				}
			case *ast.MapType:
				mapFields = append(mapFields, name.Name)
			case *ast.SelectorExpr:
				if fieldType.Sel.Name == "DAGEncodeGraph" {
					graphFields = append(graphFields, name.Name)
				}
			}
		}
	}
	return sliceFields, mapFields, graphFields
}
