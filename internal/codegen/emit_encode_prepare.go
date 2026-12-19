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
	// unionValueLiteral selects the active union payload.
	unionValueLiteral = "unionValue.Value"
)

// emitPlanDAGOrder assigns wire indices in reverse postorder.
//
// Takes vertices ([]*schema.RecordDeclaration) which lists records in vertex order.
func (e *emitter) emitPlanDAGOrder(vertices []*schema.RecordDeclaration) {
	for _, record := range vertices {
		e.add(ifStatement(
			nil, binaryExpression(selector(encoderReceiverID, dagReferencePrefix+record.Name), token.EQL, nilID),
			blockOf(set(
				selector(encoderReceiverID, dagReferencePrefix+record.Name), token.ASSIGN,
				invoke(makeID, mapOf(pointerTo(identifier(e.typeReference(record.Name))), uint32ID), lengthOf(selector(encoderReceiverID, dagPostPrefix+record.Name))),
			)),
			nil,
		))
		e.begin(loop(
			set(postorderIndexID, token.DEFINE, binaryExpression(lengthOf(selector(encoderReceiverID, dagPostPrefix+record.Name)), token.SUB, integer(1))),
			binaryExpression(postorderIndexID, token.GEQ, integer(0)), increment(postorderIndexID, token.DEC), blockOf(),
		))
		e.add(set(pointerID, token.DEFINE, indexed(selector(encoderReceiverID, dagPostPrefix+record.Name), postorderIndexID)))
		e.add(set(selector(encoderReceiverID, queuePrefix+record.Name), token.ASSIGN, invoke(appendID, selector(encoderReceiverID, queuePrefix+record.Name), pointerID)))
		e.add(set(indexed(selector(encoderReceiverID, dagReferencePrefix+record.Name), pointerID), token.ASSIGN, asUint32(lengthOf(selector(encoderReceiverID, queuePrefix+record.Name)))))
		e.end()
	}
}

// emitPlanRoot collects references and counts for a direct root.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
// Takes encoderType (string) which names the generated encoder.
func (e *emitter) emitPlanRoot(record *schema.RecordDeclaration, encoderType string) {
	slots := e.stringSlots[record.Name]
	if slots.width > 0 {
		e.beginFunction(
			recordPlanMethodPrefix+record.Name, encoderReceiver(encoderType),
			signature(
				parameters(parameter(pointerTo(identifier(e.rootName)), "item"), parameter(pointerTo(arrayOf(integer(slots.end), uint32ID)), rootStringReferencesID.Name)),
				parameters(parameter(errorID)),
			),
		)
	} else {
		e.beginFunction(
			recordPlanMethodPrefix+record.Name, encoderReceiver(encoderType),
			signature(parameters(parameter(pointerTo(identifier(e.rootName)), "item")), parameters(parameter(errorID))),
		)
	}
	e.add(set(blankID, token.ASSIGN, itemID))
	fixedStringIndex := 0
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		if field.Deprecated {
			continue
		}
		e.emitPlanField(record, field, true, &fixedStringIndex)
	}
	e.add(giveBack(nilID))
	e.end()
}

// emitPlanRecordSlice collects child records that need an encoder queue.
//
// Takes element (*schema.TypeExpression) which describes the element type.
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
// Takes valueExpression (string) which names the expression to encode.
func (e *emitter) emitPlanRecordSlice(element *schema.TypeExpression, record *schema.RecordDeclaration, valueExpression string) {
	target, ok := e.isRecord(element.Name)
	if !ok {
		return
	}
	if e.isDAGVertex(target) {
		if record.SCCIndex != target.SCCIndex {
			e.begin(rangeLoop(blankID, elementID, e.expression(valueExpression), blockOf()))
			e.add(returnIf(binaryExpression(elementID, token.EQL, nilID), wireErrInvalidValue))
			e.emitPushDAGRoot(target, "element")
			e.end()
		}
		return
	}
	if target.Graph == schema.GraphShared {
		e.begin(rangeLoop(blankID, elementID, e.expression(valueExpression), blockOf()))
		e.emitPlanRecordPointer(record, target, "element", false)
		e.end()
		return
	}
	queue := selector(encoderReceiverID, queuePrefix+target.Name)
	source := e.expression(valueExpression)
	e.emitQueueLimit(target, lengthOf(source))
	if e.directRecordSlices[target.Name] != nil {
		return
	}
	if target.SortedBy != "" && target.SortedByFieldIndex >= 0 {
		e.begin(blockOf())
		e.emitOrderedRecords(target, queue, source)
		e.end()
	} else {
		e.emitQueueRecordValues(queue, source)
	}
}

// emitReserveQueue reserves room for one entry per source element.
//
// Takes queue (ast.Expr) which selects the encoder slice to grow.
// Takes source (ast.Expr) which supplies the input slice or map.
func (e *emitter) emitReserveQueue(queue, source ast.Expr) {
	e.add(set(queue, token.ASSIGN, invoke(selector(slicesID, "Grow"), queue, lengthOf(source))))
}

// emitQueueRecordValues reserves space for a slice and queues its elements by address.
//
// Takes queue (ast.Expr) which selects the encoder's record pointers.
// Takes source (ast.Expr) which supplies the records after the wire size check.
func (e *emitter) emitQueueRecordValues(queue, source ast.Expr) {
	e.emitReserveQueue(queue, source)
	e.add(rangeLoop(sliceIndexID, nil, source, blockOf(set(
		queue, token.ASSIGN, invoke(appendID, queue, unary(token.AND, indexed(parenthesised(source), sliceIndexID))),
	))))
}

// emitEncoderPlan generates the helpers that collect strings, size sections and order
// records.
func (e *emitter) emitEncoderPlan() {
	encoderType := e.encoderCoreType()

	for index := range e.schema.SCCs {
		component := &e.schema.SCCs[index]
		if !component.IsCyclic {
			continue
		}
		switch component.AnchorGraph {
		case schema.GraphTree:
			e.emitPlanTreeBreadthFirst(encoderType, component)
		case schema.GraphDAG:
			e.emitPlanDAGReversePostorder(encoderType, component)
		case schema.GraphOwned, schema.GraphShared:
		}
	}

	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if e.isSharedRoot(record) || !e.recordNeedsPlan(record) {
			continue
		}
		e.emitPlanRecord(encoderType, record)
	}
	for index := range e.schema.Sections {
		if section := &e.schema.Sections[index]; e.unionVectorNeedsPlanStep(section) {
			e.emitPlanUnionVector(encoderType, section)
		}
	}

	if !e.multiRoot() {
		e.emitPlanEntry(encoderType)
	}
}

// emitPlanEntry generates pwkPlan to visit records and cycles in topological order.
//
// Takes encoderType (string) which names the generated encoder.
func (e *emitter) emitPlanEntry(encoderType string) {
	rootStringSlotCount := e.stringSlots[e.root.Name].end
	if rootStringSlotCount > 0 {
		e.beginFunction(
			"pwkPlan", encoderReceiver(encoderType),
			signature(
				parameters(parameter(pointerTo(identifier(e.rootName)), "root"), parameter(pointerTo(arrayOf(integer(rootStringSlotCount), uint32ID)), rootStringReferencesID.Name)),
				parameters(parameter(errorID)),
			),
		)
	} else {
		e.beginFunction(
			"pwkPlan", encoderReceiver(encoderType),
			signature(parameters(parameter(pointerTo(identifier(e.rootName)), "root")), parameters(parameter(errorID))),
		)
	}
	if !isDirectRoot(e.root) {
		if e.root.IsSCCAnchor && e.root.Graph == schema.GraphDAG {
			e.add(set(
				selector(encoderReceiverID, dagRootsPrefix+e.root.Name), token.ASSIGN,
				invoke(
					appendID, selector(encoderReceiverID, dagRootsPrefix+e.root.Name),
					composite(identifier(e.internalSymbol("DAGRoot_"+e.root.Name)), keyed(identifier("pointer_"+e.root.Name), rootID), keyed(kindID, integer(0))),
				),
			))
		} else {
			e.add(set(selector(encoderReceiverID, queuePrefix+e.root.Name), token.ASSIGN, invoke(appendID, selector(encoderReceiverID, queuePrefix+e.root.Name), rootID)))
		}
	}

	for _, recordIndex := range e.scopedRecordOrder() {
		e.emitPlanTopologicalRecordStep(&e.schema.Records[recordIndex])
	}
	e.add(giveBack(nilID))
	e.end()
}

// emitPlanTopologicalRecordStep prepares a record after all its owners.
//
// This order ensures the queue for each table is complete before its references are
// collected.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
func (e *emitter) emitPlanTopologicalRecordStep(record *schema.RecordDeclaration) {
	if isDirectRoot(record) {
		e.emitPlanDirectRootCall(record)
		e.emitPlanUnionVectorCalls(record)
		return
	}
	if !record.IsSCCAnchor || !record.InCyclicSCC {
		e.emitPlanNonCyclicRecordCall(record)
		e.emitPlanUnionVectorCalls(record)
		return
	}
	switch record.Graph {
	case schema.GraphTree:
		e.add(ifStatement(set(errID, token.DEFINE, invoke(selector(encoderReceiverID, "pwkPlanTree_"+record.Name))), errNotNil(), blockOf(giveBack(errID)), nil))
	case schema.GraphDAG:
		e.add(ifStatement(set(errID, token.DEFINE, invoke(selector(encoderReceiverID, "pwkPlanDAG_"+record.Name))), errNotNil(), blockOf(giveBack(errID)), nil))
	case schema.GraphOwned, schema.GraphShared:
	}
	if e.recordNeedsPlan(record) {
		e.add(ifStatement(set(errID, token.DEFINE, invoke(selector(encoderReceiverID, recordPlanMethodPrefix+record.Name), integer(0))), errNotNil(), blockOf(giveBack(errID)), nil))
	}
	e.emitPlanUnionVectorCalls(record)
}

// emitPlanDirectRootCall calls pwkPlanRecord_<Root> for a direct root when needed.
//
// Takes record (*schema.RecordDeclaration) which defines the direct root record.
func (e *emitter) emitPlanDirectRootCall(record *schema.RecordDeclaration) {
	if !e.recordNeedsPlan(record) {
		return
	}
	inputs := expressions(rootID)
	if e.stringSlots[record.Name].width > 0 {
		inputs = append(inputs, rootStringReferencesID)
	}
	e.add(ifStatement(set(errID, token.DEFINE, invoke(selector(encoderReceiverID, recordPlanMethodPrefix+record.Name), inputs...)), errNotNil(), blockOf(giveBack(errID)), nil))
}

// emitPlanNonCyclicRecordCall calls pwkPlanRecord_<R> for a non-cyclic record table when
// needed.
//
// Takes record (*schema.RecordDeclaration) which defines the record table to plan.
func (e *emitter) emitPlanNonCyclicRecordCall(record *schema.RecordDeclaration) {
	if !e.recordNeedsPlan(record) {
		return
	}
	inputs := expressions(integer(0))
	if e.directRecordSlices[record.Name] != nil {
		inputs[0] = e.rootRecordSource(record)
	}
	if slots := e.stringSlots[record.Name]; slots.width > 0 {
		inputs = append(inputs, sliceOf(rootStringReferencesID, integer(slots.start), integer(slots.end)))
	}
	e.add(ifStatement(set(errID, token.DEFINE, invoke(selector(encoderReceiverID, recordPlanMethodPrefix+record.Name), inputs...)), errNotNil(), blockOf(giveBack(errID)), nil))
}

// recordNeedsPlan reports whether any non-deprecated field of record requires planning
// work during pass 1.
//
// Takes record (*schema.RecordDeclaration) which defines the record to inspect.
//
// Returns bool which is true when pwkPlanRecord_<R> performs work.
func (e *emitter) recordNeedsPlan(record *schema.RecordDeclaration) bool {
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated || e.handlePlanTreeComponentSkip(record, field) {
			continue
		}
		if e.fieldNeedsPlan(record, field) {
			return true
		}
	}
	return false
}

// fieldNeedsPlan reports whether planning a single field emits any statements.
//
// Takes record (*schema.RecordDeclaration) which owns the field.
// Takes field (*schema.FieldDeclaration) which declares the field to inspect.
//
// Returns bool which is true when pass 1 must visit the field.
func (e *emitter) fieldNeedsPlan(record *schema.RecordDeclaration, field *schema.FieldDeclaration) bool {
	switch field.Type.Kind {
	case schema.TypeString, schema.TypeBytes, schema.TypeMap, schema.TypeValue:
		return true
	case schema.TypeSlice:
		return e.sliceFieldNeedsPlan(record, field)
	case schema.TypeNamed:
		if unionDeclaration, ok := e.isUnion(field.Type.Name); ok {
			return !field.Type.Optional || unionNeedsPlanStep(unionDeclaration)
		}
		target, ok := e.isRecord(field.Type.Name)
		if !ok {
			return false
		}
		return !field.Type.Optional || !e.isDAGVertex(target) || record.SCCIndex != target.SCCIndex
	case schema.TypeScalar, schema.TypeArray:
		return false
	}
	return false
}

// sliceFieldNeedsPlan reports whether planning a slice field emits any statements.
//
// Takes record (*schema.RecordDeclaration) which owns the field.
// Takes field (*schema.FieldDeclaration) which declares the slice field.
//
// Returns bool which is true when pass 1 must count or queue elements of field.
func (e *emitter) sliceFieldNeedsPlan(record *schema.RecordDeclaration, field *schema.FieldDeclaration) bool {
	if targetSection, ok := e.schema.SectionByID(field.TargetSectionID); ok && targetSection.Kind == wire.SectionKindFixedVector {
		return true
	}
	element := field.Type.Element
	if element == nil {
		return false
	}
	if element.Kind == schema.TypeString || element.Kind == schema.TypeBytes || element.Kind == schema.TypeValue {
		return true
	}
	if element.Kind != schema.TypeNamed {
		return false
	}
	if _, ok := e.isUnion(element.Name); ok {
		return true
	}
	target, ok := e.isRecord(element.Name)
	return ok && (!e.isDAGVertex(target) || record.SCCIndex != target.SCCIndex)
}

// emitPlanUnionVectorCalls collects the union vectors of record after its whole table.
//
// Takes record (*schema.RecordDeclaration) which owns the vectors.
func (e *emitter) emitPlanUnionVectorCalls(record *schema.RecordDeclaration) {
	for _, section := range e.planUnionVectors(record) {
		e.add(ifStatement(set(errID, token.DEFINE, invoke(selector(encoderReceiverID, vectorPlanMethodPrefix+section.Name), integer(0))), errNotNil(), blockOf(giveBack(errID)), nil))
	}
}

// emitPlanTreeBreadthFirst emits breadth-first queue expansion for a cyclic @tree
// component with cycle check.
//
// Takes encoderType (string) which names the generated encoder.
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
func (e *emitter) emitPlanTreeBreadthFirst(encoderType string, component *schema.StronglyConnectedComponent) {
	anchor := &e.schema.Records[component.AnchorRecord]
	e.beginFunction("pwkPlanTree_"+anchor.Name, encoderReceiver(encoderType), signature(nil, parameters(parameter(errorID))))
	e.add(returnIf(binaryExpression(lengthOf(selector(encoderReceiverID, queuePrefix+anchor.Name)), token.EQL, integer(0)), nilID))
	e.add(ifStatement(
		nil, binaryExpression(selector(encoderReceiverID, treeReferencePrefix+anchor.Name), token.EQL, nilID),
		blockOf(set(
			selector(encoderReceiverID, treeReferencePrefix+anchor.Name), token.ASSIGN,
			invoke(makeID, mapOf(pointerTo(identifier(e.typeReference(anchor.Name))), uint32ID), lengthOf(selector(encoderReceiverID, queuePrefix+anchor.Name))),
		)),
		nil,
	))
	if e.treeHasMapNodes(anchor) {
		e.add(ifStatement(
			nil, binaryExpression(selector(encoderReceiverID, treeMapsPrefix+anchor.Name), token.EQL, nilID),
			blockOf(set(selector(encoderReceiverID, treeMapsPrefix+anchor.Name), token.ASSIGN, invoke(makeID, mapOf(identifier("uintptr"), boolID)))),
			nil,
		))
	}
	e.begin(rangeLoop(identifier("initialIndex"), pointerID, selector(encoderReceiverID, queuePrefix+anchor.Name), blockOf()))
	e.add(ifStatement(
		multiSet(expressions(blankID, existsID), token.DEFINE, indexed(selector(encoderReceiverID, treeReferencePrefix+anchor.Name), pointerID)), existsID,
		blockOf(giveBack(wireErrCycleOrDAGBomb)), nil,
	))
	e.add(set(indexed(selector(encoderReceiverID, treeReferencePrefix+anchor.Name), pointerID), token.ASSIGN, asUint32(binaryExpression(identifier("initialIndex"), token.ADD, integer(1)))))
	e.end()
	e.begin(loop(set(indexID, token.DEFINE, integer(0)), binaryExpression(indexID, token.LSS, lengthOf(selector(encoderReceiverID, queuePrefix+anchor.Name))), increment(indexID,
		token.INC), blockOf()))
	e.add(set(currentID, token.DEFINE, indexed(selector(encoderReceiverID, queuePrefix+anchor.Name), indexID)))
	e.add(set(blankID, token.ASSIGN, currentID))
	e.emitTreeBreadthFirstEdges(component, anchor, "current", 0)
	e.end()
	e.add(giveBack(nilID))
	e.end()
}

// emitTreeBreadthFirstEdges expands intra-component fields of currentRecord during the
// breadth-first walk.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes currentRecord (*schema.RecordDeclaration) which declares the record at this step
// of the walk.
// Takes itemVariable (string) which names the current record in the generated loop.
// Takes depth (int) which counts nested record references.
func (e *emitter) emitTreeBreadthFirstEdges(component *schema.StronglyConnectedComponent, currentRecord *schema.RecordDeclaration, itemVariable string, depth int) {
	anchor := &e.schema.Records[component.AnchorRecord]
	for fieldIndex := range currentRecord.Fields {
		field := &currentRecord.Fields[fieldIndex]
		if field.Deprecated || !e.fieldReachesCyclicComponent(field, component.ID) {
			continue
		}
		fieldName := goName(field.Name)
		valueExpression := itemVariable + "." + fieldName
		if currentRecord.Synthetic {
			valueExpression = itemVariable + ".value"
		}
		e.begin(blockOf())
		if currentRecord.Synthetic && field.Type.Kind == schema.TypeNamed && !field.Type.Optional {
			if target, ok := e.isRecord(field.Type.Name); ok && target.Graph != schema.GraphDAG && target.Graph != schema.GraphShared {
				valueExpression = "(&" + valueExpression + ")"
			}
		}
		e.emitTreeBreadthFirstField(component, anchor, currentRecord, field, valueExpression, depth)
		e.emitTreeMapEntryIndex(currentRecord, fieldIndex, itemVariable, anchor)
		e.end()
	}
}

// emitTreeMapEntryIndex stores the breadth-first index of a queued tree node in its map
// entry.
//
// Takes currentRecord (*schema.RecordDeclaration) which is the record being walked.
// Takes fieldIndex (int) which selects the field just walked.
// Takes itemVariable (string) which names the queued entry in the generated loop.
// Takes anchor (*schema.RecordDeclaration) which declares the anchor record.
func (e *emitter) emitTreeMapEntryIndex(currentRecord *schema.RecordDeclaration, fieldIndex int, itemVariable string, anchor *schema.RecordDeclaration) {
	if fieldIndex != 1 || !e.mapEntryIsTreeEdge(currentRecord) {
		return
	}
	e.add(set(selector(identifier(itemVariable), mapEntryTreeIndex), token.ASSIGN, asUint32(lengthOf(selector(encoderReceiverID, queuePrefix+anchor.Name)))))
}

// emitTreeMapValueNode queues a tree node stored by value in a map.
//
// The entry can move as the queue grows. Its pointer still refers to the original copy,
// so the writer uses the stored breadth-first index.
//
// Takes anchor (*schema.RecordDeclaration) which declares the anchor record.
// Takes valueExpression (string) which addresses the entry's value.
func (e *emitter) emitTreeMapValueNode(anchor *schema.RecordDeclaration, valueExpression string) {
	e.emitQueueLimit(anchor, integer(1))
	e.add(set(selector(encoderReceiverID, queuePrefix+anchor.Name), token.ASSIGN, invoke(appendID, selector(encoderReceiverID, queuePrefix+anchor.Name), e.expression(valueExpression))))
}

// emitTreeBreadthFirstField handles one intra-component field during the @tree
// breadth-first walk.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes anchor (*schema.RecordDeclaration) which declares the anchor record.
// Takes currentRecord (*schema.RecordDeclaration) which holds the field.
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes valueExpression (string) which names the expression to encode.
// Takes depth (int) which counts nested record references.
func (e *emitter) emitTreeBreadthFirstField(
	component *schema.StronglyConnectedComponent,
	anchor *schema.RecordDeclaration,
	currentRecord *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	valueExpression string,
	depth int,
) {
	positions := treeOwnedReferencePrefix + currentRecord.Name
	switch field.Type.Kind {
	case schema.TypeNamed:
		target, isRecord := e.isRecord(field.Type.Name)
		unionDeclaration, isUnion := e.isUnion(field.Type.Name)
		switch {
		case e.mapEntryIsTreeEdge(currentRecord):
			e.emitTreeMapValueNode(anchor, valueExpression)
		case isRecord:
			e.emitTreeBreadthFirstRecordReference(component, anchor, target, valueExpression, field.Type.Optional, depth, positions)
		case isUnion:
			e.emitTreeBreadthFirstUnion(component, anchor, unionDeclaration, valueExpression, depth, positions)
		}
	case schema.TypeSlice:
		e.emitTreeBreadthFirstSliceField(component, anchor, field, valueExpression, depth, positions)

	case schema.TypeMap:
		if mapRecord, ok := e.isRecord(field.DesugaredRecord); ok {
			e.emitTreeOwnedPosition(positions, asUint32(lengthOf(selector(encoderReceiverID, queuePrefix+mapRecord.Name))), valueExpression)
			e.emitTreeBreadthFirstMap(component, mapRecord, valueExpression, depth)
		}
	case schema.TypeScalar, schema.TypeString, schema.TypeBytes, schema.TypeArray, schema.TypeValue:
	}
}

// emitTreeBreadthFirstSliceField walks a slice field of records or unions during the
// @tree breadth-first walk.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes anchor (*schema.RecordDeclaration) which declares the anchor record.
// Takes field (*schema.FieldDeclaration) which declares the slice field.
// Takes valueExpression (string) which names the slice.
// Takes depth (int) which counts nested record references.
// Takes positions (string) which names the slice of walk references of the record that
// holds the field.
func (e *emitter) emitTreeBreadthFirstSliceField(
	component *schema.StronglyConnectedComponent,
	anchor *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	valueExpression string,
	depth int,
	positions string,
) {
	if field.Type.Element == nil || field.Type.Element.Kind != schema.TypeNamed {
		return
	}
	if target, ok := e.isRecord(field.Type.Element.Name); ok {
		e.emitTreeBreadthFirstSlice(component, anchor, target, valueExpression, depth, positions)
		return
	}
	unionDeclaration, ok := e.isUnion(field.Type.Element.Name)
	if !ok {
		return
	}
	if section, found := e.schema.SectionByID(field.TargetSectionID); found {
		positions = treeOwnedReferencePrefix + section.Name
	}
	e.begin(rangeLoop(blankID, armID, e.expression(valueExpression), blockOf()))
	e.emitTreeBreadthFirstUnion(component, anchor, unionDeclaration, armID.Name, depth, positions)
	e.end()
}

// emitQueueLimit rejects records that would exceed the v1 frame size.
//
// The v1 maximum fits in a 32-bit int. Subtracting the queue length avoids overflowing
// int when the caller supplies a very large slice.
//
// Takes record (*schema.RecordDeclaration) which determines the wire stride.
// Takes count (ast.Expr) which gives the number of records to add as an int.
func (e *emitter) emitQueueLimit(record *schema.RecordDeclaration, count ast.Expr) {
	var remaining ast.Expr = invoke(intID, binaryExpression(wireMaxWireBytesV1, token.QUO, integer(record.KnownStride)))
	if e.directRecordSlices[record.Name] == nil {
		queued := lengthOf(selector(encoderReceiverID, queuePrefix+record.Name))
		remaining = binaryExpression(remaining, token.SUB, queued)
	}
	e.add(returnIf(binaryExpression(count, token.GTR, remaining), wireErrLimitExceeded))
}

// emitTreeBreadthFirstRecordReference enqueues a single intra-component Ref[target]
// during the breadth-first walk.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes anchor (*schema.RecordDeclaration) which declares the anchor record.
// Takes target (*schema.RecordDeclaration) which declares the referenced record.
// Takes valueExpression (string) which names the expression to encode.
// Takes optional (bool) which reports whether an absent payload is valid.
// Takes depth (int) which counts nested record references.
// Takes positions (string) which names the encoder slice that keeps the reference for the
// write step when the target is an owned record of the cyclic component.
func (e *emitter) emitTreeBreadthFirstRecordReference(
	component *schema.StronglyConnectedComponent,
	anchor *schema.RecordDeclaration,
	target *schema.RecordDeclaration,
	valueExpression string,
	optional bool,
	depth int,
	positions string,
) {
	if !optional {
		e.add(returnIf(binaryExpression(e.expression(valueExpression), token.EQL, nilID), wireErrInvalidValue))
	} else {
		e.begin(when(binaryExpression(e.expression(valueExpression), token.NEQ, nilID)))
	}
	e.emitQueueLimit(target, integer(1))
	if target.Name == anchor.Name {
		e.add(ifStatement(
			multiSet(expressions(blankID, existsID), token.DEFINE, indexed(selector(encoderReceiverID, treeReferencePrefix+anchor.Name), e.expression(valueExpression))), existsID,
			blockOf(giveBack(wireErrCycleOrDAGBomb)), nil,
		))
		e.add(set(selector(encoderReceiverID, queuePrefix+anchor.Name), token.ASSIGN, invoke(appendID, selector(encoderReceiverID, queuePrefix+anchor.Name), e.expression(valueExpression))))
		e.add(set(indexed(selector(encoderReceiverID, treeReferencePrefix+anchor.Name), e.expression(valueExpression)), token.ASSIGN, asUint32(lengthOf(selector(encoderReceiverID,
			queuePrefix+anchor.Name)))))
	} else {
		subscriptVariable := fmt.Sprintf("treeChild_%d", depth)
		e.add(set(identifier(subscriptVariable), token.DEFINE, e.expression(valueExpression)))
		e.add(set(selector(encoderReceiverID, queuePrefix+target.Name), token.ASSIGN, invoke(appendID, selector(encoderReceiverID, queuePrefix+target.Name), identifier(subscriptVariable))))
		e.emitTreeOwnedPosition(positions, asUint32(lengthOf(selector(encoderReceiverID, queuePrefix+target.Name))), "")
		e.emitTreeBreadthFirstEdges(component, target, subscriptVariable, depth+1)
	}
	if optional {
		e.end()
	}
}

// emitTreeOwnedPosition saves the reference assigned during the tree walk because table
// order can differ from walk order.
//
// Takes positions (string) which names the encoder slice that keeps the references.
// Takes value (ast.Expr) which gives the one-based reference or zero-based slice start.
// Takes collection (string) which names a slice or map that claims nothing when empty, or
// is empty for a single reference.
func (e *emitter) emitTreeOwnedPosition(positions string, value ast.Expr, collection string) {
	statement := set(selector(encoderReceiverID, positions), token.ASSIGN, invoke(appendID, selector(encoderReceiverID, positions), value))
	if collection == "" {
		e.add(statement)
		return
	}
	e.add(ifStatement(nil, binaryExpression(lengthOf(e.expression(collection)), token.GTR, integer(0)), blockOf(statement), nil))
}

// emitTreeBreadthFirstSlice enqueues an intra-component []target slice during the
// breadth-first walk.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes anchor (*schema.RecordDeclaration) which declares the anchor record.
// Takes target (*schema.RecordDeclaration) which declares the referenced record.
// Takes valueExpression (string) which names the expression to encode.
// Takes depth (int) which counts nested record references.
// Takes positions (string) which names the encoder slice that keeps the slice start for
// the write step when the elements are owned records of the cyclic component.
func (e *emitter) emitTreeBreadthFirstSlice(
	component *schema.StronglyConnectedComponent,
	anchor *schema.RecordDeclaration,
	target *schema.RecordDeclaration,
	valueExpression string,
	depth int,
	positions string,
) {
	e.emitQueueLimit(target, lengthOf(e.expression(valueExpression)))
	indexVariable := fmt.Sprintf("treeSliceIndex_%d", depth)
	if target.Name == anchor.Name {
		if target.SortedBy != "" && target.SortedByFieldIndex >= 0 {
			e.emitOrderedTreeChildren(anchor, e.expression(valueExpression))
			return
		}
		e.begin(rangeLoop(identifier(indexVariable), nil, e.expression(valueExpression), blockOf()))
		e.add(set(pointerID, token.DEFINE, unary(token.AND, indexed(parenthesised(e.expression(valueExpression)), identifier(indexVariable)))))
		e.add(ifStatement(
			multiSet(expressions(blankID, existsID), token.DEFINE, indexed(selector(encoderReceiverID, treeReferencePrefix+anchor.Name), pointerID)), existsID,
			blockOf(giveBack(wireErrCycleOrDAGBomb)), nil,
		))
		e.add(set(selector(encoderReceiverID, queuePrefix+anchor.Name), token.ASSIGN, invoke(appendID, selector(encoderReceiverID, queuePrefix+anchor.Name), pointerID)))
		e.add(set(indexed(selector(encoderReceiverID, treeReferencePrefix+anchor.Name), pointerID), token.ASSIGN, asUint32(lengthOf(selector(encoderReceiverID, queuePrefix+anchor.Name)))))
		e.end()
		return
	}
	startVariable := fmt.Sprintf("tSlSt_%d", depth)
	e.emitTreeOwnedPosition(positions, asUint32(lengthOf(selector(encoderReceiverID, queuePrefix+target.Name))), valueExpression)
	if target.SortedBy != "" && target.SortedByFieldIndex >= 0 {
		e.emitOrderedRecords(target, selector(encoderReceiverID, queuePrefix+target.Name), e.expression(valueExpression))
		startVariable = sortedStartID.Name
	} else {
		queue := selector(encoderReceiverID, queuePrefix+target.Name)
		e.add(set(identifier(startVariable), token.DEFINE, lengthOf(queue)))
		e.emitQueueRecordValues(queue, e.expression(valueExpression))
	}
	subscriptVariable := fmt.Sprintf("treeChild_%d", depth)
	e.begin(loop(
		set(identifier(indexVariable), token.DEFINE, identifier(startVariable)), binaryExpression(identifier(indexVariable), token.LSS, lengthOf(selector(encoderReceiverID, queuePrefix+target.Name))),
		increment(identifier(indexVariable), token.INC), blockOf(),
	))
	e.add(set(identifier(subscriptVariable), token.DEFINE, indexed(selector(encoderReceiverID, queuePrefix+target.Name), identifier(indexVariable))))
	e.emitTreeBreadthFirstEdges(component, target, subscriptVariable, depth+1)
	e.end()
}

// emitTreeBreadthFirstMap sorts and enqueues an intra-component map[string]V during the
// breadth-first walk.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes mapRecord (*schema.RecordDeclaration) which describes the generated map entry.
// Takes valueExpression (string) which names the expression to encode.
// Takes depth (int) which counts nested record references.
func (e *emitter) emitTreeBreadthFirstMap(component *schema.StronglyConnectedComponent, mapRecord *schema.RecordDeclaration, valueExpression string, depth int) {
	e.emitQueueLimit(mapRecord, lengthOf(e.expression(valueExpression)))
	if e.mapEntryIsTreeEdge(mapRecord) {
		e.emitTreeMapIdentityCheck(&e.schema.Records[component.AnchorRecord], valueExpression)
	}
	startVariable := fmt.Sprintf("tMapSt_%d", depth)
	indexVariable := fmt.Sprintf("treeMapIndex_%d", depth)
	e.emitOrderedMapEntries(mapRecord, e.expression(valueExpression), identifier(startVariable))
	e.begin(loop(
		set(identifier(indexVariable), token.DEFINE, identifier(startVariable)), binaryExpression(identifier(indexVariable), token.LSS, lengthOf(selector(encoderReceiverID,
			queuePrefix+mapRecord.Name))),
		increment(identifier(indexVariable), token.INC), blockOf(),
	))
	e.add(set(entryID, token.DEFINE, unary(token.AND, indexed(selector(encoderReceiverID, queuePrefix+mapRecord.Name), identifier(indexVariable)))))
	e.emitTreeBreadthFirstEdges(component, mapRecord, "entry", depth+1)
	e.end()
}

// emitTreeMapIdentityCheck rejects a second visit to a non-empty map of tree nodes with
// ErrCycleOrDAGBomb.
//
// Copying map values hides cycles from node address checks.
//
// Takes anchor (*schema.RecordDeclaration) which is the anchor of the tree.
// Takes valueExpression (string) which names the map.
func (e *emitter) emitTreeMapIdentityCheck(anchor *schema.RecordDeclaration, valueExpression string) {
	seen := selector(encoderReceiverID, treeMapsPrefix+anchor.Name)
	e.begin(when(binaryExpression(lengthOf(e.expression(valueExpression)), token.GTR, integer(0))))
	e.add(set(identifier("mapIdentity"), token.DEFINE, invoke(selector(wireID, "MapIdentity"), e.expression(valueExpression))))
	e.add(returnIf(indexed(seen, identifier("mapIdentity")), wireErrCycleOrDAGBomb))
	e.add(set(indexed(seen, identifier("mapIdentity")), token.ASSIGN, trueID))
	e.end()
}

// emitTreeBreadthFirstUnion dispatches intra-component union variants during the @tree
// breadth-first walk.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes anchor (*schema.RecordDeclaration) which declares the anchor record.
// Takes unionDeclaration (*schema.UnionDeclaration) which declares the possible payloads.
// Takes valueExpression (string) which names the expression to encode.
// Takes depth (int) which counts nested record references.
// Takes positions (string) which names the encoder slice that keeps the payload reference
// for the write step when the arm is an owned record of the cyclic component.
func (e *emitter) emitTreeBreadthFirstUnion(
	component *schema.StronglyConnectedComponent,
	anchor *schema.RecordDeclaration,
	unionDeclaration *schema.UnionDeclaration,
	valueExpression string,
	depth int,
	positions string,
) {
	e.begin(switchType(set(unionValueID, token.DEFINE, assertType(parenthesised(e.expression(valueExpression)), nil))))
	for variantIndex := range unionDeclaration.Variants {
		variant := &unionDeclaration.Variants[variantIndex]
		if variant.PayloadKind != schema.UnionPayloadRecord || variant.Payload == nil {
			continue
		}
		target, ok := e.isRecord(variant.Payload.Name)
		if !ok || target.SCCIndex != component.ID {
			continue
		}
		e.cases(e.expression(unionVariantStruct(e.scopedType(unionDeclaration.Name), variant.Name)))
		e.emitTreeBreadthFirstRecordReference(component, anchor, target, unionValueLiteral, false, depth+1, positions)
	}
	e.end()
}

// emitPlanDAGInternHelpers emits pointer-interning and child-push helpers for @dag.
//
// Takes encoderType (string) which names the generated encoder.
// Takes anchor (*schema.RecordDeclaration) which declares the anchor record.
// Takes vertices ([]*schema.RecordDeclaration) which lists records in vertex order.
func (e *emitter) emitPlanDAGInternHelpers(encoderType string, anchor *schema.RecordDeclaration, vertices []*schema.RecordDeclaration) {
	graph := selector(encoderReceiverID, dagGraphPrefix+anchor.Name)
	for vertexIndex, record := range vertices {
		scopedRecord := e.typeReference(record.Name)
		e.beginFunction(
			dagPushMethod(anchor.Name, record.Name), encoderReceiver(encoderType),
			signature(parameters(parameter(pointerTo(identifier(scopedRecord)), pointerID.Name)), parameters(parameter(errorID))),
		)
		e.add(multiSet(
			expressions(identifierID, errID), token.DEFINE,
			invoke(
				selector(wireID, "DAGIntern"),
				unary(token.AND, graph),
				unary(token.AND, selector(encoderReceiverID, dagIDPrefix+record.Name)),
				unary(token.AND, selector(encoderReceiverID, dagPointersPrefix+record.Name)),
				pointerID, integer(vertexIndex),
			),
		))
		e.add(returnIf(errNotNil(), errID))
		e.add(giveBack(invoke(selector(graph, "PushChild"), identifierID)))
		e.end()
	}
}

// emitPlanDAGReversePostorder emits a three-colour depth-first walk that assigns
// canonical reverse postorder indices.
//
// Takes encoderType (string) which names the generated encoder.
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
func (e *emitter) emitPlanDAGReversePostorder(encoderType string, component *schema.StronglyConnectedComponent) {
	vertices := e.dagVertexRecords(component)
	anchor := vertices[0]
	vertexIndexByRecord := make(map[string]int, len(vertices))
	for index, record := range vertices {
		vertexIndexByRecord[record.Name] = index
	}

	e.emitPlanDAGInternHelpers(encoderType, anchor, vertices)
	e.emitPlanDAGExpandChildren(encoderType, component, vertices, vertexIndexByRecord)

	graph := selector(encoderReceiverID, dagGraphPrefix+anchor.Name)
	stack := selector(graph, "Stack")

	e.beginFunction("pwkPlanDAG_"+anchor.Name, encoderReceiver(encoderType), signature(nil, parameters(parameter(errorID))))
	e.emitPlanDAGSeedRoots(anchor, vertices, graph, stack)
	e.emitPlanDAGWalkLoop(anchor, vertices, graph)
	e.emitPlanDAGOrder(vertices)
	e.add(giveBack(nilID))
	e.end()
}

// emitPlanDAGSeedRoots interns all external DAG roots onto the initial walk stack.
//
// Takes anchor (*schema.RecordDeclaration) which declares the anchor record.
// Takes vertices ([]*schema.RecordDeclaration) which lists records in vertex order.
// Takes graph (ast.Expr) which selects the encoder's wire.DAGEncodeGraph.
// Takes stack (ast.Expr) which selects graph.Stack.
func (e *emitter) emitPlanDAGSeedRoots(anchor *schema.RecordDeclaration, vertices []*schema.RecordDeclaration, graph, stack ast.Expr) {
	e.begin(rangeLoop(blankID, dagRootID, selector(encoderReceiverID, dagRootsPrefix+anchor.Name), blockOf()))
	e.begin(switchOn(nil, selector(dagRootID, "kind")))
	for vertexIndex, record := range vertices {
		e.cases(integer(vertexIndex))
		e.add(multiSet(
			expressions(identifierID, errID), token.DEFINE,
			invoke(
				selector(wireID, "DAGIntern"),
				unary(token.AND, graph),
				unary(token.AND, selector(encoderReceiverID, dagIDPrefix+record.Name)),
				unary(token.AND, selector(encoderReceiverID, dagPointersPrefix+record.Name)),
				selector(dagRootID, "pointer_"+record.Name), integer(vertexIndex),
			),
		))
		e.add(returnIf(errNotNil(), errID))
		e.add(set(stack, token.ASSIGN, invoke(appendID, stack, identifierID)))
	}
	e.end()
	e.end()
}

// emitPlanDAGWalkLoop emits the iterative three-colour DFS loop producing postorder.
//
// Takes anchor (*schema.RecordDeclaration) which declares the anchor record.
// Takes vertices ([]*schema.RecordDeclaration) which lists records in vertex order.
// Takes graph (ast.Expr) which selects the encoder's wire.DAGEncodeGraph.
func (e *emitter) emitPlanDAGWalkLoop(anchor *schema.RecordDeclaration, vertices []*schema.RecordDeclaration, graph ast.Expr) {
	stack := selector(graph, "Stack")
	visitState := selector(graph, "VisitState")
	nodeKind := selector(graph, "NodeKind")
	nodeLocal := selector(graph, "NodeLocalIndex")
	postBit := e.sharedSymbol("DAGFinishedBit")
	e.begin(loop(nil, binaryExpression(lengthOf(stack), token.GTR, integer(0)), nil, blockOf()))
	e.add(set(topID, token.DEFINE, indexed(stack, binaryExpression(lengthOf(stack), token.SUB, integer(1)))))
	e.add(set(stack, token.ASSIGN, sliceOf(stack, nil, binaryExpression(lengthOf(stack), token.SUB, integer(1)))))
	e.begin(when(binaryExpression(binaryExpression(topID, token.AND, identifier(postBit)), token.NEQ, integer(0))))
	e.add(set(vertexID, token.DEFINE, binaryExpression(topID, token.AND_NOT, identifier(postBit))))
	e.add(set(indexed(visitState, vertexID), token.ASSIGN, integer(2)))
	e.begin(switchOn(nil, indexed(nodeKind, vertexID)))
	for vertexIndex, record := range vertices {
		e.cases(integer(vertexIndex))
		e.add(set(
			selector(encoderReceiverID, dagPostPrefix+record.Name), token.ASSIGN,
			invoke(
				appendID, selector(encoderReceiverID, dagPostPrefix+record.Name),
				indexed(selector(encoderReceiverID, dagPointersPrefix+record.Name), indexed(nodeLocal, vertexID)),
			),
		))
	}
	e.end()
	e.add(branchTo(token.CONTINUE))
	e.end()
	e.add(ifStatement(nil, binaryExpression(indexed(visitState, topID), token.EQL, integer(2)), blockOf(branchTo(token.CONTINUE)), nil))
	e.add(returnIf(binaryExpression(indexed(visitState, topID), token.EQL, integer(1)), wireErrCycleOrDAGBomb))
	e.add(set(indexed(visitState, topID), token.ASSIGN, integer(1)))
	e.add(set(stack, token.ASSIGN, invoke(appendID, stack, binaryExpression(topID, token.OR, identifier(postBit)))))
	e.add(ifStatement(set(errID, token.DEFINE, invoke(selector(encoderReceiverID, "pwkDAGExpand_"+anchor.Name), topID)), errNotNil(), blockOf(giveBack(errID)), nil))
	e.end()
}

// emitPlanDAGExpandChildren emits pwkDAGExpand_<Anchor> pushing child V_dag pointers.
//
// Takes encoderType (string) which names the generated encoder.
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes vertices ([]*schema.RecordDeclaration) which lists records in vertex order.
// Takes vertexIndexByRecord (map[string]int) which maps record names to vertex indices.
func (e *emitter) emitPlanDAGExpandChildren(
	encoderType string,
	component *schema.StronglyConnectedComponent,
	vertices []*schema.RecordDeclaration,
	vertexIndexByRecord map[string]int,
) {
	anchor := vertices[0]
	graph := selector(encoderReceiverID, dagGraphPrefix+anchor.Name)
	e.beginFunction(
		"pwkDAGExpand_"+anchor.Name, encoderReceiver(encoderType),
		signature(parameters(parameter(uint32ID, vertexID.Name)), parameters(parameter(errorID))),
	)
	e.begin(switchOn(nil, indexed(selector(graph, "NodeKind"), vertexID)))
	for vertexIndex, record := range vertices {
		e.cases(integer(vertexIndex))
		e.add(set(currentID, token.DEFINE, indexed(selector(encoderReceiverID, dagPointersPrefix+record.Name), indexed(selector(graph, "NodeLocalIndex"), vertexID))))
		e.add(set(blankID, token.ASSIGN, currentID))
		e.emitDAGDTOEdgesWalk(component, anchor.Name, record, vertexIndexByRecord, "current", 0)
	}
	e.end()
	e.add(giveBack(nilID))
	e.end()
}

// emitDAGDTOEdgesWalk expands DTO fields of currentRecord toward V_dag in sorted order.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes anchorName (string) which names the record anchoring the component.
// Takes currentRecord (*schema.RecordDeclaration) which declares the record at this step
// of the walk.
// Takes vertexIndexByRecord (map[string]int) which maps record names to vertex indices.
// Takes itemVariable (string) which names the current record in the generated loop.
// Takes depth (int) which counts nested record references.
func (e *emitter) emitDAGDTOEdgesWalk(
	component *schema.StronglyConnectedComponent,
	anchorName string,
	currentRecord *schema.RecordDeclaration,
	vertexIndexByRecord map[string]int,
	itemVariable string,
	depth int,
) {
	for fieldIndex := range currentRecord.Fields {
		field := &currentRecord.Fields[fieldIndex]
		if !e.fieldInDAGWalk(field, component) {
			continue
		}
		valueExpression := itemVariable + "." + goName(field.Name)
		e.begin(blockOf())
		e.emitDAGDTOFieldEdge(component, anchorName, field, vertexIndexByRecord, valueExpression, depth)
		e.end()
	}
}

// emitDAGDTOFieldEdge expands one DTO field reaching component during the DAG depth-first
// walk.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes anchorName (string) which names the record anchoring the component.
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes vertexIndexByRecord (map[string]int) which maps record names to vertex indices.
// Takes valueExpression (string) which names the expression to encode.
// Takes depth (int) which counts nested record references.
func (e *emitter) emitDAGDTOFieldEdge(
	component *schema.StronglyConnectedComponent,
	anchorName string,
	field *schema.FieldDeclaration,
	vertexIndexByRecord map[string]int,
	valueExpression string,
	depth int,
) {
	switch field.Type.Kind {
	case schema.TypeNamed:
		if target, ok := e.isRecord(field.Type.Name); ok {
			e.emitDAGDTOReferenceEdge(component, anchorName, target, vertexIndexByRecord, valueExpression, field.Type.Optional, depth)
		} else if unionDeclaration, ok := e.isUnion(field.Type.Name); ok {
			e.emitDAGDTOUnionEdge(component, anchorName, unionDeclaration, vertexIndexByRecord, valueExpression, depth)
		}
	case schema.TypeSlice:
		if field.Type.Element == nil || field.Type.Element.Kind != schema.TypeNamed {
			return
		}
		if target, ok := e.isRecord(field.Type.Element.Name); ok {
			e.emitDAGDTOSliceEdge(component, anchorName, target, vertexIndexByRecord, valueExpression, depth)
		} else if unionDeclaration, ok := e.isUnion(field.Type.Element.Name); ok {
			e.begin(rangeLoop(blankID, armID, e.expression(valueExpression), blockOf()))
			e.emitDAGDTOUnionEdge(component, anchorName, unionDeclaration, vertexIndexByRecord, armID.Name, depth)
			e.end()
		}

	case schema.TypeMap:
		e.emitDAGDTOMapEdge(component, anchorName, field, vertexIndexByRecord, valueExpression, depth)
	case schema.TypeScalar, schema.TypeString, schema.TypeBytes, schema.TypeArray, schema.TypeValue:
	}
}

// emitDAGDTOReferenceEdge pushes a single V_dag target or walks an owned intermediate DTO
// pointer.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes anchorName (string) which names the record anchoring the component.
// Takes target (*schema.RecordDeclaration) which declares the referenced record.
// Takes vertexIndexByRecord (map[string]int) which maps record names to vertex indices.
// Takes valueExpression (string) which names the expression to encode.
// Takes optional (bool) which reports whether an absent payload is valid.
// Takes depth (int) which counts nested record references.
func (e *emitter) emitDAGDTOReferenceEdge(
	component *schema.StronglyConnectedComponent,
	anchorName string,
	target *schema.RecordDeclaration,
	vertexIndexByRecord map[string]int,
	valueExpression string,
	optional bool,
	depth int,
) {
	if _, isVertex := vertexIndexByRecord[target.Name]; isVertex {
		if optional {
			e.begin(when(binaryExpression(e.expression(valueExpression), token.NEQ, nilID)))
		}
		pushCall := invoke(selector(encoderReceiverID, dagPushMethod(anchorName, target.Name)), e.expression(valueExpression))
		e.add(ifStatement(set(errID, token.DEFINE, pushCall), errNotNil(), blockOf(giveBack(errID)), nil))
		if optional {
			e.end()
		}
		return
	}
	if !optional {
		e.add(returnIf(binaryExpression(e.expression(valueExpression), token.EQL, nilID), wireErrInvalidValue))
	} else {
		e.begin(when(binaryExpression(e.expression(valueExpression), token.NEQ, nilID)))
	}
	e.emitDAGDTOIntermediateEdge(component, anchorName, target, vertexIndexByRecord, valueExpression, depth)
	if optional {
		e.end()
	}
}

// emitDAGDTOIntermediateEdge walks an owned intermediate DTO that is known not to be nil.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes anchorName (string) which names the record anchoring the component.
// Takes target (*schema.RecordDeclaration) which declares the intermediate record.
// Takes vertexIndexByRecord (map[string]int) which maps record names to vertex indices.
// Takes valueExpression (string) which names a non-nil pointer to the intermediate DTO.
// Takes depth (int) which counts nested record references.
func (e *emitter) emitDAGDTOIntermediateEdge(
	component *schema.StronglyConnectedComponent,
	anchorName string,
	target *schema.RecordDeclaration,
	vertexIndexByRecord map[string]int,
	valueExpression string,
	depth int,
) {
	subscriptVariable := fmt.Sprintf("child_%d", depth)
	e.add(set(identifier(subscriptVariable), token.DEFINE, e.expression(valueExpression)))
	e.emitDAGDTOEdgesWalk(component, anchorName, target, vertexIndexByRecord, subscriptVariable, depth+1)
}

// emitDAGDTOSliceEdge walks a slice field reaching component during the DAG depth-first
// walk.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes anchorName (string) which names the record anchoring the component.
// Takes target (*schema.RecordDeclaration) which declares the referenced record.
// Takes vertexIndexByRecord (map[string]int) which maps record names to vertex indices.
// Takes valueExpression (string) which names the expression to encode.
// Takes depth (int) which counts nested record references.
func (e *emitter) emitDAGDTOSliceEdge(
	component *schema.StronglyConnectedComponent,
	anchorName string,
	target *schema.RecordDeclaration,
	vertexIndexByRecord map[string]int,
	valueExpression string,
	depth int,
) {
	if target.SortedBy != "" && target.SortedByFieldIndex >= 0 {
		e.emitOrderedDAGEdges(component, anchorName, target, vertexIndexByRecord, valueExpression, depth)
		return
	}
	indexVariable := fmt.Sprintf("sliceIndex_%d", depth)
	if _, isVertex := vertexIndexByRecord[target.Name]; isVertex {
		e.begin(rangeLoop(blankID, elementID, e.expression(valueExpression), blockOf()))
		e.add(ifStatement(set(errID, token.DEFINE, invoke(selector(encoderReceiverID, dagPushMethod(anchorName, target.Name)), elementID)), errNotNil(), blockOf(giveBack(errID)), nil))
		e.end()
		return
	}
	subscriptVariable := fmt.Sprintf("child_%d", depth)
	e.begin(rangeLoop(identifier(indexVariable), nil, e.expression(valueExpression), blockOf()))
	e.add(set(identifier(subscriptVariable), token.DEFINE, unary(token.AND, indexed(parenthesised(e.expression(valueExpression)), identifier(indexVariable)))))
	e.emitDAGDTOEdgesWalk(component, anchorName, target, vertexIndexByRecord, subscriptVariable, depth+1)
	e.end()
}

// emitDAGDTOMapEdge visits map values in sorted key order and clears the borrowed slots.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes anchorName (string) which names the record anchoring the component.
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes vertexIndexByRecord (map[string]int) which maps record names to vertex indices.
// Takes valueExpression (string) which names the expression to encode.
// Takes depth (int) which counts nested record references.
func (e *emitter) emitDAGDTOMapEdge(
	component *schema.StronglyConnectedComponent,
	anchorName string,
	field *schema.FieldDeclaration,
	vertexIndexByRecord map[string]int,
	valueExpression string,
	depth int,
) {
	mapRecord, ok := e.isRecord(field.DesugaredRecord)
	if !ok {
		return
	}
	value := &mapRecord.Fields[1]
	e.emitQueueLimit(mapRecord, lengthOf(e.expression(valueExpression)))
	baseVariable := fmt.Sprintf("mapKeyBase_%d", depth)
	keyVariable := fmt.Sprintf("mapKey_%d", depth)
	e.begin(when(binaryExpression(lengthOf(e.expression(valueExpression)), token.GTR, integer(0))))
	e.emitReserveQueue(encoderMapKeys, e.expression(valueExpression))
	e.add(set(identifier(baseVariable), token.DEFINE, lengthOf(encoderMapKeys)))
	e.add(rangeLoop(identifier(keyVariable), nil, e.expression(valueExpression), blockOf(set(encoderMapKeys, token.ASSIGN, invoke(appendID, encoderMapKeys, identifier(keyVariable))))))
	e.add(evaluate(invoke(selector(slicesID, "Sort"), sliceOf(encoderMapKeys, identifier(baseVariable), nil))))
	e.begin(rangeLoop(blankID, identifier(keyVariable), sliceOf(encoderMapKeys, identifier(baseVariable), nil), blockOf()))
	subscriptVariable := fmt.Sprintf("mapValue_%d", depth)
	e.add(set(identifier(subscriptVariable), token.DEFINE, indexed(parenthesised(e.expression(valueExpression)), identifier(keyVariable))))
	if target, found := e.isRecord(value.Type.Name); found && value.Type.Kind == schema.TypeNamed && !value.Type.Optional && !e.isDAGVertex(target) {
		e.emitDAGDTOIntermediateEdge(component, anchorName, target, vertexIndexByRecord, "(&"+subscriptVariable+")", depth+1)
	} else {
		e.emitDAGDTOFieldEdge(component, anchorName, value, vertexIndexByRecord, subscriptVariable, depth+1)
	}
	e.end()
	e.add(evaluate(invoke(clearID, sliceOf(encoderMapKeys, identifier(baseVariable), nil))))
	e.add(set(encoderMapKeys, token.ASSIGN, sliceOf(encoderMapKeys, nil, identifier(baseVariable))))
	e.end()
}

// emitDAGDTOUnionEdge dispatches union variants targeting component during the DAG
// depth-first walk.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes anchorName (string) which names the record anchoring the component.
// Takes unionDeclaration (*schema.UnionDeclaration) which declares the possible payloads.
// Takes vertexIndexByRecord (map[string]int) which maps record names to vertex indices.
// Takes valueExpression (string) which names the expression to encode.
// Takes depth (int) which counts nested record references.
func (e *emitter) emitDAGDTOUnionEdge(
	component *schema.StronglyConnectedComponent,
	anchorName string,
	unionDeclaration *schema.UnionDeclaration,
	vertexIndexByRecord map[string]int,
	valueExpression string,
	depth int,
) {
	e.begin(switchType(set(unionValueID, token.DEFINE, assertType(parenthesised(e.expression(valueExpression)), nil))))
	for variantIndex := range unionDeclaration.Variants {
		variant := &unionDeclaration.Variants[variantIndex]
		if variant.PayloadKind != schema.UnionPayloadRecord || variant.Payload == nil {
			continue
		}
		target, ok := e.isRecord(variant.Payload.Name)
		if !ok || !e.recordInDAGWalk(component, target) {
			continue
		}
		e.cases(e.expression(unionVariantStruct(e.scopedType(unionDeclaration.Name), variant.Name)))
		e.emitDAGDTOReferenceEdge(component, anchorName, target, vertexIndexByRecord, unionValueLiteral, false, depth+1)
	}
	e.end()
}

// emitPlanRecord generates the method that collects a table's strings, blobs and child
// records.
//
// Takes encoderType (string) which names the generated encoder.
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
func (e *emitter) emitPlanRecord(encoderType string, record *schema.RecordDeclaration) {
	directRoot := isDirectRoot(record)
	if directRoot {
		e.emitPlanRoot(record, encoderType)

		return
	}

	var startIndex ast.Expr = identifier("startIndex")
	inputParameter := parameter(intID, "startIndex")
	input := e.recordPassSource(record)
	var remaining ast.Expr = lengthOf(input)
	if e.directRecordSlices[record.Name] != nil {
		startIndex = integer(0)
		inputParameter = parameter(arrayOf(nil, identifier(e.scopedType(record.Name))), "items")
	} else {
		remaining = binaryExpression(remaining, token.SUB, startIndex)
	}
	inputs := parameters(inputParameter)
	slots := e.stringSlots[record.Name]
	if slots.width > 0 {
		inputs = append(inputs, parameter(uint32SliceType(), stringReferencesID.Name))
	}
	e.beginFunction(
		recordPlanMethodPrefix+record.Name, encoderReceiver(encoderType),
		signature(inputs, parameters(parameter(errorID))),
	)
	if slots.width > 0 {
		e.emitDirectStringBuffer(record, remaining, slots.width)
	} else if e.recordUsesStringReferencesSlice(record) {
		e.emitStringReferencesReserve(record, remaining)
	}
	e.begin(loop(set(indexID, token.DEFINE, startIndex), binaryExpression(indexID, token.LSS, lengthOf(input)), increment(indexID, token.INC), blockOf()))
	e.add(set(itemID, token.DEFINE, e.recordPassItem(record, input)))
	e.add(set(blankID, token.ASSIGN, itemID))
	if slots.width > 0 {
		e.emitRecordStringSlots(slots.width)
	}
	fixedStringIndex := 0
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		if field.Deprecated {
			continue
		}
		e.emitPlanField(record, field, false, &fixedStringIndex)
	}
	e.end()
	e.add(giveBack(nilID))
	e.end()
}

// emitStringReferencesReserve hints the string table spill size and reserves room in the
// record's string reference slice when the record has fixed string fields.
//
// Takes record (*schema.RecordDeclaration) which identifies the record table.
// Takes remaining (ast.Expr) which gives the number of records about to be planned.
func (e *emitter) emitStringReferencesReserve(record *schema.RecordDeclaration, remaining ast.Expr) {
	fixedPerRecord := e.recordFixedStringCount(record)
	if fixedPerRecord <= 0 {
		return
	}
	need := identifier("need")
	e.add(ifStatement(
		set(identifier("remaining"), token.DEFINE, remaining),
		binaryExpression(identifier("remaining"), token.GTR, integer(0)),
		blockOf(
			set(need, token.DEFINE, binaryExpression(identifier("remaining"), token.MUL, integer(fixedPerRecord))),
			evaluate(invoke(selector(encoderStringTable, "SetSpillHint"), need)),
			set(
				selector(encoderReceiverID, stringReferencesPrefix+record.Name), token.ASSIGN,
				invoke(selector(slicesID, "Grow"), selector(encoderReceiverID, stringReferencesPrefix+record.Name), need),
			),
		),
		nil,
	))
}

// emitDirectStringBuffer uses a reusable slice when a direct table outgrows its fixed
// string slots.
//
// Takes record (*schema.RecordDeclaration) which identifies the direct table.
// Takes remaining (ast.Expr) which gives the record count.
// Takes width (int) which counts string references per record.
func (e *emitter) emitDirectStringBuffer(record *schema.RecordDeclaration, remaining ast.Expr, width int) {
	buffer := selector(encoderReceiverID, stringReferencesPrefix+record.Name)
	need := identifier("need")
	e.add(set(need, token.DEFINE, binaryExpression(remaining, token.MUL, integer(width))))
	e.add(evaluate(invoke(selector(encoderStringTable, "SetSpillHint"), need)))
	e.add(ifStatement(
		nil, binaryExpression(need, token.GTR, lengthOf(stringReferencesID)),
		blockOf(
			set(buffer, token.ASSIGN, sliceOf(invoke(selector(slicesID, "Grow"), buffer, need), nil, need)),
			set(stringReferencesID, token.ASSIGN, buffer),
		), nil,
	))
}

// emitPlanField interns strings, counts blobs and vectors, and queues child records.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes directRoot (bool) which reports whether the input root bypasses the record queue.
// Takes fixedStringIndex (*int) which tracks the next fixed string reference.
func (e *emitter) emitPlanField(record *schema.RecordDeclaration, field *schema.FieldDeclaration, directRoot bool, fixedStringIndex *int) {
	valueExpression := "item." + goName(field.Name)
	if record.Synthetic {
		if field.Name == "key" {
			valueExpression = "item.key"
		} else {
			valueExpression = "item.value"
		}
	}
	stringSlice := stringReferencesPrefix + record.Name

	if e.handlePlanTreeComponentSkip(record, field) {
		return
	}

	switch field.Type.Kind {
	case schema.TypeString:
		if !directRoot && e.stringSlots[record.Name].width > 0 {
			e.add(set(indexed(stringSlotsID, integer(*fixedStringIndex)), token.ASSIGN, invoke(encoderInternStringID, e.expression(valueExpression))))
			*fixedStringIndex++
			return
		}
		e.emitPlanStringField(field, valueExpression, stringSlice, directRoot, fixedStringIndex, isSortKeyField(record, field))
	case schema.TypeBytes:
		e.add(ifStatement(
			nil, binaryExpression(lengthOf(e.expression(valueExpression)), token.GTR, integer(0)),
			blockOf(
				increment(encoderBlobCount, token.INC), set(encoderBlobBytes, token.ADD_ASSIGN, asUint64(lengthOf(e.expression(valueExpression)))),
				returnIf(binaryExpression(encoderBlobBytes, token.GTR, wireMaxWireBytesV1), wireErrLimitExceeded),
			),
			nil,
		))
	case schema.TypeValue:
		if field.Type.Optional {
			e.begin(when(binaryExpression(e.expression(valueExpression), token.NEQ, nilID)))
			e.emitCollectValueCall(unary(token.MUL, e.expression(valueExpression)))
			e.end()
		} else {
			e.emitCollectValueCall(e.expression(valueExpression))
		}
	case schema.TypeNamed:
		e.emitPlanNamedField(record, field, valueExpression, stringSlice, directRoot, fixedStringIndex)
	case schema.TypeSlice:
		e.emitPlanSliceField(record, field, valueExpression, stringSlice)
	case schema.TypeMap:
		e.emitPlanMapField(field, valueExpression)
	case schema.TypeScalar, schema.TypeArray:
	}
}

// emitPlanStringField interns a string and stores its reference in a fixed root slot or
// the record queue.
//
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes valueExpression (string) which names the expression to encode.
// Takes stringSlice (string) which identifies the string references for this record.
// Takes directRoot (bool) which reports whether the input root bypasses the record queue.
// Takes fixedStringIndex (*int) which tracks the next fixed string reference.
// Takes sortKey (bool) which selects internKeyStringID for map and @sorted_by keys.
func (e *emitter) emitPlanStringField(field *schema.FieldDeclaration, valueExpression, stringSlice string, directRoot bool, fixedStringIndex *int, sortKey bool) {
	intern := encoderInternStringID
	if sortKey {
		intern = encoderInternKeyStringID
	}
	if directRoot {
		slot := *fixedStringIndex
		*fixedStringIndex++
		if field.Layout.HasBitmask {
			e.add(ifStatement(
				nil, binaryExpression(e.expression(valueExpression), token.NEQ, nilID),
				blockOf(set(indexed(rootStringReferencesID, integer(slot)), token.ASSIGN, invoke(intern, pointerTo(e.expression(valueExpression))))), nil,
			))
		} else {
			e.add(set(indexed(rootStringReferencesID, integer(slot)), token.ASSIGN, invoke(intern, e.expression(valueExpression))))
		}
		return
	}
	if field.Layout.HasBitmask {
		e.add(ifStatement(
			nil, binaryExpression(e.expression(valueExpression), token.NEQ, nilID),
			blockOf(set(selector(encoderReceiverID, stringSlice), token.ASSIGN, invoke(appendID, selector(encoderReceiverID, stringSlice), invoke(intern, pointerTo(e.expression(valueExpression)))))),
			nil,
		))
	} else {
		e.add(set(selector(encoderReceiverID, stringSlice), token.ASSIGN, invoke(appendID, selector(encoderReceiverID, stringSlice), invoke(intern, e.expression(valueExpression)))))
	}
}

// isSortKeyField reports whether a field orders its record's entries.
//
// Map entries sort by their key and @sorted_by records sort by the named field, so these
// strings must reach the slab unchanged.
//
// Takes record (*schema.RecordDeclaration) which declares the sort order.
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
//
// Returns bool which reports whether field is the record's sort key.
func isSortKeyField(record *schema.RecordDeclaration, field *schema.FieldDeclaration) bool {
	return record.SortedBy != "" && field.Name == record.SortedBy
}

// dagPushMethod names the method that interns and pushes one record type of a DAG
// component.
//
// Takes anchor (string) which names the record anchoring the component.
// Takes record (string) which names the interned record.
//
// Returns string which is pwkDAGPush_<Anchor>_<Record>.
func dagPushMethod(anchor, record string) string {
	return "pwkDAGPush_" + anchor + "_" + record
}
