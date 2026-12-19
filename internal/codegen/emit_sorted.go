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
	// sortedReferencesPrefix names queues of references in ascending key order.
	sortedReferencesPrefix = "sortedReferences_"

	// sortedStructsPrefix names scratch slices sorting inline @sorted_by structs.
	sortedStructsPrefix = "sortedStructs_"
)

var (
	// sortedStartID identifies the beginning of the current sorted slice.
	sortedStartID = identifier("sortedStart")

	// orderedID selects the entries of one sorted slice.
	orderedID = identifier("ordered")
)

// sortedReferenceTarget finds the record type used for comparison in a reference vector.
//
// Takes section (*schema.ResolvedSection) which identifies the collection storage.
//
// Returns *schema.RecordDeclaration which describes the sort key or is nil for other
// sections.
func (e *emitter) sortedReferenceTarget(section *schema.ResolvedSection) *schema.RecordDeclaration {
	target := e.inlineReferenceTarget(section)
	if target == nil || target.SortedBy == "" || target.SortedByFieldIndex < 0 {
		return nil
	}
	return target
}

// emitOrderedRecords sorts a private queue of pointers without moving caller data.
//
// The caller checks the wire budget before reserving the queue. A repeated key returns
// wire.ErrUnsorted. An invalid sort field index causes the generator to panic.
//
// Takes target (*schema.RecordDeclaration) which declares the sort key.
// Takes queue (ast.Expr) which identifies the encoder's pointer queue.
// Takes source (ast.Expr) which supplies a record slice or a slice of pointers.
func (e *emitter) emitOrderedRecords(target *schema.RecordDeclaration, queue, source ast.Expr) {
	pointers := target.Graph == schema.GraphDAG || target.Graph == schema.GraphShared
	e.add(set(sortedStartID, token.DEFINE, lengthOf(queue)))
	if pointers {
		e.add(set(queue, token.ASSIGN, spreadCall(appendID, queue, source)))
	} else {
		e.emitQueueRecordValues(queue, source)
	}
	e.add(set(orderedID, token.DEFINE, sliceOf(queue, sortedStartID, nil)))
	if pointers {
		e.add(rangeLoop(blankID, entryID, orderedID, blockOf(returnIf(binaryExpression(entryID, token.EQL, nilID), wireErrInvalidValue))))
	}
	keyName := goName(target.Fields[target.SortedByFieldIndex].Name)
	e.add(evaluate(invoke(
		selector(slicesID, "SortFunc"), orderedID,
		closure(
			signature(parameters(parameter(pointerTo(identifier(e.typeReference(target.Name))), leftID.Name, rightID.Name)), parameters(parameter(intID))),
			blockOf(giveBack(invoke(selector(identifier("cmp"), "Compare"), selector(leftID, keyName), selector(rightID, keyName)))),
		),
	)))
	e.begin(loop(set(indexID, token.DEFINE, integer(1)), binaryExpression(indexID, token.LSS, lengthOf(orderedID)), increment(indexID, token.INC), blockOf()))
	e.add(returnIf(
		binaryExpression(selector(indexed(orderedID, binaryExpression(indexID, token.SUB, integer(1))), keyName), token.EQL, selector(indexed(orderedID, indexID), keyName)),
		wireErrUnsorted,
	))
	e.end()
}

// emitOrderedStructs copies source into a reusable encoder scratch slice, sorts it by the
// struct's @sorted_by key, and rejects duplicate keys with wire.ErrUnsorted.
//
// Takes section (*schema.ResolvedSection) which names the scratch slice field.
// Takes structDeclaration (*schema.StructDeclaration) which identifies the sort key.
// Takes source (ast.Expr) which reads the caller's struct slice without mutating it.
//
// Returns ast.Expr which selects the sorted scratch slice.
func (e *emitter) emitOrderedStructs(section *schema.ResolvedSection, structDeclaration *schema.StructDeclaration, source ast.Expr) ast.Expr {
	scratch := selector(encoderReceiverID, sortedStructsPrefix+section.Name)
	keyName := goName(structDeclaration.Fields[structDeclaration.SortedByFieldIndex].Name)
	e.add(set(orderedID, token.DEFINE, spreadCall(appendID, sliceOf(scratch, nil, integer(0)), source)))
	e.add(set(scratch, token.ASSIGN, orderedID))
	e.add(evaluate(invoke(
		selector(slicesID, "SortFunc"), orderedID,
		closure(
			signature(parameters(parameter(identifier(e.typeReference(structDeclaration.Name)), leftID.Name, rightID.Name)), parameters(parameter(intID))),
			blockOf(giveBack(invoke(selector(identifier("cmp"), "Compare"), selector(leftID, keyName), selector(rightID, keyName)))),
		),
	)))
	e.begin(loop(set(indexID, token.DEFINE, integer(1)), binaryExpression(indexID, token.LSS, lengthOf(orderedID)), increment(indexID, token.INC), blockOf()))
	e.add(returnIf(
		binaryExpression(selector(indexed(orderedID, binaryExpression(indexID, token.SUB, integer(1))), keyName), token.EQL, selector(indexed(orderedID, indexID), keyName)),
		wireErrUnsorted,
	))
	e.end()
	return orderedID
}

// emitWriteStructFixedVector writes an inline struct slice into its FixedVector section,
// sorting elements first when the struct declares @sorted_by.
//
// Takes section (*schema.ResolvedSection) which describes the fixed vector.
// Takes slot (string) which names the section slot constant.
// Takes structDeclaration (*schema.StructDeclaration) which describes the element struct.
// Takes valueExpression (string) which reads the caller's struct slice.
func (e *emitter) emitWriteStructFixedVector(
	section *schema.ResolvedSection,
	slot string,
	structDeclaration *schema.StructDeclaration,
	valueExpression string,
) {
	e.emitVectorDestination(slot, structDeclaration.Size)
	values := e.expression(valueExpression)
	if structDeclaration.SortedBy != "" && structDeclaration.SortedByFieldIndex >= 0 {
		values = e.emitOrderedStructs(section, structDeclaration, values)
	}
	e.begin(rangeLoop(elementIndexID, elementID, values, blockOf()))
	e.add(ifStatement(
		set(
			errID, token.DEFINE,
			invoke(
				identifier(e.internalSymbol("EncodeStruct_"+structDeclaration.Name)),
				sliceOf(
					destinationVectorID, binaryExpression(elementIndexID, token.MUL, integer(structDeclaration.Size)),
					binaryExpression(parenthesised(binaryExpression(elementIndexID, token.ADD, integer(1))), token.MUL, integer(structDeclaration.Size)),
				),
				elementID,
			),
		),
		errNotNil(), blockOf(giveBack(errID)), nil,
	))
	e.end()
}

// emitOrderedDAGEdges visits child records in the order used by the wire encoder.
//
// The depth-first traversal borrows the target queue before graph indices are assigned.
// It releases the temporary entries before the encoding pass begins.
//
// Takes component (*schema.StronglyConnectedComponent) which identifies the recursive
// graph.
// Takes anchorName (string) which names the graph's anchor record.
// Takes target (*schema.RecordDeclaration) which declares the child records.
// Takes vertexIndexByRecord (map[string]int) which identifies vertex tables by name.
// Takes valueExpression (string) which names the caller's slice.
// Takes depth (int) which distinguishes nested record traversals.
func (e *emitter) emitOrderedDAGEdges(
	component *schema.StronglyConnectedComponent, anchorName string, target *schema.RecordDeclaration,
	vertexIndexByRecord map[string]int, valueExpression string, depth int,
) {
	source := e.expression(valueExpression)
	if _, vertex := vertexIndexByRecord[target.Name]; vertex {
		e.add(returnIf(binaryExpression(asUint64(lengthOf(source)), token.GTR, binaryExpression(wireMaxWireBytesV1, token.QUO, integer(size4))), wireErrLimitExceeded))
	} else {
		e.emitQueueLimit(target, lengthOf(source))
	}
	queue := selector(encoderReceiverID, "queue_"+target.Name)
	e.emitOrderedRecords(target, queue, source)
	e.begin(rangeLoop(blankID, entryID, orderedID, blockOf()))
	e.emitDAGDTOReferenceEdge(component, anchorName, target, vertexIndexByRecord, entryID.Name, false, depth)
	e.end()
	e.add(evaluate(invoke(clearID, orderedID)))
	e.add(set(queue, token.ASSIGN, sliceOf(queue, nil, sortedStartID)))
}

// emitOrderedTreeChildren assigns each child its breadth-first index after sorting.
//
// Takes anchor (*schema.RecordDeclaration) which declares the tree node and its sort key.
// Takes source (ast.Expr) which supplies the child records.
func (e *emitter) emitOrderedTreeChildren(anchor *schema.RecordDeclaration, source ast.Expr) {
	e.emitOrderedRecords(anchor, selector(encoderReceiverID, "queue_"+anchor.Name), source)
	references := selector(encoderReceiverID, "treeNodeIndex_"+anchor.Name)
	e.begin(rangeLoop(indexID, entryID, orderedID, blockOf()))
	e.add(ifStatement(
		multiSet(expressions(blankID, existsID), token.DEFINE, indexed(references, entryID)), existsID,
		blockOf(giveBack(wireErrCycleOrDAGBomb)), nil,
	))
	position := binaryExpression(binaryExpression(sortedStartID, token.ADD, indexID), token.ADD, integer(1))
	e.add(set(indexed(references, entryID), token.ASSIGN, asUint32(position)))
	e.end()
}

// emitTreeSliceStart finds the first child in wire order without sorting the input.
//
// Takes target (*schema.RecordDeclaration) which describes the tree node's ordering.
// Takes source (ast.Expr) which selects a non-empty slice of children.
func (e *emitter) emitTreeSliceStart(target *schema.RecordDeclaration, source ast.Expr) {
	var first ast.Expr = integer(0)
	if target.SortedBy != "" && target.SortedByFieldIndex >= 0 {
		first = identifier("first")
		key := goName(target.Fields[target.SortedByFieldIndex].Name)
		e.add(set(first, token.DEFINE, integer(0)))
		e.begin(loop(set(indexID, token.DEFINE, integer(1)), binaryExpression(indexID, token.LSS, lengthOf(source)), increment(indexID, token.INC), blockOf()))
		e.add(ifStatement(nil, binaryExpression(selector(indexed(source, indexID), key), token.LSS, selector(indexed(source, first), key)),
			blockOf(set(first, token.ASSIGN, indexID)), nil))
		e.end()
	}
	reference := indexed(selector(encoderReceiverID, "treeNodeIndex_"+target.Name), unary(token.AND, indexed(parenthesised(source), first)))
	e.add(set(startID, token.DEFINE, binaryExpression(reference, token.SUB, integer(1))))
}

// inlineReferenceTarget identifies vectors that need checks in record field order.
//
// Shared records receive indices on first use, including references in other fields.
// Sorted slices require separate key comparisons within each owned range.
//
// Takes section (*schema.ResolvedSection) which describes the wire collection.
//
// Returns *schema.RecordDeclaration which identifies the target or is nil for other
// vectors.
func (e *emitter) inlineReferenceTarget(section *schema.ResolvedSection) *schema.RecordDeclaration {
	if !section.IsReferenceVector {
		return nil
	}
	target, ok := e.recordBySectionID(section.ReferenceTargetSectionID)
	if !ok {
		return nil
	}
	if target.SortedBy != "" || target.Graph == schema.GraphShared && !e.isDAGVertex(target) {
		return target
	}
	return nil
}

// emitReferenceSliceCheck checks references and sort keys within one owned slice.
//
// The caller has checked the slice bounds and ownership. Every reference must pass its
// own bounds check before the verifier reads the corresponding sort key.
//
// Takes target (*schema.RecordDeclaration) which describes the referenced records.
// Takes vector (*schema.ResolvedSection) which contains the references.
// Takes sectionID (string) which identifies the referring record section.
// Takes offset (uint32) which locates the collection within the record.
func (e *emitter) emitReferenceSliceCheck(target *schema.RecordDeclaration, vector *schema.ResolvedSection, sectionID string, offset uint32) {
	var key *schema.FieldDeclaration
	if target.SortedBy != "" && target.SortedByFieldIndex >= 0 {
		key = &target.Fields[target.SortedByFieldIndex]
		targetSlot := e.slotConstant(&e.schema.Sections[target.Slot])
		e.add(set(targetMetadataID, token.DEFINE, indexed(sectionsID, identifier(targetSlot))))
		if key.Since > 0 {
			e.add(returnIf(binaryExpression(binaryExpression(sliceCountID, token.GTR, integer(1)), token.LAND,
				binaryExpression(selector(targetMetadataID, metaStride), token.LSS, integer(key.Layout.Offset+key.Layout.Size))),
				verificationFailure(wirePhaseRecords, identifier(sectionID), binaryExpression(recordOffsetID, token.ADD, integer(offset)), recordIndexID,
					quoted("missing sort keys compare equal"), wireErrUnsorted)))
		}
		e.add(local(token.VAR, previousOffsetID.Name, uint64ID))
	}
	vectorOffset := asUint64(selector(indexed(sectionsID, identifier(e.slotConstant(vector))), metaOffset))
	e.add(set(elementOffsetID, token.DEFINE, binaryExpression(vectorOffset, token.ADD, binaryExpression(asUint64(sliceStartID), token.MUL, integer(size4)))))
	e.add(set(vectorID, token.DEFINE, sliceOf(bufferID, elementOffsetID, nil)))
	position := identifier("position")
	e.begin(loop(set(position, token.DEFINE, asUint32(integer(0))), binaryExpression(position, token.LSS, sliceCountID), increment(position, token.INC), blockOf()))
	e.add(set(indexID, token.DEFINE, binaryExpression(sliceStartID, token.ADD, position)))
	e.add(set(referenceID, token.DEFINE, invoke(littleEndianUint32, sliceOf(vectorID, nil, integer(size4)))))
	e.emitFixedVectorReferenceCheck(target, e.sectionIDConstant(vector))
	if key != nil {
		row := binaryExpression(asUint64(binaryExpression(referenceID, token.SUB, integer(1))), token.MUL, asUint64(selector(targetMetadataID, metaStride)))
		e.add(set(currentOffsetID, token.DEFINE, binaryExpression(binaryExpression(asUint64(selector(targetMetadataID, metaOffset)), token.ADD, row), token.ADD, integer(key.Layout.Offset))))
		e.begin(when(binaryExpression(position, token.GTR, integer(0))))
		e.emitKeyOrderCheck(key, sectionID, offset)
		e.end()
		e.add(set(previousOffsetID, token.ASSIGN, currentOffsetID))
	}
	e.emitFixedVectorStepEnd(size4)
}
