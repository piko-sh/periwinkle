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
	"piko.sh/periwinkle/wire"
)

// unionPlanArms selects the union arms that emitPlanUnionValue collects.
type unionPlanArms uint8

const (
	// unionPlanAllArms collects every arm.
	unionPlanAllArms unionPlanArms = iota

	// unionPlanDAGRootArms collects external DAG roots in field order.
	unionPlanDAGRootArms

	// unionPlanOtherArms collects the remaining union references after the owner table.
	unionPlanOtherArms
)

// emitPlanNamedField collects references from a named field.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes valueExpression (string) which names the expression to encode.
// Takes stringSlice (string) which identifies the string references for this record.
// Takes directRoot (bool) which reports whether the input root bypasses the record queue.
// Takes fixedStringIndex (*int) which tracks the next fixed string reference.
func (e *emitter) emitPlanNamedField(
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	valueExpression, stringSlice string,
	directRoot bool,
	fixedStringIndex *int,
) {
	if unionDeclaration, ok := e.isUnion(field.Type.Name); ok {
		directStringSlot := -1
		if directRoot && e.hasString && unionHasStringVariant(unionDeclaration) {
			directStringSlot = *fixedStringIndex
			*fixedStringIndex++
		}
		e.emitPlanUnionValue(record, unionDeclaration, valueExpression, field.Type.Optional, stringSlice, directStringSlot, unionPlanAllArms)
		return
	}
	target, ok := e.isRecord(field.Type.Name)
	if !ok {
		return
	}
	if record.Synthetic && !field.Type.Optional && target.Graph != schema.GraphDAG && target.Graph != schema.GraphShared {
		e.emitQueueLimit(target, integer(1))
		e.add(set(collectQueue(target.Name), token.ASSIGN, invoke(appendID, collectQueue(target.Name), unary(token.AND, e.expression(valueExpression)))))
		return
	}
	e.emitPlanRecordPointer(record, target, valueExpression, field.Type.Optional)
}

// emitPlanRecordPointer queues owned records, first visits to shared records and external
// DAG roots. A missing required reference returns ErrInvalidValue.
//
// Takes source (*schema.RecordDeclaration) which holds the reference.
// Takes target (*schema.RecordDeclaration) which declares the referenced record.
// Takes pointerExpression (string) which computes the pointer to the referenced record.
// Takes optional (bool) which reports whether an absent payload is valid.
func (e *emitter) emitPlanRecordPointer(source, target *schema.RecordDeclaration, pointerExpression string, optional bool) {
	if optional && e.isDAGVertex(target) && source.SCCIndex == target.SCCIndex {
		return
	}
	if !e.isDAGVertex(target) && target.Graph == schema.GraphShared {
		if optional {
			e.begin(when(binaryExpression(e.expression(pointerExpression), token.NEQ, nilID)))
		}
		e.add(ifStatement(
			multiSet(
				expressions(blankID, blankID, errID), token.DEFINE,
				invoke(
					selector(wireID, "InternPtr"),
					unary(token.AND, collectSharedReferences(target.Name)),
					unary(token.AND, collectQueue(target.Name)),
					e.expression(pointerExpression),
					asUint32(binaryExpression(wireMaxWireBytesV1, token.QUO, integer(target.KnownStride))),
				),
			),
			errNotNil(), blockOf(giveBack(errID)), nil,
		))
		if optional {
			e.end()
		}
		return
	}
	if !optional {
		e.add(returnIf(binaryExpression(e.expression(pointerExpression), token.EQL, nilID), wireErrInvalidValue))
	} else {
		e.begin(when(binaryExpression(e.expression(pointerExpression), token.NEQ, nilID)))
	}
	if e.isDAGVertex(target) {
		if source.SCCIndex != target.SCCIndex {
			e.emitPushDAGRoot(target, pointerExpression)
		}
	} else {
		e.emitQueueLimit(target, integer(1))
		e.add(set(collectQueue(target.Name), token.ASSIGN, invoke(appendID, collectQueue(target.Name), e.expression(pointerExpression))))
	}
	if optional {
		e.end()
	}
}

// emitPushDAGRoot adds an external reference to the graph traversal roots.
//
// Takes target (*schema.RecordDeclaration) which declares the referenced record.
// Takes pointerExpression (string) which computes the pointer to the referenced record.
func (e *emitter) emitPushDAGRoot(target *schema.RecordDeclaration, pointerExpression string) {
	component := &e.schema.SCCs[target.SCCIndex]
	vertices := e.dagVertexRecords(component)
	anchor := vertices[0]
	vertexIndex := 0
	for index, record := range vertices {
		if record.Name == target.Name {
			vertexIndex = index
			break
		}
	}
	e.add(returnIf(
		binaryExpression(asUint64(lengthOf(selector(encoderReceiverID, "dagRoots_"+anchor.Name))), token.GEQ, binaryExpression(wireMaxWireBytesV1, token.QUO, integer(size4))),
		wireErrLimitExceeded,
	))
	e.add(set(
		selector(encoderReceiverID, "dagRoots_"+anchor.Name), token.ASSIGN,
		invoke(
			appendID, selector(encoderReceiverID, "dagRoots_"+anchor.Name),
			composite(identifier(e.internalSymbol("DAGRoot_"+anchor.Name)), keyed(identifier("pointer_"+target.Name), e.expression(pointerExpression)), keyed(kindID, integer(vertexIndex))),
		),
	))
}

// handlePlanTreeComponentSkip skips @tree breadth-first edges whilst handling union
// string/bytes arms.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
//
// Returns bool which reports whether the breadth-first traversal owns this edge.
func (e *emitter) handlePlanTreeComponentSkip(record *schema.RecordDeclaration, field *schema.FieldDeclaration) bool {
	if !record.InCyclicSCC || record.SCCIndex < 0 || e.schema.SCCs[record.SCCIndex].AnchorGraph != schema.GraphTree {
		return false
	}
	if !e.fieldReachesCyclicComponent(field, record.SCCIndex) {
		return false
	}
	if field.Type.Kind == schema.TypeNamed {
		if _, ok := e.isUnion(field.Type.Name); ok {
			return false
		}
	}
	if field.Type.Kind == schema.TypeSlice && field.Type.Element != nil {
		if _, ok := e.isUnion(field.Type.Element.Name); ok {
			return false
		}
	}
	return true
}

// emitPlanUnionValue collects strings, blobs and record references from an active union
// arm.
//
// Takes source (*schema.RecordDeclaration) which holds the union.
// Takes unionDeclaration (*schema.UnionDeclaration) which declares the possible payloads.
// Takes valueExpression (string) which names the expression to encode.
// Takes optional (bool) which reports whether an absent payload is valid.
// Takes stringReferenceSlice (string) which holds references for string payloads.
// Takes directStringSlot (int) which selects the fixed string slot on the root.
// Takes arms (unionPlanArms) which selects the arms to collect.
func (e *emitter) emitPlanUnionValue(
	source *schema.RecordDeclaration,
	unionDeclaration *schema.UnionDeclaration,
	valueExpression string,
	optional bool,
	stringReferenceSlice string,
	directStringSlot int,
	arms unionPlanArms,
) {
	if !optional {
		e.add(returnIf(binaryExpression(e.expression(valueExpression), token.EQL, nilID), wireErrInvalidValue))
	}
	if !unionNeedsPlanStep(unionDeclaration) {
		return
	}
	e.begin(switchType(set(unionValueID, token.DEFINE, assertType(parenthesised(e.expression(valueExpression)), nil))))
	e.cases(nilID)
	for index := range unionDeclaration.Variants {
		variant := &unionDeclaration.Variants[index]
		collect, known := e.unionPlanCollects(source, variant, arms)
		if !known {
			e.fail("unknown union record payload " + variant.Payload.Name)
			return
		}
		if !collect {
			continue
		}
		e.cases(identifier(unionVariantStruct(e.scopedType(unionDeclaration.Name), variant.Name)))
		e.emitPlanUnionVariant(source, variant, stringReferenceSlice, directStringSlot)
	}
	e.end()
}

// unionPlanCollects reports whether the selected set of arms includes a variant.
//
// Takes source (*schema.RecordDeclaration) which holds the union.
// Takes variant (*schema.UnionVariant) which declares the arm.
// Takes arms (unionPlanArms) which selects the arms to collect.
//
// Returns collect (bool) which reports whether the arm needs a case.
// Returns known (bool) which is false when a record payload names no record.
func (e *emitter) unionPlanCollects(source *schema.RecordDeclaration, variant *schema.UnionVariant, arms unionPlanArms) (collect, known bool) {
	switch variant.PayloadKind {
	case schema.UnionPayloadString, schema.UnionPayloadBytes, schema.UnionPayloadValue:
		return arms != unionPlanDAGRootArms, true
	case schema.UnionPayloadRecord:
		target, ok := e.isRecord(variant.Payload.Name)
		if !ok {
			return false, false
		}
		dagRoot := e.isDAGRootEdge(source, target)
		return arms == unionPlanAllArms || (arms == unionPlanDAGRootArms) == dagRoot, true
	case schema.UnionPayloadUnit, schema.UnionPayloadScalar, schema.UnionPayloadEnum:
	}
	return false, true
}

// emitPlanUnionVariant collects the string, blob or record reference of one union arm.
//
// Takes source (*schema.RecordDeclaration) which holds the union.
// Takes variant (*schema.UnionVariant) which declares the arm.
// Takes stringReferenceSlice (string) which holds references for string payloads.
// Takes directStringSlot (int) which selects the fixed string slot on the root.
func (e *emitter) emitPlanUnionVariant(source *schema.RecordDeclaration, variant *schema.UnionVariant, stringReferenceSlice string, directStringSlot int) {
	switch variant.PayloadKind {
	case schema.UnionPayloadString:
		if directStringSlot >= 0 {
			e.add(set(indexed(rootStringReferencesID, integer(directStringSlot)), token.ASSIGN, invoke(encoderInternStringID, selector(unionValueID, valueFieldName.Name))))
		} else {
			e.add(set(selector(encoderReceiverID, stringReferenceSlice), token.ASSIGN,
				invoke(appendID, selector(encoderReceiverID, stringReferenceSlice), invoke(encoderInternStringID, selector(unionValueID, valueFieldName.Name)))))
		}
	case schema.UnionPayloadBytes:
		e.add(ifStatement(
			nil, binaryExpression(lengthOf(selector(unionValueID, valueFieldName.Name)), token.GTR, integer(0)),
			blockOf(
				increment(encoderBlobCount, token.INC), set(encoderBlobBytes, token.ADD_ASSIGN, asUint64(lengthOf(selector(unionValueID, valueFieldName.Name)))),
				returnIf(binaryExpression(encoderBlobBytes, token.GTR, wireMaxWireBytesV1), wireErrLimitExceeded),
			),
			nil,
		))
	case schema.UnionPayloadValue:
		e.emitCollectValueCall(selector(unionValueID, valueFieldName.Name))
	case schema.UnionPayloadRecord:
		target, ok := e.isRecord(variant.Payload.Name)
		if !ok {
			e.fail("missing union payload record " + variant.Payload.Name)
			return
		}
		if source.InCyclicSCC && target.SCCIndex == source.SCCIndex && e.schema.SCCs[source.SCCIndex].AnchorGraph == schema.GraphTree {
			e.add(returnIf(binaryExpression(e.expression(unionValueLiteral), token.EQL, nilID), wireErrInvalidValue))
		} else {
			e.emitPlanRecordPointer(source, target, unionValueLiteral, false)
		}
	case schema.UnionPayloadUnit, schema.UnionPayloadScalar, schema.UnionPayloadEnum:
	}
}

// emitPlanSliceField counts vector elements and queues referenced data.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes valueExpression (string) which names the expression to encode.
// Takes stringSlice (string) which identifies the string references for this record.
func (e *emitter) emitPlanSliceField(record *schema.RecordDeclaration, field *schema.FieldDeclaration, valueExpression, stringSlice string) {
	if targetSection, ok := e.schema.SectionByID(field.TargetSectionID); ok && targetSection.Kind == wire.SectionKindFixedVector {
		slot := e.slotConstant(targetSection)
		vectorCount := indexed(selector(encoderReceiverID, "vectorCounts"), identifier(slot))
		e.add(returnIf(
			binaryExpression(
				asUint64(lengthOf(e.expression(valueExpression))), token.GTR,
				binaryExpression(binaryExpression(wireMaxWireBytesV1, token.QUO, integer(targetSection.Stride)), token.SUB, vectorCount),
			),
			wireErrLimitExceeded,
		))
		e.add(set(vectorCount, token.ADD_ASSIGN, asUint64(lengthOf(e.expression(valueExpression)))))
		if target := e.sortedReferenceTarget(targetSection); target != nil {
			e.begin(blockOf())
			e.emitOrderedRecords(target, selector(encoderReceiverID, sortedReferencesPrefix+targetSection.Name), e.expression(valueExpression))
			e.emitPlanRecordSlice(field.Type.Element, record, orderedID.Name)
			e.end()
			return
		}
	}
	element := field.Type.Element
	if element == nil {
		return
	}
	if element.Kind == schema.TypeString {
		e.begin(when(binaryExpression(lengthOf(e.expression(valueExpression)), token.GTR, integer(0))))
		e.add(set(selector(encoderReceiverID, stringSlice), token.ASSIGN, invoke(selector(slicesID, "Grow"), selector(encoderReceiverID, stringSlice), lengthOf(e.expression(valueExpression)))))
		e.add(rangeLoop(
			blankID, identifier("stringValue"), e.expression(valueExpression),
			blockOf(set(selector(encoderReceiverID, stringSlice), token.ASSIGN, invoke(appendID, selector(encoderReceiverID, stringSlice), invoke(encoderInternStringID, identifier("stringValue"))))),
		))
		e.end()
		return
	}
	if element.Kind == schema.TypeBytes {
		e.add(rangeLoop(
			blankID, identifier("blobValue"), e.expression(valueExpression),
			blockOf(ifStatement(
				nil, binaryExpression(lengthOf(identifier("blobValue")), token.GTR, integer(0)),
				blockOf(
					increment(encoderBlobCount, token.INC), set(encoderBlobBytes, token.ADD_ASSIGN, asUint64(lengthOf(identifier("blobValue")))),
					returnIf(binaryExpression(encoderBlobBytes, token.GTR, wireMaxWireBytesV1), wireErrLimitExceeded),
				),
				nil,
			)),
		))
		return
	}
	if element.Kind == schema.TypeValue {
		e.emitPlanValueSlice(valueExpression)
		return
	}
	if element.Kind != schema.TypeNamed {
		return
	}
	if unionDeclaration, ok := e.isUnion(element.Name); ok {
		e.emitPlanUnionSlice(record, field, unionDeclaration, valueExpression)
		return
	}
	e.emitPlanRecordSlice(element, record, valueExpression)
}

// emitPlanValueSlice collects dynamic value elements in a []value field during pass 1.
//
// Takes valueExpression (string) which names the slice expression to encode.
func (e *emitter) emitPlanValueSlice(valueExpression string) {
	e.begin(rangeLoop(blankID, identifier("dynamicValue"), e.expression(valueExpression), blockOf()))
	e.emitCollectValueCall(identifier("dynamicValue"))
	e.end()
}

// emitPlanUnionSlice queues the values of a []Union field for pwkPlanVector_<S> and pass
// 2, and pushes the @dag roots among them in field order.
//
// Takes record (*schema.RecordDeclaration) which holds the field.
// Takes field (*schema.FieldDeclaration) which declares the []Union field.
// Takes unionDeclaration (*schema.UnionDeclaration) which declares the possible payloads.
// Takes valueExpression (string) which names the slice to encode.
func (e *emitter) emitPlanUnionSlice(record *schema.RecordDeclaration, field *schema.FieldDeclaration, unionDeclaration *schema.UnionDeclaration, valueExpression string) {
	if section, found := e.schema.SectionByID(field.TargetSectionID); found {
		e.add(set(selector(encoderReceiverID, vectorUnionsPrefix+section.Name), token.ASSIGN,
			spreadCall(appendID, selector(encoderReceiverID, vectorUnionsPrefix+section.Name), e.expression(valueExpression))))
	}
	if e.unionHasDAGRootArm(record, unionDeclaration) {
		e.begin(rangeLoop(blankID, identifier(unionItemName), e.expression(valueExpression), blockOf()))
		e.emitPlanUnionValue(record, unionDeclaration, unionItemName, false, "", -1, unionPlanDAGRootArms)
		e.end()
	}
}

// emitPlanUnionVector collects strings, blobs and record references from queued union
// values.
//
// The verifier claims the vector's owned records after the entire owner table. The
// encoder must queue them in the same order.
//
// Takes encoderType (string) which names the generated encoder.
// Takes section (*schema.ResolvedSection) which describes the union vector.
func (e *emitter) emitPlanUnionVector(encoderType string, section *schema.ResolvedSection) {
	unionDeclaration, ok := e.isUnion(section.ElementType.Name)
	if !ok {
		e.fail("missing union vector declaration " + section.ElementType.Name)
		return
	}
	owner, ok := e.isRecord(section.OwnerRecord)
	if !ok {
		e.fail("missing union vector owner record " + section.OwnerRecord)
		return
	}
	stringReferenceSlice := ""
	if e.hasString && unionHasStringVariant(unionDeclaration) {
		stringReferenceSlice = "vecStrRefs_" + section.Name
	}
	e.beginFunction(
		vectorPlanMethodPrefix+section.Name, encoderReceiver(encoderType),
		signature(parameters(parameter(intID, "startIndex")), parameters(parameter(errorID))),
	)
	e.begin(rangeLoop(blankID, identifier(unionItemName), sliceOf(selector(encoderReceiverID, vectorUnionsPrefix+section.Name), identifier("startIndex"), nil), blockOf()))
	e.emitPlanUnionValue(owner, unionDeclaration, unionItemName, false, stringReferenceSlice, -1, unionPlanOtherArms)
	e.end()
	e.add(giveBack(nilID))
	e.end()
}

// planUnionVectors lists the union vectors to process after their owner table.
//
// Takes record (*schema.RecordDeclaration) which owns the vectors.
//
// Returns []*schema.ResolvedSection which holds the vectors in section order.
func (e *emitter) planUnionVectors(record *schema.RecordDeclaration) []*schema.ResolvedSection {
	var vectors []*schema.ResolvedSection
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		if section.OwnerRecord != record.Name || !e.unionVectorNeedsPlanStep(section) {
			continue
		}
		vectors = append(vectors, section)
	}
	return vectors
}

// unionVectorNeedsPlanStep reports whether a union vector has strings, blobs or owned or
// shared record references to collect after its owner table.
//
// Takes section (*schema.ResolvedSection) which describes the wire section.
//
// Returns bool which reports whether pwkPlanVector_<S> exists for the section.
func (e *emitter) unionVectorNeedsPlanStep(section *schema.ResolvedSection) bool {
	if section.Kind != wire.SectionKindFixedVector || section.ElementType == nil || section.ElementType.Kind != schema.TypeNamed {
		return false
	}
	unionDeclaration, ok := e.isUnion(section.ElementType.Name)
	if !ok {
		return false
	}
	owner, ok := e.isRecord(section.OwnerRecord)
	if !ok {
		return false
	}
	for index := range unionDeclaration.Variants {
		variant := &unionDeclaration.Variants[index]
		switch variant.PayloadKind {
		case schema.UnionPayloadString, schema.UnionPayloadBytes, schema.UnionPayloadValue:
			return true
		case schema.UnionPayloadRecord:
			if target, found := e.isRecord(variant.Payload.Name); found && !e.isDAGRootEdge(owner, target) {
				return true
			}
		case schema.UnionPayloadUnit, schema.UnionPayloadScalar, schema.UnionPayloadEnum:
		}
	}
	return false
}

// unionHasDAGRootArm reports whether a union held by source has a record arm into a @dag
// from outside it.
//
// Takes source (*schema.RecordDeclaration) which holds the union.
// Takes unionDeclaration (*schema.UnionDeclaration) which declares the possible payloads.
//
// Returns bool which reports whether the plan step pushes @dag traversal roots for the
// union.
func (e *emitter) unionHasDAGRootArm(source *schema.RecordDeclaration, unionDeclaration *schema.UnionDeclaration) bool {
	for index := range unionDeclaration.Variants {
		variant := &unionDeclaration.Variants[index]
		if variant.PayloadKind != schema.UnionPayloadRecord {
			continue
		}
		if target, ok := e.isRecord(variant.Payload.Name); ok && e.isDAGRootEdge(source, target) {
			return true
		}
	}
	return false
}

// isDAGRootEdge reports whether a reference enters the target's DAG from outside the
// component.
//
// Takes source (*schema.RecordDeclaration) which holds the reference.
// Takes target (*schema.RecordDeclaration) which is the referenced record.
//
// Returns bool which reports whether the edge is an external @dag root.
func (e *emitter) isDAGRootEdge(source, target *schema.RecordDeclaration) bool {
	return e.isDAGVertex(target) && source.SCCIndex != target.SCCIndex
}

// emitPlanMapField appends sorted map[string]V entries into the synthetic map record
// queue.
//
// Takes field (*schema.FieldDeclaration) which declares the field to encode.
// Takes valueExpression (string) which names the expression to encode.
func (e *emitter) emitPlanMapField(field *schema.FieldDeclaration, valueExpression string) {
	mapRecord, ok := e.isRecord(field.DesugaredRecord)
	if !ok {
		return
	}
	source := e.expression(valueExpression)
	e.begin(when(binaryExpression(lengthOf(source), token.GTR, integer(0))))
	e.emitQueueLimit(mapRecord, lengthOf(source))
	e.emitOrderedMapEntries(mapRecord, source, identifier("mapStart"))
	e.end()
}

// emitOrderedMapEntries appends a map to the record queue in key order.
//
// Takes record (*schema.RecordDeclaration) which declares the map entry type.
// Takes source (ast.Expr) which supplies the map after the size check.
// Takes start (*ast.Ident) which names the index of the first new entry.
func (e *emitter) emitOrderedMapEntries(record *schema.RecordDeclaration, source ast.Expr, start *ast.Ident) {
	entryType := identifier(e.internalSymbol("MapEntry_" + record.Name))
	queue := collectQueue(record.Name)
	entries := identifier("mapQueue")
	key, value := identifier("mapKey"), identifier("mapValue")
	e.add(set(entries, token.DEFINE, invoke(selector(slicesID, "Grow"), queue, lengthOf(source))))
	e.add(set(start, token.DEFINE, lengthOf(entries)))
	e.add(rangeLoop(key, value, source, blockOf(set(
		entries, token.ASSIGN, invoke(appendID, entries, composite(entryType, keyed(keyID, key), keyed(identifier("value"), value))),
	))))
	e.add(set(queue, token.ASSIGN, entries))
	e.add(evaluate(invoke(
		selector(slicesID, "SortFunc"), sliceOf(queue, start, nil),
		closure(
			signature(parameters(parameter(entryType, leftID.Name, rightID.Name)), parameters(parameter(intID))),
			blockOf(giveBack(invoke(selector(identifier("cmp"), "Compare"), selector(leftID, "key"), selector(rightID, "key")))),
		),
	)))
}

// unionNeedsPlanStep reports whether any variant stores a reference outside the union
// slot.
//
// Takes unionDeclaration (*schema.UnionDeclaration) which declares the possible payloads.
//
// Returns bool which reports whether the payload needs size or reference tracking.
func unionNeedsPlanStep(unionDeclaration *schema.UnionDeclaration) bool {
	for index := range unionDeclaration.Variants {
		kind := unionDeclaration.Variants[index].PayloadKind
		if kind == schema.UnionPayloadString || kind == schema.UnionPayloadBytes || kind == schema.UnionPayloadRecord || kind == schema.UnionPayloadValue {
			return true
		}
	}
	return false
}

// collectQueue selects the encoder queue that holds the records of one type in wire
// order.
//
// Takes recordName (string) which names the queued record type.
//
// Returns ast.Expr which selects the record's queue on the encoder.
func collectQueue(recordName string) ast.Expr {
	return selector(encoderReceiverID, "queue_"+recordName)
}

// collectSharedReferences selects the encoder map that gives each shared record its
// reference.
//
// Takes recordName (string) which names the shared record type.
//
// Returns ast.Expr which selects e.sharedReference_<recordName>.
func collectSharedReferences(recordName string) ast.Expr {
	return selector(encoderReceiverID, "sharedReference_"+recordName)
}
