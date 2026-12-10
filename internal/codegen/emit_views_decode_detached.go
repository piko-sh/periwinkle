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

// emitDetachedFill generates a record fill that bounds recursion for records in cycles.
//
// A recursive root is always a deferred fill record, so only deferred fills need the
// address of a temporary view.
//
// Takes target (*schema.RecordDeclaration) which describes the record the view reads.
// Takes viewExpression (ast.Expr) which produces the record view.
// Takes context (ast.Expr) which refers to the decode context.
// Takes output (ast.Expr) which points to the destination.
func (e *emitter) emitDetachedFill(target *schema.RecordDeclaration, viewExpression, context, output ast.Expr) {
	if !isDeferredFillRecord(target) {
		e.add(evaluate(invoke(selector(viewExpression, symbolFill), output, context)))
		return
	}
	if !isCyclicRoot(target) {
		e.add(evaluate(invoke(selector(context, symbolDetachedFill+target.Name), viewExpression, output)))
		return
	}
	e.begin(blockOf())
	e.add(set(childID, token.DEFINE, viewExpression))
	e.add(evaluate(invoke(selector(context, symbolDetachedFill+target.Name), unary(token.AND, childID), output)))
	e.end()
}

// emitDeferredFillMethods bounds the stack used by detached decoding.
//
// At detachedDecodeDepth, the decoder queues further fills until the current recursion
// unwinds. No caller can read the destinations before decoding finishes.
//
// Takes decodeContext (string) which names the generated context type.
// Takes records ([]*schema.RecordDeclaration) which lists the records in cycles.
func (e *emitter) emitDeferredFillMethods(decodeContext string, records []*schema.RecordDeclaration) {
	if len(records) == 0 {
		return
	}
	receiver := parameters(parameter(pointerTo(identifier(decodeContext)), decodeContextReceiverID.Name))
	mapValues := e.byValueMapValueRecords()
	limit := binaryExpression(selector(decodeContextReceiverID, depthID.Name), token.GEQ, integer(detachedDecodeDepth))
	for _, record := range records {
		scopedRecord := e.typeReference(record.Name)
		viewType := ast.Expr(identifier(e.scopedType(record.Name) + viewSuffix))
		if isCyclicRoot(record) {
			viewType = pointerTo(viewType)
		}
		pendingType := indexed(selector(wireID, "PendingFill"), identifier(scopedRecord))
		pending := selector(decodeContextReceiverID, pendingFieldName(record))
		e.directive(noInlineDirective)
		e.beginFunction(symbolDetachedFill+record.Name, receiver, signature(
			parameters(parameter(viewType, viewReceiverID.Name), parameter(pointerTo(identifier(scopedRecord)), outputID.Name)), nil,
		))
		e.begin(when(limit))
		e.add(set(pending, token.ASSIGN, invoke(appendID, pending, composite(pendingType, keyed(identifier("Output"), outputID), keyed(identifier("Index"), selector(viewReceiverID, indexID.Name))))))
		e.add(giveBack())
		e.end()
		e.add(increment(selector(decodeContextReceiverID, depthID.Name), token.INC))
		e.add(evaluate(invoke(selector(viewReceiverID, symbolFill), outputID, decodeContextReceiverID)))
		e.add(increment(selector(decodeContextReceiverID, depthID.Name), token.DEC))
		e.end()

		if !mapValues[record.Name] {
			continue
		}
		mapType := mapOf(stringID, identifier(scopedRecord))
		pendingMapType := e.internalSymbol(symbolPendingMapFill + record.Name)
		e.beginType(pendingMapType, structOf(nil), false)
		e.member(parameter(mapType, targetMapID.Name))
		e.member(parameter(stringID, keyID.Name))
		e.member(parameterIndex())
		e.end()
		pendingMap := selector(decodeContextReceiverID, pendingMapFieldName(record))
		pendingEntry := composite(identifier(pendingMapType), keyed(targetMapID, targetMapID), keyed(keyID, keyID), keyed(indexID, selector(viewReceiverID, indexID.Name)))
		e.directive(noInlineDirective)
		e.beginFunction(symbolDetachedMapFill+record.Name, receiver, signature(
			parameters(parameter(viewType, viewReceiverID.Name), parameter(mapType, targetMapID.Name), parameter(stringID, keyID.Name)), nil,
		))
		e.begin(when(limit))
		e.add(set(pendingMap, token.ASSIGN, invoke(appendID, pendingMap, pendingEntry)))
		e.add(giveBack())
		e.end()
		e.add(local(token.VAR, valueID.Name, identifier(scopedRecord)))
		e.add(increment(selector(decodeContextReceiverID, depthID.Name), token.INC))
		e.add(evaluate(invoke(selector(viewReceiverID, symbolFill), unary(token.AND, valueID), decodeContextReceiverID)))
		e.add(increment(selector(decodeContextReceiverID, depthID.Name), token.DEC))
		e.add(set(indexed(targetMapID, keyID), token.ASSIGN, valueID))
		e.end()
	}
	e.emitDrainMethod(receiver, records, mapValues)
}

// emitDrainMethod generates the loop that runs every queued detached fill.
//
// Takes receiver ([]*ast.Field) which declares the decode context receiver.
// Takes records ([]*schema.RecordDeclaration) which lists the records in cycles.
// Takes mapValues (map[string]bool) which holds the records that maps store by value.
func (e *emitter) emitDrainMethod(receiver []*ast.Field, records []*schema.RecordDeclaration, mapValues map[string]bool) {
	e.beginFunction(symbolDrain, receiver, signature(parameters(parameter(pointerTo(identifier(e.documentType())), documentID.Name)), nil))
	e.begin(loop(nil, nil, nil, blockOf()))
	for _, record := range records {
		e.emitDrainStep(selector(decodeContextReceiverID, pendingFieldName(record)), record, false)
		if mapValues[record.Name] {
			e.emitDrainStep(selector(decodeContextReceiverID, pendingMapFieldName(record)), record, true)
		}
	}
	e.add(giveBack())
	e.end()
	e.end()
}

// emitDrainStep generates the step that takes the last queued fill of one queue.
//
// Takes queue (ast.Expr) which selects the queue in the decode context.
// Takes record (*schema.RecordDeclaration) which describes the queued record.
// Takes byValue (bool) which selects the queue of map values stored by value.
func (e *emitter) emitDrainStep(queue ast.Expr, record *schema.RecordDeclaration, byValue bool) {
	last := binaryExpression(countID, token.SUB, integer(1))
	e.begin(ifStatement(set(countID, token.DEFINE, lengthOf(queue)), binaryExpression(countID, token.GTR, integer(0)), blockOf(), nil))
	e.add(set(itemID, token.DEFINE, indexed(queue, last)))
	e.add(set(queue, token.ASSIGN, sliceOf(queue, nil, last)))
	indexField := "Index"
	if byValue {
		indexField = indexID.Name
	}
	view := invoke(selector(documentID, symbolRecordGetter+record.Name), selector(itemID, indexField))
	method := symbolDetachedFill + record.Name
	arguments := []ast.Expr{selector(itemID, "Output")}
	if byValue {
		method = symbolDetachedMapFill + record.Name
		arguments = []ast.Expr{selector(itemID, targetMapID.Name), selector(itemID, keyID.Name)}
	}
	if isCyclicRoot(record) {
		e.add(set(childID, token.DEFINE, view))
		e.add(evaluate(invoke(selector(decodeContextReceiverID, method), append([]ast.Expr{unary(token.AND, childID)}, arguments...)...)))
	} else {
		e.add(evaluate(invoke(selector(decodeContextReceiverID, method), append([]ast.Expr{view}, arguments...)...)))
	}
	e.add(branchTo(token.CONTINUE))
	e.end()
}

// emitDetachedDecodeFinish drains queued fills without retaining the caller's root view.
//
// Takes document (ast.Expr) which selects the verified document.
func (e *emitter) emitDetachedDecodeFinish(document ast.Expr) {
	if e.hasDeferredFills {
		e.add(evaluate(invoke(selector(decodeContextID, symbolDrain), document)))
	}
}

// emitDetachedTableSliceFill fills a detached record slice, reusing one view for
// consecutive records of a recursive root.
//
// Takes field (*schema.FieldDeclaration) which declares the slice.
// Takes name (string) which supplies the exported field name.
func (e *emitter) emitDetachedTableSliceFill(field *schema.FieldDeclaration, name string) {
	element := unary(token.AND, indexed(sliceID, indexID))
	target, ok := e.isRecord(field.Type.Element.Name)
	if ok && isCyclicRoot(target) {
		e.add(set(childID, token.DEFINE, invoke(selector(viewReceiverID, name+symbolElementAt), integer(0))))
		e.add(set(startID, token.DEFINE, sliceStartExpression(field, name)))
		e.begin(rangeLoop(indexID, nil, countID, blockOf()))
		e.add(evaluate(invoke(selector(childID, symbolRecordSeek+target.Name), binaryExpression(startID, token.ADD, asUint32(indexID)))))
		e.add(evaluate(invoke(selector(decodeContextID, symbolDetachedFill+target.Name), unary(token.AND, childID), element)))
		e.end()
		return
	}
	e.begin(rangeLoop(indexID, nil, countID, blockOf()))
	view := invoke(selector(viewReceiverID, name+symbolElementAt), indexID)
	if ok && isDeferredFillRecord(target) {
		e.add(evaluate(invoke(selector(decodeContextID, symbolDetachedFill+target.Name), view, element)))
	} else {
		e.add(evaluate(invoke(selector(view, symbolFill), element, decodeContextID)))
	}
	e.end()
}

// emitDetachedMapValueFill decodes a record stored by value in a map.
//
// A cyclic record may need a deferred fill before insertion.
//
// Takes target (*schema.RecordDeclaration) which describes the value record.
// Takes viewExpression (ast.Expr) which produces the value view.
// Takes keyExpression (ast.Expr) which produces the decoded key.
func (e *emitter) emitDetachedMapValueFill(target *schema.RecordDeclaration, viewExpression, keyExpression ast.Expr) {
	if !isDeferredFillRecord(target) {
		e.add(local(token.VAR, valueID.Name, identifier(e.typeReference(target.Name))))
		e.add(evaluate(invoke(selector(viewExpression, symbolFill), unary(token.AND, valueID), decodeContextID)))
		e.add(set(indexed(targetMapID, keyExpression), token.ASSIGN, valueID))
		return
	}
	if !isCyclicRoot(target) {
		e.add(evaluate(invoke(selector(decodeContextID, symbolDetachedMapFill+target.Name), viewExpression, targetMapID, keyExpression)))
		return
	}
	e.add(set(childID, token.DEFINE, viewExpression))
	e.add(evaluate(invoke(selector(decodeContextID, symbolDetachedMapFill+target.Name), unary(token.AND, childID), targetMapID, keyExpression)))
}
