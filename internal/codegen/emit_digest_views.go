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
	"strconv"
	"strings"

	"piko.sh/periwinkle/internal/schema"
)

// viewLocals names the locals and accessor call that read one field from a view.
type viewLocals struct {
	// accessor calls the field's view accessor.
	accessor ast.Expr

	// local names the field's value.
	local string

	// present names the field's presence flag.
	present string

	// count names the length of a slice or map.
	count string
}

// emitStructLoadHelper writes the helper that copies a struct view into a Go value.
//
// Takes declaration (*schema.StructDeclaration) which describes the struct.
func (j *digestEmitter) emitStructLoadHelper(declaration *schema.StructDeclaration) {
	generator := j.generator
	structType := identifier(generator.typeReference(declaration.Name))
	j.rocqLine(digestAllocatesNone)
	j.rocqLine(digestBorrowsView)
	j.beginFunction(generator.digestStructLoadHelper(declaration.Name), nil, signature(
		parameters(parameter(identifier(generator.scopedType(declaration.Name)+viewSuffix), viewReceiverID.Name)),
		parameters(parameter(structType)),
	))
	j.begin(giveBack(composite(structType)))
	for index := range declaration.Fields {
		field := &declaration.Fields[index]
		name := goName(field.Name)
		var value ast.Expr = invoke(selector(viewReceiverID, name))
		if child, ok := generator.isStruct(field.Type.Name); ok && field.Type.Kind == schema.TypeNamed {
			value = invoke(identifier(generator.digestStructLoadHelper(child.Name)), value)
		}
		j.element(keyed(identifier(name), value))
	}
	j.end()
	j.end()
}

// emitUnionViewHelper writes the digest helper of a union view.
//
// Takes declaration (*schema.UnionDeclaration) which describes the union.
func (j *digestEmitter) emitUnionViewHelper(declaration *schema.UnionDeclaration) {
	generator := j.generator
	j.sourceComponent = generator.unionCycle(declaration)
	unionName := generator.scopedType(declaration.Name)
	j.rocqLine(digestBorrowsView)
	j.beginFunction(generator.digestUnionViewHelper(declaration.Name), nil, signature(
		parameters(parameter(digesterType, digesterName), parameter(identifier(unionName+viewSuffix), viewReceiverID.Name), helperDepthParameter()), nil,
	))
	j.begin(switchOn(nil, invoke(selector(viewReceiverID, "Tag"))))
	for index := range declaration.Variants {
		j.emitUnionViewVariant(unionName, &declaration.Variants[index])
	}
	j.cases()
	j.fail(errNilValueName)
	j.end()
	j.end()
}

// emitUnionViewVariant emits one case of the union view digest switch.
//
// Takes unionName (string) which names the scoped union type.
// Takes variant (*schema.UnionVariant) which describes the active arm.
func (j *digestEmitter) emitUnionViewVariant(unionName string, variant *schema.UnionVariant) {
	generator := j.generator
	payload := digestPayloadID
	j.cases(identifier(unionTagConstant(unionName, variant.Name)))
	j.write("Tagged", integer(variant.Tag))
	accessor := selector(viewReceiverID, symbolUnionAccessor+variant.Name)
	switch variant.PayloadKind {
	case schema.UnionPayloadUnit:
		j.write(nodeUnit)
	case schema.UnionPayloadScalar:
		j.add(multiSet(expressions(payload, blankID), token.DEFINE, invoke(accessor)))
		j.scalarNode(variant.Payload.Scalar, false, payload)
	case schema.UnionPayloadEnum:
		enum, ok := generator.isEnum(variant.Payload.Name)
		if !ok {
			generator.fail("missing union view payload enum " + variant.Payload.Name)
			return
		}
		j.add(multiSet(expressions(payload, blankID), token.DEFINE, invoke(accessor)))
		j.scalarNode(enum.Underlying, false, payload)
	case schema.UnionPayloadString:
		j.add(multiSet(expressions(payload, blankID), token.DEFINE, invoke(selector(viewReceiverID, symbolUnionAccessor+variant.Name+"Bytes"))))
		j.write(nodeStringBytes, payload)
	case schema.UnionPayloadBytes:
		j.add(multiSet(expressions(payload, blankID), token.DEFINE, invoke(accessor)))
		j.write(nodeBytes, payload)
	case schema.UnionPayloadValue:
		j.add(multiSet(expressions(payload, blankID), token.DEFINE, invoke(accessor)))
		j.call(selector(digestPackageID, digestWriteValueView), digesterID, payload, binaryExpression(digestDepthID, token.ADD, integer(1)))
	case schema.UnionPayloadRecord:
		target, ok := generator.isRecord(variant.Payload.Name)
		if !ok {
			generator.fail("missing union view payload record " + variant.Payload.Name)
			return
		}
		j.add(multiSet(expressions(payload, blankID), token.DEFINE, invoke(accessor)))
		j.recordViewCall(target, payload)
	}
}

// recordViewCall passes a record view to its digest helper, by address for a cyclic root.
//
// Takes target (*schema.RecordDeclaration) which describes the record.
// Takes view (ast.Expr) which holds the record view.
func (j *digestEmitter) recordViewCall(target *schema.RecordDeclaration, view ast.Expr) {
	argument := view
	if isCyclicRoot(target) {
		argument = unary(token.AND, view)
	}
	j.call(identifier(j.generator.digestRecordViewHelper(target.Name)), digesterID, argument, j.recordDepth(target))
}

// emitRecordViewHelper writes the digest helper of a record view.
//
// Takes record (*schema.RecordDeclaration) which describes the record.
func (j *digestEmitter) emitRecordViewHelper(record *schema.RecordDeclaration) {
	generator := j.generator
	j.sourceComponent = recordCycle(record)
	var viewType ast.Expr = identifier(generator.scopedType(record.Name) + viewSuffix)
	if record.IsRoot {
		viewType = pointerTo(identifier(generator.rootName + viewSuffix))
	}
	j.rocqLine(digestBorrowsView)
	j.beginFunction(generator.digestRecordViewHelper(record.Name), nil, signature(
		parameters(parameter(digesterType, digesterName), parameter(viewType, viewReceiverID.Name), helperDepthParameter()), nil,
	))
	var key ast.Expr
	if schema.IsDigestLinked(record) {
		key = invoke(selector(digestPackageID, "RecordKey"), integer(record.SectionID), invoke(selector(viewReceiverID, "RecordIndex")))
	}
	linked := j.beginRecordBody(record, key)
	fields := liveDigestFields(record)
	j.emitRecordBody(fields, func(field digestField) fieldPlan {
		return j.viewFieldPlan(field)
	})
	if linked {
		j.write("EndLink")
	}
	j.end()
}

// viewPlan declares the local of a field read through its accessor. The accessor of an
// optional field also returns whether the field is present.
//
// Takes names (viewLocals) which names the locals.
// Takes optional (bool) which selects the two-result accessor.
// Takes accessor (ast.Expr) which reads the field.
// Takes required (func(*ast.Ident) ast.Expr) which tests a required field's local, or
// returns nil for a field that is always present.
// Takes emit (func(*ast.Ident)) which writes the node of the local.
//
// Returns fieldPlan which tests and writes the field.
func (j *digestEmitter) viewPlan(names viewLocals, optional bool, accessor ast.Expr, required func(*ast.Ident) ast.Expr, emit func(*ast.Ident)) fieldPlan {
	localID := identifier(names.local)
	if optional {
		j.define([]string{names.local, names.present}, accessor)
		return fieldPlan{present: identifier(names.present), emit: func() { emit(localID) }}
	}
	j.define([]string{names.local}, accessor)
	return fieldPlan{present: required(localID), emit: func() { emit(localID) }}
}

// viewFieldPlan declares the locals of one record field read from a view and describes
// how to write it.
//
// Takes field (digestField) which pairs the field with its ID.
//
// Returns fieldPlan which tests and writes the field.
func (j *digestEmitter) viewFieldPlan(field digestField) fieldPlan {
	declaration := field.field
	name := goName(declaration.Name)
	expression := &declaration.Type
	raw := declaration.RawIEEE754
	suffix := strconv.FormatUint(field.id, 10)
	names := viewLocals{
		accessor: invoke(selector(viewReceiverID, name)),
		local:    "field" + suffix,
		present:  "present" + suffix,
		count:    "count" + suffix,
	}
	optional := declaration.Layout.HasBitmask
	switch expression.Kind {
	case schema.TypeScalar:
		return j.viewPlan(names, optional, names.accessor,
			func(local *ast.Ident) ast.Expr { return j.scalarPresent(expression.Scalar, raw, local, declaration) },
			func(local *ast.Ident) { j.scalarNode(expression.Scalar, raw, local) })
	case schema.TypeString:
		return j.viewPlan(names, optional, invoke(selector(viewReceiverID, name+"Bytes")), notEmptyLocal,
			func(local *ast.Ident) { j.write(nodeStringBytes, local) })
	case schema.TypeBytes:
		return j.viewPlan(names, false, names.accessor, notEmptyLocal, func(local *ast.Ident) { j.write(nodeBytes, local) })
	case schema.TypeValue:
		return j.viewPlan(names, optional, names.accessor,
			func(local *ast.Ident) ast.Expr {
				return binaryExpression(invoke(selector(local, "Kind")), token.NEQ, selector(wireID, "ValueNull"))
			},
			func(local *ast.Ident) {
				j.call(selector(digestPackageID, digestWriteValueView), digesterID, local, binaryExpression(digestDepthID, token.ADD, integer(1)))
			})
	case schema.TypeArray:
		return j.viewPlan(names, optional, names.accessor,
			func(local *ast.Ident) ast.Expr { return j.arrayPresent(expression, raw, unary(token.AND, local)) },
			func(local *ast.Ident) { j.arrayNode(expression, raw, unary(token.AND, local)) })
	case schema.TypeNamed:
		return j.viewNamedFieldPlan(field, names)
	case schema.TypeSlice, schema.TypeMap:
		j.define([]string{names.count}, invoke(selector(viewReceiverID, name+"Len")))
		emit := func() { j.viewMapNode(declaration, name, names.count) }
		if expression.Kind == schema.TypeSlice {
			emit = func() { j.viewListNode(declaration, name, viewReceiverID, names.count) }
		}
		return fieldPlan{present: binaryExpression(identifier(names.count), token.NEQ, integer(0)), emit: emit}
	}
	return fieldPlan{present: falseID, emit: func() {}}
}

// viewNamedFieldPlan declares the locals of an enum, struct, union or record field read
// from a view.
//
// Takes field (digestField) which pairs the field with its ID.
// Takes names (viewLocals) which names the field's locals.
//
// Returns fieldPlan which tests and writes the field.
func (j *digestEmitter) viewNamedFieldPlan(field digestField, names viewLocals) fieldPlan {
	generator := j.generator
	declaration := field.field
	expression := &declaration.Type
	optional := declaration.Layout.HasBitmask || expression.Optional
	if enum, ok := generator.isEnum(expression.Name); ok {
		return j.viewPlan(names, optional, names.accessor,
			func(local *ast.Ident) ast.Expr {
				return binaryExpression(local, token.NEQ, generator.defaultValueExpression(declaration))
			},
			func(local *ast.Ident) { j.scalarNode(enum.Underlying, false, local) })
	}
	if structDeclaration, ok := generator.isStruct(expression.Name); ok {
		return j.viewStructFieldPlan(structDeclaration, field.id, names, optional)
	}
	if unionDeclaration, ok := generator.isUnion(expression.Name); ok {
		return j.viewPlan(names, false, names.accessor,
			func(local *ast.Ident) ast.Expr { return invoke(selector(local, "IsPresent")) },
			func(local *ast.Ident) {
				j.call(identifier(generator.digestUnionViewHelper(unionDeclaration.Name)), digesterID, local, j.unionDepth(unionDeclaration))
			})
	}
	target, ok := generator.isRecord(expression.Name)
	if !ok {
		generator.fail("missing named view record declaration " + expression.Name)
		return fieldPlan{present: falseID, emit: func() {}}
	}
	return j.viewPlan(names, optional, names.accessor,
		func(*ast.Ident) ast.Expr { return nil },
		func(local *ast.Ident) { j.recordViewCall(target, local) })
}

// viewStructFieldPlan declares the locals of a struct field read from a view. The view is
// copied into a Go value, which the value helpers digest using cached counts.
//
// Takes declaration (*schema.StructDeclaration) which describes the struct.
// Takes fieldID (uint64) which distinguishes cached count locals.
// Takes names (viewLocals) which names the field's locals.
// Takes optional (bool) which reports an optional field.
//
// Returns fieldPlan which tests and writes the field.
func (j *digestEmitter) viewStructFieldPlan(declaration *schema.StructDeclaration, fieldID uint64, names viewLocals, optional bool) fieldPlan {
	generator := j.generator
	load := identifier(generator.digestStructLoadHelper(declaration.Name))
	localID := identifier(names.local)
	if optional {
		view := "view" + strings.TrimPrefix(names.local, "field")
		j.define([]string{view, names.present}, names.accessor)
		return fieldPlan{present: identifier(names.present), emit: func() {
			j.define([]string{names.local}, invoke(load, identifier(view)))
			j.emitDigestStructCall(declaration, unary(token.AND, localID))
		}}
	}
	j.define([]string{names.local}, invoke(load, names.accessor))
	address := unary(token.AND, localID)
	suffix := strconv.FormatUint(fieldID, 10)
	countName := "structCount" + suffix
	countID := identifier(countName)
	if structUsesBitmask(declaration) {
		maskName := "structMask" + suffix
		maskID := identifier(maskName)
		j.define([]string{countName, maskName}, invoke(identifier(generator.digestStructCountHelper(declaration.Name)), address))
		return fieldPlan{
			present: binaryExpression(countID, token.NEQ, integer(0)),
			emit: func() {
				j.call(identifier(generator.digestStructHelper(declaration.Name)), digesterID, address, countID, maskID)
			},
		}
	}
	j.define([]string{countName}, invoke(identifier(generator.digestStructCountHelper(declaration.Name)), address))
	return fieldPlan{
		present: binaryExpression(countID, token.NEQ, integer(0)),
		emit: func() {
			j.call(identifier(generator.digestStructHelper(declaration.Name)), digesterID, address, countID)
		},
	}
}

// viewListNode writes the LIST node of a slice field read from a view. A @sorted_by slice
// is already in key order in a verified frame.
//
// Takes declaration (*schema.FieldDeclaration) which declares the field.
// Takes name (string) which names the field's accessors.
// Takes receiver (*ast.Ident) which names the view that holds the field.
// Takes count (string) which names the local holding the slice length.
func (j *digestEmitter) viewListNode(declaration *schema.FieldDeclaration, name string, receiver *ast.Ident, count string) {
	generator := j.generator
	element := declaration.Type.Element
	j.write(nodeList, identifier(count))
	if element.Kind == schema.TypeNamed {
		if target, ok := generator.isRecord(element.Name); ok && isCyclicRoot(target) {
			j.begin(when(binaryExpression(identifier(count), token.GTR, integer(0))))
			j.add(set(childID, token.DEFINE, invoke(selector(receiver, name+symbolElementAt), integer(0))))
			j.add(set(startID, token.DEFINE, sliceStartExpression(declaration, name)))
			j.begin(loop(set(indexID, token.DEFINE, integer(0)), binaryExpression(indexID, token.LSS, identifier(count)), increment(indexID, token.INC), blockOf()))
			j.call(selector(childID, symbolRecordSeek+target.Name), binaryExpression(startID, token.ADD, asUint32(indexID)))
			j.recordViewCall(target, childID)
			j.end()
			j.end()
			return
		}
	}
	j.begin(loop(set(indexID, token.DEFINE, integer(0)), binaryExpression(indexID, token.LSS, identifier(count)), increment(indexID, token.INC), blockOf()))
	j.viewElementNode(
		element, declaration.RawIEEE754,
		invoke(selector(receiver, name+symbolElementAt), indexID),
		invoke(selector(receiver, name+"BytesAt"), indexID),
	)
	j.end()
}

// viewMapNode writes the MAP node of a map field read from a view. A verified frame holds
// the keys in bytewise order.
//
// Takes declaration (*schema.FieldDeclaration) which declares the field.
// Takes name (string) which names the field's accessors.
// Takes count (string) which names the local holding the entry count.
func (j *digestEmitter) viewMapNode(declaration *schema.FieldDeclaration, name, count string) {
	generator := j.generator
	value := declaration.Type.Value
	j.write(nodeMap, identifier(count))
	j.begin(loop(set(indexID, token.DEFINE, integer(0)), binaryExpression(indexID, token.LSS, identifier(count)), increment(indexID, token.INC), blockOf()))
	j.write("MapKeyBytes", invoke(selector(viewReceiverID, name+"KeyBytesAt"), indexID))
	if !mapValueNeedsView(value) {
		j.viewElementNode(
			value, false,
			invoke(selector(viewReceiverID, name+symbolValueAt), indexID),
			invoke(selector(viewReceiverID, name+"ValueBytesAt"), indexID),
		)
		j.end()
		return
	}
	mapRecord, ok := generator.isRecord(declaration.DesugaredRecord)
	if !ok || len(mapRecord.Fields) < size2 {
		generator.fail("missing desugared map record " + declaration.DesugaredRecord)
		j.end()
		return
	}
	valueField := &mapRecord.Fields[1]
	valueName := goName(valueField.Name)
	j.add(set(digestEntryID, token.DEFINE, invoke(selector(viewReceiverID, name+symbolValueAt), indexID)))
	switch {
	case value.Kind == schema.TypeSlice:
		j.add(set(digestEntriesID, token.DEFINE, invoke(selector(digestEntryID, valueName+"Len"))))
		j.viewListNode(valueField, valueName, digestEntryID, digestEntriesID.Name)
	case value.Kind == schema.TypeNamed && j.isUnion(value.Name):
		j.add(set(itemID, token.DEFINE, invoke(selector(digestEntryID, valueName))))
		j.begin(when(unary(token.NOT, invoke(selector(itemID, "IsPresent")))))
		j.write(nodeUnit)
		j.otherwise(nil)
		j.viewNamedValueNode(value, itemID)
		j.end()
	default:
		j.add(multiSet(expressions(identifier(digestItemName), okID), token.DEFINE, invoke(selector(digestEntryID, valueName))))
		j.begin(when(unary(token.NOT, okID)))
		j.write(nodeUnit)
		j.otherwise(nil)
		j.viewPresentValueNode(value, identifier(digestItemName))
		j.end()
	}
	j.end()
}

// isUnion reports whether a name declares a union.
//
// Takes name (string) which names a schema type.
//
// Returns bool which is true for a union.
func (j *digestEmitter) isUnion(name string) bool {
	_, ok := j.generator.isUnion(name)
	return ok
}

// viewPresentValueNode writes the node of a present optional map value read through its
// entry view.
//
// Takes value (*schema.TypeExpression) which describes the map value.
// Takes local (*ast.Ident) which names the local holding the value.
func (j *digestEmitter) viewPresentValueNode(value *schema.TypeExpression, local *ast.Ident) {
	switch value.Kind {
	case schema.TypeScalar:
		j.scalarNode(value.Scalar, false, local)
	case schema.TypeArray:
		j.arrayNode(value, false, unary(token.AND, local))
	case schema.TypeNamed:
		j.viewNamedValueNode(value, local)
	case schema.TypeValue:
		j.call(selector(digestPackageID, digestWriteValueView), digesterID, local, binaryExpression(digestDepthID, token.ADD, integer(1)))
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap:
	}
}

// viewElementNode writes the node of a slice element or map value read from a view.
//
// Takes element (*schema.TypeExpression) which describes the value.
// Takes raw (bool) which reports @raw_ieee754.
// Takes valueAccess (ast.Expr) which reads the value.
// Takes bytesAccess (ast.Expr) which reads the bytes of a string value.
func (j *digestEmitter) viewElementNode(element *schema.TypeExpression, raw bool, valueAccess, bytesAccess ast.Expr) {
	switch element.Kind {
	case schema.TypeScalar:
		j.scalarNode(element.Scalar, raw, valueAccess)
	case schema.TypeString:
		j.write(nodeStringBytes, bytesAccess)
	case schema.TypeBytes:
		j.write(nodeBytes, valueAccess)
	case schema.TypeValue:
		j.call(selector(digestPackageID, digestWriteValueView), digesterID, valueAccess, binaryExpression(digestDepthID, token.ADD, integer(1)))
	case schema.TypeArray:
		j.begin(blockOf())
		j.add(set(itemID, token.DEFINE, valueAccess))
		j.arrayNode(element, raw, unary(token.AND, itemID))
		j.end()
	case schema.TypeNamed:
		j.begin(blockOf())
		j.add(set(itemID, token.DEFINE, valueAccess))
		j.viewNamedValueNode(element, itemID)
		j.end()
	case schema.TypeSlice, schema.TypeMap:
	}
}

// viewNamedValueNode writes the node of an enum value or of a struct, union or record
// view held in a local.
//
// Takes element (*schema.TypeExpression) which describes the value.
// Takes local (*ast.Ident) which names the local.
func (j *digestEmitter) viewNamedValueNode(element *schema.TypeExpression, local *ast.Ident) {
	generator := j.generator
	if enum, ok := generator.isEnum(element.Name); ok {
		j.scalarNode(enum.Underlying, false, local)
		return
	}
	if structDeclaration, ok := generator.isStruct(element.Name); ok {
		j.add(set(digestLoadedID, token.DEFINE, invoke(identifier(generator.digestStructLoadHelper(structDeclaration.Name)), local)))
		j.emitDigestStructCall(structDeclaration, unary(token.AND, digestLoadedID))
		return
	}
	if unionDeclaration, ok := generator.isUnion(element.Name); ok {
		j.call(identifier(generator.digestUnionViewHelper(unionDeclaration.Name)), digesterID, local, j.unionDepth(unionDeclaration))
		return
	}
	if target, ok := generator.isRecord(element.Name); ok {
		j.recordViewCall(target, local)
	}
}

// notEmptyLocal tests a local slice for at least one element.
//
// Takes local (*ast.Ident) which names the slice.
//
// Returns ast.Expr which is len(local) != 0.
func notEmptyLocal(local *ast.Ident) ast.Expr {
	return binaryExpression(lengthOf(local), token.NEQ, integer(0))
}
