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
	"math"
	"strconv"
	"strings"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

const (
	// digestWriteValue names the wire/digest helper encoding a wire.Value.
	digestWriteValue = "WriteValue"

	// digestWriteValueView names the wire/digest helper encoding a wire.ValueView.
	digestWriteValueView = "WriteValueView"
)

// emitRecordValueHelper writes the digest helper of a record's Go value.
//
// Takes record (*schema.RecordDeclaration) which describes the record.
func (j *digestEmitter) emitRecordValueHelper(record *schema.RecordDeclaration) {
	generator := j.generator
	j.sourceComponent = recordCycle(record)
	valueType := pointerTo(identifier(generator.typeReference(record.Name)))
	if !schema.IsDigestLinked(record) {
		j.rocqLine(digestBorrowsValue)
	}
	j.beginFunction(generator.digestRecordHelper(record.Name), nil, signature(
		parameters(parameter(digesterType, digesterName), parameter(valueType, digestValueName), helperDepthParameter()), nil,
	))
	j.begin(when(binaryExpression(digestValueID, token.EQL, nilID)))
	j.fail(errNilValueName)
	j.add(giveBack())
	j.end()
	linked := j.beginRecordBody(record, invoke(selector(digestPackageID, "PointerKey"), digestValueID))
	fields := liveDigestFields(record)
	j.emitRecordBody(fields, func(field digestField) fieldPlan {
		return j.valueFieldPlan(field)
	})
	if linked {
		j.write("EndLink")
	}
	j.end()
}

// valueFieldPlan describes one field of a record's Go value.
//
// Takes field (digestField) which pairs the field with its ID.
//
// Returns fieldPlan which tests and writes the field.
func (j *digestEmitter) valueFieldPlan(field digestField) fieldPlan {
	declaration := field.field
	access := selector(digestValueID, goName(declaration.Name))
	expression := &declaration.Type
	raw := declaration.RawIEEE754
	switch expression.Kind {
	case schema.TypeScalar, schema.TypeString, schema.TypeArray:
		return j.valueInlineFieldPlan(declaration, access)
	case schema.TypeBytes:
		return fieldPlan{present: notEmptyExpr(access), emit: func() { j.write(nodeBytes, access) }}
	case schema.TypeValue:
		if expression.Optional {
			return fieldPlan{
				present: notNilExpr(access),
				emit: func() {
					j.call(selector(digestPackageID, digestWriteValue), digesterID, unary(token.MUL, access), binaryExpression(digestDepthID, token.ADD, integer(1)))
				},
			}
		}
		return fieldPlan{
			present: binaryExpression(invoke(selector(access, "Kind")), token.NEQ, selector(wireID, "ValueNull")),
			emit: func() {
				j.call(selector(digestPackageID, digestWriteValue), digesterID, access, binaryExpression(digestDepthID, token.ADD, integer(1)))
			},
		}
	case schema.TypeNamed:
		return j.valueNamedFieldPlan(field, access)
	case schema.TypeSlice:
		return fieldPlan{present: notEmptyExpr(access), emit: func() { j.valueListNode(expression.Element, raw, access) }}
	case schema.TypeMap:
		return fieldPlan{present: notEmptyExpr(access), emit: func() { j.valueMapNode(expression.Value, access) }}
	}
	return fieldPlan{present: falseID, emit: func() {}}
}

// valueInlineFieldPlan describes a scalar, string or fixed array field of a Go value.
//
// Takes declaration (*schema.FieldDeclaration) which declares the field.
// Takes access (ast.Expr) which selects the field.
//
// Returns fieldPlan which tests and writes the field.
func (j *digestEmitter) valueInlineFieldPlan(declaration *schema.FieldDeclaration, access ast.Expr) fieldPlan {
	expression := &declaration.Type
	raw := declaration.RawIEEE754
	pointer := expression.Optional && (expression.Kind != schema.TypeString || declaration.Nullable)
	switch {
	case expression.Kind == schema.TypeScalar && pointer:
		return fieldPlan{present: notNilExpr(access), emit: func() { j.scalarNode(expression.Scalar, raw, unary(token.MUL, access)) }}
	case expression.Kind == schema.TypeScalar:
		return fieldPlan{present: j.scalarPresent(expression.Scalar, raw, access, declaration), emit: func() { j.scalarNode(expression.Scalar, raw, access) }}
	case expression.Kind == schema.TypeString && pointer:
		return fieldPlan{present: notNilExpr(access), emit: func() { j.write(nodeString, unary(token.MUL, access)) }}
	case expression.Kind == schema.TypeString:
		return fieldPlan{
			present: binaryExpression(access, token.NEQ, j.generator.defaultValueExpression(declaration)),
			emit:    func() { j.write(nodeString, access) },
		}
	case pointer:
		return fieldPlan{present: notNilExpr(access), emit: func() { j.arrayNode(expression, raw, access) }}
	default:
		address := unary(token.AND, access)
		return fieldPlan{present: j.arrayPresent(expression, raw, address), emit: func() { j.arrayNode(expression, raw, address) }}
	}
}

// valueNamedFieldPlan describes an enum, struct, union or record field of a Go value.
//
// Takes field (digestField) which pairs the field with its ID.
// Takes access (ast.Expr) which selects the field.
//
// Returns fieldPlan which tests and writes the field.
func (j *digestEmitter) valueNamedFieldPlan(field digestField, access ast.Expr) fieldPlan {
	generator := j.generator
	declaration := field.field
	expression := &declaration.Type
	if enum, ok := generator.isEnum(expression.Name); ok {
		if expression.Optional {
			return fieldPlan{present: notNilExpr(access), emit: func() { j.scalarNode(enum.Underlying, false, unary(token.MUL, access)) }}
		}
		return fieldPlan{
			present: binaryExpression(access, token.NEQ, generator.defaultValueExpression(declaration)),
			emit:    func() { j.scalarNode(enum.Underlying, false, access) },
		}
	}
	if structDeclaration, ok := generator.isStruct(expression.Name); ok {
		return j.valueStructFieldPlan(structDeclaration, field.id, expression.Optional, access)
	}
	if unionDeclaration, ok := generator.isUnion(expression.Name); ok {
		return fieldPlan{
			present: notNilExpr(access),
			emit: func() {
				j.call(identifier(generator.digestUnionHelper(unionDeclaration.Name)), digesterID, access, j.unionDepth(unionDeclaration))
			},
		}
	}
	target, ok := generator.isRecord(expression.Name)
	if !ok {
		generator.fail("missing named record declaration " + expression.Name)
		return fieldPlan{present: falseID, emit: func() {}}
	}
	emit := func() {
		j.call(identifier(generator.digestRecordHelper(target.Name)), digesterID, access, j.recordDepth(target))
	}
	if expression.Optional {
		return fieldPlan{present: notNilExpr(access), emit: emit}
	}
	return fieldPlan{present: nil, emit: emit}
}

// valueStructFieldPlan prepares a struct field for hashing and caches the member count
// for required structs.
//
// Takes declaration (*schema.StructDeclaration) which describes the struct.
// Takes fieldID (uint64) which distinguishes cached count locals.
// Takes optional (bool) which reports a pointer struct field.
// Takes access (ast.Expr) which selects the field.
//
// Returns fieldPlan which tests and writes the struct.
func (j *digestEmitter) valueStructFieldPlan(declaration *schema.StructDeclaration, fieldID uint64, optional bool, access ast.Expr) fieldPlan {
	if optional {
		return fieldPlan{present: notNilExpr(access), emit: func() {
			j.emitDigestStructCall(declaration, access)
		}}
	}
	address := unary(token.AND, access)
	suffix := strconv.FormatUint(fieldID, 10)
	countName := "structCount" + suffix
	countID := identifier(countName)
	if structUsesBitmask(declaration) {
		maskName := "structMask" + suffix
		maskID := identifier(maskName)
		j.define([]string{countName, maskName}, invoke(identifier(j.generator.digestStructCountHelper(declaration.Name)), address))
		return fieldPlan{
			present: binaryExpression(countID, token.NEQ, integer(0)),
			emit: func() {
				j.call(identifier(j.generator.digestStructHelper(declaration.Name)), digesterID, address, countID, maskID)
			},
		}
	}
	j.define([]string{countName}, invoke(identifier(j.generator.digestStructCountHelper(declaration.Name)), address))
	return fieldPlan{
		present: binaryExpression(countID, token.NEQ, integer(0)),
		emit: func() {
			j.call(identifier(j.generator.digestStructHelper(declaration.Name)), digesterID, address, countID)
		},
	}
}

// emitDigestStructCall counts present members of pointer and invokes the struct writer.
//
// Takes declaration (*schema.StructDeclaration) which describes the struct.
// Takes pointer (ast.Expr) which supplies a pointer to the struct value.
func (j *digestEmitter) emitDigestStructCall(declaration *schema.StructDeclaration, pointer ast.Expr) {
	countCall := invoke(identifier(j.generator.digestStructCountHelper(declaration.Name)), pointer)
	helper := identifier(j.generator.digestStructHelper(declaration.Name))
	if structUsesBitmask(declaration) {
		j.begin(blockOf())
		j.define([]string{digestStructCountID.Name, digestStructMaskID.Name}, countCall)
		j.call(helper, digesterID, pointer, digestStructCountID, digestStructMaskID)
		j.end()
		return
	}
	j.call(helper, digesterID, pointer, countCall)
}

// scalarPresent tests a required scalar field against its absent value.
//
// Takes kind (schema.ScalarKind) which selects the scalar.
// Takes raw (bool) which reports @raw_ieee754.
// Takes access (ast.Expr) which reads the value.
// Takes declaration (*schema.FieldDeclaration) which supplies the default.
//
// Returns ast.Expr which is true when the field contributes to the digest.
func (j *digestEmitter) scalarPresent(kind schema.ScalarKind, raw bool, access ast.Expr, declaration *schema.FieldDeclaration) ast.Expr {
	switch kind {
	case schema.ScalarF32, schema.ScalarF64:
		var value float64
		if declaration != nil && declaration.Default.Kind == schema.DefaultFloat {
			value = declaration.Default.FloatValue
		}
		return floatPresentExpr(kind, raw, access, value)
	case schema.ScalarBool:
		if declaration != nil && declaration.Default.Kind == schema.DefaultBool && declaration.Default.BoolValue {
			return unary(token.NOT, access)
		}
		return access
	default:
		var absent ast.Expr = integer(0)
		if declaration != nil {
			absent = j.generator.defaultValueExpression(declaration)
		}
		return binaryExpression(access, token.NEQ, absent)
	}
}

// scalarNode writes the node of a scalar or enum value.
//
// Takes kind (schema.ScalarKind) which selects the scalar or the enum's underlying type.
// Takes raw (bool) which keeps float bits.
// Takes access (ast.Expr) which reads the value.
func (j *digestEmitter) scalarNode(kind schema.ScalarKind, raw bool, access ast.Expr) {
	switch kind {
	case schema.ScalarBool:
		j.write("Bool", access)
	case schema.ScalarU8, schema.ScalarU16, schema.ScalarU32, schema.ScalarU64:
		j.write("Uint", asUint64(access))
	case schema.ScalarI8, schema.ScalarI16, schema.ScalarI32, schema.ScalarI64:
		j.write("Int", invoke(identifier("int64"), access))
	case schema.ScalarF32:
		if raw {
			j.write("RawFloat32", access)
			return
		}
		j.write("Float32", access)
	case schema.ScalarF64:
		if raw {
			j.write("RawFloat64", access)
			return
		}
		j.write("Float64", access)
	case schema.ScalarNone:
	}
}

// requestArray queues the helpers of an array type.
//
// Takes expression (*schema.TypeExpression) which describes the array.
// Takes raw (bool) which reports @raw_ieee754.
//
// Returns string which is the array's key.
func (j *digestEmitter) requestArray(expression *schema.TypeExpression, raw bool) string {
	key := arrayKey(expression, raw)
	if !j.arrays[key] {
		j.arrays[key] = true
		j.pendingArrays = append(j.pendingArrays, expression)
		j.pendingRaw = append(j.pendingRaw, raw)
	}
	return key
}

// arrayPresent tests whether a fixed array holds an element other than its zero value.
//
// Takes expression (*schema.TypeExpression) which describes the array.
// Takes raw (bool) which reports @raw_ieee754.
// Takes pointer (ast.Expr) which reads a pointer to the array.
//
// Returns ast.Expr which is true when the array contributes to the digest.
func (j *digestEmitter) arrayPresent(expression *schema.TypeExpression, raw bool, pointer ast.Expr) ast.Expr {
	if isByteArray(expression) {
		return binaryExpression(dereferenceExpr(pointer), token.NEQ,
			composite(arrayOf(integer(expression.ArrayLength), uint8ID)))
	}
	key := j.requestArray(expression, raw)
	return invoke(identifier(j.generator.digestArrayPresentHelper(key)), pointer)
}

// arrayNode writes the node of a fixed array.
//
// Takes expression (*schema.TypeExpression) which describes the array.
// Takes raw (bool) which reports @raw_ieee754.
// Takes pointer (ast.Expr) which reads a pointer to the array.
func (j *digestEmitter) arrayNode(expression *schema.TypeExpression, raw bool, pointer ast.Expr) {
	if isByteArray(expression) {
		j.write(nodeBytes, sliceOf(addressableExpr(pointer), nil, nil))
		return
	}
	key := j.requestArray(expression, raw)
	j.call(identifier(j.generator.digestArrayHelper(key)), digesterID, pointer)
}

// emitPendingArrays writes digest helpers for queued arrays, including nested arrays.
func (j *digestEmitter) emitPendingArrays() {
	for len(j.pendingArrays) > 0 {
		expression := j.pendingArrays[0]
		raw := j.pendingRaw[0]
		j.pendingArrays = j.pendingArrays[1:]
		j.pendingRaw = j.pendingRaw[1:]
		j.emitArrayHelpers(expression, raw)
	}
}

// emitArrayHelpers writes the presence test and the node writer of one array type.
//
// Takes expression (*schema.TypeExpression) which describes the array.
// Takes raw (bool) which reports @raw_ieee754.
func (j *digestEmitter) emitArrayHelpers(expression *schema.TypeExpression, raw bool) {
	generator := j.generator
	key := arrayKey(expression, raw)
	arrayType := pointerTo(j.arrayTypeExpr(expression))
	element := expression.Element
	item := indexed(digestValueID, indexID)

	j.rocqLine(digestAllocatesNone)
	j.rocqLine(digestBorrowsValue)
	j.beginFunction(generator.digestArrayPresentHelper(key), nil, signature(
		parameters(parameter(arrayType, digestValueName)), parameters(parameter(boolID)),
	))
	j.begin(rangeLoop(indexID, nil, unary(token.MUL, digestValueID), blockOf()))
	j.add(returnIf(j.elementPresent(element, raw, item), trueID))
	j.end()
	j.add(giveBack(falseID))
	j.end()

	j.beginFunction(generator.digestArrayHelper(key), nil, signature(
		parameters(parameter(digesterType, digesterName), parameter(arrayType, digestValueName)), nil,
	))
	j.write(nodeList, integer(expression.ArrayLength))
	j.begin(rangeLoop(indexID, nil, unary(token.MUL, digestValueID), blockOf()))
	j.inlineNode(element, raw, item)
	j.end()
	j.end()
}

// arrayTypeExpr builds the Go type expression for a fixed array.
//
// Takes expression (*schema.TypeExpression) which describes the array.
//
// Returns ast.Expr which represents the array type in Go syntax.
func (j *digestEmitter) arrayTypeExpr(expression *schema.TypeExpression) ast.Expr {
	if expression.Kind == schema.TypeArray {
		return arrayOf(integer(expression.ArrayLength), j.arrayTypeExpr(expression.Element))
	}
	if expression.Kind == schema.TypeScalar {
		return identifier(expression.Scalar.GoType())
	}
	return identifier(j.generator.typeReference(expression.Name))
}

// elementPresent tests whether an inline array element differs from its zero value.
//
// Takes element (*schema.TypeExpression) which describes the element.
// Takes raw (bool) which reports @raw_ieee754.
// Takes access (ast.Expr) which reads the element.
//
// Returns ast.Expr which is true for a non-zero element.
func (j *digestEmitter) elementPresent(element *schema.TypeExpression, raw bool, access ast.Expr) ast.Expr {
	switch element.Kind {
	case schema.TypeScalar:
		return j.scalarPresent(element.Scalar, raw, access, nil)
	case schema.TypeArray:
		return j.arrayPresent(element, raw, unary(token.AND, access))
	case schema.TypeNamed:
		if _, ok := j.generator.isEnum(element.Name); ok {
			return binaryExpression(access, token.NEQ, integer(0))
		}
		if structDeclaration, ok := j.generator.isStruct(element.Name); ok {
			return j.structNonZeroExpr(structDeclaration, unary(token.AND, access))
		}
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
	}
	return falseID
}

// structNonZeroExpr builds a boolean check reporting whether a nested struct has at least
// one present member.
//
// Takes declaration (*schema.StructDeclaration) which describes the struct.
// Takes pointer (ast.Expr) which supplies a pointer to the struct value.
//
// Returns ast.Expr which is true when the struct has a non-zero member.
func (j *digestEmitter) structNonZeroExpr(declaration *schema.StructDeclaration, pointer ast.Expr) ast.Expr {
	countCall := invoke(identifier(j.generator.digestStructCountHelper(declaration.Name)), pointer)
	if structUsesBitmask(declaration) {
		countFunction := closure(
			signature(nil, parameters(parameter(boolID))),
			blockOf(
				multiSet(expressions(digestStructCountID, blankID), token.DEFINE, countCall),
				giveBack(binaryExpression(digestStructCountID, token.NEQ, integer(0))),
			),
		)
		return invoke(countFunction)
	}
	return binaryExpression(countCall, token.NEQ, integer(0))
}

// inlineNode writes a scalar, enum, struct or array node.
//
// Takes element (*schema.TypeExpression) which describes the value.
// Takes raw (bool) which reports @raw_ieee754.
// Takes access (ast.Expr) which reads an addressable value.
func (j *digestEmitter) inlineNode(element *schema.TypeExpression, raw bool, access ast.Expr) {
	switch element.Kind {
	case schema.TypeScalar:
		j.scalarNode(element.Scalar, raw, access)
	case schema.TypeArray:
		j.arrayNode(element, raw, unary(token.AND, access))
	case schema.TypeNamed:
		if enum, ok := j.generator.isEnum(element.Name); ok {
			j.scalarNode(enum.Underlying, false, access)
			return
		}
		if structDeclaration, ok := j.generator.isStruct(element.Name); ok {
			j.emitDigestStructCall(structDeclaration, unary(token.AND, access))
		}
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
	}
}

// emitStructHelpers generates a member counter and a digest writer for a struct.
//
// A member's declaration order determines its ID. Structs with up to 64 fields can reuse
// a single presence mask when writing members.
//
// Takes declaration (*schema.StructDeclaration) which describes the struct.
func (j *digestEmitter) emitStructHelpers(declaration *schema.StructDeclaration) {
	generator := j.generator
	valueType := pointerTo(identifier(generator.typeReference(declaration.Name)))
	useMask := structUsesBitmask(declaration)

	j.rocqLine(digestAllocatesNone)
	j.rocqLine(digestBorrowsValue)
	if useMask {
		j.beginFunction(generator.digestStructCountHelper(declaration.Name), nil, signature(
			parameters(parameter(valueType, digestValueName)), parameters(parameter(intID), parameter(uint64ID)),
		))
		j.add(set(digestCountID, token.DEFINE, integer(0)))
		j.add(local(token.VAR, digestMaskID.Name, uint64ID))
	} else {
		j.beginFunction(generator.digestStructCountHelper(declaration.Name), nil, signature(
			parameters(parameter(valueType, digestValueName)), parameters(parameter(intID)),
		))
		j.add(set(digestCountID, token.DEFINE, integer(0)))
	}
	for index := range declaration.Fields {
		j.emitStructCountStep(&declaration.Fields[index], index, useMask)
	}
	if useMask {
		j.add(giveBack(digestCountID, digestMaskID))
	} else {
		j.add(giveBack(digestCountID))
	}
	j.end()

	j.emitStructDigestWriter(declaration, valueType, useMask)
}

// emitStructCountStep checks one struct member and updates count (and presentMask).
//
// Takes field (*schema.StructField) which describes the member.
// Takes index (int) which gives the member's ordinal.
// Takes useMask (bool) which records the member's presence bit in presentMask.
func (j *digestEmitter) emitStructCountStep(field *schema.StructField, index int, useMask bool) {
	access := selector(digestValueID, goName(field.Name))
	if field.Type.Kind == schema.TypeNamed {
		if child, ok := j.generator.isStruct(field.Type.Name); ok && structUsesBitmask(child) {
			j.begin(blockOf())
			j.define([]string{digestStructCountID.Name, blankID.Name},
				invoke(identifier(j.generator.digestStructCountHelper(child.Name)), unary(token.AND, access)))
			j.begin(when(binaryExpression(digestStructCountID, token.NEQ, integer(0))))
			if useMask {
				j.add(set(digestMaskID, token.OR_ASSIGN, maskBitExpr(index)))
			}
			j.add(increment(digestCountID, token.INC))
			j.end()
			j.end()
			return
		}
	}
	j.begin(when(j.elementPresent(&field.Type, false, access)))
	if useMask {
		j.add(set(digestMaskID, token.OR_ASSIGN, maskBitExpr(index)))
	}
	j.add(increment(digestCountID, token.INC))
	j.end()
}

// emitStructDigestWriter generates a struct writer that reuses the member count and any
// cached presence mask.
//
// Takes declaration (*schema.StructDeclaration) which describes the struct.
// Takes valueType (ast.Expr) which names the struct pointer type.
// Takes useMask (bool) which accepts a cached presence bitmask.
func (j *digestEmitter) emitStructDigestWriter(declaration *schema.StructDeclaration, valueType ast.Expr, useMask bool) {
	generator := j.generator
	inputs := parameters(parameter(digesterType, digesterName), parameter(valueType, digestValueName), parameter(intID, digestCountName))
	if useMask {
		inputs = append(inputs, parameter(uint64ID, digestMaskName))
	}
	j.rocqLine(digestBorrowsValue)
	j.beginFunction(generator.digestStructHelper(declaration.Name), nil, signature(inputs, nil))
	j.write("Record", digestCountID)
	for index := range declaration.Fields {
		field := &declaration.Fields[index]
		access := selector(digestValueID, goName(field.Name))
		if useMask {
			j.begin(when(binaryExpression(binaryExpression(digestMaskID, token.AND, maskBitExpr(index)), token.NEQ, integer(0))))
			j.write(nodeField, integer(index))
			j.inlineNode(&field.Type, false, access)
			j.end()
			continue
		}
		j.emitUnmaskedStructFieldWrite(field, index, access)
	}
	j.end()
}

// emitUnmaskedStructFieldWrite emits a single field write for a struct with more than 64
// fields.
//
// Takes field (*schema.StructField) which describes the member.
// Takes index (int) which gives the member's ordinal.
// Takes access (ast.Expr) which selects the field.
func (j *digestEmitter) emitUnmaskedStructFieldWrite(field *schema.StructField, index int, access ast.Expr) {
	if field.Type.Kind == schema.TypeNamed {
		if child, ok := j.generator.isStruct(field.Type.Name); ok {
			address := unary(token.AND, access)
			j.begin(blockOf())
			if structUsesBitmask(child) {
				j.define([]string{digestStructCountID.Name, digestStructMaskID.Name}, invoke(identifier(j.generator.digestStructCountHelper(child.Name)), address))
				j.begin(when(binaryExpression(digestStructCountID, token.NEQ, integer(0))))
				j.write(nodeField, integer(index))
				j.call(identifier(j.generator.digestStructHelper(child.Name)), digesterID, address, digestStructCountID, digestStructMaskID)
				j.end()
			} else {
				j.define([]string{digestStructCountID.Name}, invoke(identifier(j.generator.digestStructCountHelper(child.Name)), address))
				j.begin(when(binaryExpression(digestStructCountID, token.NEQ, integer(0))))
				j.write(nodeField, integer(index))
				j.call(identifier(j.generator.digestStructHelper(child.Name)), digesterID, address, digestStructCountID)
				j.end()
			}
			j.end()
			return
		}
	}
	j.begin(when(j.elementPresent(&field.Type, false, access)))
	j.write(nodeField, integer(index))
	j.inlineNode(&field.Type, false, access)
	j.end()
}

// emitUnionValueHelper writes the digest helper of a union's Go value.
//
// Takes declaration (*schema.UnionDeclaration) which describes the union.
func (j *digestEmitter) emitUnionValueHelper(declaration *schema.UnionDeclaration) {
	generator := j.generator
	j.sourceComponent = generator.unionCycle(declaration)
	unionName := generator.scopedType(declaration.Name)
	if !j.unionHasLinkedVariant(declaration) {
		j.rocqLine(digestBorrowsValue)
	}
	j.beginFunction(generator.digestUnionHelper(declaration.Name), nil, signature(
		parameters(parameter(digesterType, digesterName), parameter(identifier(generator.typeReference(declaration.Name)), digestValueName), helperDepthParameter()), nil,
	))
	usesPayload := false
	for index := range declaration.Variants {
		if declaration.Variants[index].PayloadKind != schema.UnionPayloadUnit {
			usesPayload = true
		}
	}
	if usesPayload {
		j.begin(switchType(set(digestValueID, token.DEFINE, assertType(digestValueID, nil))))
	} else {
		j.begin(switchType(evaluate(assertType(digestValueID, nil))))
	}
	for index := range declaration.Variants {
		j.emitUnionValueVariant(unionName, &declaration.Variants[index])
	}
	j.cases()
	j.fail(errNilValueName)
	j.end()
	j.end()
}

// unionHasLinkedVariant reports whether any variant of declaration holds a linked record
// payload.
//
// Takes declaration (*schema.UnionDeclaration) which describes the union.
//
// Returns bool which is true when a variant payload is a shared or DAG record.
func (j *digestEmitter) unionHasLinkedVariant(declaration *schema.UnionDeclaration) bool {
	for index := range declaration.Variants {
		variant := &declaration.Variants[index]
		if variant.PayloadKind != schema.UnionPayloadRecord || variant.Payload == nil {
			continue
		}
		if target, ok := j.generator.isRecord(variant.Payload.Name); ok && schema.IsDigestLinked(target) {
			return true
		}
	}
	return false
}

// emitUnionValueVariant emits one case of the union value digest switch.
//
// Takes unionName (string) which names the scoped union type.
// Takes variant (*schema.UnionVariant) which describes the active arm.
func (j *digestEmitter) emitUnionValueVariant(unionName string, variant *schema.UnionVariant) {
	generator := j.generator
	j.cases(identifier(unionVariantStruct(unionName, variant.Name)))
	j.write("Tagged", integer(variant.Tag))
	payload := selector(digestValueID, valueFieldName.Name)
	switch variant.PayloadKind {
	case schema.UnionPayloadUnit:
		j.write(nodeUnit)
	case schema.UnionPayloadScalar:
		j.scalarNode(variant.Payload.Scalar, false, payload)
	case schema.UnionPayloadEnum:
		enum, ok := generator.isEnum(variant.Payload.Name)
		if !ok {
			generator.fail("missing union payload enum " + variant.Payload.Name)
			return
		}
		j.scalarNode(enum.Underlying, false, payload)
	case schema.UnionPayloadString:
		j.write(nodeString, payload)
	case schema.UnionPayloadBytes:
		j.write(nodeBytes, payload)
	case schema.UnionPayloadValue:
		j.call(selector(digestPackageID, digestWriteValue), digesterID, payload, binaryExpression(digestDepthID, token.ADD, integer(1)))
	case schema.UnionPayloadRecord:
		target, ok := generator.isRecord(variant.Payload.Name)
		if !ok {
			generator.fail("missing union payload record " + variant.Payload.Name)
			return
		}
		j.call(identifier(generator.digestRecordHelper(target.Name)), digesterID, payload, j.recordDepth(target))
	}
}

// valueListNode writes the LIST node of a slice of a Go value.
//
// Takes element (*schema.TypeExpression) which describes the elements.
// Takes raw (bool) which reports @raw_ieee754.
// Takes access (ast.Expr) which reads the slice.
func (j *digestEmitter) valueListNode(element *schema.TypeExpression, raw bool, access ast.Expr) {
	generator := j.generator
	if element.Kind == schema.TypeNamed {
		if target, ok := generator.isRecord(element.Name); ok {
			j.valueRecordListNode(target, access)
			return
		}
		if target, ok := generator.isStruct(element.Name); ok && target.SortedBy != "" && target.SortedByFieldIndex >= 0 {
			j.valueSortedStructListNode(target, access)
			return
		}
	}
	j.write(nodeList, lengthOf(access))
	j.begin(rangeLoop(indexID, nil, access, blockOf()))
	j.valueElementNode(element, raw, indexed(access, indexID), false)
	j.end()
}

// valueSortedStructListNode writes a list of @sorted_by inline structs in key order and
// rejects duplicate keys with digest.ErrDuplicateKey.
//
// Takes target (*schema.StructDeclaration) which describes the elements and sort key.
// Takes access (ast.Expr) which reads the slice.
func (j *digestEmitter) valueSortedStructListNode(target *schema.StructDeclaration, access ast.Expr) {
	keyFieldName := goName(target.Fields[target.SortedByFieldIndex].Name)
	j.define([]string{digestOrderID.Name}, invoke(selector(digesterID, "ReserveOrder"), lengthOf(access)))
	compareFunction := closure(
		signature(parameters(parameter(intID, digestLeftID.Name, digestRightID.Name)), parameters(parameter(intID))),
		blockOf(giveBack(invoke(
			selector(identifier("cmp"), "Compare"),
			selector(indexed(access, digestLeftID), keyFieldName),
			selector(indexed(access, digestRightID), keyFieldName),
		))),
	)
	j.call(selector(slicesID, "SortFunc"), digestOrderID, compareFunction)
	j.begin(loop(set(indexID, token.DEFINE, integer(1)), binaryExpression(indexID, token.LSS, lengthOf(digestOrderID)), increment(indexID, token.INC), blockOf()))
	j.begin(when(binaryExpression(
		selector(indexed(access, indexed(digestOrderID, binaryExpression(indexID, token.SUB, integer(1)))), keyFieldName),
		token.EQL,
		selector(indexed(access, indexed(digestOrderID, indexID)), keyFieldName),
	)))
	j.fail("ErrDuplicateKey")
	j.add(branchTo(token.BREAK))
	j.end()
	j.end()
	j.write(nodeList, lengthOf(digestOrderID))
	j.begin(rangeLoop(blankID, digestPositionID, digestOrderID, blockOf()))
	j.emitDigestStructCall(target, unary(token.AND, indexed(access, digestPositionID)))
	j.end()
}

// valueRecordListNode writes a list of records in key order for @sorted_by records and in
// input order otherwise.
//
// Takes target (*schema.RecordDeclaration) which describes the elements.
// Takes access (ast.Expr) which reads the slice.
func (j *digestEmitter) valueRecordListNode(target *schema.RecordDeclaration, access ast.Expr) {
	generator := j.generator
	pointers := schema.IsDigestLinked(target)
	item := func(index ast.Expr) ast.Expr {
		element := indexed(access, index)
		if pointers {
			return element
		}
		return unary(token.AND, element)
	}
	if target.SortedBy == "" || target.SortedByFieldIndex < 0 {
		j.write(nodeList, lengthOf(access))
		j.begin(rangeLoop(indexID, nil, access, blockOf()))
		j.call(identifier(generator.digestRecordHelper(target.Name)), digesterID, item(indexID), j.recordDepth(target))
		j.end()
		return
	}
	if pointers {
		j.begin(rangeLoop(blankID, digestEntryID, access, blockOf()))
		j.begin(when(binaryExpression(digestEntryID, token.EQL, nilID)))
		j.fail(errNilValueName)
		j.add(giveBack())
		j.end()
		j.end()
	}
	keyFieldName := goName(target.Fields[target.SortedByFieldIndex].Name)
	j.define([]string{digestOrderID.Name}, invoke(selector(digesterID, "ReserveOrder"), lengthOf(access)))
	compareFunction := closure(
		signature(parameters(parameter(intID, digestLeftID.Name, digestRightID.Name)), parameters(parameter(intID))),
		blockOf(giveBack(invoke(
			selector(identifier("cmp"), "Compare"),
			selector(indexed(access, digestLeftID), keyFieldName),
			selector(indexed(access, digestRightID), keyFieldName),
		))),
	)
	j.call(selector(slicesID, "SortFunc"), digestOrderID, compareFunction)
	j.begin(loop(set(indexID, token.DEFINE, integer(1)), binaryExpression(indexID, token.LSS, lengthOf(digestOrderID)), increment(indexID, token.INC), blockOf()))
	j.begin(when(binaryExpression(
		selector(indexed(access, indexed(digestOrderID, binaryExpression(indexID, token.SUB, integer(1)))), keyFieldName),
		token.EQL,
		selector(indexed(access, indexed(digestOrderID, indexID)), keyFieldName),
	)))
	j.fail("ErrDuplicateKey")
	j.add(branchTo(token.BREAK))
	j.end()
	j.end()
	j.write(nodeList, lengthOf(digestOrderID))
	j.begin(rangeLoop(blankID, digestPositionID, digestOrderID, blockOf()))
	j.call(identifier(generator.digestRecordHelper(target.Name)), digesterID, item(digestPositionID), j.recordDepth(target))
	j.end()
}

// valueElementNode writes the node of a slice element or map value of a Go value.
//
// Takes element (*schema.TypeExpression) which describes the value.
// Takes raw (bool) which reports @raw_ieee754.
// Takes access (ast.Expr) which reads an addressable value.
// Takes mapValue (bool) which reports a map value, which may be optional.
func (j *digestEmitter) valueElementNode(element *schema.TypeExpression, raw bool, access ast.Expr, mapValue bool) {
	switch element.Kind {
	case schema.TypeScalar, schema.TypeArray:
		if mapValue && element.Optional {
			j.optionalUnit(access, func() {
				if element.Kind == schema.TypeArray {
					j.arrayNode(element, raw, access)
					return
				}
				j.scalarNode(element.Scalar, raw, unary(token.MUL, access))
			})
			return
		}
		j.inlineNode(element, raw, access)
	case schema.TypeString:
		j.write(nodeString, access)
	case schema.TypeBytes:
		j.write(nodeBytes, access)
	case schema.TypeValue:
		if mapValue && element.Optional {
			j.optionalUnit(access, func() {
				j.call(selector(digestPackageID, digestWriteValue), digesterID, unary(token.MUL, access), binaryExpression(digestDepthID, token.ADD, integer(1)))
			})
			return
		}
		j.call(selector(digestPackageID, digestWriteValue), digesterID, access, binaryExpression(digestDepthID, token.ADD, integer(1)))
	case schema.TypeSlice:
		j.valueListNode(element.Element, raw, access)
	case schema.TypeNamed:
		j.valueNamedElementNode(element, access, mapValue)
	case schema.TypeMap:
	}
}

// valueNamedElementNode writes the node of a named slice element or map value.
//
// Takes element (*schema.TypeExpression) which describes the value.
// Takes access (ast.Expr) which reads an addressable value.
// Takes mapValue (bool) which reports a map value, which may be optional.
func (j *digestEmitter) valueNamedElementNode(element *schema.TypeExpression, access ast.Expr, mapValue bool) {
	optional := mapValue && element.Optional
	call, pointer := j.valueNamedCall(element)
	switch {
	case optional:
		j.optionalUnit(access, func() { call(access) })
	case pointer:
		call(unary(token.AND, access))
	default:
		call(access)
	}
}

// valueNamedCall returns the writer of an enum, struct, union or record value.
//
// Takes element (*schema.TypeExpression) which names the type.
//
// Returns func(ast.Expr) which writes the node of a value read by its argument.
// Returns bool which reports whether a required value must be passed by address.
func (j *digestEmitter) valueNamedCall(element *schema.TypeExpression) (func(ast.Expr), bool) {
	generator := j.generator
	if enum, ok := generator.isEnum(element.Name); ok {
		return func(access ast.Expr) {
			if element.Optional {
				access = unary(token.MUL, access)
			}
			j.scalarNode(enum.Underlying, false, access)
		}, false
	}
	if structDeclaration, ok := generator.isStruct(element.Name); ok {
		return func(access ast.Expr) { j.emitDigestStructCall(structDeclaration, access) }, true
	}
	if unionDeclaration, ok := generator.isUnion(element.Name); ok {
		helper := identifier(generator.digestUnionHelper(unionDeclaration.Name))
		return func(access ast.Expr) { j.call(helper, digesterID, access, j.unionDepth(unionDeclaration)) }, false
	}
	target, ok := generator.isRecord(element.Name)
	if !ok {
		generator.fail("missing named record declaration " + element.Name)
		return func(ast.Expr) {}, false
	}
	helper := identifier(generator.digestRecordHelper(target.Name))
	return func(access ast.Expr) {
		j.call(helper, digesterID, access, j.recordDepth(target))
	}, !schema.IsDigestLinked(target)
}

// optionalUnit writes UNIT for an absent optional map value and the value's node
// otherwise.
//
// Takes access (ast.Expr) which reads the optional value.
// Takes present (func()) which writes the value's node.
func (j *digestEmitter) optionalUnit(access ast.Expr, present func()) {
	j.begin(when(binaryExpression(access, token.EQL, nilID)))
	j.write(nodeUnit)
	j.otherwise(nil)
	present()
	j.end()
}

// valueMapNode writes the MAP node of a map of a Go value in bytewise key order.
//
// Takes value (*schema.TypeExpression) which describes the map values.
// Takes access (ast.Expr) which reads the map.
func (j *digestEmitter) valueMapNode(value *schema.TypeExpression, access ast.Expr) {
	j.add(multiSet(expressions(digestStartID, digestEndID), token.DEFINE,
		invoke(selector(digestPackageID, "SortedKeys"), digesterID, access)))
	j.write(nodeMap, binaryExpression(digestEndID, token.SUB, digestStartID))
	j.begin(loop(set(digestPositionID, token.DEFINE, digestStartID), binaryExpression(digestPositionID, token.LSS, digestEndID),
		increment(digestPositionID, token.INC), blockOf()))
	j.add(set(digestKeyID, token.DEFINE, invoke(selector(digesterID, "KeyAt"), digestPositionID)))
	j.write("MapKey", digestKeyID)
	j.add(set(identifier(digestItemName), token.DEFINE, indexed(access, digestKeyID)))
	j.valueElementNode(value, false, identifier(digestItemName), true)
	j.end()
	j.write("PopKeys", digestStartID)
}

// structUsesBitmask reports whether a struct's fields fit in one uint64 presence mask.
//
// Takes declaration (*schema.StructDeclaration) which describes the struct.
//
// Returns bool which is true when the struct has at most 64 fields.
func structUsesBitmask(declaration *schema.StructDeclaration) bool {
	return len(declaration.Fields) <= bitmapWordBits
}

// notEmptyExpr tests a slice, map or byte string for at least one element.
//
// Takes access (ast.Expr) which selects the value.
//
// Returns ast.Expr which is len(access) != 0.
func notEmptyExpr(access ast.Expr) ast.Expr {
	return binaryExpression(lengthOf(access), token.NEQ, integer(0))
}

// notNilExpr tests a pointer, slice or interface against nil.
//
// Takes access (ast.Expr) which selects the value.
//
// Returns ast.Expr which is access != nil.
func notNilExpr(access ast.Expr) ast.Expr {
	return binaryExpression(access, token.NEQ, nilID)
}

// floatPresentExpr compares the digest bits of a float with those of its absent value.
//
// Takes kind (schema.ScalarKind) which is ScalarF32 or ScalarF64.
// Takes raw (bool) which compares raw bits instead of canonical bits.
// Takes value (ast.Expr) which reads the value.
// Takes absent (float64) which is the default or zero.
//
// Returns ast.Expr which is true when the bits differ.
func floatPresentExpr(kind schema.ScalarKind, raw bool, value ast.Expr, absent float64) ast.Expr {
	switch {
	case raw && kind == schema.ScalarF32:
		return binaryExpression(invoke(selector(identifier("math"), "Float32bits"), value), token.NEQ, hexInteger(uint64(math.Float32bits(float32(absent)))))
	case raw:
		return binaryExpression(invoke(selector(identifier("math"), "Float64bits"), value), token.NEQ, hexInteger(math.Float64bits(absent)))
	case kind == schema.ScalarF32:
		return binaryExpression(invoke(selector(digestPackageID, "Float32Bits"), value), token.NEQ, hexInteger(wire.CanonicalF64Bits(float64(float32(absent)))))
	default:
		return binaryExpression(invoke(selector(digestPackageID, "Float64Bits"), value), token.NEQ, hexInteger(wire.CanonicalF64Bits(absent)))
	}
}

// arrayKey identifies a fixed array type for its helpers.
//
// Takes expression (*schema.TypeExpression) which describes the array.
// Takes raw (bool) which reports @raw_ieee754 on float elements.
//
// Returns string which is a valid identifier suffix.
func arrayKey(expression *schema.TypeExpression, raw bool) string {
	var key strings.Builder
	current := expression
	for current != nil && current.Kind == schema.TypeArray {
		key.WriteString(strconv.FormatUint(uint64(current.ArrayLength), 10))
		key.WriteByte('_')
		current = current.Element
	}
	if current == nil {
		return key.String()
	}
	switch current.Kind {
	case schema.TypeScalar:
		key.WriteString(current.Scalar.GoType())
		if raw && current.Scalar.IsFloat() {
			key.WriteString("_raw")
		}
	default:
		key.WriteString(current.Name)
	}
	return key.String()
}

// isByteArray reports whether an array holds uint8 and hashes as BYTES.
//
// Takes expression (*schema.TypeExpression) which describes the array.
//
// Returns bool which is true for [N]uint8.
func isByteArray(expression *schema.TypeExpression) bool {
	return expression.Kind == schema.TypeArray && expression.Element != nil &&
		expression.Element.Kind == schema.TypeScalar && expression.Element.Scalar == schema.ScalarU8
}

// dereferenceExpr reads the value that a pointer expression points to.
//
// Takes pointer (ast.Expr) which is &value or a pointer expression.
//
// Returns ast.Expr which is value or *pointer.
func dereferenceExpr(pointer ast.Expr) ast.Expr {
	if address, ok := pointer.(*ast.UnaryExpr); ok && address.Op == token.AND {
		return address.X
	}
	return unary(token.MUL, pointer)
}

// addressableExpr selects an array that can be sliced from a pointer expression.
//
// Takes pointer (ast.Expr) which is &value or a pointer expression.
//
// Returns ast.Expr which is value, or the pointer itself because Go slices a pointer to
// an array directly.
func addressableExpr(pointer ast.Expr) ast.Expr {
	if address, ok := pointer.(*ast.UnaryExpr); ok && address.Op == token.AND {
		return address.X
	}
	return pointer
}
