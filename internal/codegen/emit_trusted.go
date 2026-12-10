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

// emitTrustedRoot generates a view that borrows only the root record.
//
// Takes root (string) which names the scoped root type.
func (e *emitter) emitTrustedRoot(root string) {
	viewName := root + "TrustedView"
	view := identifier(viewName)
	width := integer(e.root.Epoch0Stride)
	record := identifier("record")
	singleEpoch := len(e.root.Epochs) == 1

	e.beginType(viewName, structOf(nil), false)
	if singleEpoch {
		e.member(parameter(pointerTo(arrayOf(width, byteID)), rawID.Name))
	} else {
		e.member(parameter(byteSliceType(), rawID.Name))
	}
	e.end()

	e.rocqLine("allocates 0 claim=P-CODEGEN-PERF")
	if singleEpoch {
		e.beginFunction(openPrefix+root+"Trusted", nil, signature(
			parameters(parameterBuffer()), parameters(parameter(view, "view"), parameter(errorID, errID.Name)),
		))
		e.add(local(token.VAR, record.Name, byteSliceType()))
		e.begin(ifStatement(
			multiSet(expressions(record, errID), token.ASSIGN, invoke(selector(wireID, "TrustedRootRecord"), bufferID, identifier(rootSectionIDConstant(root)), width)),
			binaryExpression(errID, token.EQL, nilID), blockOf(), nil,
		))
		e.add(set(selector(identifier("view"), rawID.Name), token.ASSIGN, invoke(parenthesised(pointerTo(arrayOf(width, byteID))), record)))
		e.end()
		e.add(giveBack())
	} else {
		e.beginFunction(openPrefix+root+"Trusted", nil, signature(
			parameters(parameterBuffer()), parameters(parameter(view), parameter(errorID)),
		))
		e.add(multiSet(expressions(record, errID), token.DEFINE,
			invoke(selector(wireID, "TrustedRootRecord"), bufferID, identifier(rootSectionIDConstant(root)), width)))
		e.add(giveBack(composite(view, keyed(rawID, record)), errID))
	}
	e.end()

	receiver := viewReceiver(viewName, false)
	for index := range e.root.Fields {
		field := &e.root.Fields[index]
		if !field.Deprecated {
			e.emitTrustedField(field, receiver)
		}
	}
}

// emitTrustedField generates accessors that read only the root record's own bytes.
//
// Takes field (*schema.FieldDeclaration) which describes the root field.
// Takes receiver ([]*ast.Field) which declares the view receiver.
func (e *emitter) emitTrustedField(field *schema.FieldDeclaration, receiver []*ast.Field) {
	switch field.Type.Kind {
	case schema.TypeScalar:
		e.emitScalarFieldGetter(e.root, field, receiver, false)
	case schema.TypeArray:
		e.emitArrayFieldGetter(e.root, field, receiver, false)
	case schema.TypeSlice, schema.TypeMap:
		e.emitCollectionLength(e.root, field, receiver, false)
	case schema.TypeString, schema.TypeBytes:
		if field.Layout.HasBitmask {
			e.emitBitmaskHasMethod(e.root, field, receiver, false)
		}
		if e.scope.surface.accessor(AccessorReference) {
			name := goName(field.Name) + field.ReferenceMethodSuffix()
			e.emitSlabReferenceGetter(e.root, field, receiver, name, false)
		}
	case schema.TypeNamed:
		if enum, ok := e.isEnum(field.Type.Name); ok {
			e.emitEnumFieldGetter(e.root, field, enum, receiver, false)
		} else if inline, ok := e.isStruct(field.Type.Name); ok {
			e.emitInlineStructFieldGetter(e.root, field, inline, receiver, false)
		}
	}
}
