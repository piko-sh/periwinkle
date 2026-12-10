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

// emitDecodeArenaStorage sizes each arena and copies numeric vectors in bulk.
//
// Takes arenas ([]decodeArena) which lists the storage used by this decoder.
// Takes document (ast.Expr) which selects the root view.
func (e *emitter) emitDecodeArenaStorage(arenas []decodeArena, document ast.Expr) {
	for _, arena := range arenas {
		owner := arena.section
		if owner == nil {
			owner = &e.schema.Sections[arena.owner.Slot]
		}
		section := indexed(selector(document, sectionsID.Name), identifier(e.slotConstant(owner)))
		if isBulkScalarVector(arena.section) {
			e.emitDecodeScalarVectorArena(arena, document, section)
			continue
		}
		allocMethod := "Exact"
		if arena.section != nil && arena.section.Kind == wire.SectionKindRecordTable && recordFullyOverwritten(arena.owner) {
			allocMethod = "Overwrite"
		}
		slots := invoke(selector(selector(decoderID, arena.name), allocMethod), verifiedCount(selector(section, metaCount)))
		e.add(set(selector(decodeContextID, arena.name), token.ASSIGN, slots))
	}
}

// emitDecodeScalarVectorArena fills a whole vector arena from its verified section.
//
// Overwrite reuses storage without clearing the prefix because the copy fills every
// entry, including entries that a compatible reader does not reference.
//
// Takes arena (decodeArena) which identifies the scalar vector and its storage.
// Takes document (ast.Expr) which selects the root view.
// Takes section (ast.Expr) which selects the verified section metadata.
func (e *emitter) emitDecodeScalarVectorArena(arena decodeArena, document, section ast.Expr) {
	values := selector(decodeContextID, arena.name)
	slots := invoke(selector(selector(decoderID, arena.name), "Overwrite"), verifiedCount(selector(metadataID, metaCount)))
	end := binaryExpression(vectorOffsetID, token.ADD, asUint64(selector(metadataID, metaByteLength)))
	e.add(blockOf(
		set(metadataID, token.DEFINE, section),
		set(values, token.ASSIGN, slots),
		set(vectorOffsetID, token.DEFINE, asUint64(selector(metadataID, metaOffset))),
		copyDecodedScalarVector(arena.section.ElementType.Scalar, values, sliceOf(selector(document, bufferID.Name), vectorOffsetID, end)),
	))
}

// emitDecodeScalarSliceField assigns a capped arena range or copies a detached slice.
//
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes name (string) which supplies the exported field name.
// Takes section (*schema.ResolvedSection) which describes the scalar vector.
// Takes document (ast.Expr) which selects the root view.
func (e *emitter) emitDecodeScalarSliceField(field *schema.FieldDeclaration, name string, section *schema.ResolvedSection, document ast.Expr) {
	kind := section.ElementType.Scalar
	values := selector(outputID, name)
	arena := selector(decodeContextID, arenaFieldName(section))
	e.begin(ifStatement(set(countID, token.DEFINE, lengthCall(name)), binaryExpression(countID, token.GTR, integer(0)), blockOf(), nil))
	e.add(set(startID, token.DEFINE, sliceStartExpression(field, name)))
	if !e.scope.surface.childDecode() {
		e.add(set(endID, token.DEFINE, binaryExpression(startID, token.ADD, asUint32(countID))))
		e.add(set(values, token.ASSIGN, sliceOf(arena, startID, endID, endID)))
		e.otherwise(nil)
		e.add(set(values, token.ASSIGN, nilID))
		e.end()
		return
	}
	e.begin(when(contextArenas))
	e.add(set(endID, token.DEFINE, binaryExpression(startID, token.ADD, asUint32(countID))))
	e.add(set(values, token.ASSIGN, sliceOf(arena, startID, endID, endID)))
	e.otherwise(nil)
	metadata := indexed(selector(document, sectionsID.Name), identifier(e.slotConstant(section)))
	start := binaryExpression(asUint64(startID), token.MUL, integer(section.Stride))
	length := binaryExpression(asUint64(countID), token.MUL, integer(section.Stride))
	end := binaryExpression(vectorOffsetID, token.ADD, length)
	e.add(set(vectorOffsetID, token.DEFINE, binaryExpression(asUint64(selector(metadata, metaOffset)), token.ADD, start)))
	e.add(set(values, token.ASSIGN, invoke(makeID, arrayOf(nil, identifier(kind.GoType())), countID)))
	e.add(copyDecodedScalarVector(kind, values, sliceOf(selector(document, bufferID.Name), vectorOffsetID, end)))
	e.end()
	e.otherwise(nil)
	e.add(set(values, token.ASSIGN, nilID))
	e.end()
}

// isBulkScalarVector reports whether a section stores pointer-free scalar values.
//
// Takes section (*schema.ResolvedSection) which describes the section, or nil.
//
// Returns bool which reports whether the section holds an integer or float vector.
func isBulkScalarVector(section *schema.ResolvedSection) bool {
	if section == nil || section.Kind != wire.SectionKindFixedVector || section.IsReferenceVector || section.ElementType == nil || section.ElementType.Kind != schema.TypeScalar {
		return false
	}
	kind := section.ElementType.Scalar
	return kind.IsInteger() || kind.IsFloat()
}

// copyDecodedScalarVector emits a copy from packed wire bytes into owned storage.
//
// The verified source holds the bytes of every destination element, which is the
// precondition of wire.ReadVerifiedScalarVector.
//
// Takes kind (schema.ScalarKind) which identifies the scalar type.
// Takes destination (ast.Expr) which selects a typed slice.
// Takes source (ast.Expr) which selects the corresponding verified bytes.
//
// Returns ast.Stmt which copies every element in the destination.
func copyDecodedScalarVector(kind schema.ScalarKind, destination, source ast.Expr) ast.Stmt {
	if kind == schema.ScalarU8 {
		return evaluate(invoke(identifier("copy"), destination, source))
	}
	return evaluate(invoke(selector(wireID, "ReadVerifiedScalarVector"), destination, source))
}
