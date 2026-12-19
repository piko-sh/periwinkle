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

// recordSupportsPadOnlyZeroing checks whether a writer can reuse a record after clearing
// only its padding.
//
// Takes record (*schema.RecordDeclaration) which describes the layout to check.
//
// Returns bool which is true for a single epoch whose fields overwrite all data bytes.
func (e *emitter) recordSupportsPadOnlyZeroing(record *schema.RecordDeclaration) bool {
	if record == nil || len(record.Epochs) != 1 {
		return false
	}
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated || field.Layout.HasBitmask || field.Type.Optional {
			return false
		}
		if !e.fieldSupportsPadOnlyZeroing(&field.Type) {
			return false
		}
	}
	return true
}

// fieldSupportsPadOnlyZeroing checks whether a required field overwrites all its bytes.
//
// Takes expression (*schema.TypeExpression) which describes the field type.
//
// Returns bool which reports whether the field needs no clearing.
func (e *emitter) fieldSupportsPadOnlyZeroing(expression *schema.TypeExpression) bool {
	switch expression.Kind {
	case schema.TypeScalar, schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
		return true
	case schema.TypeNamed, schema.TypeArray:
		return e.inlineTypeHasNoPads(expression)
	default:
		return false
	}
}

// inlineTypeHasNoPads checks an inline type for padding at any nesting depth.
//
// Takes expression (*schema.TypeExpression) which describes the type to check.
//
// Returns bool which is true for scalars, enums and padding-free structs and arrays.
func (e *emitter) inlineTypeHasNoPads(expression *schema.TypeExpression) bool {
	if expression == nil {
		return false
	}
	switch expression.Kind {
	case schema.TypeScalar:
		return true
	case schema.TypeNamed:
		if _, ok := e.isEnum(expression.Name); ok {
			return true
		}
		if nested, ok := e.isStruct(expression.Name); ok {
			return e.structHasNoPads(nested)
		}
		return false
	case schema.TypeArray:
		return e.inlineTypeHasNoPads(expression.Element)
	default:
		return false
	}
}

// structHasNoPads checks a struct and its nested fields for padding.
//
// Takes declaration (*schema.StructDeclaration) which supplies the field layout.
//
// Returns bool which reports whether every byte belongs to field data.
func (e *emitter) structHasNoPads(declaration *schema.StructDeclaration) bool {
	if len(declaration.Pads) != 0 {
		return false
	}
	for index := range declaration.Fields {
		if !e.inlineTypeHasNoPads(&declaration.Fields[index].Type) {
			return false
		}
	}
	return true
}

// vectorSupportsPadOnlyZeroing checks whether a vector can reuse uncleared storage.
//
// Takes section (*schema.ResolvedSection) which describes the section to check.
//
// Returns bool which is true for fully overwritten vectors and sections other than fixed
// vectors.
func (e *emitter) vectorSupportsPadOnlyZeroing(section *schema.ResolvedSection) bool {
	if section.Kind != wire.SectionKindFixedVector || section.IsReferenceVector {
		return true
	}
	if section.ElementType == nil {
		return false
	}
	switch section.ElementType.Kind {
	case schema.TypeScalar, schema.TypeString, schema.TypeBytes, schema.TypeValue:
		return true
	case schema.TypeNamed, schema.TypeArray:
		return e.inlineTypeHasNoPads(section.ElementType)
	default:
		return false
	}
}

// rootSupportsPadOnlyZeroing checks whether a reused frame needs only its padding
// cleared.
//
// Returns bool which reports whether all reachable records and vectors overwrite their
// data bytes.
func (e *emitter) rootSupportsPadOnlyZeroing() bool {
	for _, recordIndex := range e.scopedRecords() {
		if !e.recordSupportsPadOnlyZeroing(&e.schema.Records[recordIndex]) {
			return false
		}
	}
	for _, sectionIndex := range e.scopedSections() {
		if !e.vectorSupportsPadOnlyZeroing(&e.schema.Sections[sectionIndex]) {
			return false
		}
	}
	return true
}

// emitZeroRecordPads generates writes that clear record padding across all epochs.
//
// Takes record (*schema.RecordDeclaration) which supplies the padding ranges.
func (e *emitter) emitZeroRecordPads(record *schema.RecordDeclaration) {
	for epochIndex := range record.Epochs {
		epoch := &record.Epochs[epochIndex]
		for _, pad := range epoch.Pads {
			e.emitZeroByteRange(recordID, pad.Offset, pad.Length)
		}
	}
}

// emitZeroByteRange generates writes that clear a fixed range of record bytes.
//
// Takes target (*ast.Ident) which names the record buffer.
// Takes offset (uint32) which locates the first byte to clear.
// Takes length (uint32) which counts the bytes to clear.
func (e *emitter) emitZeroByteRange(target *ast.Ident, offset, length uint32) {
	position := offset
	remaining := length
	for remaining >= size8 {
		e.add(evaluate(invoke(littleEndianPutUint64, sliceOf(target, integer(position), integer(position+size8)), integer(0))))
		position += size8
		remaining -= size8
	}
	if remaining >= size4 {
		e.add(evaluate(invoke(littleEndianPutUint32, sliceOf(target, integer(position), integer(position+size4)), integer(0))))
		position += size4
		remaining -= size4
	}
	if remaining >= size2 {
		e.add(evaluate(invoke(selector(littleEndian, "PutUint16"), sliceOf(target, integer(position), integer(position+size2)), integer(0))))
		position += size2
		remaining -= size2
	}
	if remaining == size1 {
		e.add(set(indexed(target, integer(position)), token.ASSIGN, integer(0)))
	}
}
