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

package schema

import (
	"cmp"
	"context"
	"crypto/sha256"
	"encoding/binary"
	"math"
	"slices"
	"strconv"
)

const (
	// canonicalDomainTag distinguishes complete schema hashes from lineage hashes.
	canonicalDomainTag = "PWK1-CANON-v1\x00"

	// lineageDomainTag identifies the epoch-zero compatibility hash input.
	lineageDomainTag = "PWK1-LINEAGE-v1\x00"

	// structSortKeysTag starts the optional trailing section of struct @sorted_by fields.
	structSortKeysTag = "PWK1-STRUCT-SORT-v1\x00"

	// rootMarkerWithEpoch marks a root followed by its nonzero epoch.
	rootMarkerWithEpoch = 2

	// compatibilityIDBytes sets the width of a compatibility ID in bytes.
	compatibilityIDBytes = 8

	// initialASTBufferSize sets the initial byte capacity of the encoding buffer.
	initialASTBufferSize = 512

	// int64TextBufferSize reserves space for signed decimal digits.
	int64TextBufferSize = 24

	// decimalBase selects decimal integer encoding.
	decimalBase = 10
)

// astWriter appends length-prefixed little-endian fields into a canonical byte buffer.
type astWriter struct {
	// buffer holds the encoded bytes in wire order.
	buffer []byte

	// maximumDepth limits type expression nesting.
	maximumDepth int

	// overflow records a type expression deeper than maximumDepth or an oversized length.
	overflow bool
}

// writeRaw appends raw bytes without a length prefix.
//
// Takes data (string) which supplies the bytes to encode.
func (w *astWriter) writeRaw(data string) {
	w.buffer = append(w.buffer, data...)
}

// writeBool appends a single canonical boolean byte (0 or 1).
//
// Takes value (bool) which supplies the data to encode.
func (w *astWriter) writeBool(value bool) {
	if value {
		w.buffer = append(w.buffer, 1)
		return
	}
	w.buffer = append(w.buffer, 0)
}

// writeRootMarker encodes the root status and introduction epoch of a record.
//
// The marker is 0 for a non-root record and 1 for an epoch-zero root. Later roots use 2
// followed by the epoch as a little-endian uint32.
//
// Takes record (*RecordDeclaration) which supplies the root flag and epoch.
func (w *astWriter) writeRootMarker(record *RecordDeclaration) {
	marker := rootMarkerTag(record.IsRoot, record.Since)
	w.writeUint8(marker)
	if marker == rootMarkerWithEpoch {
		w.writeUint32(record.Since)
	}
}

// writeUint8 appends one byte.
//
// Takes value (uint8) which supplies the data to encode.
func (w *astWriter) writeUint8(value uint8) {
	w.buffer = append(w.buffer, value)
}

// writeUint16 appends a little-endian uint16.
//
// Takes value (uint16) which supplies the data to encode.
func (w *astWriter) writeUint16(value uint16) {
	w.buffer = binary.LittleEndian.AppendUint16(w.buffer, value)
}

// writeUint32 appends a little-endian uint32.
//
// Takes value (uint32) which supplies the data to encode.
func (w *astWriter) writeUint32(value uint32) {
	w.buffer = binary.LittleEndian.AppendUint32(w.buffer, value)
}

// writeLength encodes a count in the unsigned 32-bit range, flagging overflow if
// exceeded.
//
// Takes length (int) which gives the count to encode.
//
//rocq:no-narrowing claim=P-SCHEMA-DIGEST
func (w *astWriter) writeLength(length int) {
	encoded, ok := checkedASTLength(length)
	if !ok {
		w.overflow = true
		return
	}
	w.writeUint32(encoded)
}

// writeUint64 appends a little-endian uint64.
//
// Takes value (uint64) which supplies the data to encode.
func (w *astWriter) writeUint64(value uint64) {
	w.buffer = binary.LittleEndian.AppendUint64(w.buffer, value)
}

// writeInt64 writes a length-prefixed decimal integer.
//
// Takes value (int64) which supplies the data to encode.
func (w *astWriter) writeInt64(value int64) {
	var scratch [int64TextBufferSize]byte
	digits := strconv.AppendInt(scratch[:0], value, decimalBase)
	w.writeLength(len(digits))
	w.buffer = append(w.buffer, digits...)
}

// writeString appends a uint32 length prefix followed by the raw UTF-8 bytes.
//
// Takes value (string) which supplies the data to encode.
func (w *astWriter) writeString(value string) {
	w.writeLength(len(value))
	w.buffer = append(w.buffer, value...)
}

// writeTypeExpression encodes a type expression or an absent marker.
//
// An expression beyond the depth limit invalidates the encoding.
//
// Takes expression (*TypeExpression) which describes the type expression.
// Takes depth (int) which counts enclosing types.
func (w *astWriter) writeTypeExpression(expression *TypeExpression, depth int) {
	if expression == nil {
		w.writeUint8(0)
		return
	}
	if depth > w.maximumDepth {
		w.overflow = true
		w.writeUint8(0)
		return
	}
	w.writeUint8(1)
	w.writeUint8(uint8(expression.Kind))
	w.writeBool(expression.Optional)
	w.writeUint8(uint8(expression.Scalar))
	w.writeString(expression.Name)
	w.writeUint32(expression.ArrayLength)
	w.writeTypeExpression(expression.Element, depth+1)
	w.writeTypeExpression(expression.Key, depth+1)
	w.writeTypeExpression(expression.Value, depth+1)
}

// writeDefault encodes a DefaultLiteral deterministically.
//
// Takes defaultLiteral (DefaultLiteral) which supplies the declared default.
func (w *astWriter) writeDefault(defaultLiteral DefaultLiteral) {
	w.writeUint8(uint8(defaultLiteral.Kind))
	switch defaultLiteral.Kind {
	case DefaultNone:
	case DefaultBool:
		w.writeBool(defaultLiteral.BoolValue)
	case DefaultInt:
		w.writeInt64(defaultLiteral.IntValue)
	case DefaultUint:
		w.writeUint64(defaultLiteral.UintValue)
	case DefaultFloat:
		w.writeUint64(math.Float64bits(defaultLiteral.FloatValue))
	case DefaultEnum:
		w.writeString(defaultLiteral.EnumValue)
	case DefaultString:
		w.writeString(defaultLiteral.StringValue)
	}
}

// writePads encodes a slice of PadSpan entries.
//
// Takes pads ([]PadSpan) which lists the required zero-padding ranges.
func (w *astWriter) writePads(pads []PadSpan) {
	w.writeLength(len(pads))
	for index := range pads {
		w.writeUint32(pads[index].Offset)
		w.writeUint32(pads[index].Length)
	}
}

// writeFieldLayout encodes a resolved FieldLayout.
//
// Takes layout (FieldLayout) which supplies the resolved placement.
func (w *astWriter) writeFieldLayout(layout FieldLayout) {
	w.writeUint32(layout.Epoch)
	w.writeUint32(layout.Offset)
	w.writeUint32(layout.Size)
	w.writeUint32(layout.Alignment)
	w.writeBool(layout.HasBitmask)
	w.writeUint8(layout.BitmaskBit)
}

// writeEpochLayout encodes an EpochLayout header and its padding spans.
//
// Takes layout (*EpochLayout) which supplies the resolved placement.
func (w *astWriter) writeEpochLayout(layout *EpochLayout) {
	w.writeUint32(layout.Epoch)
	w.writeUint32(layout.StartOffset)
	w.writeUint32(layout.EndOffset)
	w.writeUint32(layout.BitmaskOffset)
	w.writeUint32(layout.BitmaskSize)
	w.writeUint8(layout.BitmaskFieldCount)
	w.writePads(layout.Pads)
}

// writeEnum encodes an EnumDeclaration, optionally including its enumerator value list.
//
// Takes declaration (*EnumDeclaration) which supplies the declaration.
// Takes includeValues (bool) which includes enum members when true.
func (w *astWriter) writeEnum(declaration *EnumDeclaration, includeValues bool) {
	w.writeString(declaration.Name)
	w.writeUint8(uint8(declaration.Underlying))
	w.writeBool(declaration.Open)
	if !includeValues {
		w.writeUint32(0)
		return
	}
	w.writeLength(len(declaration.Values))
	for index := range declaration.Values {
		w.writeString(declaration.Values[index].Name)
		w.writeInt64(declaration.Values[index].Value)
	}
}

// writeStruct encodes a StructDeclaration verbatim including field offsets and pad spans.
//
// Takes declaration (*StructDeclaration) which supplies the declaration.
func (w *astWriter) writeStruct(declaration *StructDeclaration) {
	w.writeString(declaration.Name)
	w.writeUint32(declaration.Size)
	w.writeUint32(declaration.Alignment)
	w.writeLength(len(declaration.Fields))
	for index := range declaration.Fields {
		field := &declaration.Fields[index]
		w.writeString(field.Name)
		w.writeTypeExpression(&field.Type, 0)
		w.writeUint32(field.Offset)
		w.writeUint32(field.Size)
		w.writeUint32(field.Alignment)
		w.writeBool(field.RawIEEE754)
	}
	w.writePads(declaration.Pads)
}

// writeStructSortKeys appends the @sorted_by field of every listed struct that has one.
//
// The keys form one optional section at the very end of the encoding, after a tag, so
// every earlier item stays self-delimiting and schemas without sorted structs keep their
// existing bytes.
//
// Takes structs ([]StructDeclaration) which supplies the declarations.
// Takes order ([]int) which lists the struct indices to include in encoding order.
func (w *astWriter) writeStructSortKeys(structs []StructDeclaration, order []int) {
	count := 0
	for _, index := range order {
		if structs[index].SortedBy != "" {
			count++
		}
	}
	if count == 0 {
		return
	}
	w.writeRaw(structSortKeysTag)
	w.writeLength(count)
	for _, index := range order {
		if structs[index].SortedBy == "" {
			continue
		}
		w.writeString(structs[index].Name)
		w.writeString(structs[index].SortedBy)
	}
}

// writeUnion encodes a UnionDeclaration with variants sorted by ascending Tag.
//
// Takes declaration (*UnionDeclaration) which supplies the declaration.
func (w *astWriter) writeUnion(declaration *UnionDeclaration) {
	w.writeString(declaration.Name)
	variants := slices.Clone(declaration.Variants)
	slices.SortFunc(variants, func(left, right UnionVariant) int {
		return cmp.Or(cmp.Compare(left.Tag, right.Tag), cmp.Compare(left.Name, right.Name))
	})
	w.writeLength(len(variants))
	for index := range variants {
		variant := &variants[index]
		w.writeUint8(variant.Tag)
		w.writeString(variant.Name)
		w.writeUint8(uint8(variant.PayloadKind))
		w.writeUint32(variant.PayloadSize)
		w.writeUint16(variant.TargetSectionID)
		w.writeTypeExpression(variant.Payload, 0)
	}
}

// writeRecordField encodes one record field for either canonical or lineage digests.
//
// Takes field (*FieldDeclaration) which supplies the field declaration.
// Takes includeEvolutionMetadata (bool) which selects field evolution metadata.
func (w *astWriter) writeRecordField(field *FieldDeclaration, includeEvolutionMetadata bool) {
	w.writeString(field.Name)
	if includeEvolutionMetadata {
		w.writeUint32(field.Since)
		w.writeBool(field.Deprecated)
	}
	w.writeBool(field.Nullable)
	w.writeBool(field.RawIEEE754)
	w.writeTypeExpression(&field.Type, 0)
	w.writeDefault(field.Default)
	w.writeFieldLayout(field.Layout)
	w.writeBool(field.HasTargetSection)
	w.writeUint16(field.TargetSectionID)
}

// writeFixedVectorSection encodes one ResolvedSection of kind SectionKindFixedVector.
//
// Takes section (*ResolvedSection) which supplies the resolved vector metadata.
func (w *astWriter) writeFixedVectorSection(section *ResolvedSection) {
	w.writeUint16(section.SectionID)
	w.writeString(section.OwnerRecord)
	w.writeString(section.OwnerField)
	w.writeUint32(section.Stride)
	w.writeBool(section.IsReferenceVector)
	w.writeUint16(section.ReferenceTargetSectionID)
	w.writeBool(section.ElementRawIEEE754)
	w.writeTypeExpression(section.ElementType, 0)
}

// lineageTypeSet tracks which named enums, structs, and unions belong to epoch 0.
type lineageTypeSet struct {
	// enums collects enum names reachable in epoch zero.
	enums map[string]struct{}

	// structs collects struct names reachable in epoch zero.
	structs map[string]struct{}

	// unions collects union names reachable in epoch zero.
	unions map[string]struct{}

	// maximumDepth limits type expression and struct nesting.
	maximumDepth int

	// overflow records a type nested deeper than maximumDepth.
	overflow bool
}

// fingerprintOf hashes the complete schema encoding.
//
// Generated code recomputes this value with wire.SaltedFingerprint, which must agree byte
// for byte when the salt is empty.
//
// Takes canonicalAST ([]byte) which supplies the canonical schema encoding.
//
// Returns [FingerprintBytes]byte which contains the first 16 bytes of the SHA-256 digest.
//
//rocq:borrows canonicalAST claim=P-SCHEMA-DIGEST
//rocq:nopanic claim=P-SCHEMA-DIGEST
func fingerprintOf(canonicalAST []byte) [FingerprintBytes]byte {
	sum := sha256.Sum256(canonicalAST)
	return [FingerprintBytes]byte(sum[:FingerprintBytes])
}

// compatibilityIDOf hashes the epoch-zero schema encoding.
//
// Generated code recomputes this value with wire.SaltedCompatibilityID, which must agree
// when the salt is empty.
//
// Takes lineageAST ([]byte) which supplies the epoch-zero schema encoding.
//
// Returns uint64 which interprets the first eight digest bytes in little-endian order.
//
//rocq:borrows lineageAST claim=P-SCHEMA-DIGEST
//rocq:nopanic claim=P-SCHEMA-DIGEST
func compatibilityIDOf(lineageAST []byte) uint64 {
	sum := sha256.Sum256(lineageAST)
	return binary.LittleEndian.Uint64(sum[:compatibilityIDBytes])
}

// fingerprintCleanLayout computes the fingerprints of a layout that has no findings.
//
// Takes definition (*Schema) which supplies the schema.
// Takes diagnostics ([]Diagnostic) which collects earlier findings.
//
// Returns []Diagnostic which adds a limit finding when the fingerprint walk overflows.
// Returns error which reports cancellation and its cause.
func fingerprintCleanLayout(ctx context.Context, definition *Schema, diagnostics []Diagnostic) ([]Diagnostic, error) {
	if len(diagnostics) > 0 {
		return diagnostics, nil
	}
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if issue, ok := computeFingerprints(definition); !ok {
		return append(diagnostics, issue), nil
	}
	return diagnostics, nil
}

// computeFingerprints stores the canonical and lineage encodings, fingerprint and
// compatibility ID. Exceeding the type depth limit leaves all four fields unchanged.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns Diagnostic which describes the error or is empty on success.
// Returns bool which is true when the fingerprints were computed.
func computeFingerprints(definition *Schema) (Diagnostic, bool) {
	maximumDepth := definition.Limits.Normalised().MaxTypeDepth
	canonical, canonicalOK := encodeCanonicalAST(definition, maximumDepth)
	lineage, lineageOK := encodeLineageAST(definition, maximumDepth)
	if !canonicalOK || !lineageOK {
		return newErrorDiagnostic(CodeLimit, definition.Position, "type depth exceeds the fingerprint limit"), false
	}
	definition.CanonicalASTBytes = canonical
	definition.LineageASTBytes = lineage
	definition.Fingerprint = fingerprintOf(definition.CanonicalASTBytes)
	definition.CompatibilityID = compatibilityIDOf(definition.LineageASTBytes)
	return Diagnostic{}, true
}

// encodeCanonicalAST serialises the complete resolved schema for Fingerprint hashing.
//
// Takes definition (*Schema) which supplies the schema.
// Takes maximumDepth (int) which limits type expression nesting.
//
// Returns []byte which owns the complete schema encoding.
// Returns bool which is false when a type exceeds maximumDepth.
func encodeCanonicalAST(definition *Schema, maximumDepth int) ([]byte, bool) {
	writer := astWriter{buffer: make([]byte, 0, initialASTBufferSize), maximumDepth: maximumDepth, overflow: false}
	writer.writeRaw(canonicalDomainTag)
	writer.writeString(definition.Name)
	writer.writeString(definition.Package)
	writer.writeUint16(definition.RootSectionID)
	writer.writeBool(definition.UsesStrings)
	writer.writeBool(definition.UsesBlobs)

	encodeCanonicalDeclarations(&writer, definition)
	encodeCanonicalRecords(&writer, definition)
	encodeFixedVectorSections(&writer, definition, false)
	writer.writeStructSortKeys(
		definition.Structs,
		sortedNamedIndices(definition.Structs, nil, func(item *StructDeclaration) string { return item.Name }),
	)

	return writer.buffer, !writer.overflow
}

// encodeCanonicalDeclarations encodes all enums, structs, and unions sorted by name.
//
// Takes writer (*astWriter) which receives the encoded schema bytes.
// Takes definition (*Schema) which supplies the schema.
func encodeCanonicalDeclarations(writer *astWriter, definition *Schema) {
	enumOrder := sortedNamedIndices(definition.Enums, nil, func(item *EnumDeclaration) string { return item.Name })
	writer.writeLength(len(enumOrder))
	for _, index := range enumOrder {
		writer.writeEnum(&definition.Enums[index], true)
	}

	structOrder := sortedNamedIndices(definition.Structs, nil, func(item *StructDeclaration) string { return item.Name })
	writer.writeLength(len(structOrder))
	for _, index := range structOrder {
		writer.writeStruct(&definition.Structs[index])
	}

	unionOrder := sortedNamedIndices(definition.Unions, nil, func(item *UnionDeclaration) string { return item.Name })
	writer.writeLength(len(unionOrder))
	for _, index := range unionOrder {
		writer.writeUnion(&definition.Unions[index])
	}
}

// encodeCanonicalRecords encodes all records sorted by SectionID across all epochs.
//
// Takes writer (*astWriter) which receives the encoded schema bytes.
// Takes definition (*Schema) which supplies the schema.
func encodeCanonicalRecords(writer *astWriter, definition *Schema) {
	recordOrder := sortedRecordIndicesBySectionID(definition, false)
	writer.writeLength(len(recordOrder))
	for _, index := range recordOrder {
		record := &definition.Records[index]
		writer.writeUint16(record.SectionID)
		writer.writeString(record.Name)
		writer.writeRootMarker(record)
		writer.writeUint8(uint8(record.Graph))
		writer.writeString(record.SortedBy)
		writer.writeBool(record.Synthetic)
		writer.writeUint32(record.KnownStride)

		writer.writeLength(len(record.Epochs))
		for epochIndex := range record.Epochs {
			writer.writeEpochLayout(&record.Epochs[epochIndex])
		}
		writer.writeLength(len(record.Fields))
		for fieldIndex := range record.Fields {
			writer.writeRecordField(&record.Fields[fieldIndex], true)
		}
	}
}

// encodeLineageAST serialises only epoch-0 lineage facts so @since(1+) fields and new
// @open enum values leave CompatibilityID invariant.
//
// Takes definition (*Schema) which supplies the schema.
//
// Takes maximumDepth (int) which limits type expression and struct nesting.
//
// Returns []byte which owns the encoding used to determine compatibility.
// Returns bool which is false when a type exceeds maximumDepth.
func encodeLineageAST(definition *Schema, maximumDepth int) ([]byte, bool) {
	writer := astWriter{buffer: make([]byte, 0, initialASTBufferSize), maximumDepth: maximumDepth, overflow: false}
	writer.writeRaw(lineageDomainTag)
	writer.writeString(definition.Package)
	writer.writeUint16(definition.RootSectionID)
	writer.writeBool(definition.Epoch0UsesStrings)
	writer.writeBool(definition.Epoch0UsesBlobs)

	included := collectEpoch0LineageTypes(definition, maximumDepth)
	encodeLineageDeclarations(&writer, definition, included)
	encodeLineageRecords(&writer, definition)
	encodeFixedVectorSections(&writer, definition, true)
	writer.writeStructSortKeys(
		definition.Structs,
		sortedNamedIndices(definition.Structs, included.structs, func(item *StructDeclaration) string { return item.Name }),
	)

	return writer.buffer, !writer.overflow && !included.overflow
}

// encodeLineageDeclarations encodes enums, structs and unions from epoch zero. Open enums
// omit member values so additions preserve compatibility.
//
// Takes writer (*astWriter) which receives the encoded schema bytes.
// Takes definition (*Schema) which supplies the schema.
// Takes included (*lineageTypeSet) which selects the declarations reachable in epoch
// zero.
func encodeLineageDeclarations(writer *astWriter, definition *Schema, included *lineageTypeSet) {
	enumOrder := sortedNamedIndices(definition.Enums, included.enums, func(item *EnumDeclaration) string { return item.Name })
	writer.writeLength(len(enumOrder))
	for _, index := range enumOrder {
		declaration := &definition.Enums[index]
		writer.writeEnum(declaration, !declaration.Open)
	}

	structOrder := sortedNamedIndices(definition.Structs, included.structs, func(item *StructDeclaration) string { return item.Name })
	writer.writeLength(len(structOrder))
	for _, index := range structOrder {
		writer.writeStruct(&definition.Structs[index])
	}

	unionOrder := sortedNamedIndices(definition.Unions, included.unions, func(item *UnionDeclaration) string { return item.Name })
	writer.writeLength(len(unionOrder))
	for _, index := range unionOrder {
		writer.writeUnion(&definition.Unions[index])
	}
}

// encodeLineageRecords encodes only epoch-0 records and their epoch-0 fields and layout.
//
// Takes writer (*astWriter) which receives the encoded schema bytes.
// Takes definition (*Schema) which supplies the schema.
func encodeLineageRecords(writer *astWriter, definition *Schema) {
	recordOrder := sortedRecordIndicesBySectionID(definition, true)
	writer.writeLength(len(recordOrder))
	for _, index := range recordOrder {
		record := &definition.Records[index]
		writer.writeUint16(record.SectionID)
		writer.writeString(record.Name)
		writer.writeRootMarker(record)
		writer.writeUint8(uint8(record.Graph))
		writer.writeString(record.SortedBy)
		writer.writeBool(record.Synthetic)
		writer.writeUint32(record.Epoch0Stride)

		if len(record.Epochs) > 0 {
			writer.writeUint8(1)
			writer.writeEpochLayout(&record.Epochs[0])
		} else {
			writer.writeUint8(0)
		}

		epoch0Fields := collectEpoch0FieldIndices(record.Fields)
		writer.writeLength(len(epoch0Fields))
		for _, fieldIndex := range epoch0Fields {
			writer.writeRecordField(&record.Fields[fieldIndex], false)
		}
	}
}

// encodeFixedVectorSections writes fixed-width vectors in section ID order.
//
// Takes writer (*astWriter) which receives the encoded schema bytes.
// Takes definition (*Schema) which supplies the schema.
// Takes epoch0Only (bool) which restricts the selection to epoch zero when true.
func encodeFixedVectorSections(writer *astWriter, definition *Schema, epoch0Only bool) {
	var matching []*ResolvedSection
	for index := range definition.Sections {
		section := &definition.Sections[index]
		if section.Kind != SectionKindFixedVector {
			continue
		}
		if epoch0Only && section.IntroducedEpoch != 0 {
			continue
		}
		matching = append(matching, section)
	}
	writer.writeLength(len(matching))
	for _, section := range matching {
		writer.writeFixedVectorSection(section)
	}
}

// collectEpoch0LineageTypes returns the enums, structs, and unions reachable in epoch 0.
//
// Takes definition (*Schema) which supplies the schema.
// Takes maximumDepth (int) which limits type expression and struct nesting.
//
// Returns *lineageTypeSet which groups reachable types by declaration kind.
func collectEpoch0LineageTypes(definition *Schema, maximumDepth int) *lineageTypeSet {
	if len(definition.Records) == 0 {
		return &lineageTypeSet{enums: nil, structs: nil, unions: nil, maximumDepth: maximumDepth, overflow: false}
	}
	set := &lineageTypeSet{
		enums:        make(map[string]struct{}),
		structs:      make(map[string]struct{}),
		unions:       make(map[string]struct{}),
		maximumDepth: maximumDepth,
		overflow:     false,
	}
	for recordIndex := range definition.Records {
		record := &definition.Records[recordIndex]
		if record.IntroducedEpoch != 0 {
			continue
		}
		for fieldIndex := range record.Fields {
			field := &record.Fields[fieldIndex]
			if field.Since != 0 {
				continue
			}
			markTypeExpressionLineage(definition, &field.Type, set, 0)
		}
	}
	return set
}

// markTypeExpressionLineage marks the named types reachable from expression.
//
// Takes definition (*Schema) which supplies the schema.
// Takes expression (*TypeExpression) which describes the type expression.
// Takes set (*lineageTypeSet) which accumulates names needed for epoch-zero
// compatibility.
// Takes depth (int) which counts enclosing types.
func markTypeExpressionLineage(definition *Schema, expression *TypeExpression, set *lineageTypeSet, depth int) {
	if expression == nil {
		return
	}
	if depth > set.maximumDepth {
		set.overflow = true
		return
	}
	switch expression.Kind {
	case TypeNamed:
		markNamedLineage(definition, expression.Name, set, depth)
	case TypeArray, TypeSlice:
		markTypeExpressionLineage(definition, expression.Element, set, depth+1)
	case TypeMap:
		markTypeExpressionLineage(definition, expression.Key, set, depth+1)
		markTypeExpressionLineage(definition, expression.Value, set, depth+1)
	case TypeScalar, TypeString, TypeBytes, TypeValue:
	}
}

// markNamedLineage marks named dependencies once for the epoch-zero encoding.
//
// Takes definition (*Schema) which supplies the schema.
// Takes name (string) which identifies the declaration.
// Takes set (*lineageTypeSet) which accumulates names needed for epoch-zero
// compatibility.
// Takes depth (int) which counts enclosing types.
func markNamedLineage(definition *Schema, name string, set *lineageTypeSet, depth int) {
	if _, ok := definition.EnumByName(name); ok {
		set.enums[name] = struct{}{}
		return
	}
	if structDeclaration, ok := definition.StructByName(name); ok {
		if _, seen := set.structs[name]; seen {
			return
		}
		set.structs[name] = struct{}{}
		for index := range structDeclaration.Fields {
			markTypeExpressionLineage(definition, &structDeclaration.Fields[index].Type, set, depth+1)
		}
		return
	}
	if unionDeclaration, ok := definition.UnionByName(name); ok {
		if _, seen := set.unions[name]; seen {
			return
		}
		set.unions[name] = struct{}{}
		for index := range unionDeclaration.Variants {
			markTypeExpressionLineage(definition, unionDeclaration.Variants[index].Payload, set, depth+1)
		}
	}
}

// collectEpoch0FieldIndices returns field indices with Since == 0 in declaration order.
//
// Takes fields ([]FieldDeclaration) which lists the fields in declaration order.
//
// Returns []int which lists the original fields in declaration order.
func collectEpoch0FieldIndices(fields []FieldDeclaration) []int {
	indices := make([]int, 0, len(fields))
	for index := range fields {
		if fields[index].Since == 0 {
			indices = append(indices, index)
		}
	}
	return indices
}

// sortedNamedIndices returns slice indices sorted by name, optionally filtered by allow.
//
// Takes items ([]T) which lists the declarations to order.
// Takes allow (map[string]struct{}) which limits eligible names when non-nil.
// Takes nameOf (func(*T) string) which extracts each declaration name.
//
// Returns []int which lists the selected indices in name order.
func sortedNamedIndices[T any](items []T, allow map[string]struct{}, nameOf func(*T) string) []int {
	indices := make([]int, 0, len(items))
	for index := range items {
		if allow != nil {
			if _, ok := allow[nameOf(&items[index])]; !ok {
				continue
			}
		}
		indices = append(indices, index)
	}
	slices.SortFunc(indices, func(left, right int) int {
		return cmp.Compare(nameOf(&items[left]), nameOf(&items[right]))
	})
	return indices
}

// sortedRecordIndicesBySectionID returns record indices sorted by SectionID.
//
// Takes definition (*Schema) which supplies the schema.
// Takes epoch0Only (bool) which restricts the selection to epoch zero when true.
//
// Returns []int which lists record indices in ascending section order.
func sortedRecordIndicesBySectionID(definition *Schema, epoch0Only bool) []int {
	indices := make([]int, 0, len(definition.Records))
	for index := range definition.Records {
		if epoch0Only && definition.Records[index].IntroducedEpoch != 0 {
			continue
		}
		indices = append(indices, index)
	}
	slices.SortFunc(indices, func(left, right int) int {
		return cmp.Or(
			cmp.Compare(definition.Records[left].SectionID, definition.Records[right].SectionID),
			cmp.Compare(definition.Records[left].Name, definition.Records[right].Name),
		)
	})
	return indices
}

// checkedASTLength converts a Go length into an unsigned 32-bit AST prefix without silent
// truncation.
//
// Takes length (int) which gives the element or byte count to encode.
//
// Returns uint32 which holds the 32-bit count, or zero for non-positive or overflowing
// lengths.
// Returns bool which is false only when length exceeds math.MaxUint32.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-DIGEST
//rocq:ensures length <= 0 ==> result.0 == 0 && result.1 claim=P-SCHEMA-DIGEST
//rocq:ensures length > 0 && uint64(length) <= math.MaxUint32 ==> result.0 == uint32(length) && result.1 claim=P-SCHEMA-DIGEST
//rocq:ensures length > 0 && uint64(length) > math.MaxUint32 ==> result.0 == 0 && !result.1 claim=P-SCHEMA-DIGEST
//rocq:proof rocq/proofs/schema/checkedASTLength.v#checkedASTLength_contract
func checkedASTLength(length int) (uint32, bool) {
	if length <= 0 {
		return 0, true
	}
	unsignedLength := uint64(length)
	if unsignedLength > math.MaxUint32 {
		return 0, false
	}
	return uint32(unsignedLength), true
}

// rootMarkerTag selects the canonical one-byte root status tag for a record.
//
// Takes isRoot (bool) which reports whether the record is a schema root.
// Takes since (uint32) which gives the record's introduction epoch.
//
// Returns uint8 which is 0 for non-roots, 1 for epoch-zero roots, and rootMarkerWithEpoch
// for later roots.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-DIGEST
//rocq:ensures !isRoot ==> result == 0 claim=P-SCHEMA-DIGEST
//rocq:ensures isRoot && since == 0 ==> result == 1 claim=P-SCHEMA-DIGEST
//rocq:ensures isRoot && since > 0 ==> result == rootMarkerWithEpoch claim=P-SCHEMA-DIGEST
//rocq:proof rocq/proofs/schema/rootMarkerTag.v#rootMarkerTag_contract
func rootMarkerTag(isRoot bool, since uint32) uint8 {
	if !isRoot {
		return 0
	}
	if since == 0 {
		return 1
	}
	return rootMarkerWithEpoch
}
