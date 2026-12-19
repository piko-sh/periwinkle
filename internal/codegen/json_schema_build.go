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
	"errors"
	"fmt"
	"math"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

var (
	// errJSONSchemaTooLarge reports a schema whose JSON descriptor tables do not fit the
	// 16-bit indices of wire.JSONSchema.
	errJSONSchemaTooLarge = errors.New("periwinkle: JSON schema exceeds the descriptor index range")

	// errJSONUnsupportedType reports a type that has no JSON descriptor in its position.
	errJSONUnsupportedType = errors.New("periwinkle: type has no JSON descriptor")
)

// runtimeJSONBuilder constructs a concrete wire.JSONSchema directly from a resolved
// schema so codegen and runtime inspection share one definition.
type runtimeJSONBuilder struct {
	// definition supplies the resolved schema declarations and layout.
	definition *schema.Schema

	// recordIndex maps each record name (including synthetic maps) to its Records index.
	recordIndex map[string]uint16

	// structIndex maps each struct name to its Structs index.
	structIndex map[string]uint16

	// unionIndex maps each emitted union name to its Unions index.
	unionIndex map[string]uint16

	// enumIndex maps each enum name to its Enums index.
	enumIndex map[string]uint16

	// unionCycles maps each union name to its cyclic component index, or -1.
	unionCycles map[string]int

	// typeSuffix appends an optional lineage revision suffix to enum names.
	typeSuffix string

	// types accumulates nested element wire.JSONTypeSpec entries for arrays and slices.
	types []wire.JSONTypeSpec
}

// buildRecords constructs wire.JSONRecordSpec entries for every record in definition.
//
// Returns []wire.JSONRecordSpec which holds one descriptor per schema record.
// Returns error which reports an invalid or unresolved field type.
func (b *runtimeJSONBuilder) buildRecords() ([]wire.JSONRecordSpec, error) {
	records := make([]wire.JSONRecordSpec, 0, len(b.definition.Records))
	for index := range b.definition.Records {
		record := &b.definition.Records[index]
		fields, err := b.buildRecordFields(record)
		if err != nil {
			return nil, err
		}
		cycle, err := jsonCycle(recordCycle(record))
		if err != nil {
			return nil, fmt.Errorf("record %s: %w", record.Name, err)
		}
		records = append(records, wire.JSONRecordSpec{
			Fields:      fields,
			Slot:        record.Slot,
			Cycle:       cycle,
			IsDepthNode: isJSONDepthNode(record),
		})
	}
	return records, nil
}

// buildRecordFields encodes all non-deprecated fields of record in declaration order.
//
// Takes record (*schema.RecordDeclaration) which supplies fields and epochs.
//
// Returns []wire.JSONFieldSpec which holds one descriptor per live field.
// Returns error which reports a missing target section, an unknown field type or a field
// epoch outside the record's epochs.
func (b *runtimeJSONBuilder) buildRecordFields(record *schema.RecordDeclaration) ([]wire.JSONFieldSpec, error) {
	fields := make([]wire.JSONFieldSpec, 0, len(record.Fields))
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		if field.Deprecated {
			continue
		}
		spec, err := b.buildRecordField(record, field)
		if err != nil {
			return nil, err
		}
		fields = append(fields, spec)
	}
	if len(fields) == 0 {
		return nil, nil
	}
	return fields, nil
}

// buildRecordField encodes one live record field with its epoch and presence bit.
//
// Takes record (*schema.RecordDeclaration) which supplies the epochs.
// Takes field (*schema.FieldDeclaration) which declares the field.
//
// Returns wire.JSONFieldSpec which describes the field.
// Returns error which reports a missing target section, an unknown field type or a field
// epoch outside the record's epochs.
func (b *runtimeJSONBuilder) buildRecordField(record *schema.RecordDeclaration, field *schema.FieldDeclaration) (wire.JSONFieldSpec, error) {
	typeSpec, err := b.buildFieldTypeSpec(field)
	if err != nil {
		return wire.JSONFieldSpec{}, err
	}
	spec := wire.JSONFieldSpec{
		Name:          field.Name,
		Type:          typeSpec,
		Offset:        field.Layout.Offset,
		EpochEnd:      0,
		BitmaskOffset: 0,
		BitmaskSize:   0,
		BitmaskBit:    0,
		HasBitmask:    false,
	}
	if field.Since == 0 && !field.Layout.HasBitmask {
		return spec, nil
	}
	if uint64(field.Since) >= uint64(len(record.Epochs)) {
		return wire.JSONFieldSpec{}, fmt.Errorf("%w: field %s.%s has epoch %d outside the record epochs", errUnresolvedSchema, record.Name, field.Name, field.Since)
	}
	epoch := &record.Epochs[field.Since]
	if field.Since > 0 {
		spec.EpochEnd = epoch.EndOffset
	}
	if !field.Layout.HasBitmask {
		return spec, nil
	}
	if epoch.BitmaskSize > math.MaxUint8 {
		return wire.JSONFieldSpec{}, fmt.Errorf("%w: field %s.%s presence mask is %d bytes", errJSONSchemaTooLarge, record.Name, field.Name, epoch.BitmaskSize)
	}
	spec.BitmaskOffset = epoch.BitmaskOffset
	spec.BitmaskSize = uint8(epoch.BitmaskSize)
	spec.BitmaskBit = field.Layout.BitmaskBit
	spec.HasBitmask = true
	return spec, nil
}

// buildStructs constructs wire.JSONStructSpec entries for every inline struct.
//
// Returns []wire.JSONStructSpec which holds one descriptor per inline struct.
// Returns error which reports an unknown field type.
func (b *runtimeJSONBuilder) buildStructs() ([]wire.JSONStructSpec, error) {
	if len(b.definition.Structs) == 0 {
		return nil, nil
	}
	structs := make([]wire.JSONStructSpec, 0, len(b.definition.Structs))
	for index := range b.definition.Structs {
		declaration := &b.definition.Structs[index]
		fields := make([]wire.JSONFieldSpec, 0, len(declaration.Fields))
		for fieldIndex := range declaration.Fields {
			field := &declaration.Fields[fieldIndex]
			typeSpec, err := b.buildTypeSpec(&field.Type, 0, "")
			if err != nil {
				return nil, err
			}
			fields = append(fields, wire.JSONFieldSpec{
				Name:          field.Name,
				Type:          typeSpec,
				Offset:        field.Offset,
				EpochEnd:      0,
				BitmaskOffset: 0,
				BitmaskSize:   0,
				BitmaskBit:    0,
				HasBitmask:    false,
			})
		}
		if len(fields) == 0 {
			fields = nil
		}
		structs = append(structs, wire.JSONStructSpec{
			Fields: fields,
			Size:   declaration.Size,
		})
	}
	return structs, nil
}

// buildUnions constructs wire.JSONUnionSpec entries for every emitted union.
//
// Returns []wire.JSONUnionSpec which holds one descriptor per emitted union.
// Returns error which reports an unresolved payload or an out of range cycle index.
func (b *runtimeJSONBuilder) buildUnions() ([]wire.JSONUnionSpec, error) {
	if len(b.unionIndex) == 0 {
		return nil, nil
	}
	unions := make([]wire.JSONUnionSpec, 0, len(b.unionIndex))
	for index := range b.definition.Unions {
		declaration := &b.definition.Unions[index]
		if !schemaUnionFitsSlabs(b.definition, declaration) {
			continue
		}
		variants, err := b.buildUnionVariants(declaration)
		if err != nil {
			return nil, err
		}
		component, ok := b.unionCycles[declaration.Name]
		if !ok {
			component = -1
		}
		cycle, err := jsonCycle(component)
		if err != nil {
			return nil, fmt.Errorf("union %s: %w", declaration.Name, err)
		}
		unions = append(unions, wire.JSONUnionSpec{
			Variants: variants,
			Cycle:    cycle,
		})
	}
	return unions, nil
}

// buildUnionVariants constructs the variant descriptors of one union.
//
// Takes declaration (*schema.UnionDeclaration) which declares the variants.
//
// Returns []wire.JSONUnionVariantSpec which holds one descriptor per variant.
// Returns error which reports an enum or record payload missing from the schema.
func (b *runtimeJSONBuilder) buildUnionVariants(declaration *schema.UnionDeclaration) ([]wire.JSONUnionVariantSpec, error) {
	variants := make([]wire.JSONUnionVariantSpec, 0, len(declaration.Variants))
	for variantIndex := range declaration.Variants {
		variant := &declaration.Variants[variantIndex]
		spec := wire.JSONUnionVariantSpec{
			Name:    variant.Name,
			Payload: wire.JSONTypeSpec{DefaultString: "", DefaultBits: 0, ElemStride: 0, ArrayLen: 0, TargetIndex: 0, TargetSlot: 0, Kind: 0, Optional: false, IsRefVector: false},
			Tag:     variant.Tag,
		}
		if variant.PayloadKind != schema.UnionPayloadUnit {
			payload, err := b.buildUnionPayloadSpec(variant)
			if err != nil {
				return nil, fmt.Errorf("union %s variant %s: %w", declaration.Name, variant.Name, err)
			}
			spec.Payload = payload
		}
		variants = append(variants, spec)
	}
	return variants, nil
}

// buildEnums constructs wire.JSONEnumSpec entries for every schema enumeration.
//
// Returns []wire.JSONEnumSpec which holds one descriptor per schema enum.
func (b *runtimeJSONBuilder) buildEnums() []wire.JSONEnumSpec {
	if len(b.definition.Enums) == 0 {
		return nil
	}
	enums := make([]wire.JSONEnumSpec, 0, len(b.definition.Enums))
	for index := range b.definition.Enums {
		declaration := &b.definition.Enums[index]
		entries := make([]wire.JSONEnumEntry, 0, len(declaration.Values))
		for valueIndex := range declaration.Values {
			item := &declaration.Values[valueIndex]
			entries = append(entries, wire.JSONEnumEntry{
				Name:  item.Name,
				Value: signedBits(item.Value, declaration.Underlying),
			})
		}
		enums = append(enums, wire.JSONEnumSpec{
			Name:       goName(declaration.Name) + b.typeSuffix,
			Entries:    entries,
			Underlying: jsonScalarKind(declaration.Underlying),
		})
	}
	return enums
}

// buildFieldTypeSpec builds the wire.JSONTypeSpec for one record field.
//
// Takes field (*schema.FieldDeclaration) which declares the record field.
//
// Returns wire.JSONTypeSpec which describes how to render the field.
// Returns error which reports a missing target section or unknown named type.
func (b *runtimeJSONBuilder) buildFieldTypeSpec(field *schema.FieldDeclaration) (wire.JSONTypeSpec, error) {
	switch field.Type.Kind {
	case schema.TypeSlice:
		section, ok := b.definition.SectionByID(field.TargetSectionID)
		if !ok {
			return wire.JSONTypeSpec{}, fmt.Errorf("%w: missing slice section for %s", errUnresolvedSchema, field.Name)
		}
		elementIndex, err := b.appendTypeSpec(field.Type.Element)
		if err != nil {
			return wire.JSONTypeSpec{}, err
		}
		return wire.JSONTypeSpec{
			DefaultString: "",
			DefaultBits:   0,
			ElemStride:    0,
			ArrayLen:      0,
			TargetIndex:   elementIndex,
			TargetSlot:    section.Slot,
			Kind:          wire.JSONKindSlice,
			Optional:      false,
			IsRefVector:   section.IsReferenceVector,
		}, nil
	case schema.TypeMap:
		mapRecord, ok := b.definition.RecordByName(field.DesugaredRecord)
		if !ok {
			return wire.JSONTypeSpec{}, fmt.Errorf("%w: missing desugared map record %s", errUnresolvedSchema, field.DesugaredRecord)
		}
		recordIndex, ok := b.recordIndex[mapRecord.Name]
		if !ok {
			return wire.JSONTypeSpec{}, fmt.Errorf("%w: unindexed desugared map record %s", errUnresolvedSchema, mapRecord.Name)
		}
		return wire.JSONTypeSpec{
			DefaultString: "",
			DefaultBits:   0,
			ElemStride:    0,
			ArrayLen:      0,
			TargetIndex:   recordIndex,
			TargetSlot:    mapRecord.Slot,
			Kind:          wire.JSONKindMap,
			Optional:      false,
			IsRefVector:   false,
		}, nil
	default:
		defaultBits, defaultString := schemaFieldDefault(b.definition, field)
		return b.buildTypeSpec(&field.Type, defaultBits, defaultString)
	}
}

// buildTypeSpec builds a wire.JSONTypeSpec for expression.
//
// Takes expression (*schema.TypeExpression) which describes the wire value type.
// Takes defaultBits (uint64) which holds the raw default bits for an epoch scalar or
// enum.
// Takes defaultString (string) which holds the default string for an epoch string field.
//
// Returns wire.JSONTypeSpec which describes the value representation.
// Returns error which reports an unknown named type or a slice or map in an inline
// position.
func (b *runtimeJSONBuilder) buildTypeSpec(expression *schema.TypeExpression, defaultBits uint64, defaultString string) (wire.JSONTypeSpec, error) {
	spec := wire.JSONTypeSpec{
		DefaultString: defaultString,
		DefaultBits:   defaultBits,
		ElemStride:    0,
		ArrayLen:      0,
		TargetIndex:   0,
		TargetSlot:    0,
		Kind:          wire.JSONKindUnit,
		Optional:      false,
		IsRefVector:   false,
	}
	if expression == nil {
		return wire.JSONTypeSpec{}, fmt.Errorf("%w: missing type expression", errUnresolvedSchema)
	}
	switch expression.Kind {
	case schema.TypeScalar:
		spec.Kind = jsonScalarKind(expression.Scalar)
	case schema.TypeString:
		spec.Kind = wire.JSONKindString
	case schema.TypeBytes:
		spec.Kind = wire.JSONKindBytes
	case schema.TypeValue:
		spec.Kind = wire.JSONKindValue
		spec.TargetIndex = b.definition.ValueNodeSlot
		spec.TargetSlot = b.definition.ValueMapSlot
		spec.Optional = expression.Optional
	case schema.TypeArray:
		elementIndex, err := b.appendTypeSpec(expression.Element)
		if err != nil {
			return wire.JSONTypeSpec{}, err
		}
		stride, err := schemaInlineWireSize(b.definition, expression.Element)
		if err != nil {
			return wire.JSONTypeSpec{}, err
		}
		spec.Kind = wire.JSONKindArray
		spec.ArrayLen = expression.ArrayLength
		spec.ElemStride = stride
		spec.TargetIndex = elementIndex
	case schema.TypeNamed:
		if err := b.applyNamedTypeSpec(&spec, expression); err != nil {
			return wire.JSONTypeSpec{}, err
		}
	case schema.TypeSlice, schema.TypeMap:
		return wire.JSONTypeSpec{}, fmt.Errorf("%w: %s cannot appear inside an array or struct", errJSONUnsupportedType, expression.String())
	}
	return spec, nil
}

// applyNamedTypeSpec fills Kind, TargetIndex and Optional for a named type reference.
//
// Takes spec (*wire.JSONTypeSpec) which receives the resolved metadata.
// Takes expression (*schema.TypeExpression) which names an enum, struct, union or record.
//
// Returns error which reports an unresolved named type.
func (b *runtimeJSONBuilder) applyNamedTypeSpec(spec *wire.JSONTypeSpec, expression *schema.TypeExpression) error {
	if enumIndex, ok := b.enumIndex[expression.Name]; ok {
		spec.Kind = wire.JSONKindEnum
		spec.TargetIndex = enumIndex
		return nil
	}
	if structIndex, ok := b.structIndex[expression.Name]; ok {
		spec.Kind = wire.JSONKindStruct
		spec.TargetIndex = structIndex
		return nil
	}
	if unionIndex, ok := b.unionIndex[expression.Name]; ok {
		spec.Kind = wire.JSONKindUnion
		spec.TargetIndex = unionIndex
		return nil
	}
	if recordIndex, ok := b.recordIndex[expression.Name]; ok {
		spec.Kind = wire.JSONKindRecord
		spec.TargetIndex = recordIndex
		spec.Optional = expression.Optional
		return nil
	}
	return fmt.Errorf("%w: unknown JSON named type %s", errUnresolvedSchema, expression.Name)
}

// buildUnionPayloadSpec builds the wire.JSONTypeSpec for a non-unit union variant.
//
// Takes variant (*schema.UnionVariant) which describes the variant payload.
//
// Returns wire.JSONTypeSpec which describes the payload representation.
// Returns error which reports an enum or record payload missing from the schema.
func (b *runtimeJSONBuilder) buildUnionPayloadSpec(variant *schema.UnionVariant) (wire.JSONTypeSpec, error) {
	spec := wire.JSONTypeSpec{
		DefaultString: "",
		DefaultBits:   0,
		ElemStride:    0,
		ArrayLen:      0,
		TargetIndex:   0,
		TargetSlot:    0,
		Kind:          wire.JSONKindUnit,
		Optional:      false,
		IsRefVector:   false,
	}
	switch variant.PayloadKind {
	case schema.UnionPayloadScalar:
		spec.Kind = jsonScalarKind(variant.Payload.Scalar)
	case schema.UnionPayloadEnum:
		enumIndex, ok := b.enumIndex[variant.Payload.Name]
		if !ok {
			return wire.JSONTypeSpec{}, fmt.Errorf("%w: unknown enum payload %s", errUnresolvedSchema, variant.Payload.Name)
		}
		spec.Kind = wire.JSONKindEnum
		spec.TargetIndex = enumIndex
	case schema.UnionPayloadString:
		spec.Kind = wire.JSONKindString
	case schema.UnionPayloadBytes:
		spec.Kind = wire.JSONKindBytes
	case schema.UnionPayloadValue:
		spec.Kind = wire.JSONKindValue
		spec.TargetIndex = b.definition.ValueNodeSlot
		spec.TargetSlot = b.definition.ValueMapSlot
	case schema.UnionPayloadRecord:
		recordIndex, ok := b.recordIndex[variant.Payload.Name]
		if !ok {
			return wire.JSONTypeSpec{}, fmt.Errorf("%w: unknown record payload %s", errUnresolvedSchema, variant.Payload.Name)
		}
		spec.Kind = wire.JSONKindRecord
		spec.TargetIndex = recordIndex
	case schema.UnionPayloadUnit:
	}
	return spec, nil
}

// appendTypeSpec appends a nested element wire.JSONTypeSpec to b.types.
//
// Takes expression (*schema.TypeExpression) which describes the element type.
//
// Returns uint16 which indexes the appended element in wire.JSONSchema.Types.
// Returns error which reports an unknown element type or a full Types table.
func (b *runtimeJSONBuilder) appendTypeSpec(expression *schema.TypeExpression) (uint16, error) {
	spec, err := b.buildTypeSpec(expression, 0, "")
	if err != nil {
		return 0, err
	}
	index, err := jsonIndex(len(b.types), "nested types")
	if err != nil {
		return 0, err
	}
	b.types = append(b.types, spec)
	return index, nil
}

// BuildJSONSchema constructs a runtime wire.JSONSchema directly from a resolved schema.
//
// Takes definition (*schema.Schema) which supplies the resolved schema and layout.
// Takes typeSuffix (string) which appends an optional lineage suffix to enum names.
//
// Returns wire.JSONSchema which drives wire.AppendJSONFromSchema.
// Returns map[string]uint16 which maps each record name to its index in Records.
// Returns error which reports a nil or unresolved schema, or descriptor tables larger
// than the 16-bit index range.
func BuildJSONSchema(definition *schema.Schema, typeSuffix string) (wire.JSONSchema, map[string]uint16, error) {
	if definition == nil {
		return wire.JSONSchema{}, nil, ErrNilSchema
	}
	if !definition.Resolved {
		return wire.JSONSchema{}, nil, errUnresolvedSchema
	}
	builder, err := newRuntimeJSONBuilder(definition, typeSuffix)
	if err != nil {
		return wire.JSONSchema{}, nil, err
	}
	records, err := builder.buildRecords()
	if err != nil {
		return wire.JSONSchema{}, nil, err
	}
	structs, err := builder.buildStructs()
	if err != nil {
		return wire.JSONSchema{}, nil, err
	}
	unions, err := builder.buildUnions()
	if err != nil {
		return wire.JSONSchema{}, nil, err
	}
	enums := builder.buildEnums()
	return wire.JSONSchema{
		Records: records,
		Structs: structs,
		Unions:  unions,
		Enums:   enums,
		Types:   builder.types,
	}, builder.recordIndex, nil
}

// BuildSectionSpecs builds the ascending wire.SectionSpec slice for a resolved schema.
//
// Takes definition (*schema.Schema) which supplies the resolved sections and epochs.
//
// Returns []wire.SectionSpec which matches the generated verifier's section table.
func BuildSectionSpecs(definition *schema.Schema) []wire.SectionSpec {
	if definition == nil || len(definition.Sections) == 0 {
		return nil
	}
	specs := make([]wire.SectionSpec, len(definition.Sections))
	for index := range definition.Sections {
		section := &definition.Sections[index]
		spec := wire.SectionSpec{
			Strides: nil,
			Stride:  section.Stride,
			ID:      section.SectionID,
			Kind:    section.Kind,
		}
		if section.RecordIndex >= 0 && section.RecordIndex < len(definition.Records) {
			record := &definition.Records[section.RecordIndex]
			if len(record.Epochs) > 0 {
				strides := make([]uint32, len(record.Epochs))
				for epochIndex := range record.Epochs {
					strides[epochIndex] = record.Epochs[epochIndex].EndOffset
				}
				spec.Strides = strides
			}
		}
		specs[index] = spec
	}
	return specs
}

// newRuntimeJSONBuilder initialises name-to-index lookup tables for definition.
//
// Takes definition (*schema.Schema) which supplies declarations and layout.
// Takes typeSuffix (string) which appends an optional lineage suffix to enum names.
//
// Returns *runtimeJSONBuilder which is ready to construct wire.JSONSchema.
// Returns error which reports more records, structs, unions or enums than a 16-bit index
// can address.
func newRuntimeJSONBuilder(definition *schema.Schema, typeSuffix string) (*runtimeJSONBuilder, error) {
	records, err := jsonNameIndex(len(definition.Records), "records", func(index int) string { return definition.Records[index].Name })
	if err != nil {
		return nil, err
	}
	structs, err := jsonNameIndex(len(definition.Structs), "structs", func(index int) string { return definition.Structs[index].Name })
	if err != nil {
		return nil, err
	}
	enums, err := jsonNameIndex(len(definition.Enums), "enums", func(index int) string { return definition.Enums[index].Name })
	if err != nil {
		return nil, err
	}
	unions := make(map[string]uint16, len(definition.Unions))
	for index := range definition.Unions {
		declaration := &definition.Unions[index]
		if !schemaUnionFitsSlabs(definition, declaration) {
			continue
		}
		unionIndex, err := jsonIndex(len(unions), "unions")
		if err != nil {
			return nil, err
		}
		unions[declaration.Name] = unionIndex
	}
	return &runtimeJSONBuilder{
		definition:  definition,
		recordIndex: records,
		structIndex: structs,
		unionIndex:  unions,
		enumIndex:   enums,
		unionCycles: indexSchemaUnionCycles(definition),
		typeSuffix:  typeSuffix,
		types:       nil,
	}, nil
}

// jsonNameIndex maps count declaration names to their 16-bit table positions.
//
// Takes count (int) which gives the number of declarations.
// Takes table (string) which names the table in errors.
// Takes nameAt (func(int) string) which returns the name of one declaration.
//
// Returns map[string]uint16 which maps each name to its position.
// Returns error which reports a table larger than a 16-bit index can address.
func jsonNameIndex(count int, table string, nameAt func(int) string) (map[string]uint16, error) {
	names := make(map[string]uint16, count)
	for index := range count {
		position, err := jsonIndex(index, table)
		if err != nil {
			return nil, err
		}
		names[nameAt(index)] = position
	}
	return names, nil
}

// jsonIndex converts a table position to a wire.JSONSchema 16-bit index.
//
// Takes position (int) which gives the zero-based position in the table.
// Takes table (string) which names the table in errors.
//
// Returns uint16 which holds position.
// Returns error which wraps errJSONSchemaTooLarge when position does not fit.
func jsonIndex(position int, table string) (uint16, error) {
	if position > math.MaxUint16 {
		return 0, fmt.Errorf("%w: %d %s exceed the limit of %d", errJSONSchemaTooLarge, position+1, table, math.MaxUint16+1)
	}
	return uint16(max(position, 0)), nil
}

// jsonCycle converts a cyclic component index, or -1, to the 16-bit descriptor field.
//
// Takes component (int) which gives the component index or -1 for none.
//
// Returns int16 which holds component.
// Returns error which wraps errJSONSchemaTooLarge when component does not fit.
func jsonCycle(component int) (int16, error) {
	if component < -1 || component > math.MaxInt16 {
		return 0, fmt.Errorf("%w: cyclic component %d is out of range", errJSONSchemaTooLarge, component)
	}
	return int16(component), nil
}

// indexSchemaUnionCycles finds the cyclic component of every union in definition.
//
// Takes definition (*schema.Schema) which supplies records and unions.
//
// Returns map[string]int which maps each union name to its component, or -1.
func indexSchemaUnionCycles(definition *schema.Schema) map[string]int {
	holders := make(map[string][]int, len(definition.Unions))
	for index := range definition.Unions {
		holders[definition.Unions[index].Name] = nil
	}
	for index := range definition.Records {
		if record := &definition.Records[index]; record.InCyclicSCC {
			for fieldIndex := range record.Fields {
				addUnionHolder(holders, &record.Fields[fieldIndex].Type, record.SCCIndex)
			}
		}
	}
	output := make(map[string]int, len(definition.Unions))
	for index := range definition.Unions {
		declaration := &definition.Unions[index]
		output[declaration.Name] = -1
		payloadCycles := schemaUnionPayloadCycles(definition, declaration)
		for _, component := range holders[declaration.Name] {
			if payloadCycles[component] {
				output[declaration.Name] = component
				break
			}
		}
	}
	return output
}

// schemaUnionPayloadCycles collects cyclic components of record payloads in declaration.
//
// Takes definition (*schema.Schema) which resolves target record names.
// Takes declaration (*schema.UnionDeclaration) which supplies union variants.
//
// Returns map[int]bool which marks each cyclic component reached by a record payload.
func schemaUnionPayloadCycles(definition *schema.Schema, declaration *schema.UnionDeclaration) map[int]bool {
	output := make(map[int]bool)
	for index := range declaration.Variants {
		variant := &declaration.Variants[index]
		if variant.PayloadKind != schema.UnionPayloadRecord || variant.Payload == nil {
			continue
		}
		if target, ok := definition.RecordByName(variant.Payload.Name); ok && target.InCyclicSCC {
			output[target.SCCIndex] = true
		}
	}
	return output
}

// schemaUnionFitsSlabs reports whether a union's string and bytes payloads match the
// slabs present in definition.
//
// Takes definition (*schema.Schema) which reports whether string and blob slabs exist.
// Takes declaration (*schema.UnionDeclaration) which describes the union.
//
// Returns bool which is true when the union should be emitted.
func schemaUnionFitsSlabs(definition *schema.Schema, declaration *schema.UnionDeclaration) bool {
	return (definition.UsesStrings || !unionHasStringVariant(declaration)) &&
		(definition.UsesBlobs || !unionNeedsBlobSlab(declaration))
}

// schemaFieldDefault extracts the raw default bits or string for an epoch field.
//
// Takes definition (*schema.Schema) which resolves enum member values.
// Takes field (*schema.FieldDeclaration) which declares the field and default literal.
//
// Returns bits (uint64) which holds the zero-extended scalar or enum default bit pattern.
// Returns text (string) which holds the default string value.
func schemaFieldDefault(definition *schema.Schema, field *schema.FieldDeclaration) (bits uint64, text string) {
	literal := field.Default
	switch literal.Kind {
	case schema.DefaultBool:
		if literal.BoolValue {
			return 1, ""
		}
		return 0, ""
	case schema.DefaultInt:
		return signedBits(literal.IntValue, field.Type.Scalar), ""
	case schema.DefaultUint:
		return maskScalarBits(literal.UintValue, field.Type.Scalar), ""
	case schema.DefaultFloat:
		return floatDefaultBits(field.Type.Scalar, literal.FloatValue, field.RawIEEE754), ""
	case schema.DefaultEnum:
		if enumDeclaration, ok := definition.EnumByName(field.Type.Name); ok {
			for index := range enumDeclaration.Values {
				if enumDeclaration.Values[index].Name == literal.EnumValue {
					return signedBits(enumDeclaration.Values[index].Value, enumDeclaration.Underlying), ""
				}
			}
		}
		return 0, ""
	case schema.DefaultString:
		return 0, literal.StringValue
	case schema.DefaultNone:
		return 0, ""
	}
	return 0, ""
}

// schemaInlineWireSize computes the wire byte width of an inline array element type.
//
// Takes definition (*schema.Schema) which resolves named enum and struct declarations.
// Takes expression (*schema.TypeExpression) which describes the inline element.
//
// Returns uint32 which gives the wire byte width of one element.
// Returns error which wraps errJSONSchemaTooLarge when the width does not fit 32 bits.
func schemaInlineWireSize(definition *schema.Schema, expression *schema.TypeExpression) (uint32, error) {
	if expression == nil {
		return 0, nil
	}
	switch expression.Kind {
	case schema.TypeScalar:
		return expression.Scalar.Size(), nil
	case schema.TypeArray:
		elementSize, err := schemaInlineWireSize(definition, expression.Element)
		if err != nil {
			return 0, err
		}
		total := uint64(expression.ArrayLength) * uint64(elementSize)
		if total > math.MaxUint32 {
			return 0, fmt.Errorf("%w: inline array %s is %d bytes", errJSONSchemaTooLarge, expression.String(), total)
		}
		return uint32(total), nil
	case schema.TypeNamed:
		if enumDeclaration, ok := definition.EnumByName(expression.Name); ok {
			return enumDeclaration.Underlying.Size(), nil
		}
		if structDeclaration, ok := definition.StructByName(expression.Name); ok {
			return structDeclaration.Size, nil
		}
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
	}
	return 0, nil
}

// jsonScalarKind maps a schema scalar kind to its wire.JSONKind constant.
//
// Takes kind (schema.ScalarKind) which identifies the scalar representation.
//
// Returns wire.JSONKind which selects the matching runtime JSON scalar kind.
func jsonScalarKind(kind schema.ScalarKind) wire.JSONKind {
	switch kind {
	case schema.ScalarBool:
		return wire.JSONKindBool
	case schema.ScalarU8:
		return wire.JSONKindU8
	case schema.ScalarI8:
		return wire.JSONKindI8
	case schema.ScalarU16:
		return wire.JSONKindU16
	case schema.ScalarI16:
		return wire.JSONKindI16
	case schema.ScalarU32:
		return wire.JSONKindU32
	case schema.ScalarI32:
		return wire.JSONKindI32
	case schema.ScalarU64:
		return wire.JSONKindU64
	case schema.ScalarI64:
		return wire.JSONKindI64
	case schema.ScalarF32:
		return wire.JSONKindF32
	case schema.ScalarF64:
		return wire.JSONKindF64
	case schema.ScalarNone:
	}
	return wire.JSONKindUnit
}
