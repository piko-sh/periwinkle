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
	"fmt"
	"slices"
)

// pendingFixedVector describes a fixed-width vector before section IDs are assigned.
type pendingFixedVector struct {
	// elementType points to the vector element type.
	elementType *TypeExpression

	// name identifies the synthetic vector section.
	name string

	// ownerRecord names the containing record.
	ownerRecord string

	// ownerField names the vector field.
	ownerField string

	// ownerRecordIndex selects the containing record.
	ownerRecordIndex int

	// ownerFieldIndex selects the vector field in the record.
	ownerFieldIndex int

	// referenceTargetRecordIndex is the target index or negative for inline elements.
	referenceTargetRecordIndex int

	// stride counts bytes between vector elements.
	stride uint32

	// introducedEpoch identifies the first epoch that can reach the vector.
	introducedEpoch uint32

	// sectionID stores the assigned vector section ID.
	sectionID uint16

	// isReferenceVector marks a vector of record references.
	isReferenceVector bool

	// elementRawIEEE754 preserves floating-point bit patterns in the vector.
	elementRawIEEE754 bool
}

// desugarMaps lowers every map[string]V field into a synthetic @sorted_by(key) record.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns []Diagnostic which lists the layout errors found during resolution.
func desugarMaps(ctx context.Context, definition *Schema) []Diagnostic {
	var diagnostics []Diagnostic
	origins := make(map[string]string)
	for recordIndex := range len(definition.Records) {
		if ctx.Err() != nil || definition.diagnosticsExceeded(diagnostics) {
			return diagnostics
		}
		diagnostics = desugarRecordMaps(definition, recordIndex, origins, diagnostics)
	}
	return diagnostics
}

// desugarRecordMaps lowers the map fields declared by one record.
//
// Takes definition (*Schema) which supplies the schema.
// Takes recordIndex (int) which selects a record declared before lowering began.
// Takes origins (map[string]string) which maps each synthetic record name to the field
// that produced it.
// Takes diagnostics ([]Diagnostic) which collects earlier findings.
//
// Returns []Diagnostic which adds this record's findings.
func desugarRecordMaps(definition *Schema, recordIndex int, origins map[string]string, diagnostics []Diagnostic) []Diagnostic {
	recordName := definition.Records[recordIndex].Name
	for fieldIndex := range len(definition.Records[recordIndex].Fields) {
		field := &definition.Records[recordIndex].Fields[fieldIndex]
		if field.Type.Kind != TypeMap {
			continue
		}
		if diagnostic, ok := desugarOneMapField(definition, recordName, field, origins); !ok {
			diagnostics = append(diagnostics, diagnostic)
			if definition.diagnosticsExceeded(diagnostics) {
				return diagnostics
			}
		}
	}
	return diagnostics
}

// desugarOneMapField validates and lowers a single map[string]V field.
//
// Takes definition (*Schema) which supplies the schema.
// Takes recordName (string) which names the containing record.
// Takes field (*FieldDeclaration) which supplies the field declaration.
// Takes origins (map[string]string) which maps each synthetic record name to the field
// that produced it.
//
// Returns Diagnostic which describes the error or is empty on success.
// Returns bool which is true when validation succeeds.
func desugarOneMapField(definition *Schema, recordName string, field *FieldDeclaration, origins map[string]string) (Diagnostic, bool) {
	if field.Type.Key == nil || field.Type.Key.Kind != TypeString {
		return newErrorDiagnostic(
			CodeInvalidMap,
			field.Position,
			fmt.Sprintf("map field %s.%s must use string keys in v1", recordName, field.Name),
		), false
	}
	if field.Type.Value == nil {
		return newErrorDiagnostic(
			CodeUnknownType,
			field.Position,
			fmt.Sprintf("map field %s.%s is missing value type", recordName, field.Name),
		), false
	}

	mapRecordName := SyntheticMapRecordName(recordName, field.Name)
	if origin, ok := origins[mapRecordName]; ok {
		return newErrorDiagnostic(
			CodeReservedPrefix,
			field.Position,
			fmt.Sprintf("map fields %s and %s.%s both need synthetic record %q; rename one of them", origin, recordName, field.Name, mapRecordName),
		), false
	}
	if hasTypeName(definition, mapRecordName) {
		return newErrorDiagnostic(
			CodeReservedPrefix,
			field.Position,
			fmt.Sprintf("synthetic record %q for map field %s.%s collides with an existing declaration", mapRecordName, recordName, field.Name),
		), false
	}
	origins[mapRecordName] = recordName + "." + field.Name

	synthetic := buildSyntheticMapRecord(mapRecordName, field)
	definition.recordIndex[mapRecordName] = len(definition.Records)
	definition.Records = append(definition.Records, synthetic)
	field.DesugaredRecord = mapRecordName

	return Diagnostic{}, true
}

// buildSyntheticMapRecord constructs the owned @sorted_by(key) record for map[string]V.
//
// Takes mapRecordName (string) which names the synthetic entry record.
// Takes field (*FieldDeclaration) which supplies the field declaration.
//
// Returns RecordDeclaration which describes a table of entries sorted by key.
func buildSyntheticMapRecord(mapRecordName string, field *FieldDeclaration) RecordDeclaration {
	return RecordDeclaration{
		Fields:              buildSyntheticMapFields(field),
		Epochs:              nil,
		DuplicateAttributes: nil,
		Name:                mapRecordName,
		Comment:             "",
		SortedBy:            "key",
		Position:            field.Position,
		SCCIndex:            -1,
		SortedByFieldIndex:  -1,
		GraphAttributeCount: 0,
		KnownStride:         0,
		Epoch0Stride:        0,
		IntroducedEpoch:     field.Since,
		Since:               0,
		SectionID:           0,
		ExplicitID:          0,
		Slot:                0,
		Graph:               GraphOwned,
		IsRoot:              false,
		HasExplicitID:       false,
		Synthetic:           true,
		InCyclicSCC:         false,
		IsSCCAnchor:         false,
		IsSCCIntermediate:   false,
	}
}

// buildSyntheticMapFields constructs the key and value fields for a synthetic map record.
//
// Takes field (*FieldDeclaration) which supplies the field declaration.
//
// Returns []FieldDeclaration which lists the key followed by the map value.
func buildSyntheticMapFields(field *FieldDeclaration) []FieldDeclaration {
	keyType := TypeExpression{
		Element:     nil,
		Key:         nil,
		Value:       nil,
		Qualifier:   "",
		Name:        "",
		Position:    field.Position,
		ArrayLength: 0,
		Kind:        TypeString,
		Scalar:      ScalarNone,
		Optional:    false,
	}
	keyField := FieldDeclaration{
		Name:             "key",
		Comment:          "",
		DesugaredRecord:  "",
		Position:         field.Position,
		Default:          DefaultLiteral{},
		Type:             keyType,
		Layout:           FieldLayout{},
		Since:            0,
		TargetSectionID:  0,
		RenamedFrom:      "",
		FieldID:          0,
		Deprecated:       false,
		Nullable:         false,
		RawIEEE754:       false,
		HasTargetSection: false,
		HasFieldID:       false,
		useSlabReference: false,
	}
	valueField := FieldDeclaration{
		Name:             "value",
		Comment:          "",
		DesugaredRecord:  "",
		Position:         field.Position,
		Default:          DefaultLiteral{},
		Type:             *field.Type.Value,
		Layout:           FieldLayout{},
		Since:            0,
		TargetSectionID:  0,
		RenamedFrom:      "",
		FieldID:          0,
		Deprecated:       false,
		Nullable:         field.Nullable,
		RawIEEE754:       field.RawIEEE754,
		HasTargetSection: false,
		HasFieldID:       false,
		useSlabReference: false,
	}
	return []FieldDeclaration{keyField, valueField}
}

// assignSections assigns deterministic section IDs and sorts the directory.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns []Diagnostic which lists the layout errors found during resolution.
func assignSections(definition *Schema) []Diagnostic {
	vectors, diagnostics := collectFixedVectors(definition)
	if definition.diagnosticsExceeded(diagnostics) {
		return diagnostics
	}
	hiddenSections := 0
	if definition.UsesValue {
		hiddenSections = valueSectionCount
	}
	if len(vectors)+hiddenSections > maximumSections-len(definition.Records) {
		return append(diagnostics, newErrorDiagnostic(CodeLimit, definition.Position, "vector count exceeds available section IDs"))
	}

	usedIDs := make(map[uint16]string, len(definition.Records)+len(vectors)+2)
	if definition.UsesStrings {
		usedIDs[SectionIDStringSlab] = "StringSlab"
	}
	if definition.UsesBlobs {
		usedIDs[SectionIDBlobSlab] = "BlobSlab"
	}

	diagnostics = append(diagnostics, reserveExplicitRecordIDs(definition, usedIDs)...)
	if definition.diagnosticsExceeded(diagnostics) {
		return diagnostics
	}
	diagnostics = append(diagnostics, assignEpochOrderedIDs(definition, vectors, usedIDs)...)
	wireSectionTargets(definition, vectors)
	buildSortedSectionTable(definition, vectors)

	return diagnostics
}

// reserveExplicitRecordIDs validates and reserves all explicit @id(N) attributes.
//
// Takes definition (*Schema) which supplies the schema.
// Takes usedIDs (map[uint16]string) which tracks reserved and allocated section IDs.
//
// Returns []Diagnostic which lists the layout errors found during resolution.
func reserveExplicitRecordIDs(definition *Schema, usedIDs map[uint16]string) []Diagnostic {
	var diagnostics []Diagnostic
	for index := range definition.Records {
		record := &definition.Records[index]
		if !record.HasExplicitID {
			continue
		}
		if definition.diagnosticsExceeded(diagnostics) {
			return diagnostics
		}
		if !isValidExplicitSectionID(record.ExplicitID) {
			diagnostics = append(diagnostics, newErrorDiagnostic(
				CodeInvalidSectionID,
				record.Position,
				fmt.Sprintf("record %q explicit @id(%d) must be in range 2..65534", record.Name, record.ExplicitID),
			))
			continue
		}
		if owner, exists := usedIDs[record.ExplicitID]; exists {
			diagnostics = append(diagnostics, newErrorDiagnostic(
				CodeDuplicateSectionID,
				record.Position,
				fmt.Sprintf("record %q @id(%d) duplicates section ID already used by %q", record.Name, record.ExplicitID, owner),
			))
			continue
		}
		record.SectionID = record.ExplicitID
		usedIDs[record.ExplicitID] = record.Name
	}
	return diagnostics
}

// assignEpochOrderedIDs allocates IDs by introduction epoch. Within an epoch user records
// precede synthetic map records and then vectors.
//
// Takes definition (*Schema) which supplies the schema.
// Takes vectors ([]pendingFixedVector) which lists pending fixed-width sections.
// Takes usedIDs (map[uint16]string) which tracks reserved and allocated section IDs.
//
// Returns []Diagnostic which lists the layout errors found during resolution.
func assignEpochOrderedIDs(definition *Schema, vectors []pendingFixedVector, usedIDs map[uint16]string) []Diagnostic {
	type sectionRequest struct {
		target *uint16
		name   string
		epoch  uint32
	}
	requests := make([]sectionRequest, 0, len(definition.Records)+len(vectors))
	for index := range definition.Records {
		record := &definition.Records[index]
		if !record.HasExplicitID {
			requests = append(requests, sectionRequest{name: record.Name, target: &record.SectionID, epoch: record.IntroducedEpoch})
		}
	}
	for index := range vectors {
		vector := &vectors[index]
		requests = append(requests, sectionRequest{name: vector.name, target: &vector.sectionID, epoch: vector.introducedEpoch})
	}
	if definition.UsesValue {
		requests = append(requests,
			sectionRequest{name: syntheticValueNodeSectionName, target: &definition.ValueNodeSectionID, epoch: definition.ValueIntroducedEpoch},
			sectionRequest{name: syntheticValueMapSectionName, target: &definition.ValueMapSectionID, epoch: definition.ValueIntroducedEpoch},
		)
	}
	slices.SortStableFunc(requests, func(left, right sectionRequest) int { return cmp.Compare(left.epoch, right.epoch) })
	nextID := SectionIDFirstSchema
	for _, request := range requests {
		assigned, ok := nextFreeSectionID(usedIDs, &nextID)
		if !ok {
			return []Diagnostic{newErrorDiagnostic(CodeInvalidSectionID, definition.Position, "section ID space exhausted")}
		}
		*request.target = assigned
		usedIDs[assigned] = request.name
	}
	return nil
}

// nextFreeSectionID returns the lowest unused SectionID in 2..65534.
//
// Takes usedIDs (map[uint16]string) which tracks reserved and allocated section IDs.
// Takes cursor (*uint16) which advances past the last ID examined.
//
// Returns uint16 which identifies the free slot or is zero on exhaustion.
// Returns bool which reports whether an ID was available.
func nextFreeSectionID(usedIDs map[uint16]string, cursor *uint16) (uint16, bool) {
	for {
		candidate, next, ok := nextCandidateSectionID(*cursor)
		if !ok {
			return 0, false
		}
		*cursor = next
		if _, exists := usedIDs[candidate]; !exists {
			return candidate, true
		}
	}
}

// isValidExplicitSectionID reports whether an explicit @id(N) lies in the schema section
// range 2..65534.
//
// Takes id (uint16) which is the requested section identifier.
//
// Returns bool which is true when id is in 2..65534.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures result == (id >= SectionIDFirstSchema && id < SectionIDReservedMax) claim=P-SCHEMA-LAYOUT
//rocq:proof rocq/proofs/schema/isValidExplicitSectionID.v#isValidExplicitSectionID_contract
func isValidExplicitSectionID(id uint16) bool {
	return id >= SectionIDFirstSchema && id < SectionIDReservedMax
}

// nextCandidateSectionID advances a section-ID cursor without reaching the reserved
// sentinel SectionIDReservedMax.
//
// Takes cursor (uint16) which is the next section ID to test.
//
// Returns candidate (uint16) which is the candidate ID or zero when exhausted.
// Returns next (uint16) which is the advanced cursor.
// Returns ok (bool) which reports whether a candidate ID was available.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures cursor >= SectionIDReservedMax ==> !result.2 && result.0 == 0 && result.1 == cursor claim=P-SCHEMA-LAYOUT
//rocq:ensures cursor < SectionIDReservedMax ==> result.2 && result.0 == cursor && result.1 == cursor + 1 && result.0 < SectionIDReservedMax claim=P-SCHEMA-LAYOUT
//rocq:proof rocq/proofs/schema/nextCandidateSectionID.v#nextCandidateSectionID_contract
func nextCandidateSectionID(cursor uint16) (candidate, next uint16, ok bool) {
	if cursor >= SectionIDReservedMax {
		return 0, cursor, false
	}
	return cursor, cursor + 1, true
}

// wireSectionTargets populates TargetSectionID across record fields, unions, and root.
//
// Takes definition (*Schema) which supplies the schema.
// Takes vectors ([]pendingFixedVector) which lists pending fixed-width sections.
func wireSectionTargets(definition *Schema, vectors []pendingFixedVector) {
	for index := range vectors {
		vector := &vectors[index]
		field := &definition.Records[vector.ownerRecordIndex].Fields[vector.ownerFieldIndex]
		field.TargetSectionID = vector.sectionID
		field.HasTargetSection = true
	}

	for recordIndex := range definition.Records {
		for fieldIndex := range definition.Records[recordIndex].Fields {
			wireOneFieldTarget(definition, &definition.Records[recordIndex].Fields[fieldIndex])
		}
	}

	wireUnionTargets(definition)

	if definition.RootRecordIndex >= 0 && definition.RootRecordIndex < len(definition.Records) {
		definition.RootSectionID = definition.Records[definition.RootRecordIndex].SectionID
	}
}

// wireUnionTargets sets TargetSectionID on every record-bearing union variant.
//
// Takes definition (*Schema) which supplies the schema.
func wireUnionTargets(definition *Schema) {
	for unionIndex := range definition.Unions {
		for variantIndex := range definition.Unions[unionIndex].Variants {
			variant := &definition.Unions[unionIndex].Variants[variantIndex]
			if variant.PayloadKind != UnionPayloadRecord || variant.Payload == nil {
				continue
			}
			if target, ok := definition.RecordByName(variant.Payload.Name); ok {
				variant.TargetSectionID = target.SectionID
			}
		}
	}
}

// wireOneFieldTarget resolves direct record, map and record slice references.
//
// Takes definition (*Schema) which supplies the schema.
// Takes field (*FieldDeclaration) which supplies the field declaration.
func wireOneFieldTarget(definition *Schema, field *FieldDeclaration) {
	if field.HasTargetSection {
		return
	}
	switch field.Type.Kind {
	case TypeNamed:
		if target, ok := definition.RecordByName(field.Type.Name); ok {
			field.TargetSectionID = target.SectionID
			field.HasTargetSection = true
		}
	case TypeMap:
		if target, ok := definition.RecordByName(field.DesugaredRecord); ok {
			field.TargetSectionID = target.SectionID
			field.HasTargetSection = true
		}
	case TypeSlice:
		if field.Type.Element != nil && field.Type.Element.Kind == TypeNamed {
			if target, ok := definition.RecordByName(field.Type.Element.Name); ok {
				field.TargetSectionID = target.SectionID
				field.HasTargetSection = true
			}
		}
	case TypeScalar, TypeString, TypeBytes, TypeArray, TypeValue:
	}
}

// buildSortedSectionTable assembles Schema.Sections sorted by ascending SectionID.
//
// Takes definition (*Schema) which supplies the schema.
// Takes vectors ([]pendingFixedVector) which lists pending fixed-width sections.
func buildSortedSectionTable(definition *Schema, vectors []pendingFixedVector) {
	total := len(definition.Records) + len(vectors)
	if definition.UsesStrings {
		total++
	}
	if definition.UsesBlobs {
		total++
	}
	if definition.UsesValue {
		total += 2
	}

	sections := make([]ResolvedSection, 0, total)
	if definition.UsesStrings {
		sections = append(sections, makeSlabSection("StringSlab", SectionIDStringSlab, SectionKindStringSlab, definition.Epoch0UsesStrings))
	}
	if definition.UsesBlobs {
		sections = append(sections, makeSlabSection("BlobSlab", SectionIDBlobSlab, SectionKindBlobSlab, definition.Epoch0UsesBlobs))
	}

	sections = appendRecordSections(definition, sections)
	sections = appendVectorSections(definition, vectors, sections)
	if definition.UsesValue {
		sections = appendValueSections(definition, sections)
	}

	slices.SortFunc(sections, func(left, right ResolvedSection) int {
		return cmp.Compare(left.SectionID, right.SectionID)
	})

	definition.sectionByID = make(map[uint16]int, len(sections))
	assignSectionSlots(definition, sections)
	definition.Sections = sections
}

// assignSectionSlots records each section's directory slot and cross-references records
// and synthetic dynamic value sections.
//
// Takes definition (*Schema) which receives the slot assignments.
// Takes sections ([]ResolvedSection) which holds the sorted section table.
func assignSectionSlots(definition *Schema, sections []ResolvedSection) {
	for slot := range sections {
		sections[slot].Slot = uint16(slot)
		sectionID := sections[slot].SectionID
		definition.sectionByID[sectionID] = slot
		if sections[slot].Kind == SectionKindRecordTable && sections[slot].RecordIndex >= 0 {
			definition.Records[sections[slot].RecordIndex].Slot = uint16(slot)
		}
		if !definition.UsesValue {
			continue
		}
		switch sectionID {
		case definition.ValueNodeSectionID:
			definition.ValueNodeSlot = uint16(slot)
		case definition.ValueMapSectionID:
			definition.ValueMapSlot = uint16(slot)
		}
	}
}

// appendValueSections appends the synthetic _Value and _ValueMapEntry record tables.
//
// Takes definition (*Schema) which supplies the assigned dynamic value section IDs.
// Takes sections ([]ResolvedSection) which receives the appended sections.
//
// Returns []ResolvedSection which includes the two synthetic dynamic value tables.
func appendValueSections(definition *Schema, sections []ResolvedSection) []ResolvedSection {
	nodeSection := ResolvedSection{
		ElementType:              nil,
		Name:                     syntheticValueNodeSectionName,
		OwnerRecord:              "",
		OwnerField:               "",
		RecordIndex:              -1,
		Stride:                   ValueNodeStride,
		IntroducedEpoch:          definition.ValueIntroducedEpoch,
		SectionID:                definition.ValueNodeSectionID,
		Slot:                     0,
		ReferenceTargetSectionID: 0,
		Kind:                     SectionKindRecordTable,
		IsReferenceVector:        false,
		ElementRawIEEE754:        false,
	}
	mapSection := ResolvedSection{
		ElementType:              nil,
		Name:                     syntheticValueMapSectionName,
		OwnerRecord:              "",
		OwnerField:               "",
		RecordIndex:              -1,
		Stride:                   ValueMapEntryStride,
		IntroducedEpoch:          definition.ValueIntroducedEpoch,
		SectionID:                definition.ValueMapSectionID,
		Slot:                     0,
		ReferenceTargetSectionID: 0,
		Kind:                     SectionKindRecordTable,
		IsReferenceVector:        false,
		ElementRawIEEE754:        false,
	}
	return append(sections, nodeSection, mapSection)
}

// makeSlabSection constructs a ResolvedSection for StringSlab or BlobSlab.
//
// Takes name (string) which identifies the slab.
// Takes sectionID (uint16) which identifies the wire section.
// Takes kind (uint8) which identifies the section encoding.
// Takes usedInEpoch0 (bool) which reports whether the slab is needed in epoch zero.
//
// Returns ResolvedSection which describes the slab and its introduction epoch.
func makeSlabSection(name string, sectionID uint16, kind uint8, usedInEpoch0 bool) ResolvedSection {
	return ResolvedSection{
		ElementType:              nil,
		Name:                     name,
		OwnerRecord:              "",
		OwnerField:               "",
		RecordIndex:              -1,
		Stride:                   0,
		IntroducedEpoch:          slabIntroducedEpoch(usedInEpoch0),
		SectionID:                sectionID,
		Slot:                     0,
		ReferenceTargetSectionID: 0,
		Kind:                     kind,
		IsReferenceVector:        false,
		ElementRawIEEE754:        false,
	}
}

// appendRecordSections appends a ResolvedSection for every record in definition.
//
// Takes definition (*Schema) which supplies the schema.
// Takes sections ([]ResolvedSection) which holds the sections collected so far.
//
// Returns []ResolvedSection which contains the original sections followed by record
// tables.
func appendRecordSections(definition *Schema, sections []ResolvedSection) []ResolvedSection {
	for index := range definition.Records {
		record := &definition.Records[index]
		sections = append(sections, ResolvedSection{
			ElementType:              nil,
			Name:                     record.Name,
			OwnerRecord:              "",
			OwnerField:               "",
			RecordIndex:              index,
			Stride:                   record.KnownStride,
			IntroducedEpoch:          record.IntroducedEpoch,
			SectionID:                record.SectionID,
			Slot:                     0,
			ReferenceTargetSectionID: 0,
			Kind:                     SectionKindRecordTable,
			IsReferenceVector:        false,
			ElementRawIEEE754:        false,
		})
	}
	return sections
}

// appendVectorSections appends one section per pending vector.
//
// Takes definition (*Schema) which supplies the schema.
// Takes vectors ([]pendingFixedVector) which lists pending fixed-width sections.
// Takes sections ([]ResolvedSection) which holds the sections collected so far.
//
// Returns []ResolvedSection which contains the original sections followed by vector
// entries.
func appendVectorSections(definition *Schema, vectors []pendingFixedVector, sections []ResolvedSection) []ResolvedSection {
	for index := range vectors {
		vector := &vectors[index]
		var referenceTargetID uint16
		if vector.isReferenceVector && vector.referenceTargetRecordIndex >= 0 {
			referenceTargetID = definition.Records[vector.referenceTargetRecordIndex].SectionID
		}
		sections = append(sections, ResolvedSection{
			ElementType:              vector.elementType,
			Name:                     vector.name,
			OwnerRecord:              vector.ownerRecord,
			OwnerField:               vector.ownerField,
			RecordIndex:              -1,
			Stride:                   vector.stride,
			IntroducedEpoch:          vector.introducedEpoch,
			SectionID:                vector.sectionID,
			Slot:                     0,
			ReferenceTargetSectionID: referenceTargetID,
			Kind:                     SectionKindFixedVector,
			IsReferenceVector:        vector.isReferenceVector,
			ElementRawIEEE754:        vector.elementRawIEEE754,
		})
	}
	return sections
}

// collectFixedVectors finds slice fields that need separate vector sections.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns []pendingFixedVector which lists fields requiring separate vector sections.
// Returns []Diagnostic which reports invalid or unresolved element types.
func collectFixedVectors(definition *Schema) ([]pendingFixedVector, []Diagnostic) {
	var vectors []pendingFixedVector
	var diagnostics []Diagnostic

	for recordIndex := range definition.Records {
		record := &definition.Records[recordIndex]
		for fieldIndex := range record.Fields {
			field := &record.Fields[fieldIndex]
			if field.Type.Kind != TypeSlice {
				continue
			}
			vector, needed, diagnostic := classifySliceField(definition, recordIndex, fieldIndex)
			switch {
			case diagnostic.Code != "":
				diagnostics = append(diagnostics, diagnostic)
				if definition.diagnosticsExceeded(diagnostics) {
					return nil, diagnostics
				}
			case needed:
				vectors = append(vectors, vector)
			}
		}
	}
	return vectors, diagnostics
}

// classifySliceField checks whether a slice needs its own vector section.
//
// Takes definition (*Schema) which supplies the schema.
// Takes recordIndex (int) which selects the record in the schema.
// Takes fieldIndex (int) which selects the field in declaration order.
//
// Returns pendingFixedVector which describes the vector when one is needed.
// Returns bool which reports whether a separate vector must be allocated.
// Returns Diagnostic which reports an unsupported element type or is empty.
func classifySliceField(definition *Schema, recordIndex, fieldIndex int) (pendingFixedVector, bool, Diagnostic) {
	record := &definition.Records[recordIndex]
	field := &record.Fields[fieldIndex]
	element := field.Type.Element
	if element == nil {
		return pendingFixedVector{}, false, newErrorDiagnostic(CodeUnknownType, field.Position, "slice is missing element type")
	}

	effectiveEpoch := max(record.IntroducedEpoch, field.Since)
	base := pendingFixedVector{
		elementType:                element,
		name:                       SyntheticVectorSectionPrefix + record.Name + "_" + field.Name,
		ownerRecord:                record.Name,
		ownerField:                 field.Name,
		ownerRecordIndex:           recordIndex,
		ownerFieldIndex:            fieldIndex,
		referenceTargetRecordIndex: -1,
		stride:                     0,
		introducedEpoch:            effectiveEpoch,
		sectionID:                  0,
		isReferenceVector:          false,
		elementRawIEEE754:          field.RawIEEE754,
	}

	switch element.Kind {
	case TypeScalar:
		base.stride = element.Scalar.Size()
		return base, true, Diagnostic{}
	case TypeString, TypeBytes, TypeValue:
		base.stride = ReferenceSize
		return base, true, Diagnostic{}
	case TypeArray:
		size, _, diagnostics := resolveInlineTypeMetrics(definition, element, nil, 0)
		if len(diagnostics) > 0 {
			return pendingFixedVector{}, false, diagnostics[0]
		}
		base.stride = size
		return base, true, Diagnostic{}
	case TypeNamed:
		return classifyNamedSliceElement(definition, element, field.Position, base)
	case TypeSlice, TypeMap:
		return pendingFixedVector{}, false, newErrorDiagnostic(
			CodeInvalidSlice,
			field.Position,
			fmt.Sprintf("nested slice or map slice %s is not supported in v1", QuotedPreview(field.Type.String())),
		)
	default:
		return pendingFixedVector{}, false, newErrorDiagnostic(CodeUnknownType, field.Position, "unsupported slice element type")
	}
}

// classifyNamedSliceElement checks whether a slice requires a separate vector.
//
// Takes definition (*Schema) which supplies the schema.
// Takes element (*TypeExpression) which describes the collection element.
// Takes position (Position) which locates the source of the finding.
// Takes base (pendingFixedVector) which supplies the pending vector metadata.
//
// Returns pendingFixedVector which describes the vector when one is needed.
// Returns bool which reports whether a separate vector must be allocated.
// Returns Diagnostic which reports an unsupported element type or is empty.
func classifyNamedSliceElement(
	definition *Schema,
	element *TypeExpression,
	position Position,
	base pendingFixedVector,
) (pendingFixedVector, bool, Diagnostic) {
	if enumDeclaration, ok := definition.EnumByName(element.Name); ok {
		base.stride = enumDeclaration.Underlying.Size()
		return base, true, Diagnostic{}
	}
	if structDeclaration, ok := definition.StructByName(element.Name); ok {
		base.stride = structDeclaration.Size
		return base, true, Diagnostic{}
	}
	if _, ok := definition.UnionByName(element.Name); ok {
		base.stride = UnionSize
		return base, true, Diagnostic{}
	}
	if targetIndex, ok := definition.recordIndex[element.Name]; ok {
		target := &definition.Records[targetIndex]
		if target.Graph == GraphDAG || target.Graph == GraphShared {
			base.stride = ReferenceSize
			base.isReferenceVector = true
			base.referenceTargetRecordIndex = targetIndex
			return base, true, Diagnostic{}
		}
		return pendingFixedVector{}, false, Diagnostic{}
	}
	return pendingFixedVector{}, false, newErrorDiagnostic(
		CodeUnknownType,
		position,
		fmt.Sprintf("unknown slice element type %q", element.Name),
	)
}

// computeSlabUsage tracks string and blob references across epochs.
//
// Takes definition (*Schema) which supplies the schema.
func computeSlabUsage(definition *Schema) {
	for recordIndex := range definition.Records {
		record := &definition.Records[recordIndex]
		for fieldIndex := range record.Fields {
			recordFieldSlabUsage(definition, record, &record.Fields[fieldIndex])
		}
	}
}

// recordFieldSlabUsage updates schema string and blob slab flags for one record field.
//
// Takes definition (*Schema) which supplies the schema.
// Takes record (*RecordDeclaration) which supplies the record declaration.
// Takes field (*FieldDeclaration) which supplies the field declaration.
func recordFieldSlabUsage(definition *Schema, record *RecordDeclaration, field *FieldDeclaration) {
	effectiveEpoch := max(record.IntroducedEpoch, field.Since)
	usesString, usesBlob, usesValue := fieldSlabUsage(definition, &field.Type)
	if usesValue {
		if !definition.UsesValue || effectiveEpoch < definition.ValueIntroducedEpoch {
			definition.ValueIntroducedEpoch = effectiveEpoch
		}
		definition.UsesValue = true
		usesString = true
		usesBlob = true
	}
	if usesString {
		definition.UsesStrings = true
		if effectiveEpoch == 0 {
			definition.Epoch0UsesStrings = true
		}
	}
	if usesBlob {
		definition.UsesBlobs = true
		if effectiveEpoch == 0 {
			definition.Epoch0UsesBlobs = true
		}
	}
}

// fieldSlabUsage checks whether a field or its union cases reference a slab or value
// type.
//
// Takes definition (*Schema) which supplies the schema.
// Takes expression (*TypeExpression) which describes the type expression.
//
// Returns bool which reports whether a string slab is needed.
// Returns bool which reports whether a blob slab is needed.
// Returns bool which reports whether dynamic value sections are needed.
func fieldSlabUsage(definition *Schema, expression *TypeExpression) (usesStrings, usesBlobs, usesValue bool) {
	switch expression.Kind {
	case TypeString:
		return true, false, false
	case TypeBytes:
		return false, true, false
	case TypeValue:
		return true, true, true
	case TypeSlice:
		if expression.Element == nil {
			return false, false, false
		}
		return fieldSlabUsage(definition, expression.Element)
	case TypeNamed:
		unionDeclaration, ok := definition.UnionByName(expression.Name)
		if !ok {
			return false, false, false
		}
		return unionSlabUsage(unionDeclaration)
	default:
		return false, false, false
	}
}

// unionSlabUsage reports whether any variant of unionDeclaration uses strings, blobs or
// dynamic values.
//
// Takes unionDeclaration (*UnionDeclaration) which supplies the union declaration.
//
// Returns bool which reports whether a string slab is needed.
// Returns bool which reports whether a blob slab is needed.
// Returns bool which reports whether dynamic value sections are needed.
func unionSlabUsage(unionDeclaration *UnionDeclaration) (usesStrings, usesBlobs, usesValue bool) {
	for index := range unionDeclaration.Variants {
		switch unionDeclaration.Variants[index].PayloadKind {
		case UnionPayloadString:
			usesStrings = true
		case UnionPayloadBytes:
			usesBlobs = true
		case UnionPayloadValue:
			usesStrings = true
			usesBlobs = true
			usesValue = true
		case UnionPayloadUnit, UnionPayloadScalar, UnionPayloadEnum, UnionPayloadRecord:
		}
	}
	return usesStrings, usesBlobs, usesValue
}
