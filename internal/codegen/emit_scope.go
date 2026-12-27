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
	"slices"

	"piko.sh/periwinkle/wire"

	"piko.sh/periwinkle/internal/schema"
)

// rootReach lists the declarations reachable from the selected root in schema order.
//
// The emitter reuses the lookup tables across roots to avoid rescanning the whole schema.
type rootReach struct {
	// structIndexByName maps struct names to their index in the schema structs.
	structIndexByName map[string]int

	// unionIndexByName maps union names to their index in the schema unions.
	unionIndexByName map[string]int

	// all holds the identity list 0, 1, 2, ... that the full-scope lists share.
	all []int

	// sectionsByRecord lists, by record index, the record table and the fixed vectors that
	// the record owns.
	sectionsByRecord [][]int

	// commonSections lists the sections that frames of every root can carry.
	commonSections []int

	// verifyPositions lists, by section index, the positions of the section in
	// TopologicalVerifyOrder.
	verifyPositions [][]int

	// recordPositions lists, by record index, the positions of the record in
	// TopologicalRecordOrder.
	recordPositions [][]int

	// componentsByAnchor lists, by record index, the cyclic components the record anchors.
	componentsByAnchor [][]int

	// cyclicComponents lists the index of every cyclic component.
	cyclicComponents []int

	// structMarks records the last root's scope stamp for each struct it reaches.
	structMarks []uint32

	// unionMarks holds, by union index, the scope stamp of the last root reaching it.
	unionMarks []uint32

	// records lists the reached record indices in ascending order.
	records []int

	// structs lists the reached struct indices in ascending order.
	structs []int

	// unions lists the reached union indices in ascending order.
	unions []int

	// sections lists the reached section indices in ascending order.
	sections []int

	// verifyOrder lists the reached entries of TopologicalVerifyOrder in order.
	verifyOrder []uint16

	// recordOrder lists the reached entries of TopologicalRecordOrder in order.
	recordOrder []int

	// components lists the reached cyclic components in ascending order.
	components []int

	// positions holds scratch positions while an ordered list is rebuilt.
	positions []int

	// stringSectionIndex locates the schema's StringSlab section, or -1 if absent.
	stringSectionIndex int

	// blobSectionIndex locates the schema's BlobSlab section, or -1 if absent.
	blobSectionIndex int

	// valueNodeSectionIndex locates the schema's _Value section, or -1 if absent.
	valueNodeSectionIndex int

	// valueMapSectionIndex locates the schema's _ValueMapEntry section, or -1 if absent.
	valueMapSectionIndex int

	// generation gives each root selection a distinct stamp while earlier marks remain.
	generation uint32

	// hasStrings reports whether the selected root reaches any string type.
	hasStrings bool

	// hasBlobs reports whether the selected root reaches any bytes type.
	hasBlobs bool

	// hasValues reports whether the selected root reaches any dynamic value type.
	hasValues bool
}

// clearMarks forgets every struct and union mark.
func (r *rootReach) clearMarks() {
	clear(r.structMarks)
	clear(r.unionMarks)
}

// reachTables returns the scope lookup tables, building them on first use.
//
// Returns *rootReach which holds the tables and the lists of the selected root.
func (e *emitter) reachTables() *rootReach {
	if e.reach != nil {
		return e.reach
	}
	definition := e.schema
	reach := &rootReach{
		structIndexByName:     make(map[string]int, len(definition.Structs)),
		unionIndexByName:      make(map[string]int, len(definition.Unions)),
		all:                   make([]int, max(len(definition.Records), len(definition.Structs), len(definition.Unions), len(definition.Sections), len(definition.SCCs))),
		sectionsByRecord:      make([][]int, len(definition.Records)),
		verifyPositions:       make([][]int, len(definition.Sections)),
		recordPositions:       make([][]int, len(definition.Records)),
		componentsByAnchor:    make([][]int, len(definition.Records)),
		structMarks:           make([]uint32, len(definition.Structs)),
		unionMarks:            make([]uint32, len(definition.Unions)),
		commonSections:        nil,
		stringSectionIndex:    -1,
		blobSectionIndex:      -1,
		valueNodeSectionIndex: -1,
		valueMapSectionIndex:  -1,
		hasStrings:            false,
		hasBlobs:              false,
		hasValues:             false,
		cyclicComponents:      nil,
		records:               nil,
		structs:               nil,
		unions:                nil,
		sections:              nil,
		verifyOrder:           nil,
		recordOrder:           nil,
		components:            nil,
		positions:             nil,
		generation:            0,
	}
	for index := range reach.all {
		reach.all[index] = index
	}
	for index := range definition.Structs {
		reach.structIndexByName[definition.Structs[index].Name] = index
	}
	for index := range definition.Unions {
		reach.unionIndexByName[definition.Unions[index].Name] = index
	}
	e.indexReachSections(reach)
	for position, recordIndex := range definition.TopologicalRecordOrder {
		if recordIndex >= 0 && recordIndex < len(definition.Records) {
			reach.recordPositions[recordIndex] = append(reach.recordPositions[recordIndex], position)
		}
	}
	for index := range definition.SCCs {
		component := &definition.SCCs[index]
		if !component.IsCyclic {
			continue
		}
		reach.cyclicComponents = append(reach.cyclicComponents, index)
		if component.AnchorRecord >= 0 && component.AnchorRecord < len(definition.Records) {
			reach.componentsByAnchor[component.AnchorRecord] = append(reach.componentsByAnchor[component.AnchorRecord], index)
		}
	}
	e.reach = reach
	return reach
}

// indexUnownedSection records the index of a section that no record owns.
//
// Takes reach (*rootReach) which receives the index.
// Takes section (*schema.ResolvedSection) which describes the section.
// Takes index (int) which locates the section in the schema.
func (e *emitter) indexUnownedSection(reach *rootReach, section *schema.ResolvedSection, index int) {
	definition := e.schema
	switch {
	case section.Kind == wire.SectionKindStringSlab:
		reach.stringSectionIndex = index
	case section.Kind == wire.SectionKindBlobSlab:
		reach.blobSectionIndex = index
	case definition.UsesValue && section.SectionID == definition.ValueNodeSectionID:
		reach.valueNodeSectionIndex = index
	case definition.UsesValue && section.SectionID == definition.ValueMapSectionID:
		reach.valueMapSectionIndex = index
	default:
		reach.commonSections = append(reach.commonSections, index)
	}
}

// indexReachSections records section owners, slab indices and positions in
// TopologicalVerifyOrder.
//
// A root includes a slab only when a reachable field uses that slab.
//
// Takes reach (*rootReach) which receives the tables.
func (e *emitter) indexReachSections(reach *rootReach) {
	definition := e.schema
	sectionIndexByID := make(map[uint16]int, len(definition.Sections))
	for index := range definition.Sections {
		section := &definition.Sections[index]
		sectionIndexByID[section.SectionID] = index
		owner, owned := e.sectionOwner(section)
		if !owned {
			e.indexUnownedSection(reach, section, index)
			continue
		}
		if owner >= 0 && owner < len(definition.Records) {
			reach.sectionsByRecord[owner] = append(reach.sectionsByRecord[owner], index)
		}
	}
	for position, sectionID := range definition.TopologicalVerifyOrder {
		if index, ok := sectionIndexByID[sectionID]; ok {
			reach.verifyPositions[index] = append(reach.verifyPositions[index], position)
		}
	}
}

// sectionOwner finds the record that owns a record table or fixed vector.
//
// Takes section (*schema.ResolvedSection) which describes the wire section.
//
// Returns int which gives the owner's record index or -1 if unknown.
// Returns bool which reports whether the section kind has a record owner.
func (e *emitter) sectionOwner(section *schema.ResolvedSection) (int, bool) {
	switch section.Kind {
	case wire.SectionKindRecordTable:
		if section.RecordIndex < 0 {
			return -1, false
		}
		return section.RecordIndex, true
	case wire.SectionKindFixedVector:
		if record, ok := e.isRecord(section.OwnerRecord); ok {
			if recordIndex, found := e.recordIndex(record); found {
				return recordIndex, true
			}
		}
		return -1, true
	default:
		return -1, false
	}
}

// appendOptionalSection appends a section index when the selected root uses the section.
//
// Takes sections ([]int) which lists the section indices so far.
// Takes include (bool) which reports whether the root uses the section.
// Takes index (int) which locates the section, or is negative when it is absent.
//
// Returns []int which lists the section indices including any new one.
func appendOptionalSection(sections []int, include bool, index int) []int {
	if include && index >= 0 {
		return append(sections, index)
	}
	return sections
}

// collectReach rebuilds the lists of the selected root from the records in scopeQueue.
func (e *emitter) collectReach() {
	reach := e.reachTables()
	definition := e.schema
	reach.records = append(reach.records[:0], e.scopeQueue...)
	slices.Sort(reach.records)

	reach.structs = reach.structs[:0]
	reach.unions = reach.unions[:0]
	reach.hasStrings = false
	reach.hasBlobs = false
	reach.hasValues = false
	for _, recordIndex := range reach.records {
		record := &definition.Records[recordIndex]
		for fieldIndex := range record.Fields {
			e.markReachedType(reach, &record.Fields[fieldIndex].Type)
		}
	}
	slices.Sort(reach.structs)
	slices.Sort(reach.unions)

	reach.sections = append(reach.sections[:0], reach.commonSections...)
	reach.sections = appendOptionalSection(reach.sections, reach.hasStrings, reach.stringSectionIndex)
	reach.sections = appendOptionalSection(reach.sections, reach.hasBlobs, reach.blobSectionIndex)
	reach.sections = appendOptionalSection(reach.sections, reach.hasValues, reach.valueNodeSectionIndex)
	reach.sections = appendOptionalSection(reach.sections, reach.hasValues, reach.valueMapSectionIndex)
	reach.components = reach.components[:0]
	for _, recordIndex := range reach.records {
		reach.sections = append(reach.sections, reach.sectionsByRecord[recordIndex]...)
		reach.components = append(reach.components, reach.componentsByAnchor[recordIndex]...)
	}
	slices.Sort(reach.sections)
	slices.Sort(reach.components)

	reach.positions = reach.positions[:0]
	for _, sectionIndex := range reach.sections {
		reach.positions = append(reach.positions, reach.verifyPositions[sectionIndex]...)
	}
	slices.Sort(reach.positions)
	reach.verifyOrder = reach.verifyOrder[:0]
	for _, position := range reach.positions {
		reach.verifyOrder = append(reach.verifyOrder, definition.TopologicalVerifyOrder[position])
	}

	reach.positions = reach.positions[:0]
	for _, recordIndex := range reach.records {
		reach.positions = append(reach.positions, reach.recordPositions[recordIndex]...)
	}
	slices.Sort(reach.positions)
	reach.recordOrder = reach.recordOrder[:0]
	for _, position := range reach.positions {
		reach.recordOrder = append(reach.recordOrder, definition.TopologicalRecordOrder[position])
	}
}

// markReachedType adds the structs and unions reachable through a field's type to the
// selected root's lists.
//
// Takes reach (*rootReach) which holds the marks and lists.
// Takes expression (*schema.TypeExpression) which describes the type to visit.
func (e *emitter) markReachedType(reach *rootReach, expression *schema.TypeExpression) {
	if expression == nil {
		return
	}
	switch expression.Kind {
	case schema.TypeArray, schema.TypeSlice:
		e.markReachedType(reach, expression.Element)
	case schema.TypeMap:
		e.markReachedType(reach, expression.Key)
		e.markReachedType(reach, expression.Value)
	case schema.TypeNamed:
		if index, ok := reach.structIndexByName[expression.Name]; ok {
			e.markReachedStruct(reach, index)
		} else if index, ok := reach.unionIndexByName[expression.Name]; ok {
			e.markReachedUnion(reach, index)
		}
	case schema.TypeString:
		reach.hasStrings = true
	case schema.TypeBytes:
		reach.hasBlobs = true
	case schema.TypeValue:
		reach.hasStrings = true
		reach.hasBlobs = true
		reach.hasValues = true
	case schema.TypeScalar:
	}
}

// markReachedStruct adds one struct, and the types its fields name, to the selected
// root's lists.
//
// Takes reach (*rootReach) which holds the marks and lists.
// Takes index (int) which is the struct's index in the schema structs.
func (e *emitter) markReachedStruct(reach *rootReach, index int) {
	if reach.structMarks[index] == e.scopeStamp {
		return
	}
	reach.structMarks[index] = e.scopeStamp
	reach.structs = append(reach.structs, index)
	declaration := &e.schema.Structs[index]
	for fieldIndex := range declaration.Fields {
		e.markReachedType(reach, &declaration.Fields[fieldIndex].Type)
	}
}

// markReachedUnion adds one union, and the types its payloads name, to the selected
// root's lists.
//
// Takes reach (*rootReach) which holds the marks and lists.
// Takes index (int) which is the union's index in the schema unions.
func (e *emitter) markReachedUnion(reach *rootReach, index int) {
	if reach.unionMarks[index] == e.scopeStamp {
		return
	}
	reach.unionMarks[index] = e.scopeStamp
	reach.unions = append(reach.unions, index)
	declaration := &e.schema.Unions[index]
	for variantIndex := range declaration.Variants {
		e.markReachedType(reach, declaration.Variants[variantIndex].Payload)
	}
}

// scopedRecords lists the indices of the records the selected root reaches.
//
// Returns []int which holds every record index, in order, when no root is selected.
func (e *emitter) scopedRecords() []int {
	if e.scopeStamp == 0 {
		return e.reachTables().all[:len(e.schema.Records)]
	}
	return e.reach.records
}

// scopedStructs lists the indices of the structs the selected root reaches.
//
// Returns []int which holds every struct index, in order, when no root is selected.
func (e *emitter) scopedStructs() []int {
	if e.scopeStamp == 0 {
		return e.reachTables().all[:len(e.schema.Structs)]
	}
	return e.reach.structs
}

// scopedUnions lists the indices of the unions the selected root reaches.
//
// Returns []int which holds every union index, in order, when no root is selected.
func (e *emitter) scopedUnions() []int {
	if e.scopeStamp == 0 {
		return e.reachTables().all[:len(e.schema.Unions)]
	}
	return e.reach.unions
}

// scopedSections lists the indices of the sections frames of the selected root can carry,
// matching sectionInScope.
//
// Returns []int which holds every section index, in order, when no root is selected.
func (e *emitter) scopedSections() []int {
	if e.scopeStamp == 0 {
		return e.reachTables().all[:len(e.schema.Sections)]
	}
	return e.reach.sections
}

// scopedVerifyOrder lists the section IDs of TopologicalVerifyOrder that frames of the
// selected root can carry.
//
// Returns []uint16 which is the whole order when no root is selected.
func (e *emitter) scopedVerifyOrder() []uint16 {
	if e.scopeStamp == 0 {
		return e.schema.TopologicalVerifyOrder
	}
	return e.reach.verifyOrder
}

// scopedRecordOrder lists the record indices of TopologicalRecordOrder that the selected
// root reaches.
//
// Returns []int which is the whole order when no root is selected.
func (e *emitter) scopedRecordOrder() []int {
	if e.scopeStamp == 0 {
		return e.schema.TopologicalRecordOrder
	}
	return e.reach.recordOrder
}

// scopedCyclicComponents lists the cyclic components whose anchor the selected root
// reaches.
//
// Returns []int which lists every cyclic component when no root is selected.
func (e *emitter) scopedCyclicComponents() []int {
	if e.scopeStamp == 0 {
		return e.reachTables().cyclicComponents
	}
	return e.reach.components
}
