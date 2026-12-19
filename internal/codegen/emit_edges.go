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
	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

// recordHasDirectDAGExternalEdge checks a record for direct references to graph vertices.
//
// Takes record (*schema.RecordDeclaration) which identifies the record and its fields.
// Takes vertexIndexByRecord (map[string]int) which maps record names to vertex indices.
//
// Returns bool which reports whether any field directly targets a vertex.
func (e *emitter) recordHasDirectDAGExternalEdge(record *schema.RecordDeclaration, vertexIndexByRecord map[string]int) bool {
	for index := range record.Fields {
		field := &record.Fields[index]
		if !field.Deprecated && e.fieldTargetsVertex(field, vertexIndexByRecord) {
			return true
		}
	}
	return false
}

// fieldTargetsVertex tests whether a field directly addresses a graph vertex.
//
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes vertexIndexByRecord (map[string]int) which maps record names to vertex indices.
//
// Returns bool which reports whether the field can refer to a vertex.
func (e *emitter) fieldTargetsVertex(field *schema.FieldDeclaration, vertexIndexByRecord map[string]int) bool {
	switch field.Type.Kind {
	case schema.TypeNamed:
		if _, ok := vertexIndexByRecord[field.Type.Name]; ok {
			return true
		}
		if unionDeclaration, ok := e.isUnion(field.Type.Name); ok {
			return unionTargetsVertex(unionDeclaration, vertexIndexByRecord)
		}
	case schema.TypeSlice:
		if field.Type.Element != nil && field.Type.Element.Kind == schema.TypeNamed {
			if unionDeclaration, ok := e.isUnion(field.Type.Element.Name); ok {
				return unionTargetsVertex(unionDeclaration, vertexIndexByRecord)
			}
			_, ok := vertexIndexByRecord[field.Type.Element.Name]
			return ok
		}
	case schema.TypeScalar, schema.TypeString, schema.TypeBytes, schema.TypeArray, schema.TypeMap, schema.TypeValue:
	}
	return false
}

// fieldInDAGWalk reports whether a live field can reference a record in the DAG walk.
//
// Takes field (*schema.FieldDeclaration) which describes the field.
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
//
// Returns bool which reports whether the walk follows the field.
func (e *emitter) fieldInDAGWalk(field *schema.FieldDeclaration, component *schema.StronglyConnectedComponent) bool {
	if field.Deprecated {
		return false
	}
	for target := range e.schema.FieldTargetRecords(field) {
		if e.recordInDAGWalk(component, &e.schema.Records[target]) {
			return true
		}
	}
	return false
}

// recordInDAGWalk reports whether a DAG walk visits a record.
//
// Deprecated fields still determine component membership, but the walk follows only live
// fields that lead to vertices.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
// Takes record (*schema.RecordDeclaration) which is the record to test.
//
// Returns bool which reports whether the walk goes into the record.
func (e *emitter) recordInDAGWalk(component *schema.StronglyConnectedComponent, record *schema.RecordDeclaration) bool {
	if record.SCCIndex != component.ID {
		return false
	}
	walks, ok := e.dagWalks[component.ID]
	if !ok {
		walks = dagWalkRecords(e.schema, component)
		if e.dagWalks == nil {
			e.dagWalks = make(map[int][]bool)
		}
		e.dagWalks[component.ID] = walks
	}
	for _, member := range component.Members {
		if &e.schema.Records[member] == record {
			return walks[member]
		}
	}
	return false
}

// fieldReachesCyclicComponent tests whether a field reaches the selected component.
//
// Takes field (*schema.FieldDeclaration) which describes the field and its wire layout.
// Takes componentID (int) which identifies the target component.
//
// Returns bool which reports whether the field targets a record in the component.
func (e *emitter) fieldReachesCyclicComponent(field *schema.FieldDeclaration, componentID int) bool {
	switch field.Type.Kind {
	case schema.TypeNamed:
		if target, ok := e.isRecord(field.Type.Name); ok {
			return target.SCCIndex == componentID
		}
		if unionDeclaration, ok := e.isUnion(field.Type.Name); ok {
			return e.unionReachesCyclicComponent(unionDeclaration, componentID)
		}
	case schema.TypeSlice, schema.TypeMap:
		return e.sectionReachesCyclicComponent(field.TargetSectionID, componentID)
	case schema.TypeScalar, schema.TypeString, schema.TypeBytes, schema.TypeArray, schema.TypeValue:
	}
	return false
}

// unionReachesCyclicComponent checks the record variants for references into a component.
//
// Takes unionDeclaration (*schema.UnionDeclaration) which describes the possible union
// variants.
// Takes componentID (int) which identifies the target component.
//
// Returns bool which reports whether any variant targets a record in the component.
func (e *emitter) unionReachesCyclicComponent(unionDeclaration *schema.UnionDeclaration, componentID int) bool {
	for index := range unionDeclaration.Variants {
		variant := &unionDeclaration.Variants[index]
		if variant.PayloadKind != schema.UnionPayloadRecord || variant.Payload == nil {
			continue
		}
		if target, ok := e.isRecord(variant.Payload.Name); ok && target.SCCIndex == componentID {
			return true
		}
	}
	return false
}

// sectionReachesCyclicComponent checks whether a section refers to the selected
// component.
//
// Takes sectionID (uint16) which identifies the section in the wire directory.
// Takes componentID (int) which identifies the target component.
//
// Returns bool which reports whether the section can reach a record in the component.
func (e *emitter) sectionReachesCyclicComponent(sectionID uint16, componentID int) bool {
	targetSection, ok := e.schema.SectionByID(sectionID)
	if !ok {
		return false
	}
	if targetSection.Kind == wire.SectionKindRecordTable && targetSection.RecordIndex >= 0 {
		return e.schema.Records[targetSection.RecordIndex].SCCIndex == componentID
	}
	if targetSection.Kind == wire.SectionKindFixedVector && targetSection.IsReferenceVector {
		target, exists := e.recordBySectionID(targetSection.ReferenceTargetSectionID)
		return exists && target.SCCIndex == componentID
	}
	if targetSection.ElementType != nil && targetSection.ElementType.Kind == schema.TypeNamed {
		if unionDeclaration, exists := e.isUnion(targetSection.ElementType.Name); exists {
			return e.unionReachesCyclicComponent(unionDeclaration, componentID)
		}
	}
	return false
}

// unionTargetsVertex tests whether a union can reference a graph vertex.
//
// Takes unionDeclaration (*schema.UnionDeclaration) which describes the possible union
// variants.
// Takes vertexIndexByRecord (map[string]int) which maps record names to vertex indices.
//
// Returns bool which reports whether any variant targets a vertex.
func unionTargetsVertex(unionDeclaration *schema.UnionDeclaration, vertexIndexByRecord map[string]int) bool {
	for index := range unionDeclaration.Variants {
		variant := &unionDeclaration.Variants[index]
		if variant.PayloadKind != schema.UnionPayloadRecord || variant.Payload == nil {
			continue
		}
		if _, match := vertexIndexByRecord[variant.Payload.Name]; match {
			return true
		}
	}
	return false
}

// dagWalkRecords marks each vertex and each component member that can reach a vertex
// through live fields.
//
// Takes definition (*schema.Schema) which supplies the records.
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
//
// Returns []bool which marks visited records by index.
func dagWalkRecords(definition *schema.Schema, component *schema.StronglyConnectedComponent) []bool {
	walks := make([]bool, len(definition.Records))
	walks[component.AnchorRecord] = true
	for _, member := range component.Members {
		walks[member] = walks[member] || definition.Records[member].Graph == schema.GraphShared
	}
	for changed := true; changed; {
		changed = false
		for _, member := range component.Members {
			if walks[member] {
				continue
			}
			if recordFieldsReachMarked(definition, &definition.Records[member], walks) {
				walks[member] = true
				changed = true
			}
		}
	}
	return walks
}

// recordFieldsReachMarked reports whether a field of record that is not deprecated can
// reference a record marked in marks.
//
// Takes definition (*schema.Schema) which supplies the records.
// Takes record (*schema.RecordDeclaration) which declares the fields.
// Takes marks ([]bool) which marks records by index.
//
// Returns bool which reports whether such a field exists.
func recordFieldsReachMarked(definition *schema.Schema, record *schema.RecordDeclaration, marks []bool) bool {
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		if field.Deprecated {
			continue
		}
		for target := range definition.FieldTargetRecords(field) {
			if marks[target] {
				return true
			}
		}
	}
	return false
}
