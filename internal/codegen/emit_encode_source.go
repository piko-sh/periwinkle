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

const (
	// stackTableReferences allows up to 2 KiB of extra string references for direct tables.
	stackTableReferences = 512

	// maxStackReferences limits the array shared with direct tables to 128 KiB.
	maxStackReferences = 1 << 15
)

// stringSlotRange identifies a range of reusable string references in the encoder.
type stringSlotRange struct {
	// start gives the first slot in the array.
	start int

	// end gives the first slot beyond the range.
	end int

	// width counts fixed string fields per record.
	width int
}

// planStringSlots reserves the root's string slots and divides the remaining space
// between direct tables with a fixed number of references per record.
//
// Returns map[string]stringSlotRange which lists each root's full array and each eligible
// table's range within that array.
func (e *emitter) planStringSlots() map[string]stringSlotRange {
	if !e.hasString {
		return nil
	}
	slots := make(map[string]stringSlotRange)
	for _, root := range e.roots {
		if !isDirectRoot(root) {
			continue
		}
		tables := e.directStringTables(root)
		fixed := e.recordFixedStringCount(root)
		budget := min(stackTableReferences, max(0, maxStackReferences-fixed))
		next := fixed
		for _, child := range tables {
			width, _ := e.writeFixedStringCount(child)
			size := budget / len(tables)
			if size < width {
				continue
			}
			slots[child.Name] = stringSlotRange{start: next, end: next + size, width: width}
			next += size
		}
		slots[root.Name] = stringSlotRange{start: 0, end: next, width: fixed}
	}
	return slots
}

// directStringTables finds tables that use a fixed number of references per record.
//
// Takes root (*schema.RecordDeclaration) which supplies the record slices.
//
// Returns []*schema.RecordDeclaration which lists eligible tables in field order.
func (e *emitter) directStringTables(root *schema.RecordDeclaration) []*schema.RecordDeclaration {
	var tables []*schema.RecordDeclaration
	for index := range root.Fields {
		field := &root.Fields[index]
		child := e.directSliceTarget(field)
		if child == nil || e.directRecordSlices[child.Name] != field {
			continue
		}
		if width, _ := e.writeFixedStringCount(child); width > 0 {
			tables = append(tables, child)
		}
	}
	return tables
}

// findDirectRecordSlices finds children that can be encoded from a root field in place.
//
// A child qualifies when one direct root slice is the only source of its records. Sorted
// and graph records use queues to assign wire order. The check covers all roots because
// their encoders share the per-record methods.
//
// Returns map[string]*schema.FieldDeclaration which maps each child to its root field.
func (e *emitter) findDirectRecordSlices() map[string]*schema.FieldDeclaration {
	var fields map[string]*schema.FieldDeclaration
	for _, root := range e.roots {
		if !isDirectRoot(root) {
			continue
		}
		for index := range root.Fields {
			field := &root.Fields[index]
			child := e.directSliceTarget(field)
			if child == nil {
				continue
			}
			if fields == nil {
				fields = make(map[string]*schema.FieldDeclaration)
			}
			fields[child.Name] = field
		}
	}
	if len(fields) != 0 {
		e.excludeOtherOwners(fields)
	}
	return fields
}

// directSliceTarget selects an owned table that the root supplies in wire order.
//
// Takes field (*schema.FieldDeclaration) which describes a direct root field.
//
// Returns *schema.RecordDeclaration which identifies the table or is nil for an
// ineligible field.
func (e *emitter) directSliceTarget(field *schema.FieldDeclaration) *schema.RecordDeclaration {
	if field.Deprecated || field.Type.Kind != schema.TypeSlice || field.Type.Element == nil ||
		field.Type.Element.Kind != schema.TypeNamed {
		return nil
	}
	child, ok := e.isRecord(field.Type.Element.Name)
	if !ok || child.IsRoot || child.Synthetic || child.InCyclicSCC ||
		child.Graph != schema.GraphOwned || child.SortedBy != "" ||
		field.TargetSectionID != e.schema.Sections[child.Slot].SectionID {
		return nil
	}
	return child
}

// excludeOtherOwners removes tables reachable through another field.
//
// A deprecated field still makes the table reachable from its root.
//
// Takes fields (map[string]*schema.FieldDeclaration) which maps candidate tables to the
// fields that supply them.
func (e *emitter) excludeOtherOwners(fields map[string]*schema.FieldDeclaration) {
	for recordIndex := range e.schema.Records {
		record := &e.schema.Records[recordIndex]
		for fieldIndex := range record.Fields {
			field := &record.Fields[fieldIndex]
			for target := range e.schema.FieldTargetRecords(field) {
				name := e.schema.Records[target].Name
				if fields[name] != field {
					delete(fields, name)
				}
			}
		}
	}
}

// rootRecordSource selects the encoder queue or the root's by-value slice field.
//
// Takes record (*schema.RecordDeclaration) which identifies the record table.
//
// Returns ast.Expr which reads the source for the root encoder.
func (e *emitter) rootRecordSource(record *schema.RecordDeclaration) ast.Expr {
	if field := e.directRecordSlices[record.Name]; field != nil {
		return selector(rootID, goName(field.Name))
	}
	return collectQueue(record.Name)
}

// recordPassSource selects the source that a record's plan and write methods use.
//
// Takes record (*schema.RecordDeclaration) which identifies the record table.
//
// Returns ast.Expr which reads the input slice or encoder queue.
func (e *emitter) recordPassSource(record *schema.RecordDeclaration) ast.Expr {
	if e.directRecordSlices[record.Name] != nil {
		return identifier("items")
	}
	return collectQueue(record.Name)
}

// recordPassItem selects a pointer to the record at the current loop index.
//
// Takes record (*schema.RecordDeclaration) which identifies the record table.
// Takes source (ast.Expr) which supplies the record values or pointers.
//
// Returns ast.Expr which selects a record pointer without copying the record.
func (e *emitter) recordPassItem(record *schema.RecordDeclaration, source ast.Expr) ast.Expr {
	item := indexed(source, indexID)
	if record.Synthetic || e.directRecordSlices[record.Name] != nil {
		return unary(token.AND, item)
	}
	return item
}

// maxRootStringSlots finds the largest number of string slots used by a direct root.
//
// Returns int which is zero when no direct root uses fixed string slots.
func (e *emitter) maxRootStringSlots() int {
	maximum := 0
	for _, root := range e.roots {
		if slots := e.stringSlots[root.Name].end; slots > maximum {
			maximum = slots
		}
	}
	return maximum
}

// rootStringReferencesArgument selects the part of the encoder's reusable string
// reference array assigned to the active root.
//
// Takes slotCount (int) which gives the active root's slot count.
//
// Returns ast.Expr which yields *[slotCount]uint32 without zeroing scratch storage.
func (e *emitter) rootStringReferencesArgument(slotCount int) ast.Expr {
	field := selector(encoderReceiverID, rootStringReferencesID.Name)
	if slotCount == e.maxRootStringSlots() {
		return unary(token.AND, field)
	}
	return invoke(
		parenthesised(pointerTo(arrayOf(integer(slotCount), uint32ID))),
		sliceOf(field, nil, integer(slotCount)),
	)
}

// recordHasSliceOf checks for a slice of the given element kind.
//
// Takes record (*schema.RecordDeclaration) which declares the fields to inspect.
// Takes kind (schema.TypeKind) which selects the element type.
//
// Returns bool which reports whether a non-deprecated field matches.
func recordHasSliceOf(record *schema.RecordDeclaration, kind schema.TypeKind) bool {
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated {
			continue
		}
		if field.Type.Kind == schema.TypeSlice && field.Type.Element != nil && field.Type.Element.Kind == kind {
			return true
		}
	}
	return false
}
