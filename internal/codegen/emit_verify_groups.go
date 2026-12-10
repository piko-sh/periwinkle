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
	"fmt"
	"go/ast"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

const (
	// recordsPerGroup sets the number of records checked per loop iteration.
	recordsPerGroup = 4

	// maxGroupedChecks limits the string fields or padding ranges in a grouped record.
	maxGroupedChecks = 4
)

// canGroupStringChecks selects tables that need only padding and 1..4 string bounds
// checks, which delegate to wire.VerifyStringRecords1..4.
//
// Takes record (*schema.RecordDeclaration) which contains string references.
//
// Returns bool which reports whether the record table can use wire.VerifyStringRecordsN.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (e *emitter) canGroupStringChecks(record *schema.RecordDeclaration) bool {
	if len(record.Epochs) != 1 || record.Epochs[0].BitmaskSize != 0 ||
		len(record.Epochs[0].Pads) > maxGroupedChecks ||
		uint64(record.Epoch0Stride) > wire.MaxWireBytesV1/recordsPerGroup {
		return false
	}
	stringFields := 0
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Type.Kind == schema.TypeString && !field.Deprecated {
			stringFields++
		} else if e.fieldNeedsVerify(field) {
			return false
		}
	}
	return stringFields >= 1 && stringFields <= maxGroupedChecks
}

// emitGroupedStringRecordBody delegates a grouped string-only record table verifier to
// wire.VerifyStringRecords1..4.
//
// Takes record (*schema.RecordDeclaration) which describes the grouped record layout.
// Takes slot (string) which names the record table's slot constant.
// Takes sectionID (string) which names the record table's section ID constant.
func (e *emitter) emitGroupedStringRecordBody(record *schema.RecordDeclaration, slot, sectionID string) {
	offsets := recordStringFieldOffsetsInDeclOrder(record)
	bounded, padding := recordWordMasks(record)
	stringSection := &e.schema.Sections[e.stringSlot]

	var padOffsets [maxGroupedChecks]ast.Expr
	var padLengths [maxGroupedChecks]ast.Expr
	for index := range maxGroupedChecks {
		padOffsets[index] = integer(0)
		padLengths[index] = integer(0)
	}
	for index, pad := range record.Epochs[0].Pads {
		padOffsets[index] = integer(pad.Offset)
		padLengths[index] = integer(pad.Length)
	}

	var strOffsets [maxGroupedChecks]ast.Expr
	for index := range maxGroupedChecks {
		strOffsets[index] = integer(0)
	}
	for index, offset := range offsets {
		strOffsets[index] = integer(offset)
	}

	specFields := []ast.Expr{
		keyed(identifier("StrOffsets"), composite(arrayOf(integer(maxGroupedChecks), uint32ID), strOffsets[:]...)),
		keyed(identifier("Stride"), integer(record.Epoch0Stride)),
		keyed(identifier("SectionID"), identifier(sectionID)),
	}
	if len(record.Epochs[0].Pads) > 0 {
		specFields = append(
			specFields,
			keyed(identifier("PadOffsets"), composite(arrayOf(integer(maxGroupedChecks), uint32ID), padOffsets[:]...)),
			keyed(identifier("PadLengths"), composite(arrayOf(integer(maxGroupedChecks), uint32ID), padLengths[:]...)),
			keyed(identifier("PadCount"), integer(len(record.Epochs[0].Pads))),
		)
	}
	if bounded != 0 {
		specFields = append(specFields, keyed(identifier("BoundedMask"), integer(bounded)))
	}
	if padding != 0 {
		specFields = append(specFields, keyed(identifier("PaddingMask"), integer(padding)))
	}

	helperName := fmt.Sprintf("VerifyStringRecords%d", len(offsets))
	e.add(giveBack(invoke(
		selector(wireID, helperName),
		bufferID,
		indexed(sectionsID, identifier(slot)),
		composite(selector(wireID, "StringRecordSpec"), specFields...),
		selector(indexed(sectionsID, identifier(e.slotConstant(stringSection))), metaCount),
		seenID,
		diagnosticID,
	)))
}

// recordWordMasks maps a repeating record layout onto a block of uint32 words.
//
// The layout must divide a block exactly. Padding that shares a word with data needs the
// ordinary byte checks.
//
// Takes record (*schema.RecordDeclaration) which qualifies for grouped checks.
//
// Returns bounded (uint32) which selects string references or is zero to skip blocks.
// Returns padding (uint32) which selects whole words of padding.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func recordWordMasks(record *schema.RecordDeclaration) (bounded, padding uint32) {
	stride := record.Epoch0Stride
	if stride == 0 || stride%size4 != 0 || wire.RecordBlockSize%stride != 0 {
		return 0, 0
	}
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Type.Kind == schema.TypeString {
			if field.Layout.Offset%size4 != 0 {
				return 0, 0
			}
			bounded |= 1 << (field.Layout.Offset / size4)
		}
	}
	for _, pad := range record.Epochs[0].Pads {
		if pad.Offset%size4 != 0 || pad.Length%size4 != 0 {
			return 0, 0
		}
		for offset := uint32(0); offset < pad.Length; offset += size4 {
			padding |= 1 << ((pad.Offset + offset) / size4)
		}
	}
	for start := stride; start < wire.RecordBlockSize; start += stride {
		bounded |= bounded << (stride / size4)
		padding |= padding << (stride / size4)
	}
	return bounded, padding
}

// recordStringFieldOffsetsInDeclOrder lists live string field offsets in schema
// declaration order so verification diagnostics report the first failing field.
//
// Takes record (*schema.RecordDeclaration) which declares the fields.
//
// Returns []uint32 which lists field offsets in declaration order.
func recordStringFieldOffsetsInDeclOrder(record *schema.RecordDeclaration) []uint32 {
	var offsets []uint32
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Type.Kind == schema.TypeString && !field.Deprecated {
			offsets = append(offsets, field.Layout.Offset)
		}
	}
	return offsets
}
