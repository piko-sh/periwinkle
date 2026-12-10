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

package compatibility

import (
	"fmt"

	"piko.sh/periwinkle/internal/schema"
)

// recordRequirements tracks fields that require a record with a finite value.
type recordRequirements struct {
	// pending counts unmet requirements for each record.
	pending []int

	// owners maps each requirement to the index of its declaring record.
	owners []int

	// done marks each satisfied requirement.
	done []bool

	// waiting lists the requirements each record can satisfy.
	waiting [][]int
}

// resolve meets every requirement that a record with a value can satisfy.
//
// Takes recordIndex (int) which selects a record known to have a value.
// Takes queue ([]int) which holds the records known to have a value.
//
// Returns []int which is queue with every record that now has a value appended.
func (r *recordRequirements) resolve(recordIndex int, queue []int) []int {
	for _, requirement := range r.waiting[recordIndex] {
		if r.done[requirement] {
			continue
		}
		r.done[requirement] = true
		owner := r.owners[requirement]
		if r.pending[owner]--; r.pending[owner] == 0 {
			queue = append(queue, owner)
		}
	}
	return queue
}

// checkUninhabitedRecords reports P047 for user records with no finite value.
//
// A required reference needs a target with a finite value. A required union with only
// record variants needs at least one such target. Cyclic values are forbidden, so an
// endless chain of required references cannot be encoded.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
func checkUninhabitedRecords(state *vetState) {
	records := state.schema.Records
	requirements := collectRecordRequirements(state)
	queue := make([]int, 0, len(records))
	for recordIndex := range records {
		if requirements.pending[recordIndex] == 0 {
			queue = append(queue, recordIndex)
		}
	}
	for next := 0; next < len(queue); next++ {
		queue = requirements.resolve(queue[next], queue)
	}
	pending := requirements.pending
	for recordIndex := range records {
		if record := &records[recordIndex]; pending[recordIndex] > 0 && !record.Synthetic {
			state.add(
				schema.CodeUninhabitedRecord,
				record.Position,
				fmt.Sprintf("record %q has no finite value because its required references never end; make one of them optional or a collection", record.Name),
			)
		}
	}
}

// collectRecordRequirements finds the fields that require a record as their value.
//
// Takes state (*vetState) which holds the schema indices.
//
// Returns recordRequirements which holds the requirements and their targets.
func collectRecordRequirements(state *vetState) recordRequirements {
	records := state.schema.Records
	requirements := recordRequirements{
		pending: make([]int, len(records)),
		owners:  nil,
		done:    nil,
		waiting: make([][]int, len(records)),
	}
	for recordIndex := range records {
		for fieldIndex := range records[recordIndex].Fields {
			targets := requiredRecordTargets(state, &records[recordIndex].Fields[fieldIndex])
			if len(targets) == 0 {
				continue
			}
			requirement := len(requirements.owners)
			requirements.owners = append(requirements.owners, recordIndex)
			requirements.done = append(requirements.done, false)
			requirements.pending[recordIndex]++
			for _, target := range targets {
				requirements.waiting[target] = append(requirements.waiting[target], requirement)
			}
		}
	}
	return requirements
}

// requiredRecordTargets lists the records that can satisfy a required field.
//
// Takes state (*vetState) which holds the schema indices.
// Takes field (*schema.FieldDeclaration) which supplies the record field.
//
// Returns []int which holds the record indices that can satisfy the field, or nil when
// the field needs no record.
func requiredRecordTargets(state *vetState, field *schema.FieldDeclaration) []int {
	if field.Deprecated || field.Type.Optional || field.Type.Kind != schema.TypeNamed {
		return nil
	}
	if recordIndex, ok := state.recordNames[field.Type.Name]; ok {
		return []int{recordIndex}
	}
	unionIndex, ok := state.unionNames[field.Type.Name]
	if !ok {
		return nil
	}
	declaration := &state.schema.Unions[unionIndex]
	targets := make([]int, 0, len(declaration.Variants))
	for index := range declaration.Variants {
		variant := &declaration.Variants[index]
		if variant.PayloadKind != schema.UnionPayloadRecord || variant.Payload == nil {
			return nil
		}
		recordIndex, found := state.recordNames[variant.Payload.Name]
		if !found {
			return nil
		}
		targets = append(targets, recordIndex)
	}
	return targets
}
