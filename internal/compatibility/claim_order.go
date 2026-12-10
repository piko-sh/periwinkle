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
	"cmp"
	"context"
	"fmt"
	"maps"
	"slices"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// fastOwnerBufferSize caps stack-buffered owner-order checks without allocating.
	fastOwnerBufferSize = 16
)

// claimOwner is a record that claims records of one table through fields that both
// revisions read.
type claimOwner struct {
	// name names the owning record.
	name string

	// previous is the owner's place in the published verification order.
	previous int

	// current is the owner's place in the proposed verification order.
	current int
}

// checkClaimOrderCompatibility rejects changes in the order of owned record claims.
//
// A reader follows known fields, so its claims must form a subsequence of the writer's
// claims. That requires each record to keep its role in its recursive group. Owners that
// claim the same table through fields known to both revisions must also keep their
// verification order.
//
// Takes previous (*schema.Schema) which supplies the published schema.
// Takes current (*schema.Schema) which supplies the proposed schema.
func (c *comparison) checkClaimOrderCompatibility(ctx context.Context, previous, current *schema.Schema) {
	for index := range previous.Records {
		if c.stopped(ctx) {
			return
		}
		record := &previous.Records[index]
		if next, ok := current.RecordByName(record.Name); ok {
			c.checkRecordGroup(previous, current, record, next)
		}
	}
	previousPlaces := verificationPlaces(previous)
	currentPlaces := verificationPlaces(current)
	owners := sharedClaimOwners(previous, current)
	for _, target := range slices.Sorted(maps.Keys(owners)) {
		if c.stopped(ctx) {
			return
		}
		list := owners[target]
		for index := range list {
			list[index].previous = previousPlaces[list[index].name]
			list[index].current = currentPlaces[list[index].name]
		}
		c.checkOwnerOrder(target, list)
	}
}

// checkOwnerOrder reports P093 when two owners of target's records swap places.
//
// Takes target (string) which names the owned record.
// Takes owners ([]claimOwner) which lists the owners with their places in both revisions.
func (c *comparison) checkOwnerOrder(target string, owners []claimOwner) {
	slices.SortFunc(owners, func(left, right claimOwner) int { return cmp.Compare(left.previous, right.previous) })
	if len(owners) <= fastOwnerBufferSize {
		var currentPlaces [fastOwnerBufferSize]int
		for index := range owners {
			currentPlaces[index] = owners[index].current
		}
		if ownerOrderPreserved(currentPlaces[:len(owners)]) {
			return
		}
	}
	for index := 1; index < len(owners); index++ {
		if owners[index].current > owners[index-1].current {
			continue
		}
		c.add(schema.CodeClaimOrderChanged, target, fmt.Sprintf(
			"records %q and %q both own records of %q, and the change makes verification claim them in the other order; "+
				"older and newer readers would reject each other's frames, so the change needs a new lineage revision",
			owners[index-1].name, owners[index].name, target,
		))
		return
	}
}

// checkRecordGroup reports P093 when a record changes its place in a recursive group.
//
// Takes previous (*schema.Schema) which supplies the published schema.
// Takes current (*schema.Schema) which supplies the proposed schema.
// Takes record (*schema.RecordDeclaration) which is the published record.
// Takes next (*schema.RecordDeclaration) which is the same record in the proposed schema.
func (c *comparison) checkRecordGroup(previous, current *schema.Schema, record, next *schema.RecordDeclaration) {
	previousAnchor, currentAnchor := groupAnchor(previous, record), groupAnchor(current, next)
	if record.InCyclicSCC == next.InCyclicSCC && record.IsSCCAnchor == next.IsSCCAnchor &&
		record.IsSCCIntermediate == next.IsSCCIntermediate && previousAnchor == currentAnchor {
		return
	}
	c.add(schema.CodeClaimOrderChanged, record.Name, fmt.Sprintf(
		"record %q changes its place in a recursive group (anchor %q becomes %q), which changes how frames claim its records; "+
			"the change needs a new lineage revision",
		record.Name, previousAnchor, currentAnchor,
	))
}

// groupAnchor names the anchor of the recursive group that holds record.
//
// Takes definition (*schema.Schema) which supplies the schema.
// Takes record (*schema.RecordDeclaration) which is the record.
//
// Returns string which names the anchor, or is empty when record is in no cycle.
func groupAnchor(definition *schema.Schema, record *schema.RecordDeclaration) string {
	if !record.InCyclicSCC || record.SCCIndex < 0 || record.SCCIndex >= len(definition.SCCs) {
		return ""
	}
	anchor := definition.SCCs[record.SCCIndex].AnchorRecord
	if anchor < 0 || anchor >= len(definition.Records) {
		return ""
	}
	return definition.Records[anchor].Name
}

// verificationPlaces maps each record name to its place in the verification order.
//
// Takes definition (*schema.Schema) which supplies the schema.
//
// Returns map[string]int which holds the place of each ordered record.
func verificationPlaces(definition *schema.Schema) map[string]int {
	places := make(map[string]int, len(definition.TopologicalRecordOrder))
	for place, recordIndex := range definition.TopologicalRecordOrder {
		if recordIndex >= 0 && recordIndex < len(definition.Records) {
			places[definition.Records[recordIndex].Name] = place
		}
	}
	return places
}

// sharedClaimOwners groups owners by target for fields that both revisions read.
//
// References within a @tree group follow tree traversal order, so they do not contribute
// to table order.
//
// Takes previous (*schema.Schema) which supplies the published schema.
// Takes current (*schema.Schema) which supplies the proposed schema.
//
// Returns map[string][]claimOwner which groups the owners by target record name.
func sharedClaimOwners(previous, current *schema.Schema) map[string][]claimOwner {
	owners := make(map[string][]claimOwner)
	for index := range previous.Records {
		record := &previous.Records[index]
		next, ok := current.RecordByName(record.Name)
		if !ok {
			continue
		}
		claimed := make(map[string]struct{})
		for fieldIndex := range record.Fields {
			field := &record.Fields[fieldIndex]
			nextField := recordField(next, field.Name)
			if !field.Deprecated && nextField != nil && !nextField.Deprecated {
				addTableClaims(previous, current, record, field, nextField, claimed)
			}
		}
		for target := range claimed {
			owners[target] = append(owners[target], claimOwner{name: record.Name, previous: 0, current: 0})
		}
	}
	return owners
}

// addTableClaims adds to claimed the records that field claims in table order in both
// revisions.
//
// Takes previous (*schema.Schema) which supplies the published schema.
// Takes current (*schema.Schema) which supplies the proposed schema.
// Takes record (*schema.RecordDeclaration) which holds field in the published schema.
// Takes field (*schema.FieldDeclaration) which is the published field.
// Takes nextField (*schema.FieldDeclaration) which is the same field in the proposed
// schema.
// Takes claimed (map[string]struct{}) which collects the claimed record names.
func addTableClaims(previous, current *schema.Schema, record *schema.RecordDeclaration, field, nextField *schema.FieldDeclaration, claimed map[string]struct{}) {
	currentTargets := make(map[string]struct{})
	for target := range current.FieldTargetRecords(nextField) {
		currentTargets[current.Records[target].Name] = struct{}{}
	}
	for target := range previous.FieldTargetRecords(field) {
		targetRecord := &previous.Records[target]
		if _, both := currentTargets[targetRecord.Name]; both && !inSameTree(previous, record, targetRecord) {
			claimed[targetRecord.Name] = struct{}{}
		}
	}
}

// recordField finds a field by name.
//
// Takes record (*schema.RecordDeclaration) which declares the fields.
// Takes name (string) which names the field.
//
// Returns *schema.FieldDeclaration which points into record.Fields or is nil when the
// field is absent.
func recordField(record *schema.RecordDeclaration, name string) *schema.FieldDeclaration {
	for index := range record.Fields {
		if record.Fields[index].Name == name {
			return &record.Fields[index]
		}
	}
	return nil
}

// inSameTree reports whether two records belong to the recursive group of one @tree.
//
// Takes definition (*schema.Schema) which supplies the schema.
// Takes source (*schema.RecordDeclaration) which holds the reference.
// Takes target (*schema.RecordDeclaration) which the reference names.
//
// Returns bool which reports whether the reference stays inside a @tree group.
func inSameTree(definition *schema.Schema, source, target *schema.RecordDeclaration) bool {
	if !source.InCyclicSCC || source.SCCIndex != target.SCCIndex || source.SCCIndex < 0 || source.SCCIndex >= len(definition.SCCs) {
		return false
	}
	return definition.SCCs[source.SCCIndex].AnchorGraph == schema.GraphTree
}

// ownerOrderPreserved reports whether verification places strictly increase across all
// shared owners after sorting by their published places.
//
// Takes currentPlaces ([]int) which holds the proposed verification places.
//
// Returns bool which is true when adjacent places strictly increase.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:terminates claim=P-COMPAT-EVOLVE
//rocq:nopanic claim=P-COMPAT-EVOLVE
//rocq:ensures len(currentPlaces) <= 1 ==> result claim=P-COMPAT-EVOLVE
//rocq:ensures result ==> (forall i in [1, len(currentPlaces)): old(currentPlaces)[i] > old(currentPlaces)[i-1]) claim=P-COMPAT-EVOLVE
//rocq:proof rocq/proofs/compatibility/ownerOrderPreserved.v#ownerOrderPreserved_contract
func ownerOrderPreserved(currentPlaces []int) bool {
	if len(currentPlaces) <= 1 {
		return true
	}
	//rocq:invariant 1 <= index && index <= len(currentPlaces) && (forall k in [1, index): currentPlaces[k] > currentPlaces[k-1])
	//rocq:decreases len(currentPlaces) - index
	for index := 1; index < len(currentPlaces); index++ {
		if currentPlaces[index] <= currentPlaces[index-1] {
			return false
		}
	}
	return true
}
