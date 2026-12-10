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
	"cmp"
	"go/ast"

	"piko.sh/periwinkle/internal/schema"
)

// unionCycle finds the cyclic component shared by a union's owner and a record payload.
//
// Takes declaration (*schema.UnionDeclaration) which describes the union.
//
// Returns int which selects the component, or is negative when the union lies on no
// cycle.
func (e *emitter) unionCycle(declaration *schema.UnionDeclaration) int {
	if e.unionCycleIndex == nil {
		e.unionCycleIndex = e.indexUnionCycles()
	}
	if component, ok := e.unionCycleIndex[declaration.Name]; ok {
		return component
	}
	return -1
}

// indexUnionCycles finds the cyclic component of every union in one pass over the
// records.
//
// For each union, the component is that of the first cyclic record, in declaration order,
// that holds the union and shares a component with one of its record payloads.
//
// Returns map[string]int which maps each union name to its component, or to -1 when the
// union lies on no cycle.
func (e *emitter) indexUnionCycles() map[string]int {
	holders := make(map[string][]int, len(e.schema.Unions))
	for index := range e.schema.Unions {
		holders[e.schema.Unions[index].Name] = nil
	}
	for index := range e.schema.Records {
		if record := &e.schema.Records[index]; record.InCyclicSCC {
			for fieldIndex := range record.Fields {
				addUnionHolder(holders, &record.Fields[fieldIndex].Type, record.SCCIndex)
			}
		}
	}
	output := make(map[string]int, len(e.schema.Unions))
	for index := range e.schema.Unions {
		declaration := &e.schema.Unions[index]
		output[declaration.Name] = -1
		payloadCycles := e.unionPayloadCycles(declaration)
		for _, component := range holders[declaration.Name] {
			if payloadCycles[component] {
				output[declaration.Name] = component
				break
			}
		}
	}
	return output
}

// unionPayloadCycles collects the cyclic components of the record payloads of a union.
//
// Takes declaration (*schema.UnionDeclaration) which describes the union.
//
// Returns map[int]bool which holds the components of the payloads in a cycle.
func (e *emitter) unionPayloadCycles(declaration *schema.UnionDeclaration) map[int]bool {
	output := make(map[int]bool)
	for index := range declaration.Variants {
		variant := &declaration.Variants[index]
		if variant.PayloadKind != schema.UnionPayloadRecord || variant.Payload == nil {
			continue
		}
		if target, ok := e.isRecord(variant.Payload.Name); ok && target.InCyclicSCC {
			output[target.SCCIndex] = true
		}
	}
	return output
}

// addUnionHolder records component as a holder of each union that a field type names,
// directly or as the element or value of a collection.
//
// Takes holders (map[string][]int) which maps each union name to the components of the
// records that hold it, in declaration order.
// Takes expression (*schema.TypeExpression) which describes the field type.
// Takes component (int) which identifies the cyclic component of the holding record.
func addUnionHolder(holders map[string][]int, expression *schema.TypeExpression, component int) {
	for ; expression != nil; expression = cmp.Or(expression.Value, expression.Element) {
		components, ok := holders[expression.Name]
		if !ok || expression.Kind != schema.TypeNamed || len(components) > 0 && components[len(components)-1] == component {
			continue
		}
		holders[expression.Name] = append(components, component)
	}
}

// rootJSONDepth gives the JSON depth that the root record starts at.
//
// Takes root (*schema.RecordDeclaration) which describes the root record.
//
// Returns ast.Expr which is one for a root that is a tree or DAG node and zero otherwise.
func rootJSONDepth(root *schema.RecordDeclaration) ast.Expr {
	if isJSONDepthNode(root) {
		return integer(1)
	}
	return integer(0)
}

// recordCycle selects the cyclic component of a record.
//
// Takes record (*schema.RecordDeclaration) which describes the record.
//
// Returns int which selects the component, or is negative outside any cycle.
func recordCycle(record *schema.RecordDeclaration) int {
	if !record.InCyclicSCC {
		return -1
	}
	return record.SCCIndex
}

// isJSONDepthNode reports whether a record counts as one level of tree or DAG depth.
//
// Verification counts the anchor of a tree, and the anchor and shared records of a DAG.
//
// Takes record (*schema.RecordDeclaration) which describes the record.
//
// Returns bool which is true for a record that verification counts against MaxDepth.
func isJSONDepthNode(record *schema.RecordDeclaration) bool {
	return record.InCyclicSCC && (record.IsSCCAnchor || record.Graph == schema.GraphShared)
}
