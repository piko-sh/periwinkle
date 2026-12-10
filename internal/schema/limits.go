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
	"context"
	"slices"
)

const (
	// DefaultMaxTypeDepth is the default nesting limit for type expressions and for structs
	// stored inside structs.
	DefaultMaxTypeDepth = 32

	// MaximumTypeDepth caps the configured nesting limit.
	MaximumTypeDepth = 256

	// DefaultMaxTypeExpansion limits the inline fields, union cases and type nodes expanded
	// per schema by default.
	DefaultMaxTypeExpansion = 1 << 20

	// DefaultMaxGraphWalkSteps is the default budget of path steps walked inside one
	// recursive group.
	DefaultMaxGraphWalkSteps = 1 << 16

	// DefaultMaxGraphPathDepth is the default limit on records and unions between two graph
	// vertices on one path.
	DefaultMaxGraphPathDepth = 12

	// maximumWorkBudget caps the expansion and walk budgets so their counters cannot
	// overflow a 32-bit int.
	maximumWorkBudget = 1 << 30

	// maximumDAGVertices limits distinct vertex kinds to the range of a byte.
	maximumDAGVertices = 1 << 8

	// graphWalkSchemaFactor scales MaxGraphWalkSteps into the budget shared by every
	// recursive group of one schema.
	graphWalkSchemaFactor = 16

	// graphWalkCancellationInterval counts walk steps between cancellation checks.
	graphWalkCancellationInterval = 256
)

// WorkLimits sets the budgets for resolution, vetting and compatibility checks.
//
// A non-positive field selects its default. Callers can raise the limits within the hard
// caps applied by Normalised.
type WorkLimits struct {
	// MaxTypeDepth limits type expression and struct nesting up to MaximumTypeDepth.
	MaxTypeDepth int

	// MaxTypeExpansion limits the inline fields, union cases and type nodes expanded across
	// the schema.
	MaxTypeExpansion int

	// MaxGraphWalkSteps limits path steps per recursive group and allows up to 16 times that
	// many across the schema, capped at maximumWorkBudget.
	MaxGraphWalkSteps int

	// MaxGraphPathDepth limits records and unions between graph vertices up to
	// MaximumTypeDepth.
	MaxGraphPathDepth int
}

// Normalised restores non-positive limits to their defaults and applies the hard caps.
//
// Returns WorkLimits which holds the effective limits.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LIMITS
//rocq:ensures result.MaxTypeDepth > 0 && result.MaxTypeDepth <= MaximumTypeDepth claim=P-SCHEMA-LIMITS
//rocq:ensures result.MaxTypeExpansion > 0 && result.MaxTypeExpansion <= maximumWorkBudget claim=P-SCHEMA-LIMITS
//rocq:ensures result.MaxGraphWalkSteps > 0 && result.MaxGraphWalkSteps <= maximumWorkBudget claim=P-SCHEMA-LIMITS
//rocq:ensures result.MaxGraphPathDepth > 0 && result.MaxGraphPathDepth <= MaximumTypeDepth claim=P-SCHEMA-LIMITS
func (l WorkLimits) Normalised() WorkLimits {
	return WorkLimits{
		MaxTypeDepth:      normaliseLimit(l.MaxTypeDepth, DefaultMaxTypeDepth, MaximumTypeDepth),
		MaxTypeExpansion:  normaliseLimit(l.MaxTypeExpansion, DefaultMaxTypeExpansion, maximumWorkBudget),
		MaxGraphWalkSteps: normaliseLimit(l.MaxGraphWalkSteps, DefaultMaxGraphWalkSteps, maximumWorkBudget),
		MaxGraphPathDepth: normaliseLimit(l.MaxGraphPathDepth, DefaultMaxGraphPathDepth, MaximumTypeDepth),
	}
}

// graphWalk tracks the per-group and schema-wide budgets for expanding owned paths
// between graph vertices.
type graphWalk struct {
	// schema supplies declarations and resolved type indices.
	schema *Schema

	// component identifies the recursive component under examination.
	component *StronglyConnectedComponent

	// active tracks record indices on the current path.
	active []int

	// remaining counts the path expansion steps left in the current group.
	remaining int

	// schemaRemaining counts the path expansion steps left across all groups.
	schemaRemaining int

	// perGroup is the budget each group starts with.
	perGroup int

	// maximumDepth limits intermediate record and union steps on one path.
	maximumDepth int

	// fields counts visited fields so cancellation is checked periodically.
	fields int
}

// newGraphWalk prepares one walk shared by every recursive group of definition.
//
// Each group may spend MaxGraphWalkSteps, and all groups together may spend
// graphWalkSchemaFactor times that, capped at maximumWorkBudget.
//
// Takes definition (*Schema) which supplies the schema and its limits.
//
// Returns *graphWalk which holds the per-group and schema-wide budgets.
func newGraphWalk(definition *Schema) *graphWalk {
	limits := definition.Limits.Normalised()
	return &graphWalk{
		active:          make([]int, limits.MaxGraphPathDepth+1),
		schema:          definition,
		component:       nil,
		remaining:       limits.MaxGraphWalkSteps,
		schemaRemaining: min(limits.MaxGraphWalkSteps, maximumWorkBudget/graphWalkSchemaFactor) * graphWalkSchemaFactor,
		perGroup:        limits.MaxGraphWalkSteps,
		maximumDepth:    limits.MaxGraphPathDepth,
		fields:          0,
	}
}

// visit follows each live path until another vertex takes ownership of the walk.
//
// Takes index (int) which identifies the current record.
// Takes depth (int) which counts intermediate record and union steps.
// Takes pathLength (int) which counts active records including the parent.
//
// Returns Diagnostic which describes the error or is empty on success.
// Returns bool which is true when validation succeeds.
func (w *graphWalk) visit(ctx context.Context, index, depth, pathLength int) (Diagnostic, bool) {
	record := &w.schema.Records[index]
	if depth > w.maximumDepth || pathLength >= len(w.active) {
		return newErrorDiagnostic(CodeLimit, record.Position, "graph path exceeds the intermediate depth limit"), false
	}
	if slices.Contains(w.active[:pathLength], index) {
		return newErrorDiagnostic(CodeUnannotatedCycle, record.Position, "owned cycle bypasses every graph vertex"), false
	}
	w.active[pathLength] = index
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		if field.Deprecated {
			continue
		}
		if issue, ok := w.visitField(ctx, field, depth, pathLength); !ok {
			return issue, false
		}
	}
	return Diagnostic{}, true
}

// visitField counts union dispatch and skips references owned by another vertex.
//
// A cancelled context stops the walk with an empty diagnostic, which the caller replaces
// with the cancellation cause.
//
// Takes field (*FieldDeclaration) which supplies the field declaration.
// Takes depth (int) which counts intermediate record and union steps.
// Takes pathLength (int) which counts active records including the parent.
//
// Returns Diagnostic which describes the error or is empty on success.
// Returns bool which is true when validation succeeds.
func (w *graphWalk) visitField(ctx context.Context, field *FieldDeclaration, depth, pathLength int) (Diagnostic, bool) {
	w.fields++
	if w.fields%graphWalkCancellationInterval == 0 && ctx.Err() != nil {
		return Diagnostic{}, false
	}
	nextDepth := depth + 1
	expression := &field.Type
	if expression.Kind == TypeSlice {
		expression = expression.Element
	}
	steps := 1
	if expression != nil && expression.Kind == TypeNamed {
		if union, ok := w.schema.UnionByName(expression.Name); ok {
			nextDepth++
			steps += len(union.Variants)
		}
	}
	w.remaining -= steps
	w.schemaRemaining -= steps
	if w.remaining < 0 {
		return newErrorDiagnostic(CodeLimit, field.Position, "graph path expansion exceeds the layout limit"), false
	}
	if w.schemaRemaining < 0 {
		return newErrorDiagnostic(CodeLimit, field.Position, "graph path expansion across the schema exceeds the layout limit"), false
	}
	for target := range w.schema.FieldTargetRecords(field) {
		child := &w.schema.Records[target]
		if child.SCCIndex != w.component.ID || child.IsSCCAnchor || child.Graph == GraphShared {
			continue
		}
		if issue, ok := w.visit(ctx, target, nextDepth, pathLength+1); !ok {
			return issue, false
		}
	}
	return Diagnostic{}, true
}

// typeCost counts expanded fields and nesting when a struct is stored inline.
type typeCost struct {
	// fields counts expanded inline fields and union cases.
	fields int

	// depth measures the deepest nested type.
	depth int
}

// expansionBudget shares inline costs across declarations and counts repeated use.
type expansionBudget struct {
	// schema supplies declarations and resolved type indices.
	schema *Schema

	// costs caches expanded type costs by struct index.
	costs []typeCost

	// state tracks struct visits to avoid repeated expansion.
	state []uint8

	// remaining counts the available expansion steps.
	remaining int

	// maximum is the whole expansion budget.
	maximum int

	// maximumDepth limits type and struct nesting.
	maximumDepth int
}

// charge accounts for each use of a named type before lowering expands it.
//
// Takes expression (*TypeExpression) which describes the type expression.
//
// Returns bool which reports whether the expression fits the remaining budget.
func (b *expansionBudget) charge(expression *TypeExpression) bool {
	cost, ok := b.measure(expression, 0)
	if !ok || cost.fields > b.remaining {
		return false
	}
	b.remaining -= cost.fields
	return true
}

// measure computes the cost of an expression with a bounded recursion stack.
//
// Takes expression (*TypeExpression) which describes the type expression.
// Takes depth (int) which counts enclosing types.
//
// Returns typeCost which summarises expansion size and depth.
// Returns bool which reports whether the type fits the expansion limits.
func (b *expansionBudget) measure(expression *TypeExpression, depth int) (typeCost, bool) {
	if expression == nil {
		return typeCost{}, true
	}
	if depth > b.maximumDepth {
		return typeCost{}, false
	}
	cost := typeCost{fields: 1, depth: 1}
	if expression.Kind == TypeNamed {
		if index, ok := b.schema.structIndex[expression.Name]; ok {
			return b.measureStruct(index, depth)
		}
		if index, ok := b.schema.unionIndex[expression.Name]; ok {
			cost.fields += len(b.schema.Unions[index].Variants)
		}
	}
	for _, nested := range [...]*TypeExpression{expression.Element, expression.Key, expression.Value} {
		if nested == nil {
			continue
		}
		child, ok := b.measure(nested, depth+1)
		if !ok {
			return typeCost{}, false
		}
		cost.fields += child.fields
		cost.depth = max(cost.depth, child.depth+1)
	}
	return cost, cost.fields <= b.maximum && depth+cost.depth <= b.maximumDepth+1
}

// measureStruct caches each struct cost and leaves cycle reporting to layout.
//
// Takes index (int) which selects the struct declaration.
// Takes depth (int) which counts enclosing types.
//
// Returns typeCost which summarises expansion size and depth.
// Returns bool which reports whether the type fits the expansion limits.
func (b *expansionBudget) measureStruct(index, depth int) (typeCost, bool) {
	switch b.state[index] {
	case visitDone:
		cost := b.costs[index]
		return cost, depth+cost.depth <= b.maximumDepth+1
	case visitActive:
		return typeCost{}, true
	}
	b.state[index] = visitActive
	cost := typeCost{fields: 1, depth: 1}
	declaration := &b.schema.Structs[index]
	for fieldIndex := range declaration.Fields {
		child, ok := b.measure(&declaration.Fields[fieldIndex].Type, depth+1)
		if !ok || child.fields > b.maximum-cost.fields {
			return typeCost{}, false
		}
		cost.fields += child.fields
		cost.depth = max(cost.depth, child.depth+1)
	}
	b.state[index] = visitDone
	b.costs[index] = cost
	return cost, true
}

// checkUnions accounts for each union's payload types.
//
// Returns Diagnostic which describes the error or is empty on success.
// Returns bool which is true when validation succeeds.
func (b *expansionBudget) checkUnions(ctx context.Context) (Diagnostic, bool) {
	definition := b.schema
	for index := range definition.Unions {
		if ctx.Err() != nil {
			return Diagnostic{}, false
		}
		for variantIndex := range definition.Unions[index].Variants {
			variant := &definition.Unions[index].Variants[variantIndex]
			if !b.charge(variant.Payload) {
				return newErrorDiagnostic(CodeLimit, variant.Position, "union payload exceeds the layout limit"), false
			}
		}
	}

	return Diagnostic{}, true
}

// checkRecords accounts for inline fields and synthetic map sections.
//
// Returns Diagnostic which describes the error or is empty on success.
// Returns bool which is true when validation succeeds.
func (b *expansionBudget) checkRecords(ctx context.Context) (Diagnostic, bool) {
	definition := b.schema
	sections := len(definition.Records)
	for index := range definition.Records {
		if ctx.Err() != nil {
			return Diagnostic{}, false
		}
		for fieldIndex := range definition.Records[index].Fields {
			field := &definition.Records[index].Fields[fieldIndex]
			if !b.charge(&field.Type) {
				return newErrorDiagnostic(CodeLimit, field.Position, "field depth or expansion exceeds the layout limit"), false
			}
			if field.Type.Kind == TypeMap {
				sections++
			}
		}
	}
	if sections > maximumSections {
		return newErrorDiagnostic(CodeLimit, definition.Position, "record count exceeds available section IDs"), false
	}
	return Diagnostic{}, true
}

// checkExpansion rejects layouts that could exhaust section IDs or expand excessively.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns Diagnostic which describes the error or is empty on success.
// Returns bool which is true when validation succeeds.
func checkExpansion(ctx context.Context, definition *Schema) (Diagnostic, bool) {
	limits := definition.Limits.Normalised()
	budget := expansionBudget{
		schema:       definition,
		costs:        make([]typeCost, len(definition.Structs)),
		state:        make([]uint8, len(definition.Structs)),
		remaining:    limits.MaxTypeExpansion,
		maximum:      limits.MaxTypeExpansion,
		maximumDepth: limits.MaxTypeDepth,
	}
	for index := range definition.Structs {
		if ctx.Err() != nil {
			return Diagnostic{}, false
		}
		cost, ok := budget.measureStruct(index, 0)
		if !ok || cost.fields > budget.remaining {
			return newErrorDiagnostic(CodeLimit, definition.Structs[index].Position, "inline type depth or expansion exceeds the layout limit"), false
		}
		budget.remaining -= cost.fields
	}
	if problem, ok := budget.checkUnions(ctx); !ok {
		return problem, false
	}
	return budget.checkRecords(ctx)
}

// validateGraphWalks checks the emitter's depth and one-byte vertex kind limits.
//
// Takes walk (*graphWalk) which carries the schema-wide budget between groups.
// Takes component (*StronglyConnectedComponent) which supplies the recursive component to
// check.
//
// Returns Diagnostic which describes the error, or is empty on success or cancellation.
// Returns bool which is true when validation succeeds.
func validateGraphWalks(ctx context.Context, walk *graphWalk, component *StronglyConnectedComponent) (Diagnostic, bool) {
	definition := walk.schema
	walk.component = component
	walk.remaining = walk.perGroup
	vertices := 0
	for _, index := range component.Members {
		record := &definition.Records[index]
		if !record.IsSCCAnchor && record.Graph != GraphShared {
			continue
		}
		vertices++
		if vertices > maximumDAGVertices {
			return newErrorDiagnostic(CodeLimit, record.Position, "DAG vertex kinds exceed the byte range"), false
		}
		if issue, ok := walk.visit(ctx, index, 0, 0); !ok {
			return issue, false
		}
	}
	return Diagnostic{}, true
}

// normaliseLimit applies a default to a non-positive limit and caps it.
//
// Takes limit (int) which supplies the configured value.
// Takes fallback (int) which replaces a non-positive limit.
// Takes ceiling (int) which caps the result.
//
// Returns int which gives the effective limit.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LIMITS
//rocq:ensures fallback > 0 && fallback <= ceiling ==> result > 0 && result <= ceiling claim=P-SCHEMA-LIMITS
func normaliseLimit(limit, fallback, ceiling int) int {
	if limit <= 0 {
		return fallback
	}
	return min(limit, ceiling)
}
