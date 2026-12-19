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
	"go/ast"
	"go/token"
	"math"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

var (
	// errVerifierSpecOverflow reports a verifier spec table that outgrows uint16 indices.
	errVerifierSpecOverflow = errors.New("periwinkle: verifier spec table exceeds uint16 indices")
)

// dagEdgeInput carries the fields needed to construct one wire.DAGEdgeSpec literal.
type dagEdgeInput struct {
	// targetSlot names the target section slot constant, or is empty when unused.
	targetSlot string

	// kindName names the wire.DAGEdgeKind constant.
	kindName string

	// targetVertex gives the target vertex index or -1.
	targetVertex int

	// targetNode gives the target intermediate index or -1.
	targetNode int

	// fieldOffset locates the field within its record.
	fieldOffset uint32

	// minStride gives the epoch end stride, or 0 for epoch 0.
	minStride uint32

	// armStart gives the starting union arm index.
	armStart uint16

	// armCount gives the number of union arms.
	armCount uint16
}

// dagSpecBuilder accumulates edges and union arms while building a wire.DAGSpec.
type dagSpecBuilder struct {
	// emitter supplies the resolved schema and slot/ID helpers.
	emitter *emitter

	// component identifies the cyclic DAG strongly connected component.
	component *schema.StronglyConnectedComponent

	// vertexIndex maps vertex record names to their zero-based vertex indices.
	vertexIndex map[string]int

	// nodeIndex maps intermediate record names to their zero-based intermediate indices.
	nodeIndex map[string]int

	// edges accumulates wire.DAGEdgeSpec composite literals.
	edges []ast.Expr

	// arms accumulates wire.DAGUnionArm composite literals.
	arms []ast.Expr
}

// collectNodeSpecs builds wire.DAGNodeSpec literals for records and appends their edges.
//
// Takes records ([]*schema.RecordDeclaration) which lists the source records.
// Takes externalOnly (bool) which restricts collected edges to DAG vertices.
//
// Returns []ast.Expr which holds one wire.DAGNodeSpec per record.
func (b *dagSpecBuilder) collectNodeSpecs(records []*schema.RecordDeclaration, externalOnly bool) []ast.Expr {
	specs := make([]ast.Expr, 0, len(records))
	for _, record := range records {
		edgeStart, edgeCount := b.collectRecordEdges(record, externalOnly)
		specs = append(specs, dagNodeSpecExpr(b.emitter.slotConstant(&b.emitter.schema.Sections[record.Slot]), edgeStart, edgeCount))
	}
	return specs
}

// collectExternalSpecs collects wire.DAGNodeSpec literals for tables outside the
// component that directly reference a DAG vertex.
//
// Returns []ast.Expr which holds one wire.DAGNodeSpec per external source table.
func (b *dagSpecBuilder) collectExternalSpecs() []ast.Expr {
	var externalSpecs []ast.Expr
	for _, recordIndex := range b.emitter.schema.TopologicalRecordOrder {
		record := &b.emitter.schema.Records[recordIndex]
		if record.SCCIndex == b.component.ID || !b.emitter.recordHasDirectDAGExternalEdge(record, b.vertexIndex) {
			continue
		}
		edgeStart, edgeCount := b.collectRecordEdges(record, true)
		externalSpecs = append(externalSpecs, dagNodeSpecExpr(b.emitter.slotConstant(&b.emitter.schema.Sections[record.Slot]), edgeStart, edgeCount))
	}
	return externalSpecs
}

// collectRecordEdges appends all relevant edges of record and returns their slice range.
//
// Takes record (*schema.RecordDeclaration) which owns the fields.
// Takes externalOnly (bool) which restricts targets to DAG vertices.
//
// Returns start (uint16) which is the first edge index in b.edges.
// Returns count (uint16) which counts the edges appended for record.
func (b *dagSpecBuilder) collectRecordEdges(record *schema.RecordDeclaration, externalOnly bool) (start, count uint16) {
	first := len(b.edges)
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		if !b.fieldRelevant(field, externalOnly) {
			continue
		}
		if edgeExpr, ok := b.buildEdgeSpec(record, field, externalOnly); ok {
			b.edges = append(b.edges, edgeExpr)
		}
	}
	return b.emitter.specTableRange(first, len(b.edges), "DAG edge")
}

// fieldRelevant reports whether field contributes an edge to the DAG verifier spec.
//
// Takes field (*schema.FieldDeclaration) which declares the field.
// Takes externalOnly (bool) which selects external-root filtering.
//
// Returns bool which is true when field should be inspected for edges.
func (b *dagSpecBuilder) fieldRelevant(field *schema.FieldDeclaration, externalOnly bool) bool {
	if externalOnly {
		return !field.Deprecated && b.emitter.fieldTargetsVertex(field, b.vertexIndex)
	}
	return b.emitter.fieldInDAGWalk(field, b.component)
}

// buildEdgeSpec constructs one wire.DAGEdgeSpec literal for field when it targets the
// DAG.
//
// Takes record (*schema.RecordDeclaration) which owns field.
// Takes field (*schema.FieldDeclaration) which describes the outgoing edge.
// Takes externalOnly (bool) which restricts targets to DAG vertices.
//
// Returns ast.Expr which is the wire.DAGEdgeSpec composite literal.
// Returns bool which reports whether field emits an edge descriptor.
func (b *dagSpecBuilder) buildEdgeSpec(record *schema.RecordDeclaration, field *schema.FieldDeclaration, externalOnly bool) (ast.Expr, bool) {
	minStride := fieldEpochMinStride(record, field)
	switch field.Type.Kind {
	case schema.TypeNamed:
		return b.buildNamedEdgeSpec(field, minStride, externalOnly)
	case schema.TypeSlice, schema.TypeMap:
		return b.buildCollectionEdgeSpec(field, minStride, externalOnly)
	case schema.TypeScalar, schema.TypeString, schema.TypeBytes, schema.TypeArray, schema.TypeValue:
	}
	return nil, false
}

// buildNamedEdgeSpec constructs a wire.DAGEdgeSpec for a named record or union field.
//
// Takes field (*schema.FieldDeclaration) which declares the named field.
// Takes minStride (uint32) which gives the minimum record stride of the field.
// Takes externalOnly (bool) which restricts targets to DAG vertices.
//
// Returns ast.Expr which is the wire.DAGEdgeSpec composite literal.
// Returns bool which reports whether field emits an edge descriptor.
func (b *dagSpecBuilder) buildNamedEdgeSpec(field *schema.FieldDeclaration, minStride uint32, externalOnly bool) (ast.Expr, bool) {
	if target, ok := b.emitter.isRecord(field.Type.Name); ok {
		vertex, node, matched := resolveDAGTargets(target.Name, b.vertexIndex, b.nodeIndex, externalOnly)
		if !matched {
			return nil, false
		}
		return dagEdgeSpecExpr(dagEdgeInput{
			fieldOffset: field.Layout.Offset, minStride: minStride, targetSlot: "",
			armStart: 0, armCount: 0, targetVertex: vertex, targetNode: node, kindName: "DAGEdgeRef",
		}), true
	}
	if unionDeclaration, ok := b.emitter.isUnion(field.Type.Name); ok {
		armStart, armCount := b.emitter.appendDAGUnionArms(unionDeclaration, b.vertexIndex, b.nodeIndex, externalOnly, &b.arms)
		if armCount == 0 {
			return nil, false
		}
		return dagEdgeSpecExpr(dagEdgeInput{
			fieldOffset: field.Layout.Offset, minStride: minStride, targetSlot: "",
			armStart: armStart, armCount: armCount, targetVertex: -1, targetNode: -1, kindName: "DAGEdgeUnion",
		}), true
	}
	return nil, false
}

// buildCollectionEdgeSpec constructs a wire.DAGEdgeSpec for a slice or map field.
//
// Takes field (*schema.FieldDeclaration) which declares the collection field.
// Takes minStride (uint32) which gives the minimum record stride of the field.
// Takes externalOnly (bool) which restricts targets to DAG vertices.
//
// Returns ast.Expr which is the wire.DAGEdgeSpec composite literal.
// Returns bool which reports whether field emits an edge descriptor.
func (b *dagSpecBuilder) buildCollectionEdgeSpec(field *schema.FieldDeclaration, minStride uint32, externalOnly bool) (ast.Expr, bool) {
	targetSection, ok := b.emitter.schema.SectionByID(field.TargetSectionID)
	if !ok {
		return nil, false
	}
	targetSlot := b.emitter.slotConstant(targetSection)
	if edge, matched := b.buildUnionSliceEdgeSpec(field.Layout.Offset, minStride, targetSlot, targetSection, externalOnly); matched {
		return edge, true
	}
	if targetSection.Kind == wire.SectionKindFixedVector && targetSection.IsReferenceVector {
		return b.buildRefVectorEdgeSpec(field.Layout.Offset, minStride, targetSlot, targetSection)
	}
	if !externalOnly && targetSection.Kind == wire.SectionKindRecordTable && targetSection.RecordIndex >= 0 {
		target := &b.emitter.schema.Records[targetSection.RecordIndex]
		if nodeIndex, isNode := b.nodeIndex[target.Name]; isNode {
			return dagEdgeSpecExpr(dagEdgeInput{
				fieldOffset: field.Layout.Offset, minStride: minStride, targetSlot: targetSlot,
				armStart: 0, armCount: 0, targetVertex: -1, targetNode: nodeIndex, kindName: "DAGEdgeRecordSlice",
			}), true
		}
	}
	return nil, false
}

// buildUnionSliceEdgeSpec constructs a wire.DAGEdgeSpec when targetSection holds unions.
//
// Takes fieldOffset (uint32) which locates the slice field in its record.
// Takes minStride (uint32) which gives the minimum record stride of the field.
// Takes targetSlot (string) which names the union vector slot constant.
// Takes targetSection (*schema.ResolvedSection) which describes the slice section.
// Takes externalOnly (bool) which restricts targets to DAG vertices.
//
// Returns ast.Expr which is the wire.DAGEdgeSpec composite literal.
// Returns bool which reports whether targetSection is a matching union slice.
func (b *dagSpecBuilder) buildUnionSliceEdgeSpec(
	fieldOffset, minStride uint32,
	targetSlot string,
	targetSection *schema.ResolvedSection,
	externalOnly bool,
) (ast.Expr, bool) {
	armStart, armCount := b.emitter.unionSliceArms(targetSection, b.vertexIndex, b.nodeIndex, externalOnly, &b.arms)
	if armCount == 0 {
		return nil, false
	}
	return unionSliceEdgeSpecExpr(fieldOffset, minStride, targetSlot, armStart, armCount), true
}

// buildRefVectorEdgeSpec constructs a wire.DAGEdgeSpec for a reference vector targeting a
// DAG vertex.
//
// Takes fieldOffset (uint32) which locates the slice field in its record.
// Takes minStride (uint32) which gives the minimum record stride of the field.
// Takes targetSlot (string) which names the reference vector slot constant.
// Takes targetSection (*schema.ResolvedSection) which describes the reference vector.
//
// Returns ast.Expr which is the wire.DAGEdgeSpec composite literal.
// Returns bool which reports whether the vector targets a DAG vertex.
func (b *dagSpecBuilder) buildRefVectorEdgeSpec(
	fieldOffset, minStride uint32,
	targetSlot string,
	targetSection *schema.ResolvedSection,
) (ast.Expr, bool) {
	target, exists := b.emitter.recordBySectionID(targetSection.ReferenceTargetSectionID)
	if !exists {
		return nil, false
	}
	vertexIndex, isVertex := b.vertexIndex[target.Name]
	if !isVertex {
		return nil, false
	}
	return dagEdgeSpecExpr(dagEdgeInput{
		fieldOffset: fieldOffset, minStride: minStride, targetSlot: targetSlot,
		armStart: 0, armCount: 0, targetVertex: vertexIndex, targetNode: -1, kindName: "DAGEdgeRefVectorSlice",
	}), true
}

// dagHelperName names one generated graph verification helper.
//
// Takes tier (string) which selects the helper, or is empty for the entry point.
// Takes anchorName (string) which names the recursive record in generated helpers.
//
// Returns string which names the generated helper.
func (e *emitter) dagHelperName(tier, anchorName string) string {
	return e.internalSymbol("VerifyDAG" + tier + "_" + anchorName)
}

// emitCyclicComponentVerifiers generates checks for recursive trees and directed graphs.
func (e *emitter) emitCyclicComponentVerifiers() {
	for index := range e.schema.SCCs {
		component := &e.schema.SCCs[index]
		if !component.IsCyclic {
			continue
		}
		switch component.AnchorGraph {
		case schema.GraphTree:
			e.emitTreeComponentVerifier(component)
		case schema.GraphDAG:
			e.emitDAGComponentVerifier(component)
		case schema.GraphOwned, schema.GraphShared:
		}
	}
}

// dagVertexRecords finds the record types that act as vertices in a recursive graph.
//
// The component must identify an anchor and intermediate records in the resolved schema.
// An invalid record index causes a panic.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
//
// Returns []*schema.RecordDeclaration which starts with the anchor and borrows the
// records from the schema.
func (e *emitter) dagVertexRecords(component *schema.StronglyConnectedComponent) []*schema.RecordDeclaration {
	vertices := make([]*schema.RecordDeclaration, 0, 1+len(component.Intermediates))
	vertices = append(vertices, &e.schema.Records[component.AnchorRecord])
	for _, intermediateIndex := range component.Intermediates {
		record := &e.schema.Records[intermediateIndex]
		if record.Graph == schema.GraphShared {
			vertices = append(vertices, record)
		}
	}
	return vertices
}

// emitDAGComponentVerifier emits a static wire.DAGSpec and delegates verification to
// wire.VerifyDAG.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
func (e *emitter) emitDAGComponentVerifier(component *schema.StronglyConnectedComponent) {
	vertices := e.dagVertexRecords(component)
	anchor := vertices[0]
	builder, intermediates := e.newDAGSpecBuilder(component, vertices)

	vertexSpecs := builder.collectNodeSpecs(vertices, false)
	intermediateSpecs := builder.collectNodeSpecs(intermediates, false)
	externalSpecs := builder.collectExternalSpecs()

	specName := e.internalSymbol("DAGSpec_" + anchor.Name)
	e.emitDAGSpecVar(specName, anchor, vertexSpecs, intermediateSpecs, externalSpecs, builder)
	e.emitDAGVerifyWrapper(anchor.Name, specName)
}

// newDAGSpecBuilder builds vertex and intermediate index maps for component.
//
// Takes component (*schema.StronglyConnectedComponent) which identifies the DAG.
// Takes vertices ([]*schema.RecordDeclaration) which lists DAG vertices in order.
//
// Returns *dagSpecBuilder which is ready to collect edges.
// Returns []*schema.RecordDeclaration which lists intermediate records in walk order.
func (e *emitter) newDAGSpecBuilder(
	component *schema.StronglyConnectedComponent,
	vertices []*schema.RecordDeclaration,
) (*dagSpecBuilder, []*schema.RecordDeclaration) {
	vertexIndex := make(map[string]int, len(vertices))
	for index, record := range vertices {
		vertexIndex[record.Name] = index
	}
	var intermediates []*schema.RecordDeclaration
	nodeIndex := make(map[string]int, len(component.Intermediates))
	for _, intermediateIndex := range component.Intermediates {
		record := &e.schema.Records[intermediateIndex]
		if record.Graph == schema.GraphShared || !e.recordInDAGWalk(component, record) {
			continue
		}
		nodeIndex[record.Name] = len(intermediates)
		intermediates = append(intermediates, record)
	}
	return &dagSpecBuilder{
		emitter:     e,
		component:   component,
		vertexIndex: vertexIndex,
		nodeIndex:   nodeIndex,
		edges:       nil,
		arms:        nil,
	}, intermediates
}

// emitDAGSpecVar declares the static wire.DAGSpec variable for one cyclic component.
//
// Takes specName (string) which names the emitted variable.
// Takes anchor (*schema.RecordDeclaration) which anchors the DAG component.
// Takes vertexSpecs ([]ast.Expr) which lists vertex node specs.
// Takes intermediateSpecs ([]ast.Expr) which lists intermediate node specs.
// Takes externalSpecs ([]ast.Expr) which lists external source node specs.
// Takes builder (*dagSpecBuilder) which holds collected edges and union arms.
func (e *emitter) emitDAGSpecVar(
	specName string,
	anchor *schema.RecordDeclaration,
	vertexSpecs, intermediateSpecs, externalSpecs []ast.Expr,
	builder *dagSpecBuilder,
) {
	anchorSection := &e.schema.Sections[anchor.Slot]
	specFields := []ast.Expr{
		keyed(identifier("Vertices"), composite(arrayOf(nil, selector(wireID, "DAGNodeSpec")), vertexSpecs...)),
	}
	if len(intermediateSpecs) > 0 {
		specFields = append(specFields, keyed(identifier("Intermediates"), composite(arrayOf(nil, selector(wireID, "DAGNodeSpec")), intermediateSpecs...)))
	}
	if len(externalSpecs) > 0 {
		specFields = append(specFields, keyed(identifier("ExternalSources"), composite(arrayOf(nil, selector(wireID, "DAGNodeSpec")), externalSpecs...)))
	}
	if len(builder.edges) > 0 {
		specFields = append(specFields, keyed(identifier("Edges"), composite(arrayOf(nil, selector(wireID, "DAGEdgeSpec")), builder.edges...)))
	}
	if len(builder.arms) > 0 {
		specFields = append(specFields, keyed(identifier("UnionArms"), composite(arrayOf(nil, selector(wireID, "DAGUnionArm")), builder.arms...)))
	}
	specFields = append(specFields, keyed(identifier("AnchorSectionID"), identifier(e.sectionIDConstant(anchorSection))))
	if anchor.IsRoot {
		specFields = append(specFields, keyed(identifier("AnchorIsRoot"), trueID))
	}
	e.group(token.VAR)
	e.valueSpecification(specName, nil, composite(selector(wireID, "DAGSpec"), specFields...))
	e.end()
}

// emitDAGVerifyWrapper emits the thin pwkVerifyDAG_<Anchor> function delegating to
// wire.VerifyDAG.
//
// Takes anchorName (string) which names the DAG anchor record.
// Takes specName (string) which names the static wire.DAGSpec variable.
func (e *emitter) emitDAGVerifyWrapper(anchorName, specName string) {
	slotCount := e.symbolSlotCount()
	sectionMetadata := e.symbolSectionMetadata()
	e.directive(noInlineDirective)
	e.beginFunction(
		e.dagHelperName("", anchorName), nil,
		signature(
			parameters(parameterBuffer(), parameterLimitsPointer(), parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))), sectionsID.Name), parameterDiagnostic()),
			parameters(parameter(errorID)),
		),
	)
	e.add(giveBack(invoke(
		selector(wireID, "VerifyDAG"),
		bufferID, limitsID, sliceOf(sectionsID, nil, nil), unary(token.AND, identifier(specName)), diagnosticID,
	)))
	e.end()
}

// appendDAGUnionArms appends wire.DAGUnionArm literals for record variants that target a
// DAG vertex or intermediate.
//
// Takes unionDeclaration (*schema.UnionDeclaration) which declares the variants.
// Takes vertexIndexByRecord (map[string]int) which maps vertex names to indices.
// Takes nodeIndexByRecord (map[string]int) which maps intermediate names to indices.
// Takes externalOnly (bool) which restricts targets to graph vertices.
// Takes arms (*[]ast.Expr) which receives emitted wire.DAGUnionArm literals.
//
// Returns start (uint16) which is the starting index in arms.
// Returns count (uint16) which is the number of arms appended, or zero after recording an
// error when the table outgrows uint16 indices.
func (e *emitter) appendDAGUnionArms(
	unionDeclaration *schema.UnionDeclaration,
	vertexIndexByRecord map[string]int,
	nodeIndexByRecord map[string]int,
	externalOnly bool,
	arms *[]ast.Expr,
) (start, count uint16) {
	first := len(*arms)
	for index := range unionDeclaration.Variants {
		variant := &unionDeclaration.Variants[index]
		if variant.PayloadKind != schema.UnionPayloadRecord || variant.Payload == nil {
			continue
		}
		vertex, node, matched := resolveDAGTargets(variant.Payload.Name, vertexIndexByRecord, nodeIndexByRecord, externalOnly)
		if !matched {
			continue
		}
		*arms = append(*arms, dagUnionArmExpr(vertex, node, variant.Tag))
	}
	return e.specTableRange(first, len(*arms), "DAG union arm")
}

// unionSliceArms appends the DAG arms of the union element type of a union slice section.
//
// Takes targetSection (*schema.ResolvedSection) which describes the slice section.
// Takes vertexIndexByRecord (map[string]int) which maps vertex names to indices.
// Takes nodeIndexByRecord (map[string]int) which maps intermediate names to indices.
// Takes externalOnly (bool) which restricts targets to graph vertices.
// Takes arms (*[]ast.Expr) which receives emitted wire.DAGUnionArm literals.
//
// Returns start (uint16) which is the starting index in arms.
// Returns count (uint16) which is zero when the section holds no matching union.
func (e *emitter) unionSliceArms(
	targetSection *schema.ResolvedSection,
	vertexIndexByRecord, nodeIndexByRecord map[string]int,
	externalOnly bool,
	arms *[]ast.Expr,
) (start, count uint16) {
	if targetSection.ElementType == nil || targetSection.ElementType.Kind != schema.TypeNamed {
		return 0, 0
	}
	unionDeclaration, found := e.isUnion(targetSection.ElementType.Name)
	if !found {
		return 0, 0
	}
	return e.appendDAGUnionArms(unionDeclaration, vertexIndexByRecord, nodeIndexByRecord, externalOnly, arms)
}

// specTableRange converts a [first, end) range of a verifier spec table to uint16 start
// and count values.
//
// The wire spec tables index entries with uint16. A range that does not fit records a
// wrapped errVerifierSpecOverflow so that generation fails instead of emitting wrong
// indices.
//
// Takes first (int) which is the index of the first entry in the range.
// Takes end (int) which is one past the last entry in the range.
// Takes table (string) which names the table for the error message.
//
// Returns start (uint16) which is first, or zero after an error.
// Returns count (uint16) which is end minus first, or zero after an error.
func (e *emitter) specTableRange(first, end int, table string) (start, count uint16) {
	if first < 0 || first > math.MaxUint16 || end < 0 || end > math.MaxUint16 || end < first {
		e.failWith(fmt.Errorf("%w: %s table range [%d, %d)", errVerifierSpecOverflow, table, first, end))
		return 0, 0
	}
	start, last := uint16(first), uint16(end)
	return start, last - start
}

// fieldEpochMinStride returns the minimum record stride required for field, or 0 for
// epoch 0.
//
// Takes record (*schema.RecordDeclaration) which owns field.
// Takes field (*schema.FieldDeclaration) which declares the field.
//
// Returns uint32 which is 0 for epoch 0 or the end offset of field.Since.
func fieldEpochMinStride(record *schema.RecordDeclaration, field *schema.FieldDeclaration) uint32 {
	if field.Since > 0 {
		return record.Epochs[field.Since].EndOffset
	}
	return 0
}

// resolveDAGTargets looks up a record name in the vertex and intermediate tables.
//
// Takes name (string) which is the target record name.
// Takes vertexIndexByRecord (map[string]int) which maps vertex names to indices.
// Takes nodeIndexByRecord (map[string]int) which maps intermediate names to indices.
// Takes externalOnly (bool) which ignores intermediate records when true.
//
// Returns int which is the vertex index or -1.
// Returns int which is the intermediate index or -1.
// Returns bool which reports whether an eligible target matched name.
func resolveDAGTargets(name string, vertexIndexByRecord, nodeIndexByRecord map[string]int, externalOnly bool) (vertex, node int, ok bool) {
	if index, found := vertexIndexByRecord[name]; found {
		return index, -1, true
	}
	if !externalOnly {
		if index, found := nodeIndexByRecord[name]; found {
			return -1, index, true
		}
	}
	return -1, -1, false
}

// dagNodeSpecExpr builds a wire.DAGNodeSpec composite literal.
//
// Takes slotConstant (string) which names the section slot constant.
// Takes edgeStart (uint16) which gives the starting edge index.
// Takes edgeCount (uint16) which gives the outgoing edge count.
//
// Returns ast.Expr which constructs the wire.DAGNodeSpec entry.
func dagNodeSpecExpr(slotConstant string, edgeStart, edgeCount uint16) ast.Expr {
	return composite(
		nil,
		keyed(identifier("Slot"), identifier(slotConstant)),
		keyed(identifier("EdgeStart"), integer(edgeStart)),
		keyed(identifier("EdgeCount"), integer(edgeCount)),
	)
}

// dagEdgeSpecExpr builds a wire.DAGEdgeSpec composite literal with explicit signed target
// indices so -1 is never confused with index 0.
//
// Takes input (dagEdgeInput) which supplies all edge descriptor fields.
//
// Returns ast.Expr which constructs the wire.DAGEdgeSpec entry.
func dagEdgeSpecExpr(input dagEdgeInput) ast.Expr {
	fields := []ast.Expr{
		keyed(identifier("FieldOffset"), integer(input.fieldOffset)),
	}
	if input.minStride > 0 {
		fields = append(fields, keyed(identifier("MinStride"), integer(input.minStride)))
	}
	if input.targetSlot != "" {
		fields = append(fields, keyed(identifier("TargetSlot"), identifier(input.targetSlot)))
	}
	if input.armCount > 0 {
		fields = append(fields, keyed(identifier("ArmStart"), integer(input.armStart)), keyed(identifier("ArmCount"), integer(input.armCount)))
	}
	fields = append(
		fields,
		keyed(identifier("TargetVertex"), signedIntExpr(input.targetVertex)),
		keyed(identifier("TargetNode"), signedIntExpr(input.targetNode)),
		keyed(identifier("Kind"), selector(wireID, input.kindName)),
	)
	return composite(nil, fields...)
}

// dagUnionArmExpr builds a wire.DAGUnionArm composite literal.
//
// Takes targetVertex (int) which gives the target vertex index or -1.
// Takes targetNode (int) which gives the target intermediate index or -1.
// Takes tag (uint8) which gives the union discriminant byte.
//
// Returns ast.Expr which constructs the wire.DAGUnionArm entry.
func dagUnionArmExpr(targetVertex, targetNode int, tag uint8) ast.Expr {
	return composite(
		nil,
		keyed(identifier("TargetVertex"), signedIntExpr(targetVertex)),
		keyed(identifier("TargetNode"), signedIntExpr(targetNode)),
		keyed(identifier("Tag"), integer(tag)),
	)
}

// signedIntExpr formats a signed integer literal (including negative values).
//
// Takes value (int) which is the integer to format.
//
// Returns ast.Expr which evaluates to value.
func signedIntExpr(value int) ast.Expr {
	if value < 0 {
		return unary(token.SUB, integer(-value))
	}
	return integer(value)
}

// unionSliceEdgeSpecExpr builds a wire.DAGEdgeSpec literal for a union slice edge.
//
// Takes fieldOffset (uint32) which locates the slice field in its record.
// Takes minStride (uint32) which gives the minimum record stride of the field.
// Takes targetSlot (string) which names the union vector slot constant.
// Takes armStart (uint16) which is the first arm index.
// Takes armCount (uint16) which counts the arms.
//
// Returns ast.Expr which is the wire.DAGEdgeSpec composite literal.
func unionSliceEdgeSpecExpr(fieldOffset, minStride uint32, targetSlot string, armStart, armCount uint16) ast.Expr {
	return dagEdgeSpecExpr(dagEdgeInput{
		fieldOffset: fieldOffset, minStride: minStride, targetSlot: targetSlot,
		armStart: armStart, armCount: armCount, targetVertex: -1, targetNode: -1, kindName: "DAGEdgeUnionSlice",
	})
}
