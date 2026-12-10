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
	"piko.sh/periwinkle/wire"
)

// treeSpecBuilder accumulates edges and union arms while building a wire.TreeSpec.
type treeSpecBuilder struct {
	// emitter supplies the resolved schema and slot/ID helpers.
	emitter *emitter

	// component identifies the cyclic tree strongly connected component.
	component *schema.StronglyConnectedComponent

	// anchorVertexMap maps the tree anchor name to vertex 0.
	anchorVertexMap map[string]int

	// nodeIndex maps intermediate record names to their zero-based intermediate indices.
	nodeIndex map[string]int

	// edges accumulates wire.DAGEdgeSpec composite literals.
	edges []ast.Expr

	// arms accumulates wire.DAGUnionArm composite literals.
	arms []ast.Expr
}

// collectIntermediates builds intermediate node specs and section IDs for intermediates.
//
// Takes intermediates ([]*schema.RecordDeclaration) which lists intermediate records.
//
// Returns specs ([]ast.Expr) which lists wire.DAGNodeSpec literals.
// Returns sectionIDs ([]ast.Expr) which lists intermediate section ID constants.
func (b *treeSpecBuilder) collectIntermediates(intermediates []*schema.RecordDeclaration) (specs, sectionIDs []ast.Expr) {
	specs = make([]ast.Expr, 0, len(intermediates))
	sectionIDs = make([]ast.Expr, 0, len(intermediates))
	for _, record := range intermediates {
		edgeStart, edgeCount := b.collectEdges(record)
		section := &b.emitter.schema.Sections[record.Slot]
		specs = append(specs, dagNodeSpecExpr(b.emitter.slotConstant(section), edgeStart, edgeCount))
		sectionIDs = append(sectionIDs, identifier(b.emitter.sectionIDConstant(section)))
	}
	return specs, sectionIDs
}

// collectEdges appends all tree-component edges of record and returns their slice range.
//
// Takes record (*schema.RecordDeclaration) which owns the fields.
//
// Returns start (uint16) which is the first edge index in b.edges.
// Returns count (uint16) which counts the edges appended for record.
func (b *treeSpecBuilder) collectEdges(record *schema.RecordDeclaration) (start, count uint16) {
	start = safeUint16(len(b.edges))
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		if field.Deprecated || !b.emitter.fieldReachesCyclicComponent(field, b.component.ID) {
			continue
		}
		if edgeExpr, ok := b.buildEdgeSpec(record, field); ok {
			b.edges = append(b.edges, edgeExpr)
		}
	}
	return start, safeUint16(len(b.edges)) - start
}

// buildEdgeSpec constructs one wire.DAGEdgeSpec literal for a tree component field.
//
// Takes record (*schema.RecordDeclaration) which owns field.
// Takes field (*schema.FieldDeclaration) which describes the outgoing edge.
//
// Returns ast.Expr which is the wire.DAGEdgeSpec composite literal.
// Returns bool which reports whether field emits an edge descriptor.
func (b *treeSpecBuilder) buildEdgeSpec(record *schema.RecordDeclaration, field *schema.FieldDeclaration) (ast.Expr, bool) {
	minStride := fieldEpochMinStride(record, field)
	switch field.Type.Kind {
	case schema.TypeNamed:
		return b.buildNamedEdgeSpec(field, minStride)
	case schema.TypeSlice, schema.TypeMap:
		return b.buildCollectionEdgeSpec(field, minStride)
	case schema.TypeScalar, schema.TypeString, schema.TypeBytes, schema.TypeArray:
	}
	return nil, false
}

// buildNamedEdgeSpec constructs a wire.DAGEdgeSpec for a named record or union field.
//
// Takes field (*schema.FieldDeclaration) which declares the named field.
// Takes minStride (uint32) which gives the minimum record stride for this field.
//
// Returns ast.Expr which is the wire.DAGEdgeSpec composite literal.
// Returns bool which reports whether field emits an edge descriptor.
func (b *treeSpecBuilder) buildNamedEdgeSpec(field *schema.FieldDeclaration, minStride uint32) (ast.Expr, bool) {
	if target, ok := b.emitter.isRecord(field.Type.Name); ok && target.SCCIndex == b.component.ID {
		vertex, node, matched := resolveDAGTargets(target.Name, b.anchorVertexMap, b.nodeIndex, false)
		if !matched {
			return nil, false
		}
		return dagEdgeSpecExpr(dagEdgeInput{
			fieldOffset: field.Layout.Offset, minStride: minStride, targetSlot: "",
			armStart: 0, armCount: 0, targetVertex: vertex, targetNode: node, kindName: "DAGEdgeRef",
		}), true
	}
	if unionDeclaration, ok := b.emitter.isUnion(field.Type.Name); ok {
		armStart, armCount := appendDAGUnionArms(unionDeclaration, b.anchorVertexMap, b.nodeIndex, false, &b.arms)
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

// buildCollectionEdgeSpec constructs a wire.DAGEdgeSpec for a slice or map field in a
// tree component.
//
// Takes field (*schema.FieldDeclaration) which declares the collection field.
// Takes minStride (uint32) which gives the minimum record stride for this field.
//
// Returns ast.Expr which is the wire.DAGEdgeSpec composite literal.
// Returns bool which reports whether field emits an edge descriptor.
func (b *treeSpecBuilder) buildCollectionEdgeSpec(field *schema.FieldDeclaration, minStride uint32) (ast.Expr, bool) {
	targetSection, ok := b.emitter.schema.SectionByID(field.TargetSectionID)
	if !ok {
		return nil, false
	}
	targetSlot := b.emitter.slotConstant(targetSection)
	if edge, matched := b.buildRecordSliceEdgeSpec(field.Layout.Offset, minStride, targetSlot, targetSection); matched {
		return edge, true
	}
	return b.buildUnionSliceEdgeSpec(field.Layout.Offset, minStride, targetSlot, targetSection)
}

// buildRecordSliceEdgeSpec constructs a wire.DAGEdgeSpec when targetSection is an owned
// record table inside the tree component.
//
// Takes fieldOffset (uint32) which locates the slice field in its record.
// Takes minStride (uint32) which gives the minimum record stride for this field.
// Takes targetSlot (string) which names the record table slot constant.
// Takes targetSection (*schema.ResolvedSection) which describes the slice section.
//
// Returns ast.Expr which is the wire.DAGEdgeSpec composite literal.
// Returns bool which reports whether targetSection targets the tree component.
func (b *treeSpecBuilder) buildRecordSliceEdgeSpec(
	fieldOffset, minStride uint32,
	targetSlot string,
	targetSection *schema.ResolvedSection,
) (ast.Expr, bool) {
	if targetSection.Kind != wire.SectionKindRecordTable || targetSection.RecordIndex < 0 {
		return nil, false
	}
	target := &b.emitter.schema.Records[targetSection.RecordIndex]
	if target.SCCIndex != b.component.ID {
		return nil, false
	}
	vertex, node, matched := resolveDAGTargets(target.Name, b.anchorVertexMap, b.nodeIndex, false)
	if !matched {
		return nil, false
	}
	return dagEdgeSpecExpr(dagEdgeInput{
		fieldOffset: fieldOffset, minStride: minStride, targetSlot: targetSlot,
		armStart: 0, armCount: 0, targetVertex: vertex, targetNode: node, kindName: "DAGEdgeRecordSlice",
	}), true
}

// buildUnionSliceEdgeSpec constructs a wire.DAGEdgeSpec when targetSection holds unions
// targeting the tree component.
//
// Takes fieldOffset (uint32) which locates the slice field in its record.
// Takes minStride (uint32) which gives the minimum record stride for this field.
// Takes targetSlot (string) which names the union vector slot constant.
// Takes targetSection (*schema.ResolvedSection) which describes the slice section.
//
// Returns ast.Expr which is the wire.DAGEdgeSpec composite literal.
// Returns bool which reports whether targetSection is a matching union slice.
func (b *treeSpecBuilder) buildUnionSliceEdgeSpec(
	fieldOffset, minStride uint32,
	targetSlot string,
	targetSection *schema.ResolvedSection,
) (ast.Expr, bool) {
	if targetSection.ElementType == nil || targetSection.ElementType.Kind != schema.TypeNamed {
		return nil, false
	}
	unionDeclaration, found := b.emitter.isUnion(targetSection.ElementType.Name)
	if !found {
		return nil, false
	}
	armStart, armCount := appendDAGUnionArms(unionDeclaration, b.anchorVertexMap, b.nodeIndex, false, &b.arms)
	if armCount == 0 {
		return nil, false
	}
	return dagEdgeSpecExpr(dagEdgeInput{
		fieldOffset: fieldOffset, minStride: minStride, targetSlot: targetSlot,
		armStart: armStart, armCount: armCount, targetVertex: -1, targetNode: -1, kindName: "DAGEdgeUnionSlice",
	}), true
}

// emitTreeComponentVerifier emits a static wire.TreeSpec and delegates breadth-first
// verification to wire.VerifyTree.
//
// Takes component (*schema.StronglyConnectedComponent) which groups recursive records.
func (e *emitter) emitTreeComponentVerifier(component *schema.StronglyConnectedComponent) {
	anchor := &e.schema.Records[component.AnchorRecord]
	builder, intermediates := e.newTreeSpecBuilder(component, anchor)

	anchorEdgeStart, anchorEdgeCount := builder.collectEdges(anchor)
	intermediateSpecs, intermediateSectionIDs := builder.collectIntermediates(intermediates)

	specName := e.internalSymbol("TreeSpec_" + anchor.Name)
	e.emitTreeSpecVar(specName, anchor, anchorEdgeStart, anchorEdgeCount, intermediateSpecs, intermediateSectionIDs, builder)
	e.emitTreeVerifyWrapper(anchor.Name, specName)
}

// newTreeSpecBuilder builds anchor and intermediate index maps for component.
//
// Takes component (*schema.StronglyConnectedComponent) which identifies the tree.
// Takes anchor (*schema.RecordDeclaration) which anchors the tree component.
//
// Returns *treeSpecBuilder ready to collect edges.
// Returns []*schema.RecordDeclaration which lists intermediate records in declaration
// order.
func (e *emitter) newTreeSpecBuilder(
	component *schema.StronglyConnectedComponent,
	anchor *schema.RecordDeclaration,
) (*treeSpecBuilder, []*schema.RecordDeclaration) {
	nodeIndex := make(map[string]int, len(component.Intermediates))
	intermediates := make([]*schema.RecordDeclaration, 0, len(component.Intermediates))
	for _, intermediateIndex := range component.Intermediates {
		record := &e.schema.Records[intermediateIndex]
		nodeIndex[record.Name] = len(intermediates)
		intermediates = append(intermediates, record)
	}
	return &treeSpecBuilder{
		emitter:         e,
		component:       component,
		anchorVertexMap: map[string]int{anchor.Name: 0},
		nodeIndex:       nodeIndex,
		edges:           nil,
		arms:            nil,
	}, intermediates
}

// emitTreeSpecVar declares the static wire.TreeSpec variable for one cyclic tree.
//
// Takes specName (string) which names the emitted variable.
// Takes anchor (*schema.RecordDeclaration) which anchors the tree component.
// Takes anchorEdgeStart (uint16) which gives the anchor's first edge index.
// Takes anchorEdgeCount (uint16) which counts the anchor's outgoing edges.
// Takes intermediateSpecs ([]ast.Expr) which lists intermediate node specs.
// Takes intermediateSectionIDs ([]ast.Expr) which lists intermediate section IDs.
// Takes builder (*treeSpecBuilder) which holds collected edges and union arms.
func (e *emitter) emitTreeSpecVar(
	specName string,
	anchor *schema.RecordDeclaration,
	anchorEdgeStart, anchorEdgeCount uint16,
	intermediateSpecs, intermediateSectionIDs []ast.Expr,
	builder *treeSpecBuilder,
) {
	anchorSection := &e.schema.Sections[anchor.Slot]
	var specFields []ast.Expr
	if len(intermediateSpecs) > 0 {
		specFields = append(
			specFields,
			keyed(identifier("Intermediates"), composite(arrayOf(nil, selector(wireID, "DAGNodeSpec")), intermediateSpecs...)),
			keyed(identifier("IntermediateSectionIDs"), composite(arrayOf(nil, uint16ID), intermediateSectionIDs...)),
		)
	}
	if len(builder.edges) > 0 {
		specFields = append(specFields, keyed(identifier("Edges"), composite(arrayOf(nil, selector(wireID, "DAGEdgeSpec")), builder.edges...)))
	}
	if len(builder.arms) > 0 {
		specFields = append(specFields, keyed(identifier("UnionArms"), composite(arrayOf(nil, selector(wireID, "DAGUnionArm")), builder.arms...)))
	}
	specFields = e.appendTreeSortKeyFields(specFields, anchor)
	specFields = append(
		specFields,
		keyed(identifier("AnchorSlot"), identifier(e.slotConstant(anchorSection))),
		keyed(identifier("AnchorSectionID"), identifier(e.sectionIDConstant(anchorSection))),
		keyed(identifier("AnchorEdgeStart"), integer(anchorEdgeStart)),
		keyed(identifier("AnchorEdgeCount"), integer(anchorEdgeCount)),
	)
	e.group(token.VAR)
	e.valueSpecification(specName, nil, composite(selector(wireID, "TreeSpec"), specFields...))
	e.end()
}

// appendTreeSortKeyFields adds the sort key metadata for a sorted tree anchor.
//
// An unsupported key type fails generation because Find and LowerBound require verified
// sort order.
//
// Takes specFields ([]ast.Expr) which holds existing TreeSpec fields.
// Takes anchor (*schema.RecordDeclaration) which declares the tree anchor.
//
// Returns []ast.Expr which holds specFields extended with sort-key metadata if sorted.
func (e *emitter) appendTreeSortKeyFields(specFields []ast.Expr, anchor *schema.RecordDeclaration) []ast.Expr {
	if anchor.SortedBy == "" || anchor.SortedByFieldIndex < 0 {
		return specFields
	}
	keyField := &anchor.Fields[anchor.SortedByFieldIndex]
	kindName := e.sortKeyKindName(keyField)
	if kindName == "" {
		e.fail("unsupported @sorted_by key type on tree anchor " + anchor.Name)
		return specFields
	}
	return append(
		specFields,
		keyed(identifier("AnchorSortKeyOffset"), integer(keyField.Layout.Offset)),
		keyed(identifier("AnchorSortKeySize"), integer(keyField.Layout.Size)),
		keyed(identifier("AnchorSortKeySince"), integer(keyField.Since)),
		keyed(identifier("AnchorSortKeyKind"), selector(wireID, kindName)),
	)
}

// emitTreeVerifyWrapper emits pwkVerifyTree_<Anchor> delegating to wire.VerifyTree.
//
// Takes anchorName (string) which names the tree anchor record.
// Takes specName (string) which names the static wire.TreeSpec variable.
func (e *emitter) emitTreeVerifyWrapper(anchorName, specName string) {
	slotCount := e.symbolSlotCount()
	sectionMetadata := e.symbolSectionMetadata()
	e.directive(noInlineDirective)
	e.beginFunction(
		e.internalSymbol("VerifyTree_"+anchorName), nil,
		signature(
			parameters(parameterBuffer(), parameterLimitsPointer(), parameter(pointerTo(arrayOf(identifier(slotCount), identifier(sectionMetadata))), sectionsID.Name),
				parameter(uint64ID, externalCountID.Name), parameterDiagnostic()),
			parameters(parameter(errorID)),
		),
	)
	e.add(giveBack(invoke(
		selector(wireID, "VerifyTree"),
		bufferID, limitsID, sliceOf(sectionsID, nil, nil), externalCountID, unary(token.AND, identifier(specName)), diagnosticID,
	)))
	e.end()
}

// sortKeyKindName maps a sort-key field to its wire.SortKeyKind constant name.
//
// Takes keyField (*schema.FieldDeclaration) which declares the sort key.
//
// Returns string which names the wire.SortKey* constant, or empty when unsupported.
func (e *emitter) sortKeyKindName(keyField *schema.FieldDeclaration) string {
	switch keyField.Type.Kind {
	case schema.TypeString:
		return "SortKeyString"
	case schema.TypeScalar:
		return scalarSortKeyKindName(keyField.Type.Scalar)
	case schema.TypeNamed:
		if enumDeclaration, ok := e.isEnum(keyField.Type.Name); ok {
			return scalarSortKeyKindName(enumDeclaration.Underlying)
		}
	case schema.TypeBytes, schema.TypeArray, schema.TypeSlice, schema.TypeMap:
	}
	return ""
}

// scalarSortKeyKindName maps a scalar kind to its wire.SortKeyKind constant name.
//
// Takes kind (schema.ScalarKind) which identifies the scalar representation.
//
// Returns string which names the wire.SortKey* constant, or empty when unsupported.
func scalarSortKeyKindName(kind schema.ScalarKind) string {
	switch kind {
	case schema.ScalarBool:
		return "SortKeyBool"
	case schema.ScalarU8:
		return "SortKeyU8"
	case schema.ScalarI8:
		return "SortKeyI8"
	case schema.ScalarU16:
		return "SortKeyU16"
	case schema.ScalarI16:
		return "SortKeyI16"
	case schema.ScalarU32:
		return "SortKeyU32"
	case schema.ScalarI32:
		return "SortKeyI32"
	case schema.ScalarU64:
		return "SortKeyU64"
	case schema.ScalarI64:
		return "SortKeyI64"
	case schema.ScalarF32:
		return "SortKeyF32"
	case schema.ScalarF64:
		return "SortKeyF64"
	case schema.ScalarNone:
		return ""
	}
	return ""
}
