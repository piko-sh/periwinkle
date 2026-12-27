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

package wire

// graphLayout checks a graph description once, before the graph walk.
//
// A verified directory alone does not show that the generated slots, edge windows and
// field widths fit this buffer.
type graphLayout struct {
	// sections holds the verified directory metadata by slot.
	sections []SectionMeta

	// intermediates lists the tables of the records between two graph nodes.
	intermediates []DAGNodeSpec

	// edges lists the reference fields of all tables.
	edges []DAGEdgeSpec

	// arms lists the union arms that edges can select.
	arms []DAGUnionArm

	// bufferLength counts the bytes of the frame.
	bufferLength int

	// vertices counts the tables of graph nodes.
	vertices int

	// tree reports that the description belongs to a tree and not to a DAG.
	tree bool
}

// graphSectionFits checks that all records of a section fit in the frame.
//
// The count, stride and offset each fit in 32 bits, so the sums and products cannot
// overflow 64 bits.
//
// Takes meta (SectionMeta) which describes the section.
// Takes length (int) which counts the bytes of the frame.
//
// Returns bool which is true for an empty section or when every record fits.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline claim=P-PERF-INLINE
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures meta.Count == 0 ==> result claim=P-CODEGEN-GRAPH
//rocq:ensures result && meta.Count != 0 ==> meta.Stride != 0 && meta.Present claim=P-CODEGEN-GRAPH
//rocq:ensures result && meta.Count != 0 ==> uint64(meta.Count)*uint64(meta.Stride) <= uint64(meta.ByteLength) claim=P-CODEGEN-GRAPH
func graphSectionFits(meta SectionMeta, length int) bool {
	if meta.Count == 0 {
		return true
	}
	return meta.Present && meta.Stride != 0 && length >= 0 &&
		uint64(meta.Count)*uint64(meta.Stride) <= uint64(meta.ByteLength) &&
		uint64(meta.Offset)+uint64(meta.ByteLength) <= uint64(length)
}

// graphWindowEnd returns the index after the last entry of an edge or arm window.
//
// The end can be above 65,535 even when both the start and the count fit in 16 bits.
//
// Takes start (uint16) which is the first index of the window.
// Takes count (uint16) which gives the number of entries.
//
// Returns int which is start plus count.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline claim=P-PERF-INLINE
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures result == int(start) + int(count) claim=P-CODEGEN-GRAPH
//rocq:ensures result >= int(start) && result >= int(count) claim=P-CODEGEN-GRAPH
func graphWindowEnd(start, count uint16) int { return int(start) + int(count) }

// validNode checks that every active field of a table fits in one record.
//
// A record of an older revision can be shorter and lack the fields added later.
//
// Takes node (DAGNodeSpec) which describes the table and its edge window.
//
// Returns bool which is true when the slot, edges and records are all in range.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires self != nil claim=P-CODEGEN-GRAPH
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures result ==> int(node.Slot) < len(self.sections) claim=P-CODEGEN-GRAPH
func (g *graphLayout) validNode(node DAGNodeSpec) bool {
	end := graphWindowEnd(node.EdgeStart, node.EdgeCount)
	if int(node.Slot) >= len(g.sections) || end > len(g.edges) {
		return false
	}
	meta := g.sections[node.Slot]
	if !graphSectionFits(meta, g.bufferLength) {
		return false
	}
	if meta.Count == 0 {
		return true
	}
	for index := int(node.EdgeStart); index < end; index++ {
		edge := &g.edges[index]
		if meta.Stride < edge.MinStride {
			continue
		}
		width := uint64(verifySliceFieldWidth)
		if edge.Kind == DAGEdgeRef {
			width = verifyRefWidth
		}
		if uint64(edge.FieldOffset)+width > uint64(meta.Stride) || !g.validEdge(edge) {
			return false
		}
	}
	return true
}

// validNodes checks each table that the walk uses, including external roots.
//
// Takes nodes ([]DAGNodeSpec) which describes the tables to check.
//
// Returns bool which is true when validNode accepts every table.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows nodes claim=P-CODEGEN-GRAPH
//rocq:requires self != nil claim=P-CODEGEN-GRAPH
//rocq:ensures len(nodes)==0 ==> result claim=P-CODEGEN-GRAPH
func (g *graphLayout) validNodes(nodes []DAGNodeSpec) bool {
	for _, node := range nodes {
		if !g.validNode(node) {
			return false
		}
	}
	return true
}

// validTarget checks that an edge or arm points to a known table.
//
// Two negative indices mean that there is no target, which is valid.
//
// Takes vertex (int16) which is the graph node table, or negative to use node.
// Takes node (int16) which is the intermediate table, or negative for no target.
//
// Returns bool which is true when the selected index is in range.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires self != nil claim=P-CODEGEN-GRAPH
//rocq:ensures vertex >= 0 ==> result == (int(vertex) < self.vertices) claim=P-CODEGEN-GRAPH
//rocq:ensures vertex < 0 ==> result == (int(node) < len(self.intermediates)) claim=P-CODEGEN-GRAPH
func (g *graphLayout) validTarget(vertex, node int16) bool {
	if vertex >= 0 {
		return int(vertex) < g.vertices
	}
	return int(node) < len(g.intermediates)
}

// validArms checks the target of every arm in one union window.
//
// Takes start (uint16) which is the first arm index.
// Takes count (uint16) which gives the number of arms.
//
// Returns bool which is true when the window and all its targets are in range.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires self != nil claim=P-CODEGEN-GRAPH
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures result ==> int(start)+int(count)<=len(self.arms) claim=P-CODEGEN-GRAPH
func (g *graphLayout) validArms(start, count uint16) bool {
	end := graphWindowEnd(start, count)
	if end > len(g.arms) {
		return false
	}
	for index := int(start); index < end; index++ {
		arm := g.arms[index]
		if !g.validTarget(arm.TargetVertex, arm.TargetNode) {
			return false
		}
	}
	return true
}

// validVector checks a vector section whose entries have a fixed width.
//
// Takes slot (uint16) which selects the vector section.
// Takes width (uint32) which gives the needed entry width in bytes.
//
// Returns bool which is true when the section is empty or its entries fit in the frame.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires self != nil claim=P-CODEGEN-GRAPH
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures result ==> int(slot) < len(self.sections) claim=P-CODEGEN-GRAPH
func (g *graphLayout) validVector(slot uint16, width uint32) bool {
	if int(slot) >= len(g.sections) {
		return false
	}
	meta := g.sections[slot]
	return meta.Count == 0 || meta.Stride == width && graphSectionFits(meta, g.bufferLength)
}

// validEdge checks that an edge points to tables and vectors that exist.
//
// It selects slots in the same way as visitOneDAGEdge and walkOneTreeEdge.
//
// Takes edge (*DAGEdgeSpec) which describes the reference field.
//
// Returns bool which is false for an unknown kind or a target out of range.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires self != nil && edge != nil claim=P-CODEGEN-GRAPH
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures edge.Kind > DAGEdgeUnionSlice ==> !result claim=P-CODEGEN-GRAPH
func (g *graphLayout) validEdge(edge *DAGEdgeSpec) bool {
	switch edge.Kind {
	case DAGEdgeRef:
		return g.validTarget(edge.TargetVertex, edge.TargetNode)
	case DAGEdgeRecordSlice:
		if g.tree {
			return g.validTarget(edge.TargetVertex, edge.TargetNode)
		}
		return edge.TargetNode < 0 || int(edge.TargetNode) < len(g.intermediates) && g.intermediates[edge.TargetNode].Slot == edge.TargetSlot
	case DAGEdgeRefVectorSlice:
		return !g.tree && (edge.TargetVertex < 0 || int(edge.TargetVertex) < g.vertices && g.validVector(edge.TargetSlot, verifyRefWidth))
	case DAGEdgeUnion:
		return g.validArms(edge.ArmStart, edge.ArmCount)
	case DAGEdgeUnionSlice:
		return g.validVector(edge.TargetSlot, dagUnionSlotWidth) && g.validArms(edge.ArmStart, edge.ArmCount)
	}
	return false
}

// treeSortWidth returns the number of bytes that sortKeysStrictlyAscending compares.
//
// Takes kind (SortKeyKind) which selects the type of the sort key.
//
// Returns uint32 which is the key width, or zero for no key or an unknown kind.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline claim=P-PERF-INLINE
//rocq:nopanic claim=P-CODEGEN-TREE-EDGES
//rocq:ensures result == 0 || result == 1 || result == 2 || result == 4 || result == 8 claim=P-CODEGEN-TREE-EDGES
//rocq:ensures kind == SortKeyNone || kind > SortKeyF64 ==> result == 0 claim=P-CODEGEN-TREE-EDGES
func treeSortWidth(kind SortKeyKind) uint32 {
	switch kind {
	case SortKeyBool, SortKeyU8, SortKeyI8:
		return 1
	case SortKeyU16, SortKeyI16:
		return 2
	case SortKeyString, SortKeyI32, SortKeyU32, SortKeyF32:
		return verifyRefWidth
	case SortKeyI64, SortKeyU64, SortKeyF64:
		return wordSize
	case SortKeyNone:
	}
	return 0
}

// validGraphLayout checks every table that a DAG walk can use.
//
// Call it before allocating the traversal state of the walk.
//
// Takes spec (*DAGSpec) which describes the tables, edges and union arms.
// Takes sections ([]SectionMeta) which holds the verified directory metadata by slot.
// Takes bufferLength (int) which counts the bytes of the frame.
//
// Returns bool which is true when every table fits in the frame.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows sections claim=P-CODEGEN-GRAPH
//rocq:requires spec != nil claim=P-CODEGEN-GRAPH
func validGraphLayout(spec *DAGSpec, sections []SectionMeta, bufferLength int) bool {
	layout := graphLayout{sections: sections, intermediates: spec.Intermediates, edges: spec.Edges, arms: spec.UnionArms, bufferLength: bufferLength, vertices: len(spec.Vertices), tree: false}
	return layout.validNodes(spec.Vertices) && layout.validNodes(spec.Intermediates) && layout.validNodes(spec.ExternalSources)
}

// validTreeLayout checks every table, sort key and section ID that a tree walk can use.
//
// Takes spec (*TreeSpec) which describes the tables, edges, union arms and sort key.
// Takes sections ([]SectionMeta) which holds the verified directory metadata by slot.
// Takes bufferLength (int) which counts the bytes of the frame.
//
// Returns bool which is true when the tables and the sort key fit in the frame.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows sections claim=P-CODEGEN-TREE-EDGES
//rocq:requires spec != nil claim=P-CODEGEN-TREE-EDGES
//rocq:ensures result ==> int(spec.AnchorSlot) < len(sections) claim=P-CODEGEN-TREE-EDGES
func validTreeLayout(spec *TreeSpec, sections []SectionMeta, bufferLength int) bool {
	layout := graphLayout{sections: sections, intermediates: spec.Intermediates, edges: spec.Edges, arms: spec.UnionArms, bufferLength: bufferLength, vertices: 1, tree: true}
	anchor := DAGNodeSpec{Slot: spec.AnchorSlot, EdgeStart: spec.AnchorEdgeStart, EdgeCount: spec.AnchorEdgeCount}
	if len(spec.IntermediateSectionIDs) < len(layout.intermediates) || !layout.validNode(anchor) || !layout.validNodes(layout.intermediates) {
		return false
	}
	if spec.AnchorSortKeyKind == SortKeyNone {
		return true
	}
	width := treeSortWidth(spec.AnchorSortKeyKind)
	meta := sections[anchor.Slot]
	return width != 0 && spec.AnchorSortKeySize == width && (meta.Count == 0 || spec.AnchorSortKeySince > 0 ||
		uint64(spec.AnchorSortKeyOffset)+uint64(width) <= uint64(meta.Stride))
}

// verifyTreeOwnedCompleteness rejects unclaimed intermediate records in strict mode.
//
// Takes walk (*treeWalkState) which holds the tree context and intermediate cursors.
//
// Returns error which is ErrNonCanonical when any intermediate table has orphan records.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-TREE-EDGES
//rocq:borrows walk claim=P-CODEGEN-TREE-EDGES
//rocq:requires walk != nil claim=P-CODEGEN-TREE-EDGES
//rocq:ensures walk.strict && walk.spec == nil ==> result != nil claim=P-CODEGEN-TREE-EDGES
//rocq:ensures !walk.strict ==> result == nil claim=P-CODEGEN-TREE-EDGES
func verifyTreeOwnedCompleteness(walk *treeWalkState) error {
	if !walk.strict {
		return nil
	}
	if walk.spec == nil {
		return ErrInvalidValue
	}
	if len(walk.cursors) < len(walk.spec.Intermediates) {
		return ErrBoundsViolation
	}
	if badIndex, ok := checkTreeOwnedCompleteness(true, walk.spec.Intermediates, walk.sections, walk.cursors); !ok {
		slot := walk.spec.Intermediates[badIndex].Slot
		if badIndex >= len(walk.spec.IntermediateSectionIDs) || int(slot) >= len(walk.sections) {
			return ErrBoundsViolation
		}
		meta := walk.sections[slot]
		return FailVerify(walk.diagnostic, PhaseRecords, walk.spec.IntermediateSectionIDs[badIndex], uint64(meta.Offset), 0, "orphan records in owned table", ErrNonCanonical)
	}
	return nil
}
