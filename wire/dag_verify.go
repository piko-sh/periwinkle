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

import (
	"encoding/binary"
	"math"
)

const (
	// dagActionCheckForwardEdge rejects edges pointing at or before the current node.
	dagActionCheckForwardEdge uint8 = iota

	// dagActionCountInDegree rejects same-table back edges and increments in-degree.
	dagActionCountInDegree

	// dagActionTopologicalSortStep decrements in-degree and queues zero-degree nodes.
	dagActionTopologicalSortStep

	// dagActionAccumulateDepthAndPaths aggregates child depth and expanded path counts.
	dagActionAccumulateDepthAndPaths

	// dagActionPushWalkStack pushes target vertices onto the DFS stack.
	dagActionPushWalkStack
)

const (
	// dagFinishedBit marks a post-order finish frame on the reverse-postorder stack.
	dagFinishedBit uint32 = 0x80000000

	// dagSmallNodesMax sets the node ceiling for the small stack tier.
	dagSmallNodesMax uint32 = 64

	// dagSmallWalkStackSize sizes the stack buffer for small reverse-postorder walks.
	dagSmallWalkStackSize = 1024

	// dagLargeWalkStackSize sizes the stack buffer for large reverse-postorder walks.
	dagLargeWalkStackSize = 4096

	// dagMediumVisitedWords holds one bit per node up to StackDAGNodesMax (2048/64).
	dagMediumVisitedWords = int(StackDAGNodesMax / uint32(bitsPerWord))

	// dagInlineVertexCap sizes the stack buffer for vertex base offsets and finish counts.
	dagInlineVertexCap = 16

	// dagUnionSlotWidth gives the wire byte width of one union slot.
	dagUnionSlotWidth = 8

	// dagUnionPayloadOffset locates the 4-byte payload inside an 8-byte union slot.
	dagUnionPayloadOffset = 4

	// dagSignBit8 flips the sign bit to map two's complement int8 onto uint8 order.
	dagSignBit8 uint8 = 0x80

	// dagSignBit16 flips the sign bit to map two's complement int16 onto uint16 order.
	dagSignBit16 uint16 = 0x8000

	// dagSignBit32 flips the sign bit to map two's complement int32 onto uint32 order.
	dagSignBit32 uint32 = 0x80000000

	// dagSignBit64 flips the sign bit to map two's complement int64 onto uint64 order.
	dagSignBit64 uint64 = 0x8000000000000000
)

// DAGEdgeKind classifies an outgoing edge in a recursive DAG or tree component.
type DAGEdgeKind uint8

const (
	// DAGEdgeRef follows a 4-byte one-based record reference at FieldOffset.
	DAGEdgeRef DAGEdgeKind = iota

	// DAGEdgeRecordSlice iterates a record table slice (start, count at FieldOffset).
	DAGEdgeRecordSlice

	// DAGEdgeRefVectorSlice iterates a 4-byte reference vector slice at FieldOffset.
	DAGEdgeRefVectorSlice

	// DAGEdgeUnion dispatches an 8-byte inline union slot at FieldOffset.
	DAGEdgeUnion

	// DAGEdgeUnionSlice iterates an 8-byte union vector slice at FieldOffset.
	DAGEdgeUnionSlice
)

// SortKeyKind classifies the sort-key comparison used by sorted tree slices.
type SortKeyKind uint8

const (
	// SortKeyNone indicates an unsorted tree anchor table.
	SortKeyNone SortKeyKind = iota

	// SortKeyString compares 32-bit string slab references in ascending order.
	SortKeyString

	// SortKeyBool compares 1-byte Booleans.
	SortKeyBool

	// SortKeyU8 compares unsigned 8-bit integers.
	SortKeyU8

	// SortKeyI8 compares signed 8-bit integers.
	SortKeyI8

	// SortKeyU16 compares little-endian unsigned 16-bit integers.
	SortKeyU16

	// SortKeyI16 compares little-endian signed 16-bit integers.
	SortKeyI16

	// SortKeyU32 compares little-endian unsigned 32-bit integers.
	SortKeyU32

	// SortKeyI32 compares little-endian signed 32-bit integers.
	SortKeyI32

	// SortKeyU64 compares little-endian unsigned 64-bit integers.
	SortKeyU64

	// SortKeyI64 compares little-endian signed 64-bit integers.
	SortKeyI64

	// SortKeyF32 compares little-endian IEEE 754 float32 values.
	SortKeyF32

	// SortKeyF64 compares little-endian IEEE 754 float64 values.
	SortKeyF64
)

// DAGUnionArm maps one union tag to either a graph vertex or an intermediate record.
type DAGUnionArm struct {
	// TargetVertex selects a vertex table index (0..len(Vertices)-1), or -1.
	TargetVertex int16

	// TargetNode selects an intermediate record index (0..len(Intermediates)-1), or -1.
	TargetNode int16

	// Tag holds the wire union discriminant byte.
	Tag uint8
}

// DAGEdgeSpec describes one outgoing field edge on a vertex, intermediate or external
// record.
type DAGEdgeSpec struct {
	// FieldOffset locates the field within its containing record.
	FieldOffset uint32

	// MinStride holds the epoch end offset for fields added after epoch 0, or zero.
	MinStride uint32

	// TargetSlot locates the target record table or vector section in sections.
	TargetSlot uint16

	// ArmStart gives the start index in UnionArms for union and union-slice edges.
	ArmStart uint16

	// ArmCount gives the number of entries in UnionArms for union edges.
	ArmCount uint16

	// TargetVertex selects a vertex index (0..len(Vertices)-1), or -1.
	TargetVertex int16

	// TargetNode selects an intermediate record index (0..len(Intermediates)-1), or -1.
	TargetNode int16

	// Kind selects how the edge reads wire bytes.
	Kind DAGEdgeKind
}

// DAGNodeSpec binds a record section slot to its slice of outgoing edge specs.
type DAGNodeSpec struct {
	// Slot locates the record table within sections.
	Slot uint16

	// EdgeStart gives the starting index in Edges.
	EdgeStart uint16

	// EdgeCount gives the number of consecutive edge specs in Edges.
	EdgeCount uint16
}

// DAGSpec holds the static table description for one cyclic @dag component.
type DAGSpec struct {
	// Vertices lists vertex records with the anchor first.
	Vertices []DAGNodeSpec

	// Intermediates lists owned intermediate records inside the component.
	Intermediates []DAGNodeSpec

	// ExternalSources lists non-SCC records in topological order that reference vertices.
	ExternalSources []DAGNodeSpec

	// Edges holds the flat table of edge descriptors referenced by nodes and sources.
	Edges []DAGEdgeSpec

	// UnionArms holds the flat table of union variant dispatches referenced by Edges.
	UnionArms []DAGUnionArm

	// AnchorSectionID identifies the anchor section in verification diagnostics.
	AnchorSectionID uint16

	// AnchorIsRoot reports whether the anchor record is also a schema root.
	AnchorIsRoot bool
}

// TreeSpec holds the static table description for one cyclic @tree component.
type TreeSpec struct {
	// Intermediates lists owned intermediate records inside the tree component.
	Intermediates []DAGNodeSpec

	// IntermediateSectionIDs gives the wire section ID matching each intermediate record.
	IntermediateSectionIDs []uint16

	// Edges holds the flat table of edge descriptors referenced by anchor and nodes.
	Edges []DAGEdgeSpec

	// UnionArms holds the flat table of union variant dispatches referenced by Edges.
	UnionArms []DAGUnionArm

	// AnchorSortKeyOffset gives the sort key field byte offset when sorted.
	AnchorSortKeyOffset uint32

	// AnchorSortKeySize gives the sort key field byte width when sorted.
	AnchorSortKeySize uint32

	// AnchorSlot locates the anchor record table within sections.
	AnchorSlot uint16

	// AnchorSectionID identifies the anchor section in verification diagnostics.
	AnchorSectionID uint16

	// AnchorEdgeStart gives the starting index in Edges for the anchor record.
	AnchorEdgeStart uint16

	// AnchorEdgeCount gives the number of edge specs for the anchor record.
	AnchorEdgeCount uint16

	// AnchorSortKeySince holds the epoch number of the sort key field.
	AnchorSortKeySince uint16

	// AnchorSortKeyKind selects the sort-key comparison, or SortKeyNone when unsorted.
	AnchorSortKeyKind SortKeyKind
}

// dagState carries per-pass traversal arrays and accumulators for VerifyDAG and
// applyDAGEdge.
type dagState struct {
	// InDegree holds remaining incoming edge counts during multi-vertex topological sort.
	InDegree []uint32

	// Order holds vertices in topological order during multi-vertex verification.
	Order []uint32

	// Depth holds 16-bit subtree heights when MaxDepth fits in uint16.
	Depth []uint16

	// WideDepth holds 32-bit subtree heights when both nodeCount and MaxDepth exceed 65535.
	WideDepth []uint32

	// Paths holds expanded path counts from each vertex.
	Paths []uint64

	// WalkStack holds the fixed stack buffer for reverse-postorder DFS.
	WalkStack []uint32

	// MaxPaths caps expanded paths from any single vertex.
	MaxPaths uint64

	// SumPaths accumulates expanded paths across the current vertex's outgoing edges.
	SumPaths uint64

	// WalkTop tracks the current height of WalkStack.
	WalkTop int

	// CurrentNode identifies the vertex whose outgoing edges are being scanned.
	CurrentNode uint32

	// CurrentLow gives the inclusive start vertex ID of the current vertex table.
	CurrentLow uint32

	// CurrentHigh gives the exclusive end vertex ID of the current vertex table.
	CurrentHigh uint32

	// Tail tracks the write cursor of Order during Kahn's topological sort.
	Tail uint32

	// MaxChildDepth tracks the maximum child height across outgoing edges.
	MaxChildDepth uint32

	// Action selects the operation applyDAGEdge performs on each target vertex.
	Action uint8
}

// dagRunParams bundles read-only verification parameters for internal DAG passes.
type dagRunParams struct {
	// spec describes the DAG component layout.
	spec *DAGSpec

	// diagnostic receives failure details, or is nil.
	diagnostic *VerifyDiagnostic

	// buffer holds the verified wire frame.
	buffer []byte

	// sections holds verified section metadata by slot.
	sections []SectionMeta

	// base maps each vertex type index to its starting vertex ID.
	base []uint32

	// maxPaths caps expanded paths per node.
	maxPaths uint64

	// maxDepth caps the longest path length in nodes.
	maxDepth uint32

	// nodeCount gives the total vertex count across all vertex tables.
	nodeCount uint32

	// strict enables canonical reverse-postorder and orphan checks.
	strict bool
}

// treeWalkState carries mutable cursors and read-only context for VerifyTree.
type treeWalkState struct {
	// spec describes the tree component layout.
	spec *TreeSpec

	// diagnostic receives failure details, or is nil.
	diagnostic *VerifyDiagnostic

	// buffer holds the verified wire frame.
	buffer []byte

	// sections holds verified section metadata by slot.
	sections []SectionMeta

	// cursors tracks claimed owned indices for each intermediate record type.
	cursors []uint64

	// internalCursor tracks the next unused anchor index in breadth-first order.
	internalCursor uint64

	// nodeIndex holds the current anchor node index during the BFS walk.
	nodeIndex uint64

	// anchorMeta caches sections[spec.AnchorSlot].
	anchorMeta SectionMeta

	// strict enables gapless canonical ownership and orphan checks.
	strict bool
}

// VerifyDAG checks a DAG component for cycles, excessive depth and path amplification.
//
// Strict mode also checks reverse postorder. The main traversal arrays fit on the stack
// for up to StackDAGNodesMax nodes. Larger graphs can reuse limits.Scratch.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes limits (*VerifyLimits) which supplies normalised graph limits and mode.
// Takes sections ([]SectionMeta) which holds verified directory metadata by slot.
// Takes spec (*DAGSpec) which describes the DAG vertices, intermediates and edges.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which reports invalid arguments, a graph limit violation, a cycle or a
// noncanonical traversal order.
//
//rocq:borrows buffer claim=P-CODEGEN-GRAPH
//rocq:borrows sections claim=P-CODEGEN-GRAPH
//rocq:ensures len(sections) == 0 ==> result != nil claim=P-CODEGEN-GRAPH
//rocq:ensures spec == nil || len(spec.Vertices) == 0 || limits == nil ==> result != nil claim=P-CODEGEN-GRAPH
//rocq:generator params=buffer,limits,sections,spec generateDAGDispatch
func VerifyDAG(
	buffer []byte,
	limits *VerifyLimits,
	sections []SectionMeta,
	spec *DAGSpec,
	diagnostic *VerifyDiagnostic,
) error {
	if spec == nil || len(spec.Vertices) == 0 || limits == nil {
		return FailVerify(diagnostic, PhaseRecords, 0, 0, 0, "invalid DAG verification arguments", ErrInvalidValue)
	}
	var baseStack [dagInlineVertexCap]uint32
	var base []uint32
	if len(spec.Vertices) <= len(baseStack) {
		base = baseStack[:len(spec.Vertices)]
	} else {
		base = make([]uint32, len(spec.Vertices))
	}
	var totalNodes uint64
	for index, vertex := range spec.Vertices {
		if int(vertex.Slot) >= len(sections) {
			return FailVerify(diagnostic, PhaseRecords, spec.AnchorSectionID, 0, 0, "invalid DAG vertex slot", ErrBoundsViolation)
		}
		base[index] = uint32(totalNodes)
		totalNodes += uint64(sections[vertex.Slot].Count)
	}
	if totalNodes == 0 {
		return nil
	}
	if totalNodes > uint64(limits.MaxDAGNodes) || totalNodes >= uint64(dagFinishedBit) {
		anchorOffset := uint64(sections[spec.Vertices[0].Slot].Offset)
		return FailVerify(diagnostic, PhaseRecords, spec.AnchorSectionID, anchorOffset, 0, "DAG node count exceeds MaxDAGNodes", ErrLimitExceeded)
	}
	if !validGraphLayout(spec, sections, len(buffer)) {
		return FailVerify(diagnostic, PhaseRecords, spec.AnchorSectionID, 0, 0, "invalid DAG section or edge layout", ErrBoundsViolation)
	}
	run := dagRunParams{
		spec:       spec,
		diagnostic: diagnostic,
		buffer:     buffer,
		sections:   sections,
		base:       base,
		maxPaths:   limits.MaxDAGExpandedPaths,
		maxDepth:   limits.MaxDepth,
		nodeCount:  uint32(totalNodes),
		strict:     limits.Mode == VerifyStrictCanonical,
	}
	if run.nodeCount <= dagSmallNodesMax {
		return verifyDAGSmall(&run)
	}
	if run.nodeCount <= StackDAGNodesMax {
		return verifyDAGMedium(&run)
	}
	return verifyDAGHeap(&run, limits.Scratch)
}

// VerifyTree verifies breadth-first order, depth, intermediate ownership and optional
// sorted child ordering for one cyclic @tree component.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes limits (*VerifyLimits) which supplies normalised depth limit and strict mode.
// Takes sections ([]SectionMeta) which holds verified directory metadata by slot.
// Takes externalCount (uint64) which gives the number of external roots claiming nodes.
// Takes spec (*TreeSpec) which describes the tree anchor, intermediates and edges.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which reports missing roots, depth limits, non-BFS ordering, bad sort
// order or orphan records.
//
//rocq:borrows buffer claim=P-CODEGEN-TREE-EDGES
//rocq:borrows sections claim=P-CODEGEN-TREE-EDGES
//rocq:ensures spec == nil || limits == nil || int(spec.AnchorSlot) >= len(sections) ==> result != nil claim=P-CODEGEN-TREE-EDGES
func VerifyTree(
	buffer []byte,
	limits *VerifyLimits,
	sections []SectionMeta,
	externalCount uint64,
	spec *TreeSpec,
	diagnostic *VerifyDiagnostic,
) error {
	if spec == nil || limits == nil || int(spec.AnchorSlot) >= len(sections) {
		return FailVerify(diagnostic, PhaseRecords, 0, 0, 0, "invalid tree verification arguments", ErrInvalidValue)
	}
	if !validTreeLayout(spec, sections, len(buffer)) {
		return FailVerify(diagnostic, PhaseRecords, spec.AnchorSectionID, 0, 0, "invalid tree section or edge layout", ErrBoundsViolation)
	}
	var cursorStack [dagInlineVertexCap]uint64
	var cursors []uint64
	if len(spec.Intermediates) <= len(cursorStack) {
		cursors = cursorStack[:len(spec.Intermediates)]
	} else {
		cursors = make([]uint64, len(spec.Intermediates))
	}
	meta := sections[spec.AnchorSlot]
	strict := limits.Mode == VerifyStrictCanonical
	walk := treeWalkState{
		spec:           spec,
		diagnostic:     diagnostic,
		buffer:         buffer,
		sections:       sections,
		cursors:        cursors,
		anchorMeta:     meta,
		internalCursor: externalCount,
		nodeIndex:      0,
		strict:         strict,
	}
	if !meta.Present || meta.Count == 0 {
		return verifyTreeOwnedCompleteness(&walk)
	}
	if err := verifyTreeExternalRoots(&walk, externalCount); err != nil {
		return err
	}
	if err := verifyTreeNodes(&walk, externalCount, limits.MaxDepth); err != nil {
		return err
	}
	if strict && walk.internalCursor != uint64(meta.Count) {
		return FailVerify(diagnostic, PhaseRecords, spec.AnchorSectionID, uint64(meta.Offset), 0, "orphan nodes in tree section", ErrNonCanonical)
	}
	return verifyTreeOwnedCompleteness(&walk)
}

// applyDAGEdge applies the current graph check to a target vertex.
//
// Keeping walkOverflow separate lets the traversal arrays in state stay on the stack.
//
// Takes target (uint32) which identifies the destination vertex ID.
// Takes state (*dagState) which holds the active pass action, slices and accumulators.
// Takes walkOverflow (*[]uint32) which receives spilled DFS entries, or is nil outside
// dagActionPushWalkStack.
//
// Returns error which is ErrCycleOrDAGBomb when a cycle, back edge or path-expansion bomb
// is detected, or ErrInvalidValue when a full walk stack has no overflow storage.
//
//rocq:no-narrowing claim=P-CODEGEN-GRAPH
//rocq:borrows state claim=P-CODEGEN-GRAPH
//rocq:requires state != nil claim=P-CODEGEN-GRAPH
//rocq:ensures state.Action == dagActionCheckForwardEdge && target <= state.CurrentNode ==> result != nil claim=P-CODEGEN-GRAPH
//rocq:ensures state.Action == dagActionPushWalkStack && old(state.WalkTop) >= len(state.WalkStack) && walkOverflow == nil ==> result != nil claim=P-CODEGEN-GRAPH
func applyDAGEdge(target uint32, state *dagState, walkOverflow *[]uint32) error {
	switch state.Action {
	case dagActionCheckForwardEdge:
		return checkDAGForwardEdge(state.CurrentNode, target)
	case dagActionCountInDegree:
		return countDAGInDegreeEdge(state.InDegree, state.CurrentLow, state.CurrentHigh, state.CurrentNode, target)
	case dagActionTopologicalSortStep:
		state.Tail = stepDAGTopologicalSort(state.InDegree, state.Order, state.Tail, target)
	case dagActionAccumulateDepthAndPaths:
		return applyDAGDepthAndPaths(target, state)
	case dagActionPushWalkStack:
		return pushDAGWalk(state, walkOverflow, target)
	}
	return nil
}

// applyDAGDepthAndPaths accumulates max child depth and expanded path count for target.
//
// Takes target (uint32) which identifies the destination vertex ID.
// Takes state (*dagState) which holds depth, paths and accumulators.
//
// Returns error which is ErrCycleOrDAGBomb when path counts exceed state.MaxPaths.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-GRAPH
//rocq:borrows state claim=P-CODEGEN-GRAPH
func applyDAGDepthAndPaths(target uint32, state *dagState) error {
	var childDepth uint32
	if state.WideDepth != nil {
		childDepth = state.WideDepth[target]
	} else {
		childDepth = uint32(state.Depth[target])
	}
	nextDepth, nextPaths, err := accumulateDAGChildDepthAndPaths(state.MaxChildDepth, childDepth, state.SumPaths, state.Paths[target], state.MaxPaths)
	if err != nil {
		return err
	}
	state.MaxChildDepth = nextDepth
	state.SumPaths = nextPaths
	return nil
}

// pushDAGWalk pushes a vertex or finish marker onto the walk stack or its overflow slice.
//
// Takes state (*dagState) which owns WalkStack and WalkTop.
// Takes walkOverflow (*[]uint32) which receives spilled entries when WalkStack is full.
// Takes vertex (uint32) which is the vertex ID or finish marker to push.
//
// Returns error which is ErrInvalidValue when WalkStack is full and walkOverflow is nil.
//
//rocq:no-narrowing claim=P-CODEGEN-GRAPH
//rocq:borrows state claim=P-CODEGEN-GRAPH
//rocq:requires state != nil claim=P-CODEGEN-GRAPH
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures old(state.WalkTop) >= len(state.WalkStack) && walkOverflow == nil ==> result != nil claim=P-CODEGEN-GRAPH
func pushDAGWalk(state *dagState, walkOverflow *[]uint32, vertex uint32) error {
	if state.WalkTop >= 0 && state.WalkTop < len(state.WalkStack) {
		state.WalkStack[state.WalkTop] = vertex
		state.WalkTop++
		return nil
	}
	if walkOverflow == nil {
		return ErrInvalidValue
	}
	*walkOverflow = append(*walkOverflow, vertex)
	return nil
}

// verifyDAGSmall runs DAG verification using 64-entry stack arrays.
//
// Takes run (*dagRunParams) which holds the graph parameters.
//
// Returns error which reports the first graph violation.
//
//rocq:requires run != nil && run.spec != nil claim=P-CODEGEN-GRAPH
//rocq:requires run.nodeCount > 0 && run.nodeCount <= dagSmallNodesMax claim=P-CODEGEN-GRAPH
func verifyDAGSmall(run *dagRunParams) error {
	var depthStack [dagSmallNodesMax]uint16
	var pathsStack [dagSmallNodesMax]uint64
	var inDegreeStack [dagSmallNodesMax]uint32
	var orderStack [dagSmallNodesMax]uint32
	state := initDAGStackState(run, depthStack[:run.nodeCount], pathsStack[:run.nodeCount], inDegreeStack[:run.nodeCount], orderStack[:run.nodeCount])
	return verifyDAGCore(run, &state, nil)
}

// verifyDAGMedium runs DAG verification using StackDAGNodesMax stack arrays.
//
// Takes run (*dagRunParams) which holds the graph parameters.
//
// Returns error which reports the first graph violation.
//
//go:noinline
//rocq:requires run != nil && run.spec != nil claim=P-CODEGEN-GRAPH
//rocq:requires run.nodeCount > dagSmallNodesMax && run.nodeCount <= StackDAGNodesMax claim=P-CODEGEN-GRAPH
func verifyDAGMedium(run *dagRunParams) error {
	var depthStack [StackDAGNodesMax]uint16
	var pathsStack [StackDAGNodesMax]uint64
	var inDegreeStack [StackDAGNodesMax]uint32
	var orderStack [StackDAGNodesMax]uint32
	state := initDAGStackState(run, depthStack[:run.nodeCount], pathsStack[:run.nodeCount], inDegreeStack[:run.nodeCount], orderStack[:run.nodeCount])
	return verifyDAGCore(run, &state, nil)
}

// initDAGStackState binds stack-allocated pass slices into a dagState.
//
// Takes run (*dagRunParams) which supplies MaxPaths and vertex count.
// Takes depth ([]uint16) which stores subtree heights.
// Takes paths ([]uint64) which stores expanded path counts.
// Takes inDegree ([]uint32) which stores incoming edge counts for multi-type graphs.
// Takes order ([]uint32) which stores topological order for multi-type graphs.
//
// Returns dagState which holds the bound slices.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-GRAPH
//rocq:requires run != nil && run.spec != nil claim=P-CODEGEN-GRAPH
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures result.MaxPaths == run.maxPaths claim=P-CODEGEN-GRAPH
func initDAGStackState(run *dagRunParams, depth []uint16, paths []uint64, inDegree, order []uint32) dagState {
	state := dagState{
		InDegree:      nil,
		Order:         nil,
		Depth:         depth,
		WideDepth:     nil,
		Paths:         paths,
		WalkStack:     nil,
		MaxPaths:      run.maxPaths,
		SumPaths:      0,
		WalkTop:       0,
		CurrentNode:   0,
		CurrentLow:    0,
		CurrentHigh:   0,
		Tail:          0,
		MaxChildDepth: 0,
		Action:        0,
	}
	if len(run.spec.Vertices) > 1 {
		state.InDegree = inDegree
		state.Order = order
	}
	return state
}

// verifyDAGHeap runs DAG verification using reusable VerifyScratch or heap slices.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes scratch (*VerifyScratch) which supplies optional reusable buffers, or is nil.
//
// Returns error which reports the first graph violation.
//
//go:noinline
func verifyDAGHeap(run *dagRunParams, scratch *VerifyScratch) error {
	var wideDepth []uint32
	if run.nodeCount > math.MaxUint16 && run.maxDepth > math.MaxUint16 {
		wideDepth = make([]uint32, run.nodeCount)
	}
	var depthArray []uint16
	var pathsArray []uint64
	var inDegreeArray []uint32
	var orderArray []uint32
	var visitedArray []uint64
	multi := len(run.spec.Vertices) > 1
	if scratch != nil {
		dagScratch := scratch.ensureDAGScratch(run.nodeCount)
		depthArray = dagScratch.Depth
		pathsArray = dagScratch.Paths
		if multi {
			inDegreeArray = dagScratch.InDegree
			orderArray = dagScratch.Order
		}
		visitedArray = dagScratch.Visited
	}
	if len(depthArray) < int(run.nodeCount) {
		if wideDepth == nil {
			depthArray = make([]uint16, run.nodeCount)
		}
		pathsArray = make([]uint64, run.nodeCount)
		if multi {
			inDegreeArray = make([]uint32, run.nodeCount)
			orderArray = make([]uint32, run.nodeCount)
		}
		visitedArray = nil
	}
	state := dagState{
		InDegree:      inDegreeArray,
		Order:         orderArray,
		Depth:         depthArray,
		WideDepth:     wideDepth,
		Paths:         pathsArray,
		WalkStack:     nil,
		MaxPaths:      run.maxPaths,
		SumPaths:      0,
		WalkTop:       0,
		CurrentNode:   0,
		CurrentLow:    0,
		CurrentHigh:   0,
		Tail:          0,
		MaxChildDepth: 0,
		Action:        0,
	}
	return verifyDAGCore(run, &state, visitedArray)
}

// verifyDAGCore runs cycle, depth, path-count and optional strict reverse-postorder
// checks using the prepared state arrays.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes state (*dagState) which holds the pass arrays.
// Takes visitedArray ([]uint64) which supplies optional scratch visited bits.
//
// Returns error which reports the first graph violation.
func verifyDAGCore(run *dagRunParams, state *dagState, visitedArray []uint64) error {
	if len(run.spec.Vertices) == 1 {
		if err := verifySingleTypeDAG(run, state); err != nil {
			return err
		}
	} else {
		if err := verifyMultiTypeDAG(run, state); err != nil {
			return err
		}
	}
	if !run.strict {
		return nil
	}
	if run.nodeCount <= dagSmallNodesMax {
		return verifyDAGReversePostorderSmall(run)
	}
	return verifyDAGReversePostorderLarge(run, visitedArray)
}

// verifySingleTypeDAG validates forward-only edges, depth and path amplification for a
// single-vertex-type DAG.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes state (*dagState) which holds the pass arrays.
//
// Returns error which reports a cycle, path bomb or depth violation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows run claim=P-CODEGEN-GRAPH
//rocq:borrows state claim=P-CODEGEN-GRAPH
func verifySingleTypeDAG(run *dagRunParams, state *dagState) error {
	state.Action = dagActionCheckForwardEdge
	for node := uint32(0); node < run.nodeCount; node++ {
		state.CurrentNode = node
		if err := visitDAGVertexEdges(run, node, state, nil); err != nil {
			return FailVerify(run.diagnostic, PhaseRecords, run.spec.AnchorSectionID, 0, node, "DAG cycle or backward edge", err)
		}
	}
	state.Action = dagActionAccumulateDepthAndPaths
	for remaining := run.nodeCount; remaining > 0; remaining-- {
		if err := accumulateDAGNode(run, state, remaining-1); err != nil {
			return err
		}
	}
	return nil
}

// verifyMultiTypeDAG rejects cycles before checking depth and path amplification in
// reverse topological order.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes state (*dagState) which holds the pass arrays.
//
// Returns error which reports a cycle, path bomb or depth violation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows run claim=P-CODEGEN-GRAPH
//rocq:borrows state claim=P-CODEGEN-GRAPH
func verifyMultiTypeDAG(run *dagRunParams, state *dagState) error {
	if err := countDAGInDegrees(run, state); err != nil {
		return err
	}
	if err := runDAGTopologicalSort(run, state); err != nil {
		return err
	}
	state.Action = dagActionAccumulateDepthAndPaths
	for remaining := run.nodeCount; remaining > 0; remaining-- {
		if err := accumulateDAGNode(run, state, state.Order[remaining-1]); err != nil {
			return err
		}
	}
	return nil
}

// countDAGInDegrees counts incoming edges and rejects same-table back edges.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes state (*dagState) which receives incoming edge counts in InDegree.
//
// Returns error which reports a cycle or same-table back edge.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows run claim=P-CODEGEN-GRAPH
//rocq:borrows state claim=P-CODEGEN-GRAPH
func countDAGInDegrees(run *dagRunParams, state *dagState) error {
	state.Action = dagActionCountInDegree
	for vertexIndex, vertex := range run.spec.Vertices {
		state.CurrentLow = run.base[vertexIndex]
		state.CurrentHigh = state.CurrentLow + run.sections[vertex.Slot].Count
		for node := state.CurrentLow; node < state.CurrentHigh; node++ {
			state.CurrentNode = node
			if err := visitDAGVertexEdges(run, node, state, nil); err != nil {
				return FailVerify(run.diagnostic, PhaseRecords, run.spec.AnchorSectionID, 0, node, "DAG cycle or backward edge", err)
			}
		}
	}
	return nil
}

// runDAGTopologicalSort orders all vertices via Kahn's algorithm and rejects mutual
// cycles.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes state (*dagState) which supplies InDegree and receives Order.
//
// Returns error which is ErrCycleOrDAGBomb when any vertex remains unordered.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows run claim=P-CODEGEN-GRAPH
//rocq:borrows state claim=P-CODEGEN-GRAPH
func runDAGTopologicalSort(run *dagRunParams, state *dagState) error {
	for node := range run.nodeCount {
		if state.InDegree[node] == 0 {
			state.Order[state.Tail] = node
			state.Tail++
		}
	}
	state.Action = dagActionTopologicalSortStep
	for head := uint32(0); head < state.Tail; head++ {
		vertex := state.Order[head]
		state.CurrentNode = vertex
		if err := visitDAGVertexEdges(run, vertex, state, nil); err != nil {
			return err
		}
	}
	if state.Tail != run.nodeCount {
		return FailVerify(run.diagnostic, PhaseRecords, run.spec.AnchorSectionID, 0, 0, "mutual cycle in DAG component", ErrCycleOrDAGBomb)
	}
	return nil
}

// accumulateDAGNode computes and stores the depth and expanded path count of one node.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes state (*dagState) which holds depth, paths and accumulators.
// Takes node (uint32) which identifies the vertex to compute.
//
// Returns error which reports a path amplification bomb or MaxDepth violation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows run claim=P-CODEGEN-GRAPH
//rocq:borrows state claim=P-CODEGEN-GRAPH
func accumulateDAGNode(run *dagRunParams, state *dagState, node uint32) error {
	if run.maxPaths == 0 {
		return FailVerify(run.diagnostic, PhaseRecords, run.spec.AnchorSectionID, 0, node, "DAG path amplification exceeds limit", ErrCycleOrDAGBomb)
	}
	state.CurrentNode = node
	state.MaxChildDepth = 0
	state.SumPaths = 1
	if err := visitDAGVertexEdges(run, node, state, nil); err != nil {
		return FailVerify(run.diagnostic, PhaseRecords, run.spec.AnchorSectionID, 0, node, "DAG path amplification exceeds limit", err)
	}
	wideDepth, narrowDepth, err := finaliseDAGNodeDepth(state.MaxChildDepth, run.maxDepth)
	if err != nil {
		return FailVerify(run.diagnostic, PhaseRecords, run.spec.AnchorSectionID, 0, node, "DAG depth exceeds MaxDepth", err)
	}
	if state.WideDepth != nil {
		state.WideDepth[node] = wideDepth
	} else {
		state.Depth[node] = narrowDepth
	}
	state.Paths[node] = state.SumPaths
	return nil
}

// verifyDAGReversePostorderSmall verifies canonical reverse postorder using a 1-word
// visited bitmap and 64-entry walk stack.
//
// Takes run (*dagRunParams) which holds the graph parameters.
//
// Returns error which reports non-canonical reverse postorder or orphan DAG nodes.
//
//go:noinline
func verifyDAGReversePostorderSmall(run *dagRunParams) error {
	var visitedStack [1]uint64
	var walkStack [dagSmallWalkStackSize]uint32
	return verifyDAGReversePostorderCore(run, visitedStack[:], walkStack[:])
}

// verifyDAGReversePostorderLarge verifies canonical reverse postorder for graphs with
// more than 64 nodes.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes visitedArray ([]uint64) which supplies optional scratch visited words.
//
// Returns error which reports non-canonical reverse postorder or orphan DAG nodes.
//
//go:noinline
func verifyDAGReversePostorderLarge(run *dagRunParams, visitedArray []uint64) error {
	var visitedStack [dagMediumVisitedWords]uint64
	wordCount := (uint64(run.nodeCount) + wordRoundingMask) / bitsPerWord
	var visited []uint64
	switch {
	case run.nodeCount <= StackDAGNodesMax:
		visited = visitedStack[:wordCount]
	case uint64(len(visitedArray)) >= wordCount:
		visited = visitedArray[:wordCount]
	default:
		visited = make([]uint64, wordCount)
	}
	var walkStack [dagLargeWalkStackSize]uint32
	return verifyDAGReversePostorderCore(run, visited, walkStack[:])
}

// verifyDAGReversePostorderCore runs the iterative DFS checking reverse postorder and
// reachability of every vertex.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes visited ([]uint64) which tracks visited vertex IDs.
// Takes walkStack ([]uint32) which supplies the fixed DFS stack buffer.
//
// Returns error which reports non-canonical order, invalid edges or orphan DAG nodes.
func verifyDAGReversePostorderCore(run *dagRunParams, visited []uint64, walkStack []uint32) error {
	state := dagState{
		InDegree:      nil,
		Order:         nil,
		Depth:         nil,
		WideDepth:     nil,
		Paths:         nil,
		WalkStack:     walkStack,
		MaxPaths:      0,
		SumPaths:      0,
		WalkTop:       0,
		CurrentNode:   0,
		CurrentLow:    0,
		CurrentHigh:   0,
		Tail:          0,
		MaxChildDepth: 0,
		Action:        dagActionPushWalkStack,
	}
	var walkOverflow []uint32
	if err := pushDAGExternalRoots(run, &state, &walkOverflow); err != nil {
		return err
	}
	var finishedStack [dagInlineVertexCap]uint32
	var finishedCount []uint32
	if len(run.spec.Vertices) <= len(finishedStack) {
		finishedCount = finishedStack[:len(run.spec.Vertices)]
	} else {
		finishedCount = make([]uint32, len(run.spec.Vertices))
	}
	for state.WalkTop > 0 || len(walkOverflow) > 0 {
		if err := stepDAGReversePostorder(run, &state, &walkOverflow, visited, finishedCount); err != nil {
			return err
		}
	}
	for vertexIndex, vertex := range run.spec.Vertices {
		if finishedCount[vertexIndex] != run.sections[vertex.Slot].Count {
			return FailVerify(run.diagnostic, PhaseRecords, run.spec.AnchorSectionID, 0, 0, "orphan nodes in DAG component", ErrNonCanonical)
		}
	}
	return nil
}

// stepDAGReversePostorder processes one popped entry from the reverse-postorder stack.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes state (*dagState) which owns the fixed DFS stack.
// Takes walkOverflow (*[]uint32) which holds spilled DFS entries.
// Takes visited ([]uint64) which tracks visited vertex IDs.
// Takes finishedCount ([]uint32) which tracks finished counts per vertex table.
//
// Returns error which reports non-canonical finish order or an invalid DAG edge.
func stepDAGReversePostorder(
	run *dagRunParams,
	state *dagState,
	walkOverflow *[]uint32,
	visited []uint64,
	finishedCount []uint32,
) error {
	top := popDAGWalk(state, walkOverflow)
	if top&dagFinishedBit != 0 {
		return verifyDAGFinishOrder(run, top&^dagFinishedBit, finishedCount)
	}
	if visited[top>>verifyBitsetShift]&(uint64(1)<<(top&verifyBitsetMask)) != 0 {
		return nil
	}
	visited[top>>verifyBitsetShift] |= uint64(1) << (top & verifyBitsetMask)
	if err := pushDAGWalk(state, walkOverflow, top|dagFinishedBit); err != nil {
		return err
	}
	if err := visitDAGVertexEdges(run, top, state, walkOverflow); err != nil {
		return FailVerify(run.diagnostic, PhaseRecords, run.spec.AnchorSectionID, 0, top, "invalid DAG edge", err)
	}
	return nil
}

// popDAGWalk pops one entry from walkOverflow or WalkStack.
//
// Takes state (*dagState) which owns WalkStack and WalkTop.
// Takes walkOverflow (*[]uint32) which holds spilled DFS entries.
//
// Returns uint32 which is the popped vertex ID or finish marker.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-GRAPH
//rocq:borrows state claim=P-CODEGEN-GRAPH
func popDAGWalk(state *dagState, walkOverflow *[]uint32) uint32 {
	if overflowLen := len(*walkOverflow); overflowLen > 0 {
		top := (*walkOverflow)[overflowLen-1]
		*walkOverflow = (*walkOverflow)[:overflowLen-1]
		return top
	}
	state.WalkTop--
	return state.WalkStack[state.WalkTop]
}

// verifyDAGFinishOrder checks that vertex finishes at the next expected reverse index.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes vertex (uint32) which is the finishing vertex ID.
// Takes finishedCount ([]uint32) which tracks finished vertices per vertex table.
//
// Returns error which is ErrNonCanonical when the finish order is not reverse postorder.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-GRAPH
//rocq:borrows run claim=P-CODEGEN-GRAPH
//rocq:borrows finishedCount claim=P-CODEGEN-GRAPH
func verifyDAGFinishOrder(run *dagRunParams, vertex uint32, finishedCount []uint32) error {
	for vertexIndex := len(run.spec.Vertices) - 1; vertexIndex >= 0; vertexIndex-- {
		if vertex < run.base[vertexIndex] {
			continue
		}
		localIndex := vertex - run.base[vertexIndex]
		expectedIndex := (run.sections[run.spec.Vertices[vertexIndex].Slot].Count - 1) - finishedCount[vertexIndex]
		if localIndex != expectedIndex {
			return FailVerify(run.diagnostic, PhaseRecords, run.spec.AnchorSectionID, 0, localIndex, "DAG nodes are not in reverse postorder", ErrNonCanonical)
		}
		finishedCount[vertexIndex]++
		return nil
	}
	return nil
}

// pushDAGExternalRoots seeds the reverse-postorder DFS stack from the root anchor and
// external non-SCC records.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes state (*dagState) which receives the pushed vertex IDs.
// Takes walkOverflow (*[]uint32) which receives spilled DFS entries.
//
// Returns error which reports any edge-visit error.
func pushDAGExternalRoots(run *dagRunParams, state *dagState, walkOverflow *[]uint32) error {
	if run.spec.AnchorIsRoot && run.sections[run.spec.Vertices[0].Slot].Count > 0 {
		if err := pushDAGWalk(state, walkOverflow, 0); err != nil {
			return err
		}
	}
	for _, source := range run.spec.ExternalSources {
		meta := run.sections[source.Slot]
		if !meta.Present || meta.Count == 0 {
			continue
		}
		for recordIndex := range meta.Count {
			offset := uint64(meta.Offset) + uint64(recordIndex)*uint64(meta.Stride)
			if err := visitDAGNodeEdges(run, source, offset, meta.Stride, state, walkOverflow, 0); err != nil {
				return err
			}
		}
	}
	return nil
}

// visitDAGVertexEdges locates the wire record for vertexID and visits its outgoing edges.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes vertexID (uint32) which identifies the vertex across all vertex tables.
// Takes state (*dagState) which receives each target vertex via applyDAGEdge.
// Takes walkOverflow (*[]uint32) which receives spilled DFS entries, or is nil.
//
// Returns error which reports the first failing edge action.
//
//rocq:borrows run claim=P-CODEGEN-GRAPH
//rocq:borrows state claim=P-CODEGEN-GRAPH
func visitDAGVertexEdges(run *dagRunParams, vertexID uint32, state *dagState, walkOverflow *[]uint32) error {
	for remaining := len(run.spec.Vertices); remaining > 0; remaining-- {
		vertexIndex := remaining - 1
		if vertexID < run.base[vertexIndex] {
			continue
		}
		node := run.spec.Vertices[vertexIndex]
		meta := run.sections[node.Slot]
		localIndex := vertexID - run.base[vertexIndex]
		offset := uint64(meta.Offset) + uint64(localIndex)*uint64(meta.Stride)
		return visitDAGNodeEdges(run, node, offset, meta.Stride, state, walkOverflow, 0)
	}
	return nil
}

// visitDAGNodeEdges walks all active outgoing edges of one vertex or intermediate record.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes node (DAGNodeSpec) which selects the edge slice for this record type.
// Takes recordOffset (uint64) which locates the record in run.buffer.
// Takes recordStride (uint32) which gives the record's actual wire stride.
// Takes state (*dagState) which receives each target vertex via applyDAGEdge.
// Takes walkOverflow (*[]uint32) which receives spilled DFS entries, or is nil.
// Takes depth (int) which bounds recursion across intermediate records.
//
// Returns error which reports the first failing edge action.
func visitDAGNodeEdges(
	run *dagRunParams,
	node DAGNodeSpec,
	recordOffset uint64,
	recordStride uint32,
	state *dagState,
	walkOverflow *[]uint32,
	depth int,
) error {
	if depth > len(run.spec.Intermediates) {
		return ErrCycleOrDAGBomb
	}
	edges := run.spec.Edges[node.EdgeStart:graphWindowEnd(node.EdgeStart, node.EdgeCount)]
	for index := range edges {
		edge := &edges[index]
		if edge.MinStride > 0 && recordStride < edge.MinStride {
			continue
		}
		if err := visitOneDAGEdge(run, edge, recordOffset, state, walkOverflow, depth); err != nil {
			return err
		}
	}
	return nil
}

// visitOneDAGEdge dispatches one edge descriptor on a DAG record.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes edge (*DAGEdgeSpec) which describes the outgoing field.
// Takes recordOffset (uint64) which locates the containing record in run.buffer.
// Takes state (*dagState) which receives each target vertex via applyDAGEdge.
// Takes walkOverflow (*[]uint32) which receives spilled DFS entries, or is nil.
// Takes depth (int) which bounds intermediate recursion.
//
// Returns error which reports the first failing edge action.
func visitOneDAGEdge(
	run *dagRunParams,
	edge *DAGEdgeSpec,
	recordOffset uint64,
	state *dagState,
	walkOverflow *[]uint32,
	depth int,
) error {
	fieldOffset := recordOffset + uint64(edge.FieldOffset)
	switch edge.Kind {
	case DAGEdgeRef:
		return visitDAGRefAt(run, fieldOffset, edge.TargetVertex, edge.TargetNode, state, walkOverflow, depth)
	case DAGEdgeRecordSlice:
		return visitDAGRecordSlice(run, fieldOffset, edge.TargetSlot, edge.TargetNode, state, walkOverflow, depth)
	case DAGEdgeRefVectorSlice:
		return visitDAGRefVectorSlice(run, fieldOffset, edge.TargetSlot, edge.TargetVertex, state, walkOverflow)
	case DAGEdgeUnion:
		return visitDAGUnionAt(run, fieldOffset, edge.ArmStart, edge.ArmCount, state, walkOverflow, depth)
	case DAGEdgeUnionSlice:
		return visitDAGUnionSlice(run, fieldOffset, edge, state, walkOverflow, depth)
	}
	return nil
}

// visitDAGRefAt follows a single 4-byte one-based reference to a vertex or intermediate.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes fieldOffset (uint64) which locates the 4-byte reference in run.buffer.
// Takes targetVertex (int16) which selects a vertex table when non-negative.
// Takes targetNode (int16) which selects an intermediate node when non-negative.
// Takes state (*dagState) which receives target vertices via applyDAGEdge.
// Takes walkOverflow (*[]uint32) which receives spilled DFS entries, or is nil.
// Takes depth (int) which bounds intermediate recursion.
//
// Returns error which reports the first failing edge action.
func visitDAGRefAt(
	run *dagRunParams,
	fieldOffset uint64,
	targetVertex, targetNode int16,
	state *dagState,
	walkOverflow *[]uint32,
	depth int,
) error {
	reference := binary.LittleEndian.Uint32(run.buffer[fieldOffset : fieldOffset+verifyRefWidth])
	if reference == 0 {
		return nil
	}
	if targetVertex >= 0 {
		if !referenceInTable(reference, run.sections[run.spec.Vertices[targetVertex].Slot].Count) {
			return ErrBoundsViolation
		}
		return applyDAGEdge(run.base[targetVertex]+reference-1, state, walkOverflow)
	}
	if targetNode >= 0 {
		child := run.spec.Intermediates[targetNode]
		meta := run.sections[child.Slot]
		if !referenceInTable(reference, meta.Count) {
			return ErrBoundsViolation
		}
		childOffset := uint64(meta.Offset) + uint64(reference-1)*uint64(meta.Stride)
		return visitDAGNodeEdges(run, child, childOffset, meta.Stride, state, walkOverflow, depth+1)
	}
	return nil
}

// visitDAGRecordSlice walks each intermediate record in a slice field.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes fieldOffset (uint64) which locates the 8-byte (start, count) pair.
// Takes targetSlot (uint16) which selects the target record table in run.sections.
// Takes targetNode (int16) which selects the intermediate node spec.
// Takes state (*dagState) which receives target vertices via applyDAGEdge.
// Takes walkOverflow (*[]uint32) which receives spilled DFS entries, or is nil.
// Takes depth (int) which bounds intermediate recursion.
//
// Returns error which reports the first failing edge action.
func visitDAGRecordSlice(
	run *dagRunParams,
	fieldOffset uint64,
	targetSlot uint16,
	targetNode int16,
	state *dagState,
	walkOverflow *[]uint32,
	depth int,
) error {
	start := binary.LittleEndian.Uint32(run.buffer[fieldOffset : fieldOffset+verifyRefWidth])
	count := binary.LittleEndian.Uint32(run.buffer[fieldOffset+verifyRefWidth : fieldOffset+verifySliceFieldWidth])
	if count == 0 || targetNode < 0 {
		return nil
	}
	meta := run.sections[targetSlot]
	if !sliceInTable(start, count, meta.Count) {
		return ErrBoundsViolation
	}
	child := run.spec.Intermediates[targetNode]
	for item := range count {
		childOffset := uint64(meta.Offset) + uint64(start+item)*uint64(meta.Stride)
		if err := visitDAGNodeEdges(run, child, childOffset, meta.Stride, state, walkOverflow, depth+1); err != nil {
			return err
		}
	}
	return nil
}

// visitDAGRefVectorSlice walks every 4-byte vertex reference in a reference vector slice.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes fieldOffset (uint64) which locates the 8-byte (start, count) pair.
// Takes targetSlot (uint16) which selects the reference vector in run.sections.
// Takes targetVertex (int16) which selects the target vertex table index.
// Takes state (*dagState) which receives target vertices via applyDAGEdge.
// Takes walkOverflow (*[]uint32) which receives spilled DFS entries, or is nil.
//
// Returns error which reports the first failing edge action.
func visitDAGRefVectorSlice(
	run *dagRunParams,
	fieldOffset uint64,
	targetSlot uint16,
	targetVertex int16,
	state *dagState,
	walkOverflow *[]uint32,
) error {
	start := binary.LittleEndian.Uint32(run.buffer[fieldOffset : fieldOffset+verifyRefWidth])
	count := binary.LittleEndian.Uint32(run.buffer[fieldOffset+verifyRefWidth : fieldOffset+verifySliceFieldWidth])
	if count == 0 || targetVertex < 0 {
		return nil
	}
	meta := run.sections[targetSlot]
	if !sliceInTable(start, count, meta.Count) {
		return ErrBoundsViolation
	}
	base := run.base[targetVertex]
	targetCount := run.sections[run.spec.Vertices[targetVertex].Slot].Count
	for item := range count {
		elementOffset := uint64(meta.Offset) + uint64(start+item)*verifyRefWidth
		reference := binary.LittleEndian.Uint32(run.buffer[elementOffset : elementOffset+verifyRefWidth])
		if !referenceInTable(reference, targetCount) {
			return ErrBoundsViolation
		}
		if err := applyDAGEdge(base+reference-1, state, walkOverflow); err != nil {
			return err
		}
	}
	return nil
}

// visitDAGUnionAt dispatches one 8-byte union slot against its configured union arms.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes slotOffset (uint64) which locates the 8-byte union slot in run.buffer.
// Takes armStart (uint16) which gives the start index in run.spec.UnionArms.
// Takes armCount (uint16) which gives the number of arms to inspect.
// Takes state (*dagState) which receives target vertices via applyDAGEdge.
// Takes walkOverflow (*[]uint32) which receives spilled DFS entries, or is nil.
// Takes depth (int) which bounds intermediate recursion.
//
// Returns error which reports the first failing edge action.
func visitDAGUnionAt(
	run *dagRunParams,
	slotOffset uint64,
	armStart, armCount uint16,
	state *dagState,
	walkOverflow *[]uint32,
	depth int,
) error {
	tag := run.buffer[slotOffset]
	arms := run.spec.UnionArms[armStart:graphWindowEnd(armStart, armCount)]
	for index := range arms {
		if arms[index].Tag == tag {
			return visitDAGRefAt(run, slotOffset+dagUnionPayloadOffset, arms[index].TargetVertex, arms[index].TargetNode, state, walkOverflow, depth)
		}
	}
	return nil
}

// visitDAGUnionSlice iterates an 8-byte union vector slice and dispatches each arm.
//
// Takes run (*dagRunParams) which holds the graph parameters.
// Takes fieldOffset (uint64) which locates the 8-byte (start, count) pair.
// Takes edge (*DAGEdgeSpec) which supplies the target slot and union arms.
// Takes state (*dagState) which receives target vertices via applyDAGEdge.
// Takes walkOverflow (*[]uint32) which receives spilled DFS entries, or is nil.
// Takes depth (int) which bounds intermediate recursion.
//
// Returns error which reports the first failing edge action.
func visitDAGUnionSlice(
	run *dagRunParams,
	fieldOffset uint64,
	edge *DAGEdgeSpec,
	state *dagState,
	walkOverflow *[]uint32,
	depth int,
) error {
	start := binary.LittleEndian.Uint32(run.buffer[fieldOffset : fieldOffset+verifyRefWidth])
	count := binary.LittleEndian.Uint32(run.buffer[fieldOffset+verifyRefWidth : fieldOffset+verifySliceFieldWidth])
	meta := run.sections[edge.TargetSlot]
	if !sliceInTable(start, count, meta.Count) {
		return ErrBoundsViolation
	}
	for item := range count {
		armOffset := uint64(meta.Offset) + uint64(start+item)*dagUnionSlotWidth
		if err := visitDAGUnionAt(run, armOffset, edge.ArmStart, edge.ArmCount, state, walkOverflow, depth); err != nil {
			return err
		}
	}
	return nil
}

// verifyTreeExternalRoots checks external root counts against the anchor node count.
//
// Takes walk (*treeWalkState) which holds the tree context.
// Takes externalCount (uint64) which counts external claims on the tree anchor.
//
// Returns error which is ErrNonCanonical when roots are missing or exceed node count.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-TREE-EDGES
//rocq:borrows walk claim=P-CODEGEN-TREE-EDGES
//rocq:requires walk != nil && walk.spec != nil claim=P-CODEGEN-TREE-EDGES
//rocq:nopanic claim=P-CODEGEN-TREE-EDGES
//rocq:ensures walk.strict && externalCount == 0 ==> result != nil claim=P-CODEGEN-TREE-EDGES
//rocq:ensures externalCount > uint64(walk.anchorMeta.Count) ==> result != nil claim=P-CODEGEN-TREE-EDGES
func verifyTreeExternalRoots(walk *treeWalkState, externalCount uint64) error {
	if err := checkTreeExternalRoots(walk.strict, externalCount, walk.anchorMeta.Count); err != nil {
		message := "tree has more external roots than nodes"
		if walk.strict && externalCount == 0 {
			message = "tree has no external roots"
		}
		return FailVerify(walk.diagnostic, PhaseRecords, walk.spec.AnchorSectionID, uint64(walk.anchorMeta.Offset), 0, message, err)
	}
	return nil
}

// verifyTreeNodes runs the breadth-first traversal over all anchor nodes in the tree.
//
// Takes walk (*treeWalkState) which holds the tree context and cursors.
// Takes externalCount (uint64) which sets the initial level boundary.
// Takes maxDepth (uint32) which caps the tree height in nodes.
//
// Returns error which reports depth, BFS order, sort order or ownership violations.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows walk claim=P-CODEGEN-TREE-EDGES
func verifyTreeNodes(walk *treeWalkState, externalCount uint64, maxDepth uint32) error {
	if maxDepth == 0 && walk.anchorMeta.Count > 0 {
		return FailVerify(walk.diagnostic, PhaseRecords, walk.spec.AnchorSectionID, uint64(walk.anchorMeta.Offset), 0, "tree depth exceeds MaxDepth", ErrLimitExceeded)
	}
	levelEnd := externalCount
	depth := uint32(1)
	anchorNode := DAGNodeSpec{
		Slot:      walk.spec.AnchorSlot,
		EdgeStart: walk.spec.AnchorEdgeStart,
		EdgeCount: walk.spec.AnchorEdgeCount,
	}
	for nodeIndex := range uint64(walk.anchorMeta.Count) {
		if nodeIndex == levelEnd {
			var err error
			depth, err = advanceTreeDepth(walk, nodeIndex, depth, maxDepth)
			if err != nil {
				return err
			}
			levelEnd = walk.internalCursor
		}
		walk.nodeIndex = nodeIndex
		recordOffset := uint64(walk.anchorMeta.Offset) + nodeIndex*uint64(walk.anchorMeta.Stride)
		if err := walkTreeNodeEdges(walk, anchorNode, recordOffset, walk.anchorMeta.Stride, 0); err != nil {
			return err
		}
	}
	return nil
}

// advanceTreeDepth increments the tree level counter when entering a new BFS level.
//
// Takes walk (*treeWalkState) which holds strict mode and anchor metadata.
// Takes nodeIndex (uint64) which identifies the first node of the new level.
// Takes depth (uint32) which gives the current depth in nodes.
// Takes maxDepth (uint32) which caps the tree depth.
//
// Returns uint32 which is the updated depth.
// Returns error which is ErrLimitExceeded when depth exceeds maxDepth.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-TREE-EDGES
//rocq:borrows walk claim=P-CODEGEN-TREE-EDGES
//rocq:requires walk != nil && walk.spec != nil claim=P-CODEGEN-TREE-EDGES
//rocq:nopanic claim=P-CODEGEN-TREE-EDGES
//rocq:requires depth <= maxDepth claim=P-CODEGEN-TREE-EDGES
//rocq:ensures result.1 == nil ==> depth <= result.0 && result.0 <= maxDepth claim=P-CODEGEN-TREE-EDGES
//rocq:ensures !walk.strict && walk.internalCursor <= nodeIndex ==> result.0 == depth && result.1 == nil claim=P-CODEGEN-TREE-EDGES
func advanceTreeDepth(walk *treeWalkState, nodeIndex uint64, depth, maxDepth uint32) (uint32, error) {
	nextDepth, err := advanceTreeDepthStep(walk.strict, walk.internalCursor, nodeIndex, depth, maxDepth)
	if err != nil {
		return 0, FailVerify(walk.diagnostic, PhaseRecords, walk.spec.AnchorSectionID, uint64(walk.anchorMeta.Offset), treeNodeIndex32(nodeIndex), "tree depth exceeds MaxDepth", err)
	}
	return nextDepth, nil
}

// treeNodeIndex32 narrows a tree node index bounded by a uint32 section count.
//
// Takes nodeIndex (uint64) which holds the zero-based anchor node index.
//
// Returns uint32 which is nodeIndex capped at math.MaxUint32.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-TREE-EDGES
//rocq:nopanic claim=P-CODEGEN-TREE-EDGES
//rocq:ensures nodeIndex <= math.MaxUint32 ==> uint64(result) == nodeIndex claim=P-CODEGEN-TREE-EDGES
//rocq:ensures nodeIndex > math.MaxUint32 ==> result == math.MaxUint32 claim=P-CODEGEN-TREE-EDGES
//rocq:proof rocq/proofs/wire/treeNodeIndex32.v#treeNodeIndex32_contract
func treeNodeIndex32(nodeIndex uint64) uint32 {
	return uint32(min(nodeIndex, math.MaxUint32))
}

// walkTreeNodeEdges visits every active outgoing tree edge of one anchor or intermediate.
//
// Takes walk (*treeWalkState) which holds the tree context and cursors.
// Takes node (DAGNodeSpec) which selects the edge slice for this record type.
// Takes recordOffset (uint64) which locates the record in walk.buffer.
// Takes recordStride (uint32) which gives the record's actual wire stride.
// Takes depth (int) which bounds recursion across intermediate records.
//
// Returns error which reports the first tree-order, sort-order or ownership violation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows walk claim=P-CODEGEN-TREE-EDGES
func walkTreeNodeEdges(walk *treeWalkState, node DAGNodeSpec, recordOffset uint64, recordStride uint32, depth int) error {
	if depth > len(walk.spec.Intermediates) {
		return ErrCycleOrDAGBomb
	}
	edges := walk.spec.Edges[node.EdgeStart:graphWindowEnd(node.EdgeStart, node.EdgeCount)]
	for index := range edges {
		edge := &edges[index]
		if edge.MinStride > 0 && recordStride < edge.MinStride {
			continue
		}
		if err := walkOneTreeEdge(walk, edge, recordOffset, depth); err != nil {
			return err
		}
	}
	return nil
}

// walkOneTreeEdge dispatches one outgoing tree edge descriptor.
//
// Takes walk (*treeWalkState) which holds the tree context and cursors.
// Takes edge (*DAGEdgeSpec) which describes the outgoing field.
// Takes recordOffset (uint64) which locates the containing record in walk.buffer.
// Takes depth (int) which bounds intermediate recursion.
//
// Returns error which reports the first tree-order, sort-order or ownership violation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows walk claim=P-CODEGEN-TREE-EDGES
func walkOneTreeEdge(walk *treeWalkState, edge *DAGEdgeSpec, recordOffset uint64, depth int) error {
	fieldOffset := recordOffset + uint64(edge.FieldOffset)
	switch edge.Kind {
	case DAGEdgeRef:
		return walkTreeRefAt(walk, fieldOffset, edge.TargetVertex, edge.TargetNode, depth)
	case DAGEdgeRecordSlice:
		return walkTreeSliceAt(walk, fieldOffset, edge.TargetVertex, edge.TargetNode, depth)
	case DAGEdgeUnion:
		return walkTreeUnionAt(walk, fieldOffset, edge.ArmStart, edge.ArmCount, depth)
	case DAGEdgeUnionSlice:
		return walkTreeUnionSlice(walk, fieldOffset, edge, depth)
	case DAGEdgeRefVectorSlice:
	}
	return nil
}

// walkTreeRefAt checks a single tree reference to either the anchor or an intermediate.
//
// Takes walk (*treeWalkState) which holds the tree context and cursors.
// Takes fieldOffset (uint64) which locates the 4-byte reference in walk.buffer.
// Takes targetVertex (int16) which is 0 when referencing the anchor record.
// Takes targetNode (int16) which selects an intermediate record when non-negative.
// Takes depth (int) which bounds intermediate recursion.
//
// Returns error which reports non-BFS anchor order or out-of-order intermediate claims.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows walk claim=P-CODEGEN-TREE-EDGES
func walkTreeRefAt(walk *treeWalkState, fieldOffset uint64, targetVertex, targetNode int16, depth int) error {
	reference := binary.LittleEndian.Uint32(walk.buffer[fieldOffset : fieldOffset+verifyRefWidth])
	if reference == 0 {
		return nil
	}
	if targetVertex == 0 {
		if !referenceInTable(reference, walk.anchorMeta.Count) {
			return FailVerify(walk.diagnostic, PhaseRecords, walk.spec.AnchorSectionID, fieldOffset, treeNodeIndex32(walk.nodeIndex), "tree reference out of bounds", ErrBoundsViolation)
		}
		childIndex := uint64(reference - 1)
		if ownedEntryOutOfOrder(childIndex, walk.internalCursor, walk.strict) || childIndex <= walk.nodeIndex {
			return FailVerify(walk.diagnostic, PhaseRecords, walk.spec.AnchorSectionID, fieldOffset, treeNodeIndex32(walk.nodeIndex), "tree reference is not in breadth-first order", ErrCycleOrDAGBomb)
		}
		walk.internalCursor = childIndex + 1
		return nil
	}
	if targetNode < 0 {
		return nil
	}
	child := walk.spec.Intermediates[targetNode]
	meta := walk.sections[child.Slot]
	if !referenceInTable(reference, meta.Count) {
		return FailVerify(walk.diagnostic, PhaseRecords, walk.spec.AnchorSectionID, fieldOffset, treeNodeIndex32(walk.nodeIndex), "tree owned reference out of bounds", ErrBoundsViolation)
	}
	if err := claimTreeIntermediate(walk, int(targetNode), uint64(reference-1), uint64(reference), fieldOffset); err != nil {
		return err
	}
	childOffset := uint64(meta.Offset) + uint64(reference-1)*uint64(meta.Stride)
	return walkTreeNodeEdges(walk, child, childOffset, meta.Stride, depth+1)
}

// walkTreeSliceAt checks a tree child slice targeting either the anchor or an
// intermediate record table.
//
// Takes walk (*treeWalkState) which holds the tree context and cursors.
// Takes fieldOffset (uint64) which locates the 8-byte (start, count) pair.
// Takes targetVertex (int16) which is 0 when targeting the anchor table.
// Takes targetNode (int16) which selects an intermediate record when non-negative.
// Takes depth (int) which bounds intermediate recursion.
//
// Returns error which reports non-BFS order, sort-order violations or bad owned claims.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows walk claim=P-CODEGEN-TREE-EDGES
func walkTreeSliceAt(walk *treeWalkState, fieldOffset uint64, targetVertex, targetNode int16, depth int) error {
	start := binary.LittleEndian.Uint32(walk.buffer[fieldOffset : fieldOffset+verifyRefWidth])
	count := binary.LittleEndian.Uint32(walk.buffer[fieldOffset+verifyRefWidth : fieldOffset+verifySliceFieldWidth])
	if count == 0 {
		return nil
	}
	if targetVertex == 0 {
		return walkTreeAnchorSlice(walk, fieldOffset, start, count)
	}
	if targetNode < 0 {
		return nil
	}
	child := walk.spec.Intermediates[targetNode]
	meta := walk.sections[child.Slot]
	if !sliceInTable(start, count, meta.Count) {
		return FailVerify(walk.diagnostic, PhaseRecords, walk.spec.AnchorSectionID, fieldOffset, treeNodeIndex32(walk.nodeIndex), "tree owned slice out of bounds", ErrBoundsViolation)
	}
	if err := claimTreeIntermediate(walk, int(targetNode), uint64(start), uint64(start)+uint64(count), fieldOffset); err != nil {
		return err
	}
	for item := range count {
		childOffset := uint64(meta.Offset) + uint64(start+item)*uint64(meta.Stride)
		if err := walkTreeNodeEdges(walk, child, childOffset, meta.Stride, depth+1); err != nil {
			return err
		}
	}
	return nil
}

// walkTreeAnchorSlice checks a non-empty child slice of anchor records and advances the
// breadth-first cursor past it.
//
// Takes walk (*treeWalkState) which holds the tree context and cursors.
// Takes fieldOffset (uint64) which locates the referring slice field for diagnostics.
// Takes start (uint32) which gives the first child index.
// Takes count (uint32) which gives the number of children.
//
// Returns error which reports an out-of-bounds slice, non-BFS order or bad sort order.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows walk claim=P-CODEGEN-TREE-EDGES
func walkTreeAnchorSlice(walk *treeWalkState, fieldOffset uint64, start, count uint32) error {
	if !sliceInTable(start, count, walk.anchorMeta.Count) {
		return FailVerify(walk.diagnostic, PhaseRecords, walk.spec.AnchorSectionID, fieldOffset, treeNodeIndex32(walk.nodeIndex), "tree slice out of bounds", ErrBoundsViolation)
	}
	startU64 := uint64(start)
	if ownedEntryOutOfOrder(startU64, walk.internalCursor, walk.strict) || startU64 <= walk.nodeIndex {
		return FailVerify(walk.diagnostic, PhaseRecords, walk.spec.AnchorSectionID, fieldOffset, treeNodeIndex32(walk.nodeIndex), "tree slice is not in breadth-first order", ErrCycleOrDAGBomb)
	}
	if walk.spec.AnchorSortKeyKind != SortKeyNone {
		if err := verifyTreeAnchorSliceSorted(walk, start, count, fieldOffset); err != nil {
			return err
		}
	}
	walk.internalCursor = startU64 + uint64(count)
	return nil
}

// walkTreeUnionAt dispatches one 8-byte union slot inside a tree walk.
//
// Takes walk (*treeWalkState) which holds the tree context and cursors.
// Takes slotOffset (uint64) which locates the 8-byte union slot in walk.buffer.
// Takes armStart (uint16) which gives the start index in walk.spec.UnionArms.
// Takes armCount (uint16) which gives the number of arms to inspect.
// Takes depth (int) which bounds intermediate recursion.
//
// Returns error which reports the first tree-order or ownership violation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows walk claim=P-CODEGEN-TREE-EDGES
func walkTreeUnionAt(walk *treeWalkState, slotOffset uint64, armStart, armCount uint16, depth int) error {
	tag := walk.buffer[slotOffset]
	arms := walk.spec.UnionArms[armStart:graphWindowEnd(armStart, armCount)]
	for index := range arms {
		if arms[index].Tag == tag {
			return walkTreeRefAt(walk, slotOffset+dagUnionPayloadOffset, arms[index].TargetVertex, arms[index].TargetNode, depth)
		}
	}
	return nil
}

// walkTreeUnionSlice iterates an 8-byte union vector slice inside a tree walk.
//
// Takes walk (*treeWalkState) which holds the tree context and cursors.
// Takes fieldOffset (uint64) which locates the 8-byte (start, count) pair.
// Takes edge (*DAGEdgeSpec) which supplies the target slot and union arms.
// Takes depth (int) which bounds intermediate recursion.
//
// Returns error which reports the first tree-order or ownership violation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows walk claim=P-CODEGEN-TREE-EDGES
func walkTreeUnionSlice(walk *treeWalkState, fieldOffset uint64, edge *DAGEdgeSpec, depth int) error {
	start := binary.LittleEndian.Uint32(walk.buffer[fieldOffset : fieldOffset+verifyRefWidth])
	count := binary.LittleEndian.Uint32(walk.buffer[fieldOffset+verifyRefWidth : fieldOffset+verifySliceFieldWidth])
	meta := walk.sections[edge.TargetSlot]
	if !sliceInTable(start, count, meta.Count) {
		return FailVerify(walk.diagnostic, PhaseRecords, walk.spec.AnchorSectionID, fieldOffset, treeNodeIndex32(walk.nodeIndex), "tree union slice out of bounds", ErrBoundsViolation)
	}
	for item := range count {
		armOffset := uint64(meta.Offset) + uint64(start+item)*dagUnionSlotWidth
		if err := walkTreeUnionAt(walk, armOffset, edge.ArmStart, edge.ArmCount, depth); err != nil {
			return err
		}
	}
	return nil
}

// claimTreeIntermediate verifies and advances the walk-order cursor for an intermediate.
//
// Takes walk (*treeWalkState) which holds the tree context and cursors.
// Takes intermediate (int) which selects the cursor entry.
// Takes start (uint64) which gives the first claimed zero-based index.
// Takes end (uint64) which gives the exclusive end index after the claim.
// Takes fieldOffset (uint64) which locates the referring field for diagnostics.
//
// Returns error which is ErrNonCanonical when the claim violates walk order.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows walk claim=P-CODEGEN-TREE-EDGES
func claimTreeIntermediate(walk *treeWalkState, intermediate int, start, end, fieldOffset uint64) error {
	if ownedEntryOutOfOrder(start, walk.cursors[intermediate], walk.strict) {
		return FailVerify(walk.diagnostic, PhaseRecords, walk.spec.AnchorSectionID, fieldOffset, treeNodeIndex32(walk.nodeIndex), "tree owned reference is not in walk order", ErrNonCanonical)
	}
	walk.cursors[intermediate] = end
	return nil
}

// verifyTreeAnchorSliceSorted enforces strictly ascending sort keys within one anchor
// child slice.
//
// Takes walk (*treeWalkState) which holds the tree context and anchor metadata.
// Takes start (uint32) which gives the first child index.
// Takes count (uint32) which gives the number of children in the slice.
// Takes fieldOffset (uint64) which locates the referring slice field for diagnostics.
//
// Returns error which is ErrUnsorted when keys are missing or not strictly ascending.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows walk claim=P-CODEGEN-TREE-EDGES
func verifyTreeAnchorSliceSorted(walk *treeWalkState, start, count uint32, fieldOffset uint64) error {
	keyOffset := walk.spec.AnchorSortKeyOffset
	if walk.spec.AnchorSortKeySince > 0 && count > 1 && uint64(walk.anchorMeta.Stride) < uint64(keyOffset)+uint64(walk.spec.AnchorSortKeySize) {
		return FailVerify(walk.diagnostic, PhaseRecords, walk.spec.AnchorSectionID, fieldOffset, treeNodeIndex32(walk.nodeIndex), "missing sort keys compare equal", ErrUnsorted)
	}
	for position := uint32(1); position < count; position++ {
		previousOffset := uint64(walk.anchorMeta.Offset) + uint64(start+position-1)*uint64(walk.anchorMeta.Stride) + uint64(keyOffset)
		currentOffset := uint64(walk.anchorMeta.Offset) + uint64(start+position)*uint64(walk.anchorMeta.Stride) + uint64(keyOffset)
		if !sortKeysStrictlyAscending(walk.buffer, previousOffset, currentOffset, walk.spec.AnchorSortKeyKind) {
			return FailVerify(walk.diagnostic, PhaseRecords, walk.spec.AnchorSectionID, fieldOffset, treeNodeIndex32(walk.nodeIndex), "sorted table keys not strictly ascending", ErrUnsorted)
		}
	}
	return nil
}
