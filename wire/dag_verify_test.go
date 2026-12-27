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
	"bytes"
	"encoding/binary"
	"errors"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"math"
	"testing"
)

func TestVerifyDAGSingleTypeAndTiers(t *testing.T) {
	spec := DAGSpec{
		Vertices: []DAGNodeSpec{{Slot: 0, EdgeStart: 0, EdgeCount: 2}},
		Edges: []DAGEdgeSpec{
			{FieldOffset: 0, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRef},
			{FieldOffset: 4, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRef},
		},
		AnchorSectionID: 2,
		AnchorIsRoot:    true,
	}

	buffer := make([]byte, 4*8)
	binary.LittleEndian.PutUint32(buffer[0*8+0:], 2)
	binary.LittleEndian.PutUint32(buffer[0*8+4:], 3)
	binary.LittleEndian.PutUint32(buffer[1*8+0:], 4)
	binary.LittleEndian.PutUint32(buffer[2*8+0:], 4)
	sections := []SectionMeta{{Offset: 0, ByteLength: 32, Count: 4, Stride: 8, Present: true}}

	strictLimits := DefaultVerifyLimits(WithStrictCanonical())
	var diagnostic VerifyDiagnostic
	require.NoError(t, VerifyDAG(buffer, &strictLimits, sections, &spec, &diagnostic))

	if !raceEnabled {
		assert.Zero(t, testing.AllocsPerRun(20, func() {
			_ = VerifyDAG(buffer, &strictLimits, sections, &spec, &diagnostic)
		}))
	}

	shallow := DefaultVerifyLimits(WithMaxDepth(2))
	err := VerifyDAG(buffer, &shallow, sections, &spec, &diagnostic)
	require.ErrorIs(t, err, ErrLimitExceeded)
	assert.Equal(t, "DAG depth exceeds MaxDepth", diagnostic.Message)

	tightPaths := DefaultVerifyLimits(WithMaxDAGExpandedPaths(4))
	err = VerifyDAG(buffer, &tightPaths, sections, &spec, &diagnostic)
	require.ErrorIs(t, err, ErrCycleOrDAGBomb)
	assert.Equal(t, "DAG path amplification exceeds limit", diagnostic.Message)

	cyclic := bytes.Clone(buffer)
	binary.LittleEndian.PutUint32(cyclic[3*8+0:], 1)
	compat := DefaultVerifyLimits()
	err = VerifyDAG(cyclic, &compat, sections, &spec, &diagnostic)
	require.ErrorIs(t, err, ErrCycleOrDAGBomb)
	assert.Equal(t, "DAG cycle or backward edge", diagnostic.Message)

	for _, nodeCount := range []uint32{100, 2100} {
		chainBuffer := make([]byte, nodeCount*8)
		for index := range nodeCount - 1 {
			binary.LittleEndian.PutUint32(chainBuffer[index*8:], index+2)
		}
		chainSections := []SectionMeta{{Offset: 0, ByteLength: uint32(len(chainBuffer)), Count: nodeCount, Stride: 8, Present: true}}
		var scratch VerifyScratch
		limits := DefaultVerifyLimits(WithMaxDepth(nodeCount), WithMaxDAGNodes(nodeCount))
		limits.Scratch = &scratch
		require.NoError(t, VerifyDAG(chainBuffer, &limits, chainSections, &spec, &diagnostic))

		if !raceEnabled && nodeCount == 100 {
			assert.Zero(t, testing.AllocsPerRun(10, func() {
				_ = VerifyDAG(chainBuffer, &limits, chainSections, &spec, &diagnostic)
			}))
		}
	}
}

func TestVerifyDAGMultiTypeAndCycle(t *testing.T) {
	t.Parallel()

	spec := DAGSpec{
		Vertices: []DAGNodeSpec{
			{Slot: 0, EdgeStart: 0, EdgeCount: 1},
			{Slot: 1, EdgeStart: 1, EdgeCount: 1},
		},
		Edges: []DAGEdgeSpec{
			{FieldOffset: 0, TargetVertex: 1, TargetNode: -1, Kind: DAGEdgeRef},
			{FieldOffset: 0, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRef},
		},
		AnchorSectionID: 2,
		AnchorIsRoot:    true,
	}

	buffer := make([]byte, 3*8)
	binary.LittleEndian.PutUint32(buffer[0*8:], 1)
	binary.LittleEndian.PutUint32(buffer[2*8:], 2)
	sections := []SectionMeta{
		{Offset: 0, ByteLength: 16, Count: 2, Stride: 8, Present: true},
		{Offset: 16, ByteLength: 8, Count: 1, Stride: 8, Present: true},
	}
	strict := DefaultVerifyLimits(WithStrictCanonical())
	var diagnostic VerifyDiagnostic
	require.NoError(t, VerifyDAG(buffer, &strict, sections, &spec, &diagnostic))

	cyclic := bytes.Clone(buffer)
	binary.LittleEndian.PutUint32(cyclic[2*8:], 1)
	err := VerifyDAG(cyclic, &strict, sections, &spec, &diagnostic)
	require.ErrorIs(t, err, ErrCycleOrDAGBomb)
	assert.Equal(t, "mutual cycle in DAG component", diagnostic.Message)
}

func TestVerifyTreeBFSAndSorted(t *testing.T) {
	spec := TreeSpec{
		AnchorSlot:          0,
		AnchorSectionID:     2,
		AnchorEdgeStart:     0,
		AnchorEdgeCount:     1,
		AnchorSortKeyOffset: 0,
		AnchorSortKeySize:   4,
		AnchorSortKeyKind:   SortKeyI32,
		Edges: []DAGEdgeSpec{
			{FieldOffset: 8, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRecordSlice},
		},
	}

	buffer := make([]byte, 3*16)
	binary.LittleEndian.PutUint32(buffer[0*16+8:], 1)
	binary.LittleEndian.PutUint32(buffer[0*16+12:], 2)
	minusFive := int32(-5)
	binary.LittleEndian.PutUint32(buffer[1*16+0:], uint32(minusFive))
	binary.LittleEndian.PutUint32(buffer[2*16+0:], 10)
	sections := []SectionMeta{{Offset: 0, ByteLength: 48, Count: 3, Stride: 16, Present: true}}

	strict := DefaultVerifyLimits(WithStrictCanonical())
	var diagnostic VerifyDiagnostic
	require.NoError(t, VerifyTree(buffer, &strict, sections, 1, &spec, &diagnostic))

	if !raceEnabled {
		assert.Zero(t, testing.AllocsPerRun(20, func() {
			_ = VerifyTree(buffer, &strict, sections, 1, &spec, &diagnostic)
		}))
	}

	depthOne := DefaultVerifyLimits(WithStrictCanonical(), WithMaxDepth(1))
	err := VerifyTree(buffer, &depthOne, sections, 1, &spec, &diagnostic)
	require.ErrorIs(t, err, ErrLimitExceeded)
	assert.Equal(t, "tree depth exceeds MaxDepth", diagnostic.Message)

	unsorted := bytes.Clone(buffer)
	binary.LittleEndian.PutUint32(unsorted[1*16+0:], 20)
	binary.LittleEndian.PutUint32(unsorted[2*16+0:], uint32(minusFive))
	err = VerifyTree(unsorted, &strict, sections, 1, &spec, &diagnostic)
	require.ErrorIs(t, err, ErrUnsorted)
	assert.Equal(t, "sorted table keys not strictly ascending", diagnostic.Message)

	badOrder := bytes.Clone(buffer)
	binary.LittleEndian.PutUint32(badOrder[1*16+8:], 1)
	binary.LittleEndian.PutUint32(badOrder[1*16+12:], 1)
	err = VerifyTree(badOrder, &strict, sections, 1, &spec, &diagnostic)
	require.ErrorIs(t, err, ErrCycleOrDAGBomb)
	assert.Equal(t, "tree slice is not in breadth-first order", diagnostic.Message)

	err = VerifyTree(buffer, &strict, sections, 0, &spec, &diagnostic)
	require.ErrorIs(t, err, ErrNonCanonical)
	assert.Equal(t, "tree has no external roots", diagnostic.Message)
}

func TestVerifyDAGUnionSliceAndLargeRPO(t *testing.T) {
	t.Parallel()

	spec := DAGSpec{
		Vertices: []DAGNodeSpec{{Slot: 0, EdgeStart: 0, EdgeCount: 3}},
		ExternalSources: []DAGNodeSpec{
			{Slot: 3, EdgeStart: 3, EdgeCount: 1},
		},
		Edges: []DAGEdgeSpec{
			{FieldOffset: 0, TargetSlot: 1, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRefVectorSlice},
			{FieldOffset: 8, ArmStart: 0, ArmCount: 1, TargetVertex: -1, TargetNode: -1, Kind: DAGEdgeUnion},
			{FieldOffset: 16, TargetSlot: 2, ArmStart: 0, ArmCount: 1, TargetVertex: -1, TargetNode: -1, Kind: DAGEdgeUnionSlice},
			{FieldOffset: 0, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRef},
		},
		UnionArms: []DAGUnionArm{
			{Tag: 1, TargetVertex: 0, TargetNode: -1},
		},
		AnchorSectionID: 2,
		AnchorIsRoot:    false,
	}

	const count = 70
	vertexBytes := count * 24
	referenceVectorOffset := vertexBytes
	referenceVectorBytes := 4
	unionSliceOffset := referenceVectorOffset + referenceVectorBytes
	unionSliceBytes := 8
	externalOffset := unionSliceOffset + unionSliceBytes
	externalBytes := 8
	buffer := make([]byte, externalOffset+externalBytes)

	binary.LittleEndian.PutUint32(buffer[0:], 0)
	binary.LittleEndian.PutUint32(buffer[4:], 1)
	buffer[8] = 1
	binary.LittleEndian.PutUint32(buffer[12:], 3)
	binary.LittleEndian.PutUint32(buffer[16:], 0)
	binary.LittleEndian.PutUint32(buffer[20:], 1)

	binary.LittleEndian.PutUint32(buffer[referenceVectorOffset:], 2)
	buffer[unionSliceOffset] = 1
	binary.LittleEndian.PutUint32(buffer[unionSliceOffset+4:], 4)

	for index := 3; index < count-1; index++ {
		offset := index * 24
		buffer[offset+8] = 1
		binary.LittleEndian.PutUint32(buffer[offset+12:], uint32(index+2))
	}

	binary.LittleEndian.PutUint32(buffer[externalOffset:], 1)

	sections := []SectionMeta{
		{Offset: 0, ByteLength: uint32(vertexBytes), Count: count, Stride: 24, Present: true},
		{Offset: uint32(referenceVectorOffset), ByteLength: uint32(referenceVectorBytes), Count: 1, Stride: 4, Present: true},
		{Offset: uint32(unionSliceOffset), ByteLength: uint32(unionSliceBytes), Count: 1, Stride: 8, Present: true},
		{Offset: uint32(externalOffset), ByteLength: uint32(externalBytes), Count: 1, Stride: 8, Present: true},
	}

	strict := DefaultVerifyLimits(WithStrictCanonical(), WithMaxDepth(count))
	var diagnostic VerifyDiagnostic
	require.NoError(t, VerifyDAG(buffer, &strict, sections, &spec, &diagnostic))
}

func TestPushDAGWalkWithoutOverflowFails(t *testing.T) {
	t.Parallel()

	var walkStack [1]uint32
	state := dagState{WalkStack: walkStack[:], Action: dagActionPushWalkStack}
	require.NoError(t, applyDAGEdge(7, &state, nil))
	assert.Equal(t, 1, state.WalkTop)

	err := applyDAGEdge(8, &state, nil)
	require.ErrorIs(t, err, ErrInvalidValue, "a full stack without overflow storage must not drop entries")
	assert.Equal(t, 1, state.WalkTop)

	var overflow []uint32
	require.NoError(t, applyDAGEdge(8, &state, &overflow))
	assert.Equal(t, []uint32{8}, overflow)
	assert.Equal(t, uint32(8), popDAGWalk(&state, &overflow))
	assert.Equal(t, uint32(7), popDAGWalk(&state, &overflow))
}

func dagIntermediateFixture() (DAGSpec, []byte, []SectionMeta) {
	spec := DAGSpec{
		Vertices:      []DAGNodeSpec{{Slot: 0, EdgeStart: 0, EdgeCount: 1}},
		Intermediates: []DAGNodeSpec{{Slot: 1, EdgeStart: 1, EdgeCount: 1}},
		Edges: []DAGEdgeSpec{
			{FieldOffset: 0, TargetSlot: 1, TargetVertex: -1, TargetNode: 0, Kind: DAGEdgeRecordSlice},
			{FieldOffset: 0, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRef},
		},
		AnchorSectionID: 2,
		AnchorIsRoot:    true,
	}
	buffer := make([]byte, 2*8+4)
	binary.LittleEndian.PutUint32(buffer[4:], 1)
	binary.LittleEndian.PutUint32(buffer[16:], 2)
	sections := []SectionMeta{
		{Offset: 0, ByteLength: 16, Count: 2, Stride: 8, Present: true},
		{Offset: 16, ByteLength: 4, Count: 1, Stride: 4, Present: true},
	}
	return spec, buffer, sections
}

func dagReferenceVectorFixture() (DAGSpec, []byte, []SectionMeta) {
	spec := DAGSpec{
		Vertices: []DAGNodeSpec{{Slot: 0, EdgeStart: 0, EdgeCount: 2}},
		Edges: []DAGEdgeSpec{
			{FieldOffset: 0, TargetSlot: 1, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRefVectorSlice},
			{FieldOffset: 8, TargetSlot: 2, ArmStart: 0, ArmCount: 1, TargetVertex: -1, TargetNode: -1, Kind: DAGEdgeUnionSlice},
		},
		UnionArms:       []DAGUnionArm{{Tag: 1, TargetVertex: 0, TargetNode: -1}},
		AnchorSectionID: 2,
		AnchorIsRoot:    true,
	}
	buffer := make([]byte, 2*16+4+8)
	binary.LittleEndian.PutUint32(buffer[4:], 1)
	binary.LittleEndian.PutUint32(buffer[32:], 2)
	sections := []SectionMeta{
		{Offset: 0, ByteLength: 32, Count: 2, Stride: 16, Present: true},
		{Offset: 32, ByteLength: 4, Count: 1, Stride: 4, Present: true},
		{Offset: 36, ByteLength: 8, Count: 1, Stride: 8, Present: true},
	}
	return spec, buffer, sections
}

func TestVerifyDAGRejectsOutOfRangeEdges(t *testing.T) {
	t.Parallel()

	single := DAGSpec{
		Vertices: []DAGNodeSpec{{Slot: 0, EdgeStart: 0, EdgeCount: 1}},
		Edges: []DAGEdgeSpec{
			{FieldOffset: 0, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRef},
		},
		AnchorSectionID: 2,
		AnchorIsRoot:    true,
	}
	singleBuffer := make([]byte, 2*4)
	binary.LittleEndian.PutUint32(singleBuffer[0:], 2)
	singleSections := []SectionMeta{{Offset: 0, ByteLength: 8, Count: 2, Stride: 4, Present: true}}
	intermediateSpec, intermediateBuffer, intermediateSections := dagIntermediateFixture()
	vectorSpec, vectorBuffer, vectorSections := dagReferenceVectorFixture()
	for _, test := range []struct {
		spec     *DAGSpec
		edit     func([]byte)
		name     string
		buffer   []byte
		sections []SectionMeta
	}{
		{
			name:     "vertex reference beyond table",
			spec:     &single,
			buffer:   singleBuffer,
			sections: singleSections,
			edit:     func(buffer []byte) { binary.LittleEndian.PutUint32(buffer[0:], 9) },
		},
		{
			name:     "intermediate slice beyond table",
			spec:     &intermediateSpec,
			buffer:   intermediateBuffer,
			sections: intermediateSections,
			edit:     func(buffer []byte) { binary.LittleEndian.PutUint32(buffer[0:], 1) },
		},
		{
			name:     "intermediate slice start wraps",
			spec:     &intermediateSpec,
			buffer:   intermediateBuffer,
			sections: intermediateSections,
			edit:     func(buffer []byte) { binary.LittleEndian.PutUint32(buffer[0:], math.MaxUint32) },
		},
		{
			name:     "intermediate reference beyond vertex table",
			spec:     &intermediateSpec,
			buffer:   intermediateBuffer,
			sections: intermediateSections,
			edit:     func(buffer []byte) { binary.LittleEndian.PutUint32(buffer[16:], 3) },
		},
		{
			name:     "reference vector slice beyond vector",
			spec:     &vectorSpec,
			buffer:   vectorBuffer,
			sections: vectorSections,
			edit:     func(buffer []byte) { binary.LittleEndian.PutUint32(buffer[4:], 2) },
		},
		{
			name:     "zero reference vector entry",
			spec:     &vectorSpec,
			buffer:   vectorBuffer,
			sections: vectorSections,
			edit:     func(buffer []byte) { binary.LittleEndian.PutUint32(buffer[32:], 0) },
		},
		{
			name:     "reference vector entry beyond vertex table",
			spec:     &vectorSpec,
			buffer:   vectorBuffer,
			sections: vectorSections,
			edit:     func(buffer []byte) { binary.LittleEndian.PutUint32(buffer[32:], 3) },
		},
		{
			name:     "union slice beyond vector",
			spec:     &vectorSpec,
			buffer:   vectorBuffer,
			sections: vectorSections,
			edit:     func(buffer []byte) { binary.LittleEndian.PutUint32(buffer[12:], 2) },
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			t.Parallel()
			for _, limits := range []VerifyLimits{DefaultVerifyLimits(), DefaultVerifyLimits(WithStrictCanonical())} {
				require.NoError(t, VerifyDAG(test.buffer, &limits, test.sections, test.spec, nil), "unedited fixture")
				hostile := bytes.Clone(test.buffer)
				test.edit(hostile)
				var diagnostic VerifyDiagnostic
				require.NotPanics(t, func() {
					require.ErrorIs(t, VerifyDAG(hostile, &limits, test.sections, test.spec, &diagnostic), ErrBoundsViolation)
				})
			}
		})
	}
}

func TestVerifyDAGRejectsNodeCountAtFinishBit(t *testing.T) {
	t.Parallel()

	spec := DAGSpec{
		Vertices:        []DAGNodeSpec{{Slot: 0}, {Slot: 1}},
		AnchorSectionID: 2,
	}
	sections := []SectionMeta{
		{Count: uint32(dagFinishedBit) - 1, Present: true},
		{Count: 1, Present: true},
	}
	limits := DefaultVerifyLimits(WithMaxDAGNodes(math.MaxUint32))
	var diagnostic VerifyDiagnostic
	require.ErrorIs(t, VerifyDAG(nil, &limits, sections, &spec, &diagnostic), ErrLimitExceeded)
	assert.Equal(t, "DAG node count exceeds MaxDAGNodes", diagnostic.Message)
}

func TestVerifyDAGHeapTierWithoutScratchAndWideDepth(t *testing.T) {
	t.Parallel()

	spec := DAGSpec{
		Vertices: []DAGNodeSpec{{Slot: 0, EdgeStart: 0, EdgeCount: 1}},
		Edges: []DAGEdgeSpec{
			{FieldOffset: 0, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRef},
		},
		AnchorSectionID: 2,
		AnchorIsRoot:    true,
	}
	const nodeCount = math.MaxUint16 + 2
	buffer := make([]byte, nodeCount*4)
	for index := range uint32(nodeCount - 1) {
		binary.LittleEndian.PutUint32(buffer[index*4:], index+2)
	}
	sections := []SectionMeta{{Offset: 0, ByteLength: uint32(len(buffer)), Count: nodeCount, Stride: 4, Present: true}}
	limits := DefaultVerifyLimits(WithStrictCanonical(), WithMaxDepth(nodeCount), WithMaxDAGNodes(nodeCount))
	require.NoError(t, VerifyDAG(buffer, &limits, sections, &spec, nil))

	shallow := DefaultVerifyLimits(WithMaxDepth(nodeCount-1), WithMaxDAGNodes(nodeCount))
	require.ErrorIs(t, VerifyDAG(buffer, &shallow, sections, &spec, nil), ErrLimitExceeded)
}

func TestVerifyDAGIntermediateRecordSlice(t *testing.T) {
	t.Parallel()

	spec, buffer, sections := dagIntermediateFixture()
	strict := DefaultVerifyLimits(WithStrictCanonical())
	require.NoError(t, VerifyDAG(buffer, &strict, sections, &spec, nil))

	backward := bytes.Clone(buffer)
	binary.LittleEndian.PutUint32(backward[16:], 1)
	require.ErrorIs(t, VerifyDAG(backward, &strict, sections, &spec, nil), ErrCycleOrDAGBomb)
}

func treeEdgeKindsFixture() (TreeSpec, []byte, []SectionMeta) {
	spec := TreeSpec{
		Intermediates:          []DAGNodeSpec{{Slot: 1, EdgeStart: 4, EdgeCount: 1}},
		IntermediateSectionIDs: []uint16{3},
		Edges: []DAGEdgeSpec{
			{FieldOffset: 0, TargetVertex: -1, TargetNode: 0, Kind: DAGEdgeRef},
			{FieldOffset: 8, ArmStart: 0, ArmCount: 2, TargetVertex: -1, TargetNode: -1, Kind: DAGEdgeUnion},
			{FieldOffset: 16, TargetSlot: 2, ArmStart: 0, ArmCount: 2, TargetVertex: -1, TargetNode: -1, Kind: DAGEdgeUnionSlice},
			{FieldOffset: 24, TargetVertex: -1, TargetNode: 0, Kind: DAGEdgeRecordSlice},
			{FieldOffset: 0, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRecordSlice},
		},
		UnionArms: []DAGUnionArm{
			{Tag: 1, TargetVertex: 0, TargetNode: -1},
			{Tag: 2, TargetVertex: -1, TargetNode: 0},
		},
		AnchorSlot:      0,
		AnchorSectionID: 2,
		AnchorEdgeStart: 0,
		AnchorEdgeCount: 4,
	}
	const (
		anchorBytes       = 4 * 32
		intermediateBytes = 2 * 8
		unionBytes        = 8
	)
	buffer := make([]byte, anchorBytes+intermediateBytes+unionBytes)
	binary.LittleEndian.PutUint32(buffer[0:], 1)
	buffer[8] = 1
	binary.LittleEndian.PutUint32(buffer[12:], 3)
	binary.LittleEndian.PutUint32(buffer[16:], 0)
	binary.LittleEndian.PutUint32(buffer[20:], 1)
	binary.LittleEndian.PutUint32(buffer[anchorBytes+0:], 1)
	binary.LittleEndian.PutUint32(buffer[anchorBytes+4:], 1)
	binary.LittleEndian.PutUint32(buffer[anchorBytes+8:], 3)
	binary.LittleEndian.PutUint32(buffer[anchorBytes+12:], 1)
	buffer[anchorBytes+intermediateBytes] = 2
	binary.LittleEndian.PutUint32(buffer[anchorBytes+intermediateBytes+4:], 2)
	sections := []SectionMeta{
		{Offset: 0, ByteLength: anchorBytes, Count: 4, Stride: 32, Present: true},
		{Offset: anchorBytes, ByteLength: intermediateBytes, Count: 2, Stride: 8, Present: true},
		{Offset: anchorBytes + intermediateBytes, ByteLength: unionBytes, Count: 1, Stride: 8, Present: true},
	}
	return spec, buffer, sections
}

func TestVerifyTreeEdgeKinds(t *testing.T) {
	t.Parallel()

	spec, buffer, sections := treeEdgeKindsFixture()
	strict := DefaultVerifyLimits(WithStrictCanonical())
	compatible := DefaultVerifyLimits()
	for _, limits := range []VerifyLimits{strict, compatible} {
		require.NoError(t, VerifyTree(buffer, &limits, sections, 1, &spec, nil), "mode %d", limits.Mode)
	}

	reclaimed := bytes.Clone(buffer)
	binary.LittleEndian.PutUint32(reclaimed[128+12:], 0)
	err := VerifyTree(reclaimed, &strict, sections, 1, &spec, nil)
	require.ErrorIs(t, err, ErrNonCanonical, "strict mode must reject an unclaimed node")

	reordered := bytes.Clone(buffer)
	binary.LittleEndian.PutUint32(reordered[148:], 1)
	var diagnostic VerifyDiagnostic
	err = VerifyTree(reordered, &compatible, sections, 1, &spec, &diagnostic)
	require.ErrorIs(t, err, ErrNonCanonical)
	assert.Equal(t, "tree owned reference is not in walk order", diagnostic.Message)

	backward := bytes.Clone(buffer)
	binary.LittleEndian.PutUint32(backward[12:], 1)
	err = VerifyTree(backward, &compatible, sections, 1, &spec, &diagnostic)
	require.ErrorIs(t, err, ErrCycleOrDAGBomb)
	assert.Equal(t, "tree reference is not in breadth-first order", diagnostic.Message)
}

func TestVerifyTreeRejectsOutOfRangeEdges(t *testing.T) {
	t.Parallel()

	spec, buffer, sections := treeEdgeKindsFixture()
	sorted := spec
	sorted.AnchorSortKeyOffset = 28
	sorted.AnchorSortKeySize = 4
	sorted.AnchorSortKeyKind = SortKeyU32
	for _, test := range []struct {
		spec    *TreeSpec
		edit    func([]byte)
		name    string
		message string
	}{
		{
			name:    "intermediate reference beyond table",
			spec:    &spec,
			edit:    func(buffer []byte) { binary.LittleEndian.PutUint32(buffer[0:], 9) },
			message: "tree owned reference out of bounds",
		},
		{
			name:    "anchor union reference beyond table",
			spec:    &spec,
			edit:    func(buffer []byte) { binary.LittleEndian.PutUint32(buffer[12:], 9) },
			message: "tree reference out of bounds",
		},
		{
			name:    "union slice beyond vector",
			spec:    &spec,
			edit:    func(buffer []byte) { binary.LittleEndian.PutUint32(buffer[20:], 2) },
			message: "tree union slice out of bounds",
		},
		{
			name: "intermediate slice beyond table",
			spec: &spec,
			edit: func(buffer []byte) {
				binary.LittleEndian.PutUint32(buffer[24:], 5)
				binary.LittleEndian.PutUint32(buffer[28:], 1)
			},
			message: "tree owned slice out of bounds",
		},
		{
			name: "sorted anchor slice starts beyond table",
			spec: &sorted,
			edit: func(buffer []byte) {
				binary.LittleEndian.PutUint32(buffer[128+0:], 5)
				binary.LittleEndian.PutUint32(buffer[128+4:], 2)
			},
			message: "tree slice out of bounds",
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			t.Parallel()
			hostile := bytes.Clone(buffer)
			test.edit(hostile)
			limits := DefaultVerifyLimits()
			var diagnostic VerifyDiagnostic
			require.NotPanics(t, func() {
				require.ErrorIs(t, VerifyTree(hostile, &limits, sections, 1, test.spec, &diagnostic), ErrBoundsViolation)
			})
			assert.Equal(t, test.message, diagnostic.Message)
		})
	}
}

func FuzzVerifyGraphHostileBytes(f *testing.F) {
	f.Add([]byte{9, 0, 0, 0}, uint8(0), uint8(0))
	f.Add([]byte{0xff, 0xff, 0xff, 0xff, 1, 0, 0, 0}, uint8(1), uint8(0))
	f.Add([]byte{2, 0, 0, 0}, uint8(2), uint8(32))
	f.Add([]byte{5, 0, 0, 0, 2, 0, 0, 0}, uint8(3), uint8(128))
	f.Fuzz(func(t *testing.T, overlay []byte, fixture, position uint8) {
		limits := []VerifyLimits{DefaultVerifyLimits(), DefaultVerifyLimits(WithStrictCanonical())}
		if fixture%4 == 3 {
			spec, buffer, sections := treeEdgeKindsFixture()
			copy(buffer[int(position)%len(buffer):], overlay)
			for index := range limits {
				require.NotPanics(t, func() { _ = VerifyTree(buffer, &limits[index], sections, 1, &spec, nil) })
			}
			return
		}
		var (
			spec     DAGSpec
			buffer   []byte
			sections []SectionMeta
		)
		switch fixture % 4 {
		case 0:
			spec, buffer, sections = dagIntermediateFixture()
		case 1:
			spec, buffer, sections = dagReferenceVectorFixture()
		default:
			spec = DAGSpec{
				Vertices:        []DAGNodeSpec{{Slot: 0, EdgeStart: 0, EdgeCount: 2}},
				Edges:           []DAGEdgeSpec{{FieldOffset: 0, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRef}, {FieldOffset: 4, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRef}},
				AnchorSectionID: 2,
				AnchorIsRoot:    true,
			}
			buffer = make([]byte, 80*8)
			sections = []SectionMeta{{Offset: 0, ByteLength: uint32(len(buffer)), Count: 80, Stride: 8, Present: true}}
		}
		copy(buffer[int(position)%len(buffer):], overlay)
		for index := range limits {
			require.NotPanics(t, func() { _ = VerifyDAG(buffer, &limits[index], sections, &spec, nil) })
		}
	})
}

func generateDAGDispatch(shape uint8, strict bool) ([]byte, *VerifyLimits, []SectionMeta, *DAGSpec) {
	buffer, limits, sections, spec := dagChain(1+uint32(shape), strict)
	switch shape % 12 {
	case 0:
		limits = nil
	case 1:
		spec = nil
	case 2:
		sections = nil
	case 3:
		spec.Vertices = nil
	case 4:
		limits.MaxDAGNodes--
	case 5:
		buffer = buffer[:len(buffer)-1]
	case 6:
		binary.LittleEndian.PutUint32(buffer, 1)
	case 7:
		sections[0].Count = 0
	case 8:
		sections[0].Count = dagFinishedBit
		limits.MaxDAGNodes = dagFinishedBit
	case 9:
		spec.Vertices[0].Slot = 1
	}
	return buffer, limits, sections, spec
}

func dagChain(count uint32, strict bool) ([]byte, *VerifyLimits, []SectionMeta, *DAGSpec) {
	spec := DAGSpec{Vertices: []DAGNodeSpec{{Slot: 0, EdgeCount: 1}},
		Edges: []DAGEdgeSpec{{TargetNode: -1, Kind: DAGEdgeRef}}, AnchorSectionID: 2, AnchorIsRoot: true}
	buffer := make([]byte, 4*count)
	for i := range count - 1 {
		binary.LittleEndian.PutUint32(buffer[4*i:], i+2)
	}
	sections := []SectionMeta{{Count: count, ByteLength: 4 * count, Stride: 4, Present: true}}
	limits := DefaultVerifyLimits(WithMaxDepth(count), WithMaxDAGNodes(count))
	if strict {
		limits.Mode = VerifyStrictCanonical
	}
	return buffer, &limits, sections, &spec
}

//rocq:ensures result claim=P-CODEGEN-GRAPH
func probeDAGStackThreshold(shape uint8, strict bool) bool {
	sizes := [...]uint32{1, dagSmallNodesMax - 1, dagSmallNodesMax, dagSmallNodesMax + 1, StackDAGNodesMax - 1, StackDAGNodesMax, StackDAGNodesMax + 1}
	count := sizes[int(shape)%len(sizes)]
	buffer, limits, sections, spec := dagChain(count, strict)
	if VerifyDAG(buffer, limits, sections, spec, nil) != nil {
		return false
	}
	binary.LittleEndian.PutUint32(buffer, 1)
	return errors.Is(VerifyDAG(buffer, limits, sections, spec, nil), ErrCycleOrDAGBomb)
}

func TestDAGStackThreshold(t *testing.T) {
	t.Parallel()
	for shape := range uint8(7) {
		for _, strict := range []bool{false, true} {
			assert.True(t, probeDAGStackThreshold(shape, strict), "wrong stack threshold for shape %d, strict %t", shape, strict)
		}
	}
}

func TestVerifyDAGNormalisesZeroMaxPaths(t *testing.T) {
	t.Parallel()
	const layers = 26
	buffer := make([]byte, layers*8)
	for index := range layers - 1 {
		next := uint32(index + 2)
		binary.LittleEndian.PutUint32(buffer[index*8:], next)
		binary.LittleEndian.PutUint32(buffer[index*8+4:], next)
	}
	spec := &DAGSpec{
		Vertices: []DAGNodeSpec{{Slot: 0, EdgeStart: 0, EdgeCount: 2}},
		Edges: []DAGEdgeSpec{
			{FieldOffset: 0, MinStride: 8, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRef},
			{FieldOffset: 4, MinStride: 8, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRef},
		},
		AnchorSectionID: 2,
		AnchorIsRoot:    true,
	}
	sections := []SectionMeta{{Offset: 0, Count: layers, ByteLength: layers * 8, Stride: 8, Present: true}}
	limits := &VerifyLimits{MaxDAGNodes: layers, MaxDepth: layers}
	err := VerifyDAG(buffer, limits, sections, spec, nil)
	require.ErrorIs(t, err, ErrCycleOrDAGBomb)
}
