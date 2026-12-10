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
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestGrowFrameOutput(t *testing.T) {
	t.Parallel()

	prefix := []byte("HDR!")
	grown, err := GrowFrameOutput(prefix, len(prefix), 16)
	require.NoError(t, err)
	require.Len(t, grown, 20)
	assert.Equal(t, "HDR!", string(grown[:4]))
	assert.True(t, AllZero(grown[4:]))

	_, err = GrowFrameOutput(prefix, -1, 8)
	require.ErrorIs(t, err, ErrLimitExceeded)

	_, err = GrowFrameOutput(prefix, 5, 8)
	require.ErrorIs(t, err, ErrLimitExceeded)

	_, err = GrowFrameOutput(prefix, len(prefix), math.MaxUint64)
	require.ErrorIs(t, err, ErrLimitExceeded)
}

func TestSaltedHeaderIDs(t *testing.T) {
	t.Parallel()

	canonical := []byte("canonical-ast")
	lineage := []byte("lineage-ast")
	salt := []byte("tenant-salt")

	fingerprint, compatibilityID := SaltedHeaderIDs(canonical, lineage, salt)
	assert.Equal(t, SaltedFingerprint(canonical, salt), fingerprint)
	assert.Equal(t, SaltedCompatibilityID(lineage, salt), compatibilityID)
}

func TestBuildFrameDescriptorsAndAppendSlab(t *testing.T) {
	t.Parallel()

	specs := []SectionSpec{
		{ID: SectionIDStringSlab, Kind: SectionKindStringSlab},
		{ID: SectionIDBlobSlab, Kind: SectionKindBlobSlab},
		{ID: 2, Kind: SectionKindRecordTable, Stride: 16},
		{ID: 3, Kind: SectionKindFixedVector, Stride: 4},
		{ID: 4, Kind: SectionKindRecordTable, Stride: 24},
	}
	counts := []uint64{0, 0, 5, 0, 2}
	var descriptors [5]SectionDescriptor
	var slots [5]uint16

	n, err := AppendSlabDescriptor(descriptors[:], slots[:], 0, SlabDescriptorSpec{
		Count:      3,
		ByteLength: 32,
		ID:         SectionIDStringSlab,
		Slot:       0,
		Kind:       SectionKindStringSlab,
		Flags:      SectionFlagOffsets16,
	})
	require.NoError(t, err)
	assert.Equal(t, 1, n)

	n, err = AppendSlabDescriptor(descriptors[:], slots[:], n, SlabDescriptorSpec{
		Count: 0,
		ID:    SectionIDBlobSlab,
		Slot:  1,
		Kind:  SectionKindBlobSlab,
	})
	require.NoError(t, err)
	assert.Equal(t, 1, n)

	added, err := BuildFrameDescriptors(specs, counts, descriptors[n:], slots[n:])
	require.NoError(t, err)
	assert.Equal(t, 2, added)

	assert.Equal(t, SectionIDStringSlab, descriptors[0].ID)
	assert.Equal(t, SectionFlagOffsets16, descriptors[0].Flags)
	assert.Equal(t, uint16(0), slots[0])

	assert.Equal(t, uint16(2), descriptors[1].ID)
	assert.Equal(t, uint32(80), descriptors[1].ByteLength)
	assert.Equal(t, uint32(5), descriptors[1].RecordCount)
	assert.Equal(t, uint32(16), descriptors[1].RecordStride)
	assert.Equal(t, uint16(2), slots[1])

	assert.Equal(t, uint16(4), descriptors[2].ID)
	assert.Equal(t, uint32(48), descriptors[2].ByteLength)
	assert.Equal(t, uint16(4), slots[2])

	overflowCounts := []uint64{0, 0, MaxWireBytesV1/16 + 1, 0, 0}
	_, err = BuildFrameDescriptors(specs, overflowCounts, descriptors[:], slots[:])
	require.ErrorIs(t, err, ErrLimitExceeded)

	_, err = AppendSlabDescriptor(descriptors[:], slots[:], 0, SlabDescriptorSpec{
		Count:      1,
		ByteLength: MaxWireBytesV1 + 1,
		ID:         SectionIDBlobSlab,
		Slot:       1,
		Kind:       SectionKindBlobSlab,
	})
	require.ErrorIs(t, err, ErrLimitExceeded)
}

func TestResetAndReleaseOversizedSlice(t *testing.T) {
	t.Parallel()

	a, b := 1, 2
	items := []*int{&a, &b}
	backing := items
	ResetSlice(&items)
	assert.Empty(t, items)
	assert.Equal(t, cap(backing), cap(items))
	assert.Nil(t, backing[0])
	assert.Nil(t, backing[1])

	released := false
	small := make([]int, 2, 8)
	ReleaseOversizedSlice(&small, 8, &released)
	assert.False(t, released)
	assert.NotNil(t, small)

	large := make([]int, 2, 16)
	ReleaseOversizedSlice(&large, 8, &released)
	assert.True(t, released)
	assert.Nil(t, large)
}

func TestInternPtrAndDAGIntern(t *testing.T) {
	t.Parallel()

	type node struct{ value int }
	n1, n2, n3 := &node{value: 1}, &node{value: 2}, &node{value: 3}

	var seen map[*node]uint32
	var queue []*node
	ref1, added, err := InternPtr(&seen, &queue, n1, 2)
	require.NoError(t, err)
	assert.Equal(t, uint32(1), ref1)
	assert.True(t, added)

	ref1Again, added, err := InternPtr(&seen, &queue, n1, 2)
	require.NoError(t, err)
	assert.Equal(t, uint32(1), ref1Again)
	assert.False(t, added)

	ref2, added, err := InternPtr(&seen, &queue, n2, 2)
	require.NoError(t, err)
	assert.Equal(t, uint32(2), ref2)
	assert.True(t, added)

	_, _, err = InternPtr(&seen, &queue, n3, 2)
	require.ErrorIs(t, err, ErrLimitExceeded)

	_, _, err = InternPtr(&seen, &queue, nil, 2)
	require.ErrorIs(t, err, ErrInvalidValue)

	var graph DAGEncodeGraph
	var dagSeen map[*node]uint32
	var dagPtrs []*node
	id0, err := DAGIntern(&graph, &dagSeen, &dagPtrs, n1, 0)
	require.NoError(t, err)
	assert.Equal(t, uint32(0), id0)

	id0Again, err := DAGIntern(&graph, &dagSeen, &dagPtrs, n1, 0)
	require.NoError(t, err)
	assert.Equal(t, uint32(0), id0Again)

	id1, err := DAGIntern(&graph, &dagSeen, &dagPtrs, n2, 1)
	require.NoError(t, err)
	assert.Equal(t, uint32(1), id1)
	assert.Equal(t, []uint8{0, 1}, graph.NodeKind)
	assert.Equal(t, []uint32{0, 1}, graph.NodeLocalIndex)

	require.NoError(t, graph.PushChild(id0))
	assert.Equal(t, []uint32{0}, graph.Stack)
	graph.VisitState[id0] = 1
	require.ErrorIs(t, graph.PushChild(id0), ErrCycleOrDAGBomb)
	graph.VisitState[id0] = 2
	require.NoError(t, graph.PushChild(id0))
	assert.Len(t, graph.Stack, 1)

	graph.Reset()
	assert.Empty(t, graph.Stack)
	assert.Empty(t, graph.VisitState)

	released := false
	graph.ReleaseOversized(0, &released)
	assert.True(t, released)
	assert.Nil(t, graph.Stack)
}

func TestBoolByteAndPendingFill(t *testing.T) {
	t.Parallel()

	assert.Equal(t, byte(0), BoolByte(false))
	assert.Equal(t, byte(1), BoolByte(true))

	var target int
	fill := PendingFill[int]{Output: &target, Index: 42}
	assert.Equal(t, &target, fill.Output)
	assert.Equal(t, uint32(42), fill.Index)
}
