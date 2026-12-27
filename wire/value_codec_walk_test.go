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
	"errors"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

//rocq:ensures result claim=P-VALUE-CODEC
func probeCodecSiblingOrder(scenario, prefix uint8) bool {
	base := uint32(prefix) + 1
	fault := uint32(scenario & 7)
	gap := scenario&8 != 0
	strict := scenario&128 != 0
	depth := uint32((scenario>>4)&7) + 1
	blob := func(index uint32) []byte {
		ref := base + index
		if fault != 0 {
			if gap && index >= fault {
				ref++
			}
			if !gap && index == fault {
				ref--
			}
		}
		return rawValueNode(ValueBytes, ref, 0)
	}
	entries := make([]byte, 6*ValueMapEntryStride)
	for i, pair := range [][2]uint32{{0, 6}, {1, 0}, {2, 9}, {3, 10}, {0, 13}, {0, 0}} {
		binary.LittleEndian.PutUint32(entries[i*8:], pair[0])
		binary.LittleEndian.PutUint32(entries[i*8+4:], pair[1])
	}
	table := rawValueTable([][]byte{
		rawValueNode(ValueList, 1, 4), rawValueNode(ValueMap, 0, 4),
		rawValueNode(ValueList, 10, 2), rawValueNode(ValueMap, 5, 1), blob(7),
		rawValueNode(ValueList, 6, 2), blob(1), blob(2),
		rawValueNode(ValueMap, 4, 1), blob(4), blob(5),
		rawValueNode(ValueList, 13, 1), blob(3), blob(6),
	}, entries)
	table.BlobCount = base + 8
	table.StringCount = 3
	limits := DefaultVerifyLimits()
	limits.MaxDepth = depth
	if strict {
		limits.Mode = VerifyStrictCanonical
	}
	var v ValueVerifier
	var seen [1]uint64
	if v.Init(table, &limits, seen[:]) != nil || seen[0] != 14 {
		return false
	}
	next, err := v.VerifyRef(1, uint64(base))
	switch {
	case depth < 4:
		return errors.Is(err, ErrLimitExceeded) && next == uint64(base)
	case fault != 0 && (!gap || strict):
		return errors.Is(err, ErrNonCanonical) && next == uint64(base+fault-1)
	default:
		end := uint64(base) + 7
		if fault != 0 && gap {
			end++
		}
		return err == nil && next == end && v.Finish() == nil
	}
}

//rocq:ensures result claim=P-VALUE-CODEC
func probeCodecSectionClaims(shape uint8, strict bool) bool {
	table := generateCodecTable(3)
	limits := DefaultVerifyLimits()
	if strict {
		limits.Mode = VerifyStrictCanonical
	}
	limits.MaxRecordsTotal = 4
	limits.MaxSliceLength = 2
	var want error
	switch shape % 8 {
	case 0:
		table.MapEntries = table.MapEntries[:len(table.MapEntries)-1]
		want = ErrBoundsViolation
	case 1:
		limits.MaxRecordsTotal--
		want = ErrLimitExceeded
	case 2:
		limits.MaxSliceLength--
		want = ErrLimitExceeded
	case 3:
		table.StringCount = 0
		want = ErrBoundsViolation
	case 4:
		binary.LittleEndian.PutUint32(table.MapEntries[12:], 3)
		want = ErrBoundsViolation
	case 5:
		binary.LittleEndian.PutUint32(table.MapEntries[4:], 2)
		want = ErrCycleOrDAGBomb
	case 6:
		limits.MaxDepth = 1
	}
	var v ValueVerifier
	if err := v.Init(table, &limits, nil); err != nil || want != nil {
		return errors.Is(err, want)
	}
	err := v.Finish()
	if strict {
		return errors.Is(err, ErrNonCanonical)
	}
	if limits.MaxDepth == 1 {
		return errors.Is(err, ErrLimitExceeded)
	}
	return err == nil && testBit(v.visitedWords(), 0) && testBit(v.visitedWords(), 1)
}

func TestValueCodecSiblingOrder(t *testing.T) {
	t.Parallel()
	for shape := range 8 {
		assert.True(t, probeCodecSectionClaims(uint8(shape), false), "wrong compatible section claims for shape %d", shape)
		assert.True(t, probeCodecSectionClaims(uint8(shape), true), "wrong strict section claims for shape %d", shape)
	}
	for scenario := range 256 {
		for _, prefix := range []uint8{0, 1, 63, 255} {
			require.True(t, probeCodecSiblingOrder(uint8(scenario), prefix), "wrong sibling order for scenario %d and prefix %d", scenario, prefix)
		}
	}
}

func codecDeepTable(depth uint32) *ValueTable {
	nodes := make([]byte, (2*depth-1)*ValueNodeStride)
	var parent uint32
	for level := uint32(1); level < depth; level++ {
		child := 2*level - 1
		copy(nodes[parent*ValueNodeStride:], rawValueNode(ValueList, child, 2))
		copy(nodes[(child+1)*ValueNodeStride:], rawValueNode(ValueBytes, depth-level, 0))
		parent = child
	}
	return &ValueTable{Nodes: nodes, NodeCount: 2*depth - 1, BlobCount: depth - 1}
}

func TestValueCodecWalkDepth(t *testing.T) {
	t.Parallel()
	var v ValueVerifier
	limits := DefaultVerifyLimits()
	limits.Mode = VerifyStrictCanonical
	for _, depth := range []uint32{1, 2, 256, 257, 258, 259, 600, 3} {
		table := codecDeepTable(depth)
		if depth > 1 {
			limits.MaxDepth = depth - 1
			require.NoError(t, v.Init(table, &limits, nil), "depth %d", depth)
			cursor, err := v.VerifyRef(1, 0)
			assert.ErrorIs(t, err, ErrLimitExceeded, "depth %d", depth)
			assert.Zero(t, cursor, "a rejected depth of %d moved the blob cursor", depth)
		}
		limits.MaxDepth = depth
		require.NoError(t, v.Init(table, &limits, nil), "depth %d", depth)
		cursor, err := v.VerifyRef(1, 0)
		assert.NoError(t, err, "depth %d", depth)
		assert.Equal(t, uint64(table.BlobCount), cursor, "wrong blob cursor at depth %d", depth)
		assert.NoError(t, v.Finish(), "depth %d", depth)
	}
}

func codecWideTable(kind ValueKind, n uint32) *ValueTable {
	table := &ValueTable{Nodes: make([]byte, n*ValueNodeStride), NodeCount: n}
	if kind == ValueList {
		copy(table.Nodes, rawValueNode(kind, 1, n-1))
	} else {
		copy(table.Nodes, rawValueNode(kind, 0, n-1))
		table.MapEntryCount = n - 1
		table.StringCount = n - 1
		table.MapEntries = make([]byte, (n-1)*ValueMapEntryStride)
		for i := range n - 1 {
			offset := i * ValueMapEntryStride
			binary.LittleEndian.PutUint32(table.MapEntries[offset:], i+1)
			binary.LittleEndian.PutUint32(table.MapEntries[offset+4:], i+2)
		}
	}
	for i := uint32(1); i < n; i++ {
		table.Nodes[i*ValueNodeStride] = byte(ValueInt)
	}
	return table
}

func TestValueCodecWalkAllocations(t *testing.T) {
	limits := DefaultVerifyLimits()
	limits.Mode = VerifyStrictCanonical
	branch := ListValue(ListValue(ListValue(ListValue(IntValue(1)), IntValue(2))))
	items := make([]Value, 300)
	for i := range items {
		items[i] = branch
	}
	sparse, _ := encodeTestValue(t, ListValue(items...), nil)

	deep := limits
	deep.MaxDepth = 601
	chain, _ := encodeTestValue(t, ListValue(nestedTestList(600), IntValue(1)), &deep)

	for _, tc := range []struct {
		table *ValueTable
		depth uint32
	}{
		{codecWideTable(ValueList, 259), 2},
		{codecWideTable(ValueMap, 259), 2},
		{codecWideTable(ValueList, StackDAGNodesMax), 2},
		{codecWideTable(ValueMap, StackDAGNodesMax), 2},
		{codecDeepTable(DefaultMaxDepth), DefaultMaxDepth},
		{&sparse, 6},
		{&chain, deep.MaxDepth},
	} {
		table := tc.table
		limits.MaxDepth = tc.depth
		got := testing.AllocsPerRun(32, func() {
			var v ValueVerifier
			if err := v.Init(table, &limits, nil); err != nil {
				panic(err)
			}
			if cur, err := v.VerifyRef(1, 0); err != nil || cur != uint64(table.BlobCount) || v.Finish() != nil {
				panic("invalid verification result")
			}
		})
		assert.Zero(t, got, "a fresh verifier allocated for %d nodes and %d entries", table.NodeCount, table.MapEntryCount)
	}
}

func generateCodecPending(shape uint8) *ValueVerifier {
	v := generateCodecVerifier(2+shape%2, false)
	if shape%5 == 0 {
		return v
	}
	frame := valueWalkFrame{ref: 1, next: 2}
	if shape&1 != 0 {
		frame.next = 1
	}
	v.saveFrame(frame, 3+uint32(shape&2), 2)
	return v
}

func TestValueCodecPendingFrames(t *testing.T) {
	t.Parallel()
	for n := range 10 {
		v := generateCodecPending(uint8(n))
		frame, end, mapped, saved := v.nextFrame(3)
		switch n % 5 {
		case 0:
			assert.Zero(t, frame, "restored a missing parent at %d", n)
			assert.Zero(t, end, "shape %d", n)
			assert.False(t, mapped, "shape %d", n)
			assert.Zero(t, saved, "shape %d", n)
		default:
			wantDepth := uint32(3)
			if n&2 != 0 {
				wantDepth = 2
			}
			assert.Equal(t, uint32(1), frame.ref, "wrong parent for shape %d", n)
			assert.Equal(t, n&1 != 0, mapped, "wrong container kind for shape %d", n)
			assert.Equal(t, frame.next+1, end, "wrong window end for shape %d", n)
			assert.Equal(t, wantDepth, saved, "wrong saved depth for shape %d", n)
			assert.Zero(t, v.stackLen, "frames left for shape %d", n)
		}
	}
}

func TestValueCodecResumeWindow(t *testing.T) {
	t.Parallel()
	for shape := range uint8(10) {
		v := generateCodecPending(shape)
		current := valueWalkWindow{depth: 9, saved: 4}
		resumed := v.resumeWindow(&current)
		if shape%5 == 0 {
			require.False(t, resumed, "a saved depth without a suspended window must fail, shape %d", shape)
			continue
		}
		require.True(t, resumed, "shape %d", shape)
		require.Equal(t, uint32(4), current.depth, "wrong resumed depth for shape %d", shape)
		require.Less(t, current.next, current.end, "a resumed window must have siblings left, shape %d", shape)
	}
}
