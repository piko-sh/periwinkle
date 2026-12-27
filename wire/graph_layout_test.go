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

func TestGraphLayout(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		name string
		edit func(*DAGSpec, []SectionMeta)
	}{
		{"vertex slot", func(s *DAGSpec, _ []SectionMeta) { s.Vertices[0].Slot = math.MaxUint16 }},
		{"source slot", func(s *DAGSpec, _ []SectionMeta) { s.ExternalSources = []DAGNodeSpec{{Slot: 3}} }},
		{"vertex offset", func(_ *DAGSpec, m []SectionMeta) { m[0].Offset = math.MaxUint32 }},
		{"record stride", func(_ *DAGSpec, m []SectionMeta) { m[0].Stride = 0 }},
		{"section size", func(_ *DAGSpec, m []SectionMeta) { m[0].ByteLength-- }},
		{"edge range", func(s *DAGSpec, _ []SectionMeta) { s.Vertices[0].EdgeStart = math.MaxUint16 }},
		{"edge byte", func(s *DAGSpec, _ []SectionMeta) { s.Edges[0].FieldOffset = math.MaxUint32 }},
		{"edge crosses row", func(s *DAGSpec, _ []SectionMeta) { s.Edges[1].FieldOffset = 9 }},
		{"vector slot", func(s *DAGSpec, _ []SectionMeta) { s.Edges[0].TargetSlot = 4 }},
		{"vector data", func(_ *DAGSpec, m []SectionMeta) { m[1].Offset = math.MaxUint32 }},
		{"vertex target", func(s *DAGSpec, _ []SectionMeta) { s.Edges[0].TargetVertex = 1 }},
		{"intermediate target", func(s *DAGSpec, _ []SectionMeta) {
			s.Edges[0] = DAGEdgeSpec{Kind: DAGEdgeRecordSlice, TargetSlot: 1, TargetNode: 2, TargetVertex: -1}
		}},
		{"union slot", func(s *DAGSpec, _ []SectionMeta) { s.Edges[1].TargetSlot = 4 }},
		{"union byte", func(_ *DAGSpec, m []SectionMeta) { m[2].Offset = math.MaxUint32 }},
		{"arm range", func(s *DAGSpec, _ []SectionMeta) { s.Edges[1].ArmStart = math.MaxUint16 }},
		{"arm target", func(s *DAGSpec, _ []SectionMeta) { s.UnionArms[0].TargetVertex = 1 }},
		{"unknown edge", func(s *DAGSpec, _ []SectionMeta) { s.Edges[0].Kind = math.MaxUint8 }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s, b, m := dagReferenceVectorFixture()
			tc.edit(&s, m)
			for _, limits := range []VerifyLimits{DefaultVerifyLimits(), DefaultVerifyLimits(WithStrictCanonical())} {
				var diagnostic VerifyDiagnostic
				assert.NotPanics(t, func() {
					assert.ErrorIs(t, VerifyDAG(b, &limits, m, &s, &diagnostic), ErrBoundsViolation)
				})
			}
		})
	}
}

func TestTreeLayout(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		name string
		edit func(*TreeSpec, []SectionMeta)
	}{
		{"intermediate slot", func(s *TreeSpec, _ []SectionMeta) { s.Intermediates[0].Slot = math.MaxUint16 }},
		{"intermediate count", func(s *TreeSpec, _ []SectionMeta) { s.IntermediateSectionIDs = nil }},
		{"anchor offset", func(_ *TreeSpec, m []SectionMeta) { m[0].Offset = math.MaxUint32 }},
		{"child range", func(_ *TreeSpec, m []SectionMeta) { m[1].Offset = math.MaxUint32 }},
		{"arm data", func(_ *TreeSpec, m []SectionMeta) { m[2].Stride-- }},
		{"anchor edges", func(s *TreeSpec, _ []SectionMeta) { s.AnchorEdgeStart = math.MaxUint16 }},
		{"child edges", func(s *TreeSpec, _ []SectionMeta) { s.Intermediates[0].EdgeCount++ }},
		{"anchor field", func(s *TreeSpec, _ []SectionMeta) { s.Edges[0].FieldOffset = math.MaxUint32 }},
		{"child field", func(s *TreeSpec, _ []SectionMeta) { s.Edges[4].FieldOffset = 1 }},
		{"target index", func(s *TreeSpec, _ []SectionMeta) { s.Edges[0].TargetNode++ }},
		{"arm offset", func(s *TreeSpec, _ []SectionMeta) { s.Edges[1].ArmStart = math.MaxUint16 }},
		{"arm target", func(s *TreeSpec, _ []SectionMeta) { s.UnionArms[0].TargetVertex = -1; s.UnionArms[0].TargetNode = 9 }},
		{"union slot", func(s *TreeSpec, _ []SectionMeta) { s.Edges[2].TargetSlot = 8 }},
		{"sort offset", func(s *TreeSpec, _ []SectionMeta) {
			s.AnchorSortKeyKind = SortKeyI64
			s.AnchorSortKeyOffset = math.MaxUint32
			s.AnchorSortKeySize = 8
		}},
		{"sort width", func(s *TreeSpec, _ []SectionMeta) { s.AnchorSortKeyKind = SortKeyF32; s.AnchorSortKeySize = 1 }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s, b, m := treeEdgeKindsFixture()
			tc.edit(&s, m)
			for _, limits := range []VerifyLimits{DefaultVerifyLimits(), DefaultVerifyLimits(WithStrictCanonical())} {
				var diagnostic VerifyDiagnostic
				assert.NotPanics(t, func() { assert.ErrorIs(t, VerifyTree(b, &limits, m, 1, &s, &diagnostic), ErrBoundsViolation) })
			}
		})
	}
}

func TestWalkBoundary(t *testing.T) {
	t.Parallel()
	spec, buffer, sections := dagIntermediateFixture()
	limits := DefaultVerifyLimits(WithStrictCanonical())
	require.NoError(t, VerifyDAG(buffer, &limits, sections, &spec, nil))
	require.ErrorIs(t, VerifyDAG(buffer, &limits, nil, &spec, nil), ErrBoundsViolation)
	require.ErrorIs(t, VerifyDAG(buffer[:len(buffer)-1], &limits, sections, &spec, nil), ErrBoundsViolation)
	spec.Edges[0].TargetSlot = 0
	require.ErrorIs(t, VerifyDAG(buffer, &limits, sections, &spec, nil), ErrBoundsViolation)
	tree := TreeSpec{Intermediates: []DAGNodeSpec{{Slot: 1}}}
	empty := []SectionMeta{{}}
	require.ErrorIs(t, VerifyTree(nil, &limits, empty, 0, &tree, nil), ErrBoundsViolation)
	walk := treeWalkState{}
	require.NoError(t, verifyTreeOwnedCompleteness(&walk))
	walk.strict = true
	require.ErrorIs(t, verifyTreeOwnedCompleteness(&walk), ErrInvalidValue)
	walk.spec = &tree
	require.ErrorIs(t, verifyTreeOwnedCompleteness(&walk), ErrBoundsViolation)
	walk.cursors = []uint64{0}
	require.ErrorIs(t, verifyTreeOwnedCompleteness(&walk), ErrBoundsViolation)
}

func TestGraphWideWindows(t *testing.T) {
	t.Parallel()
	const last = math.MaxUint16
	limits := DefaultVerifyLimits(WithStrictCanonical())
	edges := make([]DAGEdgeSpec, last+1)
	edges[last] = DAGEdgeSpec{Kind: DAGEdgeUnion, ArmStart: last, ArmCount: 1}
	arms := make([]DAGUnionArm, last+1)
	arms[last] = DAGUnionArm{Tag: 1, TargetVertex: 0, TargetNode: -1}
	sections := []SectionMeta{{Present: true, Stride: 8, Count: 2, ByteLength: 16}}
	b := make([]byte, 16)
	b[0] = 1
	binary.LittleEndian.PutUint32(b[4:], 2)
	s := DAGSpec{Vertices: []DAGNodeSpec{{EdgeStart: last, EdgeCount: 1}}, Edges: edges, UnionArms: arms, AnchorIsRoot: true}
	tree := TreeSpec{AnchorEdgeStart: last, AnchorEdgeCount: 1, Edges: edges, UnionArms: arms}
	require.NoError(t, VerifyDAG(b, &limits, sections, &s, nil))
	require.NoError(t, VerifyTree(b, &limits, sections, 1, &tree, nil))
	binary.LittleEndian.PutUint32(b[4:], 3)
	require.ErrorIs(t, VerifyDAG(b, &limits, sections, &s, nil), ErrBoundsViolation)
	require.ErrorIs(t, VerifyTree(b, &limits, sections, 1, &tree, nil), ErrBoundsViolation)
}

func TestFrameGrowthLimits(t *testing.T) {
	t.Parallel()
	dst := bytes.Repeat([]byte{0xff}, 64)
	for _, need := range []uint64{MaxWireBytesV1 + 1, math.MaxUint32, math.MaxInt64, math.MaxUint64, 1<<57 - 1} {
		grown, err := GrowFrameOutput(dst, 0, need)
		require.ErrorIs(t, err, ErrLimitExceeded)
		require.Nil(t, grown)
	}
	for start := range len(dst) + 1 {
		for _, n := range []int{0, 1, 7, 8, 15, 16, 63, 64, 65, 129} {
			got, err := GrowFrameOutput(dst, start, uint64(n))
			require.NoError(t, err)
			require.Len(t, got, start+n)
			require.Equal(t, dst[:start], got[:start])
			require.True(t, AllZero(got[start:]))
			if len(got) > 0 {
				got[0] = 0
			}
			require.Equal(t, byte(0xff), dst[0])
		}
	}
}

func generateFrameGrowth(n uint64) uint64 {
	if n > MaxWireBytesV1 {
		return n
	}
	return n & math.MaxUint16
}

//rocq:ensures result claim=P-CODEGEN-DET
func probeOwnedWindow(start, count, total, limit uint32, position uint64, strict, tracked bool) bool {
	var field [verifySliceFieldWidth]byte
	binary.LittleEndian.PutUint32(field[:], start)
	binary.LittleEndian.PutUint32(field[verifyRefWidth:], count)
	var cursor *uint64
	current := position
	if tracked {
		cursor = &current
	}
	var diagnostic VerifyDiagnostic
	gotStart, gotCount, gotErr := CheckOwnedSliceRange(field[:], total, cursor, limit, strict, VerifySite{Diagnostic: &diagnostic, SectionID: 3, ByteOffset: 15, RecordIndex: 7})
	var want error
	switch {
	case count == 0:
		if start != 0 {
			want = ErrNonCanonical
		}
	case start > total || count > total-start:
		want = ErrBoundsViolation
	case count > limit:
		want = ErrLimitExceeded
	case tracked && (strict && uint64(start) != position || !strict && uint64(start) < position):
		want = ErrNonCanonical
	}
	if want != nil {
		return errors.Is(gotErr, want) && gotStart == 0 && gotCount == 0 && current == position && diagnostic.SectionID == 3 && diagnostic.ByteOffset == 15 && diagnostic.RecordIndex == 7 && diagnostic.Message != ""
	}
	if count != 0 && tracked {
		position = uint64(start) + uint64(count)
	}
	return gotErr == nil && gotStart == start && gotCount == count && current == position && diagnostic == (VerifyDiagnostic{})
}

func TestOwnedWindow(t *testing.T) {
	t.Parallel()
	samples := []uint32{0, 1, 2, 7, 8, math.MaxInt32, math.MaxUint32 - 1, math.MaxUint32}
	for _, start := range samples {
		for _, count := range samples {
			for _, total := range samples {
				for _, limit := range samples {
					for _, pos := range []uint64{0, 1, uint64(start), uint64(start) + 1, math.MaxUint32, math.MaxUint64} {
						for mode := range 4 {
							if !probeOwnedWindow(start, count, total, limit, pos, mode&1 != 0, mode&2 != 0) {
								require.Failf(t, "wrong owned window", "window=(%d,%d) total=%d limit=%d pos=%d mode=%d", start, count, total, limit, pos, mode)
							}
						}
					}
				}
			}
		}
	}
	for width := range verifySliceFieldWidth {
		cursor := uint64(7)
		start, count, err := CheckOwnedSliceRange(make([]byte, width), 10, &cursor, 10, true, VerifySite{})
		require.ErrorIs(t, err, ErrBoundsViolation)
		require.Zero(t, start)
		require.Zero(t, count)
		require.Equal(t, uint64(7), cursor)
	}
}

//rocq:ensures result claim=P-PERF-STRINGTABLE
func probeRankRelease(seed uint32, length uint8, spilled, sorted bool) bool {
	var storage [18]uint32
	for i := range storage {
		storage[i] = seed | 1
	}
	table := StringTable{rank: storage[1:1:17], spilled: spilled, listSorted: sorted}
	if spilled && sorted {
		table.rank = table.rank[:int(length)%17]
	}
	table.Reset()
	if storage[0] != seed|1 || storage[17] != seed|1 || cap(table.rank) != 0 || table.spilled || table.inlineLength != 0 {
		return false
	}
	for _, value := range storage[1:17] {
		if value != 0 {
			return false
		}
	}
	return true
}

func TestRankRelease(t *testing.T) {
	t.Parallel()
	for length := range uint8(17) {
		for mode := range 4 {
			require.True(t, probeRankRelease(0xdeadbeef, length, mode&1 != 0, mode&2 != 0))
		}
	}
	table := StringTable{rank: []uint32{13, 17, 19}, spilled: true, listSorted: true}
	backing := table.rank
	table.resetSpilled()
	require.Nil(t, table.rank)
	require.Equal(t, []uint32{0, 0, 0}, backing)
}

func TestLayoutCosts(t *testing.T) {
	dag, buffer, meta := dagReferenceVectorFixture()
	tree, treeBuffer, treeMeta := treeEdgeKindsFixture()
	limits := DefaultVerifyLimits(WithStrictCanonical())
	var rank [16]uint32
	require.Zero(t, testing.AllocsPerRun(128, func() {
		table := StringTable{rank: rank[:0]}
		table.Reset()
		if VerifyDAG(buffer, &limits, meta, &dag, nil) != nil || VerifyTree(treeBuffer, &limits, treeMeta, 1, &tree, nil) != nil || !probeOwnedWindow(1, 2, 3, 2, 1, true, true) {
			panic("layout changed")
		}
	}))
}

func TestFrameSizeBoundary(t *testing.T) {
	t.Parallel()
	for _, length := range []int{-1, 0, 1, 7, math.MaxInt - 1, math.MaxInt} {
		for _, start := range []int{math.MinInt, -1, 0, 1, 8, math.MaxInt - int(MaxWireBytesV1), math.MaxInt - 1, math.MaxInt} {
			for _, need := range []uint64{0, 1, 2, MaxWireBytesV1 - 1, MaxWireBytesV1, MaxWireBytesV1 + 1, math.MaxInt64, math.MaxUint64} {
				size, ok := frameGrowthSize(length, start, need)
				want := start >= 0 && start <= length && need <= MaxWireBytesV1 && uint64(start)+need <= math.MaxInt
				require.Equal(t, want, ok)
				if want {
					require.Equal(t, uint64(start)+need, uint64(size))
				} else {
					require.Zero(t, size)
				}
			}
		}
	}
}

func TestTreeDepthBoundary(t *testing.T) {
	t.Parallel()
	for _, strict := range []bool{false, true} {
		limits := DefaultVerifyLimits()
		if strict {
			limits.Mode = VerifyStrictCanonical
		}
		var diagnostic VerifyDiagnostic
		var spec TreeSpec
		sections := []SectionMeta{{Present: true, Stride: 1, Count: 1, ByteLength: 1}}
		limits.MaxDepth = 0
		require.ErrorIs(t, VerifyTree([]byte{0}, &limits, sections, 1, &spec, &diagnostic), ErrLimitExceeded)
		require.Equal(t, "tree depth exceeds MaxDepth", diagnostic.Message)
		limits.MaxDepth = 1
		require.NoError(t, VerifyTree([]byte{0}, &limits, sections, 1, &spec, nil))
		walk := treeWalkState{strict: strict, spec: &spec, internalCursor: 2}
		next, err := advanceTreeDepth(&walk, 1, 1, 1)
		require.ErrorIs(t, err, ErrLimitExceeded)
		require.Zero(t, next)
		next, err = advanceTreeDepth(&walk, 1, 1, 2)
		require.NoError(t, err)
		require.Equal(t, uint32(2), next)
	}
}

func TestPackedWindow(t *testing.T) {
	t.Parallel()
	words := []string{"", "a", "a\x00", "a\xff", "abcdefg", "abcdefgh", "abcdefgh\x00", "abcdefgh\x00z", "abcdefgh\xff", "abcdefghabcdefgh", "\xff\xff\xff\xff\xff\xff\xff\xff"}
	for _, left := range words {
		for _, right := range words {
			data := []byte("#" + left + right + "!")
			start, end, stop := uint64(1), uint64(1+len(left)), uint64(len(data)-1)
			var one, two [8]byte
			copy(one[:], left)
			copy(two[:], right)
			got := packedKeysOrdered(data, start, end, stop, binary.BigEndian.Uint64(one[:]), binary.BigEndian.Uint64(two[:]))
			require.Equal(t, left < right, got, "%q vs %q", left, right)
		}
	}
}
