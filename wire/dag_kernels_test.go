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
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestReferenceInTable(t *testing.T) {
	t.Parallel()

	for _, test := range []struct {
		reference  uint32
		tableCount uint32
		want       bool
	}{
		{reference: 0, tableCount: 3, want: false},
		{reference: 1, tableCount: 3, want: true},
		{reference: 3, tableCount: 3, want: true},
		{reference: 4, tableCount: 3, want: false},
		{reference: 1, tableCount: 0, want: false},
		{reference: 0, tableCount: math.MaxUint32, want: false},
		{reference: math.MaxUint32, tableCount: math.MaxUint32, want: true},
	} {
		assert.Equal(t, test.want, referenceInTable(test.reference, test.tableCount), "reference %d of %d", test.reference, test.tableCount)
	}
}

func TestSliceInTable(t *testing.T) {
	t.Parallel()

	for _, test := range []struct {
		start      uint32
		count      uint32
		tableCount uint32
		want       bool
	}{
		{start: 0, count: 0, tableCount: 0, want: true},
		{start: 0, count: 3, tableCount: 3, want: true},
		{start: 1, count: 3, tableCount: 3, want: false},
		{start: 3, count: 0, tableCount: 3, want: true},
		{start: 4, count: 0, tableCount: 3, want: false},
		{start: math.MaxUint32, count: 1, tableCount: math.MaxUint32, want: false},
		{start: 1, count: math.MaxUint32, tableCount: math.MaxUint32, want: false},
	} {
		assert.Equal(t, test.want, sliceInTable(test.start, test.count, test.tableCount), "slice %d+%d of %d", test.start, test.count, test.tableCount)
	}
}

func TestFinaliseDAGNodeDepth(t *testing.T) {
	t.Parallel()

	wide, narrow, err := finaliseDAGNodeDepth(2, 3)
	require.NoError(t, err)
	assert.Equal(t, uint32(3), wide)
	assert.Equal(t, uint16(3), narrow)

	_, _, err = finaliseDAGNodeDepth(3, 3)
	require.ErrorIs(t, err, ErrLimitExceeded)

	wide, narrow, err = finaliseDAGNodeDepth(math.MaxUint16, math.MaxUint32)
	require.NoError(t, err)
	assert.Equal(t, uint32(math.MaxUint16+1), wide)
	assert.Equal(t, uint16(math.MaxUint16), narrow)
}

func TestAccumulateDAGChildDepthAndPaths(t *testing.T) {
	t.Parallel()

	depth, paths, err := accumulateDAGChildDepthAndPaths(2, 5, 3, 4, 10)
	require.NoError(t, err)
	assert.Equal(t, uint32(5), depth)
	assert.Equal(t, uint64(7), paths)

	depth, paths, err = accumulateDAGChildDepthAndPaths(5, 2, 3, 7, 10)
	require.NoError(t, err)
	assert.Equal(t, uint32(5), depth)
	assert.Equal(t, uint64(10), paths)

	_, _, err = accumulateDAGChildDepthAndPaths(0, 0, 3, 8, 10)
	require.ErrorIs(t, err, ErrCycleOrDAGBomb)

	_, _, err = accumulateDAGChildDepthAndPaths(0, 0, 1, math.MaxUint64, math.MaxUint64)
	require.ErrorIs(t, err, ErrCycleOrDAGBomb, "the path sum must not wrap")
}

func TestDAGEdgeKernels(t *testing.T) {
	t.Parallel()

	require.NoError(t, checkDAGForwardEdge(1, 2))
	require.ErrorIs(t, checkDAGForwardEdge(2, 2), ErrCycleOrDAGBomb)

	inDegree := make([]uint32, 4)
	require.NoError(t, countDAGInDegreeEdge(inDegree, 0, 2, 0, 1))
	require.NoError(t, countDAGInDegreeEdge(inDegree, 0, 2, 1, 3))
	require.ErrorIs(t, countDAGInDegreeEdge(inDegree, 0, 2, 1, 1), ErrCycleOrDAGBomb)
	assert.Equal(t, []uint32{0, 1, 0, 1}, inDegree)

	order := make([]uint32, 4)
	inDegree[3] = 2
	assert.Equal(t, uint32(0), stepDAGTopologicalSort(inDegree, order, 0, 3))
	assert.Equal(t, uint32(1), stepDAGTopologicalSort(inDegree, order, 0, 3))
	assert.Equal(t, uint32(3), order[0])
}

func TestTreeKernels(t *testing.T) {
	t.Parallel()

	require.ErrorIs(t, checkTreeExternalRoots(true, 0, 4), ErrNonCanonical)
	require.NoError(t, checkTreeExternalRoots(false, 0, 4))
	require.ErrorIs(t, checkTreeExternalRoots(false, 5, 4), ErrNonCanonical)
	require.NoError(t, checkTreeExternalRoots(true, 4, 4))

	depth, err := advanceTreeDepthStep(false, 3, 3, 2, 4)
	require.NoError(t, err)
	assert.Equal(t, uint32(2), depth, "unreachable levels are not counted in compatible mode")

	depth, err = advanceTreeDepthStep(true, 3, 3, 2, 4)
	require.NoError(t, err)
	assert.Equal(t, uint32(3), depth)

	_, err = advanceTreeDepthStep(true, 5, 3, 4, 4)
	require.ErrorIs(t, err, ErrLimitExceeded)
}

func TestSortKeysStrictlyAscending(t *testing.T) {
	t.Parallel()

	for _, test := range []struct {
		previous []byte
		current  []byte
		kind     SortKeyKind
		want     bool
	}{
		{kind: SortKeyString, previous: []byte{1, 0, 0, 0}, current: []byte{2, 0, 0, 0}, want: true},
		{kind: SortKeyU32, previous: []byte{2, 0, 0, 0}, current: []byte{2, 0, 0, 0}, want: false},
		{kind: SortKeyBool, previous: []byte{0}, current: []byte{1}, want: true},
		{kind: SortKeyU8, previous: []byte{0xff}, current: []byte{1}, want: false},
		{kind: SortKeyI8, previous: []byte{0xff}, current: []byte{1}, want: true},
		{kind: SortKeyU16, previous: []byte{0, 1}, current: []byte{1, 1}, want: true},
		{kind: SortKeyI16, previous: []byte{0, 0x80}, current: []byte{0, 0}, want: true},
		{kind: SortKeyI16, previous: []byte{0, 0}, current: []byte{0, 0x80}, want: false},
		{kind: SortKeyI32, previous: []byte{0, 0, 0, 0x80}, current: []byte{0, 0, 0, 0}, want: true},
		{kind: SortKeyU64, previous: []byte{1, 0, 0, 0, 0, 0, 0, 0}, current: []byte{0, 0, 0, 0, 0, 0, 0, 1}, want: true},
		{kind: SortKeyI64, previous: []byte{0, 0, 0, 0, 0, 0, 0, 0x80}, current: []byte{0, 0, 0, 0, 0, 0, 0, 0}, want: true},
		{kind: SortKeyI64, previous: []byte{0, 0, 0, 0, 0, 0, 0, 0}, current: []byte{0, 0, 0, 0, 0, 0, 0, 0x80}, want: false},
		{kind: SortKeyF32, previous: binary.LittleEndian.AppendUint32(nil, math.Float32bits(-1)), current: binary.LittleEndian.AppendUint32(nil, math.Float32bits(0.5)), want: true},
		{kind: SortKeyF32, previous: binary.LittleEndian.AppendUint32(nil, math.Float32bits(0.5)), current: binary.LittleEndian.AppendUint32(nil, math.Float32bits(-1)), want: false},
		{kind: SortKeyF64, previous: binary.LittleEndian.AppendUint64(nil, math.Float64bits(-2)), current: binary.LittleEndian.AppendUint64(nil, math.Float64bits(-1)), want: true},
		{kind: SortKeyF64, previous: binary.LittleEndian.AppendUint64(nil, math.Float64bits(1)), current: binary.LittleEndian.AppendUint64(nil, math.Float64bits(1)), want: false},
		{kind: SortKeyNone, previous: []byte{1}, current: []byte{0}, want: true},
	} {
		buffer := append(bytes.Clone(test.previous), test.current...)
		got := sortKeysStrictlyAscending(buffer, 0, uint64(len(test.previous)), test.kind)
		assert.Equal(t, test.want, got, "kind %d previous %v current %v", test.kind, test.previous, test.current)
	}
}
