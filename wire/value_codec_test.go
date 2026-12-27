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
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

//rocq:generator *ValueWriter generateCodecWriter inputs=all
func generateCodecWriter(shape uint8) *ValueWriter {
	var table StringTable
	table.InternKey("entry")
	table.InternKey("a")
	table.Intern("hello")
	table.Finalise()
	w := &ValueWriter{Strings: &table, Nodes: make([]byte, 8*ValueNodeStride), MapEntries: make([]byte, 4*ValueMapEntryStride)}
	switch shape % 6 {
	case 1:
		w.NextNode = math.MaxUint32
	case 2:
		w.Nodes = w.Nodes[:ValueNodeStride]
		w.MapEntries = nil
	case 3:
		w.NextNode = 1
		w.NextMapEntry = 1
	case 4:
		w.Strings = nil
	case 5:
		w.Nodes = nil
	}
	return w
}

//rocq:generator *ValueCounts generateCodecCounts inputs=all
func generateCodecCounts(shape uint8) *ValueCounts {
	c := &ValueCounts{}
	switch shape % 8 {
	case 1:
		c.Nodes = math.MaxUint64
	case 2:
		c.MapEntries = math.MaxUint64
	case 3:
		c.BlobBytes = math.MaxUint64
	case 4:
		c.Blobs = math.MaxUint64
	case 5:
		c.Nodes = DefaultMaxRecordsTotal - 1
	case 6:
		c.Nodes = 2
		c.MapEntries = 1
	case 7:
		c.Blobs = 4
		c.BlobBytes = 13
	}
	return c
}

func generateCodecBlobs(mode uint8) *BlobWriter {
	w := new(BlobWriter)
	switch mode % 8 {
	case 1:
		w.Reset(make([]byte, SlabLength(2, 128)), 2)
	case 2:
		w.ResetWithFlags(make([]byte, SlabLength16(2, 128)), 2, SectionFlagOffsets16)
	case 3:
		w.ResetWithFlags(make([]byte, SlabLength16(1, 1)), 1, SectionFlagOffsets16)
		w.Append([]byte{1})
	case 4:
		w.ResetWithFlags(make([]byte, SlabLength16(2, 8)), 2, SectionFlagOffsets16)
		w.Append([]byte{1, 2, 3})
	case 5:
		w.Reset(nil, 1)
	case 6:
		w.Reset(make([]byte, SlabLength(1, 1)), 1)
		w.Append([]byte{1, 2})
	case 7:
		w.Reset(make([]byte, SlabLength(1, 8)), 1)
		w.Append([]byte{1, 2, 3})
	}
	return w
}

func TestValueCodecBlobStates(t *testing.T) {
	t.Parallel()
	for mode, tc := range []struct {
		size   int
		ref    uint32
		failed bool
	}{
		{1, 0, true}, {65, 1, false}, {65, 1, false}, {1, 0, true},
		{5, 2, false}, {0, 0, true}, {1, 1, true}, {1, 0, true},
	} {
		w := generateCodecBlobs(uint8(mode))
		ref := w.Append(make([]byte, tc.size))
		assert.Equal(t, tc.ref, ref, "wrong reference from writer %d", mode)
		assert.Equal(t, tc.failed, w.Err() != nil, "writer %d gave error %v", mode, w.Err())
		assert.Equal(t, mode == 4, w.Finish() == nil, "writer %d reported an unexpected finish result", mode)
	}
}

func generateCodecLimits(shape uint8) VerifyLimits {
	limits := DefaultVerifyLimits()
	limits.MaxDepth = 1 + uint32(shape%5)
	limits.MaxRecordsTotal = 1 + uint64(shape%8)
	limits.MaxSliceLength = 1 + uint32(shape%3)
	limits.MaxStringBytes = 1 + uint32(shape%16)
	limits.MaxBlobBytes = 1 + uint32(shape%4)
	return limits
}

func generateCodecStrings(replace bool) *StringTable {
	table := new(StringTable)
	if replace {
		table.SetPolicy(UTF8Replace)
	}
	return table
}

func generateCodecTable(shape uint8) *ValueTable {
	switch shape % 9 {
	case 0:
		return &ValueTable{}
	case 1:
		return rawValueTable([][]byte{rawValueNode(ValueInt, 7, 0)}, nil)
	case 2:
		t := rawValueTable([][]byte{rawValueNode(ValueList, 1, 2), rawValueNode(ValueBool, 1, 0), rawValueNode(ValueBytes, 1, 0)}, nil)
		t.BlobCount = 1
		return t
	case 3:
		entries := make([]byte, 2*ValueMapEntryStride)
		binary.LittleEndian.PutUint32(entries[8:], 1)
		binary.LittleEndian.PutUint32(entries[12:], 2)
		t := rawValueTable([][]byte{rawValueNode(ValueMap, 0, 2), rawValueNode(ValueBytes, 2, 0)}, entries)
		t.StringCount = 1
		t.BlobCount = 2
		return t
	case 4:
		return rawValueTable(nil, make([]byte, ValueMapEntryStride))
	case 5:
		return rawValueTable([][]byte{rawValueNode(ValueList, 0, 1)}, nil)
	case 6:
		return &ValueTable{NodeCount: 1}
	case 7:
		return &ValueTable{MapEntryCount: 1}
	default:
		return rawValueTable([][]byte{rawValueNode(ValueBool, 3, 0)}, nil)
	}
}

func generateCodecVerifier(shape uint8, strict bool) *ValueVerifier {
	v := new(ValueVerifier)
	limits := DefaultVerifyLimits()
	if strict {
		limits.Mode = VerifyStrictCanonical
	}
	if err := v.Init(generateCodecTable(shape%5), &limits, nil); err != nil {
		panic(err)
	}
	return v
}

//rocq:generator *ValueVerifier generateCodecState inputs=all
func generateCodecState(shape uint8, strict bool) *ValueVerifier {
	switch shape % 64 {
	case 5, 6, 7, 8, 9, 10, 11, 12, 13, 14:
		return generateCodecPending(shape - 5)
	case 15, 16:
		return generateCodecBitmaps(shape%64 == 16)
	case 17, 18, 19:
		limits := DefaultVerifyLimits()
		limits.MaxDepth = uint32(valueWalkStackCap + int(shape%64) - 17)
		if strict {
			limits.Mode = VerifyStrictCanonical
		}
		v := new(ValueVerifier)
		if err := v.Init(codecDeepTable(limits.MaxDepth+1), &limits, nil); err != nil {
			panic(err)
		}
		if _, err := v.VerifyRef(1, 0); !errors.Is(err, ErrLimitExceeded) {
			panic("missing codec stack boundary")
		}
		return v
	default:
		return generateCodecVerifier(shape, strict)
	}
}

func generateCodecStack(shape uint8) *ValueVerifier {
	v := new(ValueVerifier)
	sizes := [...]int{0, 1, valueWalkStackCap - 1, valueWalkStackCap, valueWalkStackCap + 1}
	for i := range sizes[int(shape)%len(sizes)] {
		v.pushFrame(valueWalkFrame{ref: uint32(i + 1), next: 1})
	}
	return v
}

func generateCodecBitsetSize(words uint8) int {
	return int(words)
}

func generateCodecEntryCount(shape uint8) uint32 {
	return uint32(shape) * uint32(bitsPerWord)
}

func generateCodecWords(first, last uint64) []uint64 {
	return []uint64{first, 0, math.MaxUint64, last}
}

func generateCodecBit(index uint8) uint32 {
	return uint32(index)
}

func generateCodecNode(first, second uint32) *[ValueNodeStride]byte {
	var node [ValueNodeStride]byte
	binary.LittleEndian.PutUint32(node[valuePayloadOffset:], first)
	binary.LittleEndian.PutUint32(node[valueSecondWordOffset:], second)
	return &node
}

//rocq:ensures result claim=P-VALUE-CODEC
func probeCodecStack(shape uint8) bool {
	var v ValueVerifier
	n := valueWalkStackCap + int(shape%8) + 1
	for range 2 {
		for i := range n {
			v.pushFrame(valueWalkFrame{ref: uint32(i + 1), next: uint32(n - i)})
		}
		for i := n - 1; i >= 0; i-- {
			f, ok := v.popFrame()
			if !ok || f.ref != uint32(i+1) || f.next != uint32(n-i) {
				return false
			}
		}
		if _, ok := v.popFrame(); ok || v.stackLen != 0 || len(v.stackHeap) != 0 {
			return false
		}
		n /= 2
	}
	return true
}

//rocq:ensures result claim=P-VALUE-CODEC
func probeCodecRoots(nestedMap, strict bool) bool {
	shape := uint8(2)
	cursor := uint64(0)
	if nestedMap {
		shape = 3
		cursor = 1
	}
	v := generateCodecVerifier(shape, strict)
	if next, err := v.VerifyRef(0, cursor); err != nil || next != cursor {
		return false
	}
	if next, err := v.VerifyRef(2, cursor); !errors.Is(err, ErrCycleOrDAGBomb) || next != cursor {
		return false
	}
	end, err := v.VerifyRef(1, cursor)
	if err != nil || end != cursor+1 || v.Finish() != nil {
		return false
	}
	next, err := v.VerifyRef(1, end)
	return errors.Is(err, ErrCycleOrDAGBomb) && next == end
}

func TestValueCodecTraversal(t *testing.T) {
	t.Parallel()
	for i := range 8 {
		assert.True(t, probeCodecStack(uint8(i)), "wrong traversal order at spill width %d", i)
	}
	for flags := range 4 {
		assert.True(t, probeCodecRoots(flags&1 != 0, flags&2 != 0), "wrong ownership with flags %d", flags)
	}
}

//rocq:ensures result claim=P-VALUE-CODEC
func probeCodecCollection(shape, budget, state uint8) bool {
	value := generateConversionValue(shape)
	limits := generateCodecLimits(budget)
	strings := generateCodecStrings(false)
	counts := generateCodecCounts(state)
	before := *counts
	err := CollectValue(value, strings, counts, &limits)
	if counts.Nodes < before.Nodes || counts.MapEntries < before.MapEntries || counts.Blobs < before.Blobs || counts.BlobBytes < before.BlobBytes {
		return false
	}
	if err != nil || before != (ValueCounts{}) {
		return true
	}
	if counts.Nodes > limits.MaxRecordsTotal || counts.MapEntries > limits.MaxRecordsTotal-counts.Nodes {
		return false
	}
	strings.Finalise()
	w := generateCodecWriter(0)
	w.Strings = strings
	ref, err := w.Write(value, generateCodecBlobs(1))
	if err != nil {
		return false
	}
	return uint64(w.NextNode) == counts.Nodes && uint64(w.NextMapEntry) == counts.MapEntries &&
		(ref == 0) == (value.Kind() == ValueNull) && codecWriterReleased(w)
}

//rocq:ensures result claim=P-VALUE-CODEC
func probeCodecPayload(low, high, limit uint32) bool {
	node := generateCodecNode(low, high)
	refErr := verifySingleRefPayload(node, limit)
	if high != 0 {
		if !errors.Is(refErr, ErrNonCanonical) {
			return false
		}
	} else if low > limit {
		if !errors.Is(refErr, ErrBoundsViolation) {
			return false
		}
	} else if refErr != nil {
		return false
	}
	if low > limit {
		v := ValueVerifier{blobCount: limit}
		next, err := v.claimBlobNode(node, uint64(high))
		if !errors.Is(err, ErrBoundsViolation) || next != uint64(high) {
			return false
		}
	}
	boolErr := verifyBoolNode(node)
	if byte(low) > 1 {
		return errors.Is(boolErr, ErrInvalidValue)
	}
	if high != 0 || low > 1 {
		return errors.Is(boolErr, ErrNonCanonical)
	}
	return boolErr == nil
}

func TestValueCodecCollection(t *testing.T) {
	t.Parallel()
	for value := range 16 {
		for budget := range 8 {
			for state := range 8 {
				require.True(t, probeCodecCollection(uint8(value), uint8(budget), uint8(state)), "inconsistent collection for value %d, budget %d, state %d", value, budget, state)
			}
		}
	}
	for _, low := range []uint32{0, 1, 2, 255, 256, 257, math.MaxUint32} {
		for _, high := range []uint32{0, 1, math.MaxUint32} {
			for _, limit := range []uint32{0, 1, 256, math.MaxUint32} {
				require.True(t, probeCodecPayload(low, high, limit), "inconsistent payload low %d, high %d, limit %d", low, high, limit)
			}
		}
	}
}

func TestValueCodecSlotEdges(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		start            uint32
		count, available uint64
		end              uint32
		ok               bool
	}{
		{0, 0, 0, 0, true},
		{1, 1, 1, 0, false},
		{math.MaxUint32, 0, math.MaxUint32, math.MaxUint32, true},
		{0, math.MaxUint32, math.MaxUint32, math.MaxUint32, true},
		{math.MaxUint32 - 1, 1, math.MaxUint32, math.MaxUint32, true},
		{math.MaxUint32 - 1, 1, math.MaxUint32 - 1, 0, false},
		{math.MaxUint32, 1, math.MaxUint64, 0, false},
		{1, math.MaxUint64, math.MaxUint64, 0, false},
	} {
		end, ok := valueSlotEnd(tc.start, tc.count, tc.available)
		assert.Equal(t, tc.ok, ok, "wrong admission for %+v", tc)
		assert.Equal(t, tc.end, end, "wrong reservation for %+v", tc)
	}
}

//rocq:ensures result claim=P-PERF-BITSET
func probeCodecBit(index uint8) bool {
	bit := generateCodecBit(index)
	words := generateCodecWords(0, 0)
	old := words[bit/64]
	mask := uint64(1) << (bit % 64)
	if testBit(words, bit) != (old&mask != 0) || claimBit(words, bit) != (old&mask == 0) || claimBit(words, bit) {
		return false
	}
	if words[bit/64] != old|mask {
		return false
	}
	v := ValueVerifier{maxDepth: 2}
	if !errors.Is(v.claimChildren(words, bit, 1, 1, false), ErrCycleOrDAGBomb) {
		return false
	}
	seen := generateCodecWords(0xa5, 0x5a)
	want := seen[bit/64]
	if bit != 0 {
		want |= mask
	}
	markSeenStringBit(seen, bit)
	return seen[bit/64] == want
}

func TestValueCodecBitsets(t *testing.T) {
	t.Parallel()
	for index := range 256 {
		require.True(t, probeCodecBit(uint8(index)), "wrong bit at %d", index)
	}
	var v ValueVerifier
	for _, shape := range []uint8{0, 1, 31, 32, 33, 65, 255, 2} {
		count := generateCodecEntryCount(shape)
		v.prepareEntryOwned(count)
		used := generateCodecBitsetSize(shape)
		words := v.entryOwnedWords()[:used]
		for i, word := range words {
			assert.Zero(t, word, "stale mark in word %d of %d", i, used)
			words[i] = math.MaxUint64
		}
		require.NoError(t, checkAllBitsSet(words, count, ErrNonCanonical), "complete bitset of %d rejected", count)
		reused := reuseBitset(words[:0], used)
		if count > 0 {
			require.ErrorIs(t, checkAllBitsSet(reused, count, ErrNonCanonical), ErrNonCanonical, "reused scratch still claimed the old entries")
		}
	}
	for shape := range 5 {
		v := generateCodecStack(uint8(shape))
		was := v.stackLen + len(v.stackHeap)
		_, ok := v.popFrame()
		require.Equal(t, was > 0, ok, "wrong pop at size %d", was)
		require.Equal(t, max(0, was-1), len(v.stackHeap)+v.stackLen, "wrong size after a pop at size %d", was)
	}
}

func generateCodecBitmaps(large bool) *ValueVerifier {
	count := StackDAGNodesMax
	if large {
		count++
	}
	t := ValueTable{
		NodeCount: count, Nodes: make([]byte, count*ValueNodeStride),
		MapEntryCount: count, MapEntries: make([]byte, count*ValueMapEntryStride),
	}
	v := new(ValueVerifier)
	if err := v.Init(&t, nil, nil); err != nil {
		panic(err)
	}
	return v
}

func TestValueCodecBitmapLifetime(t *testing.T) {
	t.Parallel()
	v := generateCodecBitmaps(true)
	words := bitsetWords(StackDAGNodesMax + 1)
	for _, bits := range [][]uint64{v.visitedWords(), v.childOwnedWords(), v.entryOwnedWords()} {
		require.Len(t, bits, words, "incomplete heap bitmap")
		require.True(t, claimBit(bits, StackDAGNodesMax), "stale mark in a new heap bitmap")
	}
	require.NoError(t, v.Init(generateCodecTable(2), nil, nil))
	for _, bits := range [][]uint64{v.visitedWords(), v.childOwnedWords(), v.entryOwnedWords()} {
		assert.Len(t, bits, valueStackWords, "wrong inline width after reuse")
	}
	next, err := v.VerifyRef(1, 0)
	require.NoError(t, err, "stale mark after reuse")
	require.Equal(t, uint64(1), next, "wrong blob cursor after reuse")
	require.NoError(t, v.Finish(), "stale mark after reuse")
}

func TestValueCodecVerifierStates(t *testing.T) {
	t.Parallel()
	for i := range 256 {
		v := generateCodecState(uint8(i), i&1 != 0)
		size := v.stackLen + len(v.stackHeap)
		deep := i%64 >= 17 && i%64 <= 19
		if deep {
			want := valueWalkStackCap - 1 + i%64 - 17
			require.Equal(t, want, size, "wrong pending frame count for shape %d", i)
			require.Equal(t, want > valueWalkStackCap, v.stackHeap != nil, "wrong stack storage for shape %d", i)
		}
		for size > 0 {
			f, end, mapped, _ := v.nextFrame(uint32(size))
			if f.ref == 0 || f.ref > v.nodeCount || f.next >= end || (mapped && end > v.mapEntryCount) || (!mapped && end > v.nodeCount) {
				require.Failf(t, "invalid pending frame", "shape %d with %d entries", i, size)
			}
			remaining := v.stackLen + len(v.stackHeap)
			require.Less(t, remaining, size, "shape %d made no progress", i)
			if deep {
				want := size - 1
				if size == 2 {
					want = 0
				}
				if remaining != want || mapped || f.next != uint32(2*(size-1)) || f.next+1 != end {
					require.Failf(t, "lost a sibling", "shape %d at stack size %d", i, size)
				}
			}
			size = remaining
		}
	}
}

func TestValueCodecGrowthAllocations(t *testing.T) {
	limits := DefaultVerifyLimits()
	limits.Mode = VerifyStrictCanonical
	limits.MaxDepth = uint32(valueWalkStackCap + 2)
	for _, tc := range []struct {
		table *ValueTable
		cold  float64
	}{
		{codecDeepTable(limits.MaxDepth), 1},
		{codecWideTable(ValueList, StackDAGNodesMax+1), 2},
		{codecWideTable(ValueMap, StackDAGNodesMax+2), 3},
	} {
		verify := func(v *ValueVerifier) {
			if err := v.Init(tc.table, &limits, nil); err != nil {
				panic(err)
			}
			if cur, err := v.VerifyRef(1, 0); err != nil || cur != uint64(tc.table.BlobCount) || v.Finish() != nil {
				panic("invalid verification result")
			}
		}
		var retained ValueVerifier
		cold := testing.AllocsPerRun(16, func() { verify(new(ValueVerifier)) })
		warm := testing.AllocsPerRun(16, func() { verify(&retained) })
		assert.Equal(t, tc.cold, cold, "wrong cold allocations for %d nodes and %d entries", tc.table.NodeCount, tc.table.MapEntryCount)
		assert.Zero(t, warm, "a warm verifier allocated for %d nodes and %d entries", tc.table.NodeCount, tc.table.MapEntryCount)
	}
}

func TestValueVerifierInitRejectsNilTable(t *testing.T) {
	t.Parallel()
	var v ValueVerifier
	require.ErrorIs(t, v.Init(nil, nil, nil), ErrInvalidValue)
}

func TestValueVerifierAcceptsNullMapEntryAtMaxDepth(t *testing.T) {
	t.Parallel()
	limits := DefaultVerifyLimits(WithMaxDepth(1))
	table, ref := encodeTestValue(t, MapValue(map[string]Value{"k": NullValue()}), &limits)
	require.NoError(t, verifyValueTable(&table, ref, &limits))
}
