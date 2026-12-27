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
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func codecNestedMap() Value {
	return MapValue(map[string]Value{
		"":  ListValue(NullValue(), BoolValue(true)),
		"z": MapValue(map[string]Value{"": IntValue(-1)}),
	})
}

func codecWriterReleased(w *ValueWriter) bool {
	if len(w.mapOrder) != 0 || len(w.mapValues) != 0 {
		return false
	}
	for _, item := range w.mapValues[:cap(w.mapValues)] {
		if item.list != nil || item.bytes != nil || item.entries != nil || item.text != "" {
			return false
		}
	}
	return true
}

//rocq:ensures result claim=P-VALUE-CODEC
func probeWriterRelease(shape uint8) bool {
	var strings StringTable
	strings.InternKey("z")
	strings.Finalise()
	w := ValueWriter{Strings: &strings, Nodes: make([]byte, 8*ValueNodeStride), MapEntries: make([]byte, 4*ValueMapEntryStride)}
	value := codecNestedMap()
	var want error
	switch shape % 4 {
	case 1:
		value = MapValue(map[string]Value{"": ListValue(BytesValue([]byte{22}))})
		want = ErrBoundsViolation
	case 2:
		value = MapValue(map[string]Value{"": MapValue(map[string]Value{"unknown": IntValue(1)})})
		want = errValueStringNotCollected
	case 3:
		value = MapValue(map[string]Value{"": StringValue("not interned")})
		want = errValueStringNotCollected
	}
	ref, err := w.Write(value, nil)
	if !errors.Is(err, want) || (ref != 0) != (want == nil) {
		return false
	}
	capacity := cap(w.mapValues)
	released := codecWriterReleased(&w)
	w.Reset()
	return released && capacity != 0 && cap(w.mapValues) == capacity && codecWriterReleased(&w) &&
		w.Strings == nil && w.Nodes == nil && w.MapEntries == nil && w.NextNode == 0 && w.NextMapEntry == 0
}

//rocq:ensures result claim=P-VALUE-CODEC
func probeWriterFrame(fill byte) bool {
	var strings StringTable
	strings.InternKey("z")
	strings.Finalise()
	nodes := bytes.Repeat([]byte{fill}, 8*16)
	entries := bytes.Repeat([]byte{fill}, 5*8)
	wantNodes := bytes.Clone(nodes)
	wantEntries := bytes.Clone(entries)
	for i, node := range [...]struct {
		kind    ValueKind
		payload uint64
	}{
		{ValueMap, 1 | 2<<32},
		{ValueList, 3 | 2<<32},
		{ValueNull, 0},
		{ValueBool, 1},
		{ValueMap, 3 | 1<<32},
		{ValueInt, math.MaxUint64},
	} {
		off := 16 * (i + 1)
		binary.LittleEndian.PutUint64(wantNodes[off:], uint64(node.kind))
		binary.LittleEndian.PutUint64(wantNodes[off+8:], node.payload)
	}
	for i, packed := range [...]uint64{3 << 32, 1 | 6<<32, 7 << 32} {
		binary.LittleEndian.PutUint64(wantEntries[8*(i+1):], packed)
	}
	w := ValueWriter{Strings: &strings, Nodes: nodes, MapEntries: entries, NextNode: 1, NextMapEntry: 1}
	ref, err := w.Write(codecNestedMap(), nil)
	return err == nil && ref == 2 && w.NextNode == 7 && w.NextMapEntry == 4 &&
		bytes.Equal(nodes, wantNodes) && bytes.Equal(entries, wantEntries)
}

//rocq:ensures result claim=P-VALUE-CODEC
func probeCodecLookup(size uint8, reverse bool) bool {
	const alphabet = "abcdefghijklmnopqrstuvwxyz"
	n := 1 + int(size)%len(alphabet)
	var table StringTable
	for i := range n {
		index := i
		if reverse {
			index = n - i - 1
		}
		table.Intern(alphabet[index : index+1])
	}
	table.Finalise()
	for index := range n {
		if lookupFinalisedString(&table, alphabet[index:index+1]) != uint32(index+1) {
			return false
		}
	}
	for _, missing := range []string{"", "!", "mm", "~"} {
		if lookupFinalisedString(&table, missing) != 0 {
			return false
		}
	}
	return lookupFinalisedString(nil, "a") == 0
}

func TestValueCodecWriterReuse(t *testing.T) {
	t.Parallel()
	for size := range 26 {
		assert.True(t, probeCodecLookup(uint8(size), false), "wrong string reference with %d entries in order", size+1)
		assert.True(t, probeCodecLookup(uint8(size), true), "wrong string reference with %d entries in reverse order", size+1)
	}
	for shape := range 4 {
		assert.True(t, probeWriterRelease(uint8(shape)), "unreleased map staging for shape %d", shape)
	}
	for fill := range 256 {
		require.True(t, probeWriterFrame(byte(fill)), "wrong node or entry bytes with fill %d", fill)
	}
}

func TestValueCodecWriterAllocations(t *testing.T) {
	var strings StringTable
	strings.InternKey("z")
	strings.Finalise()
	nodes := make([]byte, 6*ValueNodeStride)
	entries := make([]byte, 3*ValueMapEntryStride)
	value := codecNestedMap()
	var w ValueWriter
	got := testing.AllocsPerRun(256, func() {
		w.Reset()
		w.Strings, w.Nodes, w.MapEntries = &strings, nodes, entries
		if ref, err := w.Write(value, nil); err != nil || ref != 1 {
			panic("nested value did not fit")
		}
	})
	assert.Zero(t, got, "a reused map writer allocated")
}

func TestValueCodecCounterEdges(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		name   string
		value  Value
		before ValueCounts
		want   ValueCounts
	}{
		{"node", IntValue(1), ValueCounts{Nodes: math.MaxUint64 - 1}, ValueCounts{Nodes: math.MaxUint64}},
		{"list", ListValue(NullValue()), ValueCounts{Nodes: math.MaxUint64 - 2}, ValueCounts{Nodes: math.MaxUint64}},
		{"map", MapValue(map[string]Value{"": NullValue()}), ValueCounts{MapEntries: math.MaxUint64 - 2}, ValueCounts{Nodes: 1, MapEntries: math.MaxUint64 - 1}},
		{"blob", BytesValue([]byte{1}), ValueCounts{Blobs: math.MaxUint64 - 1}, ValueCounts{Nodes: 1, Blobs: math.MaxUint64, BlobBytes: 1}},
		{"bytes", BytesValue([]byte{1, 2}), ValueCounts{BlobBytes: math.MaxUint64 - 2}, ValueCounts{Nodes: 1, Blobs: 1, BlobBytes: math.MaxUint64}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			limits := &VerifyLimits{MaxRecordsTotal: math.MaxUint64}
			counts := tc.before
			require.NoError(t, CollectValue(tc.value, nil, &counts, limits), "an exact fit must be accepted")
			require.Equal(t, tc.want, counts, "wrong counts for an exact fit")
			err := CollectValue(tc.value, nil, &counts, limits)
			require.ErrorIs(t, err, ErrLimitExceeded, "a counter wrapped to %+v", counts)
		})
	}
}

func TestValueCodecWriterExhaustion(t *testing.T) {
	t.Parallel()
	nodes := bytes.Repeat([]byte{77}, 16)
	before := bytes.Clone(nodes)
	w := ValueWriter{Nodes: nodes, NextNode: math.MaxUint32}
	for attempt := range 2 {
		ref, err := w.Write(IntValue(int64(attempt)), nil)
		assert.ErrorIs(t, err, ErrBoundsViolation, "attempt %d", attempt)
		assert.Zero(t, ref, "attempt %d", attempt)
	}
	ref, err := w.Write(NullValue(), nil)
	assert.NoError(t, err)
	assert.Zero(t, ref)
	assert.Equal(t, uint32(math.MaxUint32), w.NextNode, "an exhausted writer moved its cursor")
	assert.Equal(t, before, nodes, "an exhausted writer reused a reserved slot")
}
