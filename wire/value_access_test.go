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
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

//rocq:ensures result.0 claim=P-WIRE-CHECK
//rocq:ensures result.1 claim=P-WIRE-CHECK
//rocq:ensures result.2 claim=P-WIRE-CHECK
func probeValueNode(data []byte, count, ref uint32, missing bool) (bool, bool, bool) {
	table := &ValueTable{Nodes: data, NodeCount: count}
	if missing {
		table = nil
	}
	view := NewValueView(table, ref)
	got := view.nodeSlice()
	present := !missing && ref != 0 && ref <= count && uint64(ref) <= uint64(len(data)/16)
	if !present {
		_, number := view.AsUint()
		_, boolean := view.AsBool()
		s, text := view.AsString()
		return got == nil, view.Kind() == ValueNull, !number && !boolean && !text && s == ""
	}
	end := int(uint64(ref) * 16)
	want := data[end-16 : end]
	kind := ValueKind(want[0])
	if kind > ValueTime {
		kind = ValueNull
	}
	exact := len(got) == 16 && bytes.Equal(got, want) && &got[0] == &want[0]
	number, ok := view.AsUint()
	scalar := ok == (kind == ValueUint) && (!ok || number == binary.LittleEndian.Uint64(want[8:]))
	floating, ok := view.AsFloat()
	scalar = scalar && ok == (kind == ValueFloat) && (!ok || math.Float64bits(floating) == binary.LittleEndian.Uint64(want[8:]))
	return exact, view.Kind() == kind, scalar
}

//rocq:ensures result.0 claim=P-WIRE-CHECK
//rocq:ensures result.1 claim=P-WIRE-CHECK
//rocq:ensures result.2 claim=P-WIRE-CHECK
func probeValueRanges(data []byte, total, start, count uint32) (bool, bool, bool) {
	table := ValueTable{Nodes: data, NodeCount: total, MapEntries: data, MapEntryCount: total}
	fits := func(stride int) bool {
		available := uint64(len(data) / stride)
		return start <= total && count <= total-start && uint64(start) <= available && uint64(count) <= available-uint64(start)
	}
	nodes := table.validNodeRange(start, count) == fits(16)
	entries, ok := table.mapEntryRange(start, count)
	valid := fits(8) && count != 0
	if !valid || !ok {
		return nodes, ok == valid, entries == nil
	}
	first, n := int(uint64(start)*8), int(uint64(count)*8)
	return nodes, true, len(entries) == n && bytes.Equal(entries, data[first:first+n]) && &entries[0] == &data[first]
}

func TestValueAccessBounds(t *testing.T) {
	t.Parallel()
	var frame [65]byte
	for i := range frame {
		frame[i] = byte(255 - i)
	}
	const last = math.MaxUint32
	for _, size := range []int{0, 7, 8, 15, 16, 17, 31, 32, 63, 64, 65} {
		for _, total := range []uint32{0, 1, 2, 4, 8, last} {
			for _, index := range []uint32{0, 1, 2, 3, 4, 8, last - 1, last} {
				for _, count := range []uint32{0, 1, 2, 4, 8, last} {
					nodes, matched, contents := probeValueRanges(frame[:size], total, index, count)
					if !nodes || !matched || !contents {
						require.Failf(t, "wrong range check", "size %d total %d start %d count %d nodes %v admitted %v contents %v", size, total, index, count, nodes, matched, contents)
					}
				}
				for kind := range 256 {
					frame[0], frame[16], frame[32], frame[48] = byte(kind), byte(kind), byte(kind), byte(kind)
					for _, missing := range []bool{false, true} {
						exact, tag, scalar := probeValueNode(frame[:size], total, index, missing)
						if !exact || !tag || !scalar {
							require.Failf(t, "wrong node access", "size %d total %d ref %d kind %d missing %v exact %v tag %v scalar %v", size, total, index, kind, missing, exact, tag, scalar)
						}
					}
				}
			}
		}
	}
}

func TestValueStringOwnership(t *testing.T) {
	t.Parallel()
	for _, size := range []int{0, 1, 2, 8, 31, 32, 33, 64, 4096} {
		text := strings.Repeat("x", size)
		table, ref := encodeTestValue(t, StringValue(text), nil)
		v := NewValueView(&table, ref)
		saved, ok := v.AsString()
		require.True(t, ok)
		raw, ok := v.AsStringBytes()
		require.True(t, ok)
		require.Equal(t, text, string(raw))
		clear(table.StringData)
		require.Equal(t, text, saved)
		require.True(t, bytes.Equal(raw, make([]byte, size)))
		if size == 0 {
			continue
		}
		table, ref = encodeTestValue(t, MapValue(map[string]Value{text: NullValue()}), nil)
		v = NewValueView(&table, ref)
		key := v.MapKeyAt(0)
		borrowed := v.MapKeyBytesAt(0)
		require.Equal(t, text, string(borrowed))
		clear(table.StringData)
		require.Equal(t, text, key)
		require.Equal(t, make([]byte, size), borrowed)
		require.Empty(t, v.MapKeyAt(-1))
		require.Empty(t, v.MapKeyAt(1))
	}
}

func TestValueStringAllocations(t *testing.T) {
	for _, size := range []int{0, 1, 2, 8, 16, 24, 31, 32} {
		text := strings.Repeat("x", size)
		table, ref := encodeTestValue(t, StringValue(text), nil)
		view := NewValueView(&table, ref)
		allocations := testing.AllocsPerRun(128, func() {
			got, ok := view.AsString()
			if !ok || got != text {
				require.Fail(t, "wrong dynamic string")
			}
		})
		require.Zero(t, allocations, "short comparison, %d bytes", size)
	}
}

//rocq:ensures result.0 claim=P-WIRE-CHECK
//rocq:ensures result.1 claim=P-WIRE-CHECK
//rocq:ensures result.2 claim=P-WIRE-CHECK
func probeOwnedTime(bits uint64, offset int32, timestamp bool) (bool, bool, bool) {
	kind := ValueInt
	if timestamp {
		kind = ValueTime
	}
	owned := Value{kind: kind, bits: bits, offset: offset}
	var raw [16]byte
	raw[0] = byte(kind)
	binary.LittleEndian.PutUint32(raw[4:], uint32(offset))
	binary.LittleEndian.PutUint64(raw[8:], bits)
	view := NewValueView(&ValueTable{Nodes: raw[:], NodeCount: 1}, 1)
	a, b, ok := owned.AsTimeParts()
	c, d, valid := view.AsTimeParts()
	admitted := timestamp && offset > -86400 && offset < 86400
	exact := a == 0 && b == 0
	if admitted {
		exact = uint64(a) == bits && b == offset
	}
	return ok == admitted, exact, ok == valid && a == c && b == d
}

func TestOwnedTimeParts(t *testing.T) {
	t.Parallel()
	for _, offset := range []int32{math.MinInt32, -86400, -86399, -19800, -17, 0, 17, 19800, 20700, 86399, 86400, math.MaxInt32} {
		for _, bits := range []uint64{0, 1, 1<<63 - 1, 1 << 63, math.MaxUint64} {
			for _, timestamp := range []bool{false, true} {
				a, b, c := probeOwnedTime(bits, offset, timestamp)
				require.True(t, a && b && c, "offset %d bits %d time %t accepted %t exact %t agreement %t", offset, bits, timestamp, a, b, c)
			}
			owned := Value{kind: ValueTime, bits: bits, offset: offset}
			got, ok := owned.AsTime()
			if !ok {
				require.True(t, offset < -86399 || offset > 86399)
				require.True(t, got.IsZero())
				continue
			}
			_, zone := got.Zone()
			require.Equal(t, int(offset), zone)
			require.Equal(t, bits, uint64(got.UnixNano()))
			require.Equal(t, owned, TimeValue(got))
		}
	}
}

func TestOwnedTimeCosts(t *testing.T) {
	for _, offset := range []int32{-86400, -86399, -19800, -17, 0, 17, 19800, 20700, 86399, 86400} {
		owned := Value{kind: ValueTime, bits: math.MaxUint64, offset: offset}
		var a int64
		var b int32
		var ok bool
		allocs := testing.AllocsPerRun(256, func() { a, b, ok = owned.AsTimeParts() })
		require.Zero(t, allocs)
		if ok {
			require.Equal(t, int64(-1), a)
			require.Equal(t, offset, b)
		} else {
			require.Zero(t, a)
			require.Zero(t, b)
		}
	}
}
