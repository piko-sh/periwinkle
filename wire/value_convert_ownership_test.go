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
	"reflect"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func conversionTable(short, nested bool) *ValueTable {
	offsets := func(values ...uint16) []byte {
		var encoded []byte
		for _, n := range values {
			if short {
				encoded = binary.LittleEndian.AppendUint16(encoded, n)
			} else {
				encoded = binary.LittleEndian.AppendUint32(encoded, uint32(n))
			}
		}
		return encoded
	}
	var nodes [][]byte
	first := uint32(2)
	if nested {
		nodes = append(nodes, rawValueNode(ValueList, 1, 1))
		first++
	}
	nodes = append(nodes, rawValueNode(ValueMap, 0, 2), rawValueNode(ValueBytes, 1, 0), rawValueNode(ValueString, 3, 0))
	var entries []byte
	for _, reference := range []uint32{1, first, 2, first + 1} {
		entries = binary.LittleEndian.AppendUint32(entries, reference)
	}
	table := rawValueTable(nodes, entries)
	table.StringCount, table.BlobCount = 3, 1
	table.StringOffsets16, table.BlobOffsets16 = short, short
	table.StringOffsets = offsets(0, 4, 8, 13)
	table.BlobOffsets = offsets(0, 3)
	table.StringData = []byte("blobtextvalue")
	table.BlobData = []byte("abc")
	return table
}

//rocq:ensures result.0 claim=P-VALUE-CONVERT
//rocq:ensures result.1 claim=P-VALUE-CONVERT
//rocq:ensures result.2 claim=P-VALUE-CONVERT
func probeConversionBorrow(short, shared bool) (bool, bool, bool) {
	table := conversionTable(short, false)
	result, err := NewValueView(table, 1).ToAny(WithValueZeroCopy(shared))
	values, ok := result.(map[string]any)
	if err != nil || !ok || len(values) != 2 {
		return false, false, false
	}
	blob, ok := values["blob"].([]byte)
	blobOK := ok && bytes.Equal(blob, table.BlobData) && cap(blob) == len(blob) && (&blob[0] == &table.BlobData[0]) == shared
	pinned := shared && !SafeBuild
	aliases := func(s string, b []byte) bool { return reflect.ValueOf(s).Pointer() == reflect.ValueOf(b).Pointer() }
	text, ok := values["text"].(string)
	textOK := ok && text == "value" && aliases(text, table.StringData[8:]) == pinned
	keysOK := true
	for key := range values {
		start := 0
		if key == "text" {
			start = 4
		}
		keysOK = keysOK && aliases(key, table.StringData[start:]) == pinned
	}
	return blobOK, textOK, keysOK
}

//rocq:ensures result claim=P-VALUE-CONVERT
func probeConversionOwnership(first, last uint8, shared bool) bool {
	source := []byte{first, last}
	owned, err := ValueFromAny(source)
	if err != nil {
		return false
	}
	payload, ok := owned.AsBytes()
	if !ok || len(payload) != len(source) || &payload[0] != &source[0] {
		return false
	}
	output, err := owned.ToAny(WithValueZeroCopy(shared))
	result, ok := output.([]byte)
	return err == nil && ok && bytes.Equal(result, source) && (&result[0] == &source[0]) == shared
}

//rocq:ensures result.0 claim=P-VALUE-CONVERT
//rocq:ensures result.1 claim=P-VALUE-CONVERT
//rocq:ensures result.2 claim=P-VALUE-CONVERT
//rocq:ensures result.3 claim=P-VALUE-CONVERT
func probeConversionLimits(mode uint8) (bool, bool, bool, bool) {
	short, nested := mode&1 != 0, mode&2 != 0
	limit, depth := 1+int(mode>>2)%5, 1+int(mode>>5)%3
	options := []ValueOption{WithValueMaxDepth(depth), WithValueMaxNodes(limit)}
	var source any = map[string]any{"blob": []byte("abc"), "text": "value"}
	if nested {
		source = []any{source}
	}
	owned, err := ValueFromAny(source)
	if err != nil {
		return false, false, false, false
	}
	var want error
	switch {
	case nested && limit == 1:
		want = ErrValueTooManyNodes
	case nested && depth == 1:
		want = ErrValueTooDeep
	case limit < 3 || nested && limit == 3:
		want = ErrValueTooManyNodes
	}
	valid := func(err error) bool { return errors.Is(err, want) && (want == nil || errors.Is(err, ErrLimitExceeded)) }
	converted, fromErr := ValueFromAny(source, options...)
	checked, ownedErr := ValueFromAny(owned, options...)
	plain, toErr := owned.ToAny(options...)
	borrowed, viewErr := NewValueView(conversionTable(short, nested), 1).ToAny(options...)
	return valid(fromErr) && (converted.Kind() == ValueNull) == (want != nil),
		valid(ownedErr) && (checked.Kind() == ValueNull) == (want != nil),
		valid(toErr) && (plain == nil) == (want != nil) && (want != nil || reflect.DeepEqual(plain, source)),
		valid(viewErr) && (borrowed == nil) == (want != nil) && (want != nil || reflect.DeepEqual(borrowed, source))
}

func TestValueConvertOwnership(t *testing.T) {
	t.Parallel()
	for i := range 4 {
		short, second := i&1 != 0, i&2 != 0
		require.NoError(t, verifyValueTable(conversionTable(short, second), 1, nil))
		blob, text, keys := probeConversionBorrow(short, second)
		assert.True(t, blob && text && keys, "wrong sharing for mode %d, blob %t text %t keys %t", i, blob, text, keys)
		require.True(t, probeConversionOwnership(0, 255, second))
	}
	for mode := range 256 {
		generic, checked, plain, view := probeConversionLimits(uint8(mode))
		assert.True(t, generic && checked && plain && view, "wrong limits for mode %d, input %t checked %t output %t view %t", mode, generic, checked, plain, view)
	}
}

func TestValueConvertDefaultAllocations(t *testing.T) {
	for _, source := range []any{nil, true, 42, int64(7), uint64(255), IntValue(123)} {
		value, err := ValueFromAny(source)
		require.NoError(t, err)
		table, ref := encodeTestValue(t, value, nil)
		view := NewValueView(&table, ref)
		var converted Value
		var plain, borrowed any
		assertZeroAllocations(t, "default conversion", func() {
			converted, _ = ValueFromAny(source)
			plain, _ = converted.ToAny()
			borrowed, _ = view.ToAny()
		})
		require.Equal(t, value.Kind(), converted.Kind())
		require.Equal(t, plain, borrowed)
	}
}

//rocq:ensures result claim=P-VALUE-CONVERT
func probeConversionTruncated(cut uint8, entries, shared bool) bool {
	table := conversionTable(shared, true)
	if entries {
		table.MapEntries = table.MapEntries[:int(cut)%len(table.MapEntries)]
	} else {
		table.Nodes = table.Nodes[:int(cut)%len(table.Nodes)]
	}
	result, err := NewValueView(table, 1).ToAny(WithValueZeroCopy(shared))
	return result == nil && errors.Is(err, ErrBoundsViolation)
}

func TestValueConvertTruncated(t *testing.T) {
	t.Parallel()
	for i := range uint8(64) {
		for flags := range 4 {
			assert.True(t, probeConversionTruncated(i, flags&1 != 0, flags&2 != 0), "truncation %d flags %d returned a prefix or the wrong error", i, flags)
		}
	}
}

func TestValueConvertListAllocations(t *testing.T) {
	type signed int16
	for _, source := range []any{
		[]int{1, 2, 3}, []signed{-1, 3, 5}, []bool{false, true}, []float32{0.25, 0.5},
		[]uint64{0, ^uint64(0)}, make([]string, 64), [][]byte{nil, {}, {1, 2}},
	} {
		var converted Value
		var err error
		allocations := testing.AllocsPerRun(64, func() {
			converted, err = ValueFromAny(source)
		})
		require.NoError(t, err)
		require.Equal(t, ValueList, converted.Kind())
		assert.LessOrEqual(t, allocations, 1.0, "%T needs more than the result list", source)
	}
}

//rocq:ensures result claim=P-VALUE-CONVERT
func probeConversionListOwnership(first, last uint8, named bool) bool {
	data := []byte{first, last}
	var source any = [][]byte{data}
	if named {
		source = []convertNamedBytes{data}
	}
	v, err := ValueFromAny(source)
	items, ok := v.AsList()
	if err != nil || !ok || len(items) != 1 {
		return false
	}
	raw, ok := items[0].AsBytes()
	return ok && bytes.Equal(raw, data) && (&raw[0] != &data[0]) == named
}

func TestValueConvertListOwnership(t *testing.T) {
	t.Parallel()
	require.True(t, probeConversionListOwnership(255, 0, true))
	require.True(t, probeConversionListOwnership(0, 255, false))
}
