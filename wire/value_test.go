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
	"fmt"
	"math"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func encodeTestValue(tb testing.TB, value Value, limits *VerifyLimits) (ValueTable, uint32) {
	tb.Helper()
	return encodeTestValueWithPolicy(tb, value, limits, UTF8Reject)
}

func encodeTestValueWithPolicy(tb testing.TB, value Value, limits *VerifyLimits, policy UTF8Policy) (ValueTable, uint32) {
	tb.Helper()
	table, ref, err := buildTestValue(value, limits, policy)
	require.NoError(tb, err)
	return table, ref
}

//rocq:ensures result.2 != nil ==> result.1 == 0 claim=P-WIRE-CHECK
//rocq:ensures result.2 == nil ==> result.1 <= result.0.NodeCount claim=P-WIRE-CHECK
func buildTestValue(value Value, limits *VerifyLimits, policy UTF8Policy) (ValueTable, uint32, error) {
	var stringsTable StringTable
	stringsTable.SetPolicy(policy)
	var counts ValueCounts
	if err := CollectValue(value, &stringsTable, &counts, limits); err != nil {
		return ValueTable{}, 0, err
	}
	stringsTable.Finalise()

	stringSlab := make([]byte, stringsTable.SlabLength())
	if len(stringSlab) > 0 {
		if err := stringsTable.WriteSlab(stringSlab); err != nil {
			return ValueTable{}, 0, err
		}
	}
	stringFlags := stringsTable.SlabFlags()
	stringOffsets, stringData, ok := testSlabSlices(stringSlab, uint32(stringsTable.Len()), stringFlags)
	if !ok {
		return ValueTable{}, 0, ErrBoundsViolation
	}

	var blobSlab []byte
	var blobs BlobWriter
	var blobFlags uint8
	if counts.Blobs > 0 {
		if counts.BlobBytes <= maxOffsets16Bytes {
			blobSlab = make([]byte, SlabLength16(counts.Blobs, counts.BlobBytes))
			blobFlags = SectionFlagOffsets16
		} else {
			blobSlab = make([]byte, SlabLength(counts.Blobs, counts.BlobBytes))
		}
		blobs.ResetWithFlags(blobSlab, counts.Blobs, blobFlags)
	}

	writer := ValueWriter{
		Strings:    &stringsTable,
		Nodes:      make([]byte, counts.Nodes*uint64(ValueNodeStride)),
		MapEntries: make([]byte, counts.MapEntries*uint64(ValueMapEntryStride)),
	}
	ref, err := writer.Write(value, &blobs)
	if err != nil {
		return ValueTable{}, 0, err
	}
	if counts.Nodes != uint64(writer.NextNode) || counts.MapEntries != uint64(writer.NextMapEntry) {
		return ValueTable{}, 0, ErrInvalidValue
	}
	blobOffsets, blobData, ok := testSlabSlices(blobSlab, uint32(counts.Blobs), blobFlags)
	if !ok {
		return ValueTable{}, 0, ErrBoundsViolation
	}

	return ValueTable{
		Nodes:           writer.Nodes,
		MapEntries:      writer.MapEntries,
		StringOffsets:   stringOffsets,
		StringData:      stringData,
		BlobOffsets:     blobOffsets,
		BlobData:        blobData,
		NodeCount:       writer.NextNode,
		MapEntryCount:   writer.NextMapEntry,
		StringCount:     uint32(stringsTable.Len()),
		BlobCount:       uint32(counts.Blobs),
		StringOffsets16: stringFlags&SectionFlagOffsets16 != 0,
		BlobOffsets16:   blobFlags&SectionFlagOffsets16 != 0,
	}, ref, nil
}

//rocq:ensures count == 0 ==> result.2 && len(result.0) == 0 && len(result.1) == 0 claim=P-WIRE-SLAB
func testSlabSlices(slab []byte, count uint32, flags uint8) (offsets, data []byte, ok bool) {
	if count == 0 {
		return nil, nil, true
	}
	meta := SectionMeta{Offset: 0, ByteLength: uint32(len(slab)), Count: count, Present: true, Flags: flags}
	return TrustedSlabSlices(slab, meta, flags&SectionFlagOffsets16 != 0)
}

func rawValueNode(kind ValueKind, first, second uint32) []byte {
	node := make([]byte, ValueNodeStride)
	node[0] = byte(kind)
	binary.LittleEndian.PutUint32(node[valuePayloadOffset:], first)
	binary.LittleEndian.PutUint32(node[valueSecondWordOffset:], second)
	return node
}

func rawValueTable(nodes [][]byte, mapEntries []byte) *ValueTable {
	var joined []byte
	for _, node := range nodes {
		joined = append(joined, node...)
	}
	return &ValueTable{
		Nodes:         joined,
		MapEntries:    mapEntries,
		NodeCount:     uint32(len(nodes)),
		MapEntryCount: uint32(len(mapEntries)) / ValueMapEntryStride,
	}
}

func verifyValueTable(table *ValueTable, ref uint32, limits *VerifyLimits) error {
	var verifier ValueVerifier
	if err := verifier.Init(table, limits, nil); err != nil {
		return err
	}
	if _, err := verifier.VerifyRef(ref, 0); err != nil {
		return err
	}
	return verifier.Finish()
}

func nestedTestList(levels int) Value {
	value := IntValue(42)
	for range levels - 1 {
		value = ListValue(value)
	}
	return value
}

func sampleTestValue() Value {
	return MapValue(map[string]Value{
		"":       NullValue(),
		"bool":   BoolValue(true),
		"int":    IntValue(-42),
		"uint":   UintValue(9001),
		"float":  FloatValue(math.Copysign(0, -1)),
		"str":    StringValue("hello"),
		"bytes":  BytesValue([]byte{0xDE, 0xAD, 0xBE, 0xEF}),
		"list":   ListValue(NullValue(), IntValue(1), StringValue("two"), MapValue(map[string]Value{"k": BoolValue(false)})),
		"nested": MapValue(map[string]Value{"a": UintValue(7), "b": StringValue("")}),
	})
}

func TestValueKindNamesAndValidity(t *testing.T) {
	t.Parallel()

	assert.Equal(t, "Map", ValueMap.String())
	assert.Equal(t, "Null", ValueNull.String())
	assert.Equal(t, "ValueKind(42)", ValueKind(42).String())
	assert.Equal(t, "Time", ValueTime.String())
	assert.True(t, ValueMap.Valid())
	assert.True(t, ValueTime.Valid())
	assert.False(t, ValueKind(ValueTime+1).Valid())
	assert.False(t, ValueKind(42).Valid())
}

func TestValueAccessorsMatchKind(t *testing.T) {
	t.Parallel()

	boolean, ok := BoolValue(true).AsBool()
	assert.True(t, ok)
	assert.True(t, boolean)
	number, ok := IntValue(-3).AsInt()
	assert.True(t, ok)
	assert.Equal(t, int64(-3), number)
	unsigned, ok := UintValue(3).AsUint()
	assert.True(t, ok)
	assert.Equal(t, uint64(3), unsigned)
	float, ok := FloatValue(1.5).AsFloat()
	assert.True(t, ok)
	assert.InDelta(t, 1.5, float, 0)
	text, ok := StringValue("x").AsString()
	assert.True(t, ok)
	assert.Equal(t, "x", text)
	raw, ok := BytesValue([]byte{1}).AsBytes()
	assert.True(t, ok)
	assert.Equal(t, []byte{1}, raw)
	items, ok := ListValue(NullValue()).AsList()
	assert.True(t, ok)
	assert.Len(t, items, 1)
	entries, ok := MapValue(map[string]Value{"a": NullValue()}).AsMap()
	assert.True(t, ok)
	assert.Len(t, entries, 1)

	other := NullValue()
	assert.Equal(t, ValueNull, other.Kind())
	_, ok = other.AsBool()
	assert.False(t, ok)
	_, ok = other.AsInt()
	assert.False(t, ok)
	_, ok = other.AsUint()
	assert.False(t, ok)
	_, ok = other.AsFloat()
	assert.False(t, ok)
	_, ok = other.AsString()
	assert.False(t, ok)
	_, ok = other.AsBytes()
	assert.False(t, ok)
	_, ok = other.AsList()
	assert.False(t, ok)
	_, ok = other.AsMap()
	assert.False(t, ok)
}

func TestValueRoundTripVerifyAndZeroAllocView(t *testing.T) {
	table, ref := encodeTestValue(t, sampleTestValue(), nil)
	var verifier ValueVerifier
	require.NoError(t, verifier.Init(&table, nil, nil))
	cursor, err := verifier.VerifyRef(ref, 0)
	require.NoError(t, err)
	assert.Equal(t, uint64(1), cursor)
	require.NoError(t, verifier.Finish())

	view := NewValueView(&table, ref)
	assert.Equal(t, ValueMap, view.Kind())
	assert.Equal(t, 9, view.MapLen())

	boolView, ok := view.FindMapKey("bool")
	require.True(t, ok)
	boolean, ok := boolView.AsBool()
	require.True(t, ok)
	assert.True(t, boolean)

	floatView, ok := view.FindMapKey("float")
	require.True(t, ok)
	float, ok := floatView.AsFloat()
	require.True(t, ok)
	assert.Zero(t, math.Float64bits(float), "negative zero is written as positive zero")

	listView, ok := view.FindMapKey("list")
	require.True(t, ok)
	require.Equal(t, 4, listView.ListLen())
	assert.Equal(t, ValueNull, listView.ListAt(0).Kind())
	number, ok := listView.ListAt(1).AsInt()
	require.True(t, ok)
	assert.Equal(t, int64(1), number)

	decoded, err := view.DecodeWithLimits(nil)
	require.NoError(t, err)
	decodedMap, ok := decoded.AsMap()
	require.True(t, ok)
	assert.Len(t, decodedMap, 9)
	decodedBytes, ok := decodedMap["bytes"].AsBytes()
	require.True(t, ok)
	assert.Equal(t, []byte{0xDE, 0xAD, 0xBE, 0xEF}, decodedBytes)
	assert.Equal(t, decoded, view.Decode())

	keyBytes := []byte("nested")
	allocs := testing.AllocsPerRun(100, func() {
		found, exists := view.FindMapKey("nested")
		if !exists {
			t.Fatal("missing nested")
		}
		foundByBytes, existsByBytes := view.FindMapKeyBytes(keyBytes)
		if !existsByBytes || found.Kind() != foundByBytes.Kind() {
			t.Fatal("lookup by string and by bytes disagree")
		}
		inner, innerOK := found.FindMapKey("a")
		if !innerOK {
			t.Fatal("missing a")
		}
		unsigned, unsignedOK := inner.AsUint()
		if !unsignedOK || unsigned != 7 {
			t.Fatal("unexpected uint")
		}
		if err := verifyValueTable(&table, ref, nil); err != nil {
			t.Fatal(err)
		}
	})
	assert.Zero(t, allocs)
}

func TestValueViewBorrowedAccessors(t *testing.T) {
	t.Parallel()

	table, ref := encodeTestValue(t, sampleTestValue(), nil)
	view := NewValueView(&table, ref)

	assert.Equal(t, "", view.MapKeyAt(0))
	assert.Equal(t, "bool", view.MapKeyAt(1))
	assert.Equal(t, []byte("bool"), view.MapKeyBytesAt(1))
	assert.Equal(t, ValueNull, view.MapValueAt(0).Kind())
	assert.Equal(t, ValueBool, view.MapValueAt(1).Kind())
	key, entryValue := view.MapEntryBytesAt(0)
	assert.Empty(t, key)
	assert.Equal(t, ValueNull, entryValue.Kind())

	assert.Nil(t, view.MapKeyBytesAt(99))
	assert.Empty(t, view.MapKeyAt(-1))
	assert.Equal(t, ValueNull, view.MapValueAt(99).Kind())
	key, entryValue = view.MapEntryBytesAt(99)
	assert.Nil(t, key)
	assert.Equal(t, ValueNull, entryValue.Kind())

	textView, ok := view.FindMapKey("str")
	require.True(t, ok)
	textBytes, ok := textView.AsStringBytes()
	require.True(t, ok)
	assert.Equal(t, []byte("hello"), textBytes)
	text, ok := textView.AsString()
	require.True(t, ok)
	assert.Equal(t, "hello", text)
	_, ok = textView.AsBytes()
	assert.False(t, ok)

	bytesView, ok := view.FindMapKey("bytes")
	require.True(t, ok)
	raw, ok := bytesView.AsBytes()
	require.True(t, ok)
	assert.Equal(t, []byte{0xDE, 0xAD, 0xBE, 0xEF}, raw)
	_, ok = bytesView.AsString()
	assert.False(t, ok)

	_, ok = view.FindMapKey("missing")
	assert.False(t, ok)
	_, ok = view.FindMapKeyBytes([]byte("missing"))
	assert.False(t, ok)
	nullView, ok := view.FindMapKey("")
	assert.True(t, ok)
	assert.Equal(t, ValueNull, nullView.Kind())
	nullView, ok = view.FindMapKeyBytes(nil)
	assert.True(t, ok)
	assert.Equal(t, ValueNull, nullView.Kind())
}

func TestValueViewIterators(t *testing.T) {
	t.Parallel()

	table, ref := encodeTestValue(t, sampleTestValue(), nil)
	view := NewValueView(&table, ref)

	var keys []string
	for key, entryValue := range view.Map() {
		keys = append(keys, string(key))
		assert.Equal(t, view.MapLen() > 0, entryValue.table != nil || entryValue.ref == 0)
	}
	assert.Equal(t, []string{"", "bool", "bytes", "float", "int", "list", "nested", "str", "uint"}, keys)

	listView, ok := view.FindMapKey("list")
	require.True(t, ok)
	var kinds []ValueKind
	for item := range listView.List() {
		kinds = append(kinds, item.Kind())
	}
	assert.Equal(t, []ValueKind{ValueNull, ValueInt, ValueString, ValueMap}, kinds)

	visited := 0
	for range listView.List() {
		visited++
		break
	}
	assert.Equal(t, 1, visited)
	visited = 0
	for range view.Map() {
		visited++
		break
	}
	assert.Equal(t, 1, visited)

	for range view.List() {
		t.Fatal("a map yields no list elements")
	}
	for range listView.Map() {
		t.Fatal("a list yields no map entries")
	}
}

func TestValueViewIgnoresOutOfRangeContainers(t *testing.T) {
	t.Parallel()

	table := rawValueTable([][]byte{
		rawValueNode(ValueList, 0, 5),
		rawValueNode(ValueMap, 0, 3),
	}, make([]byte, ValueMapEntryStride))
	list := NewValueView(table, 1)
	assert.Equal(t, ValueList, list.Kind())
	assert.Zero(t, list.ListLen())
	assert.Equal(t, ValueNull, list.ListAt(0).Kind())
	for range list.List() {
		t.Fatal("an out-of-range list yields nothing")
	}

	mapView := NewValueView(table, 2)
	assert.Zero(t, mapView.MapLen())
	_, ok := mapView.FindMapKey("a")
	assert.False(t, ok)

	assert.Equal(t, ValueNull, NewValueView(table, 3).Kind())
	assert.Equal(t, ValueNull, NewValueView(nil, 1).Kind())
	assert.Equal(t, ValueNull, NewValueView(table, 0).Kind())
}

func TestValueVerifierRejectsInvalidSections(t *testing.T) {
	t.Parallel()

	t.Run("depth limit on collect and verify", func(t *testing.T) {
		t.Parallel()
		deep := nestedTestList(3)
		tight := VerifyLimits{MaxDepth: 2}
		var stringsTable StringTable
		var counts ValueCounts
		require.ErrorIs(t, CollectValue(deep, &stringsTable, &counts, &tight), ErrLimitExceeded)

		table, ref := encodeTestValue(t, deep, nil)
		require.ErrorIs(t, verifyValueTable(&table, ref, &tight), ErrLimitExceeded)
	})

	t.Run("self cycle", func(t *testing.T) {
		t.Parallel()
		table := rawValueTable([][]byte{rawValueNode(ValueList, 0, 1)}, nil)
		var verifier ValueVerifier
		require.NoError(t, verifier.Init(table, nil, nil))
		_, err := verifier.VerifyRef(1, 0)
		require.ErrorIs(t, err, ErrCycleOrDAGBomb)
		require.ErrorIs(t, verifier.Finish(), ErrCycleOrDAGBomb)
	})

	t.Run("unsorted map keys", func(t *testing.T) {
		t.Parallel()
		table, _ := encodeTestValue(t, MapValue(map[string]Value{"a": IntValue(1), "b": IntValue(2)}), nil)
		first := [ValueMapEntryStride]byte(table.MapEntries[0:ValueMapEntryStride])
		copy(table.MapEntries[0:ValueMapEntryStride], table.MapEntries[ValueMapEntryStride:2*ValueMapEntryStride])
		copy(table.MapEntries[ValueMapEntryStride:2*ValueMapEntryStride], first[:])
		var verifier ValueVerifier
		require.ErrorIs(t, verifier.Init(&table, nil, nil), ErrUnsorted)
	})

	t.Run("maps sharing one entry range", func(t *testing.T) {
		t.Parallel()
		table := rawValueTable([][]byte{
			rawValueNode(ValueList, 1, 2),
			rawValueNode(ValueMap, 0, 1),
			rawValueNode(ValueMap, 0, 1),
		}, make([]byte, ValueMapEntryStride))
		var verifier ValueVerifier
		require.ErrorIs(t, verifier.Init(table, nil, nil), ErrCycleOrDAGBomb)
	})

	t.Run("unused map entry", func(t *testing.T) {
		t.Parallel()
		table := rawValueTable([][]byte{rawValueNode(ValueMap, 0, 1)}, make([]byte, 2*ValueMapEntryStride))
		require.NoError(t, verifyValueTable(table, 1, nil))
		strict := VerifyLimits{Mode: VerifyStrictCanonical}
		require.ErrorIs(t, verifyValueTable(table, 1, &strict), ErrNonCanonical)
	})

	t.Run("map entries without nodes", func(t *testing.T) {
		t.Parallel()
		table := rawValueTable(nil, make([]byte, ValueMapEntryStride))
		strict := VerifyLimits{Mode: VerifyStrictCanonical}
		require.ErrorIs(t, verifyValueTable(table, 0, &strict), ErrNonCanonical)
		require.NoError(t, verifyValueTable(table, 0, nil))
	})

	t.Run("bad node payloads", func(t *testing.T) {
		t.Parallel()
		boolNode := rawValueNode(ValueBool, 2, 0)
		paddedBool := rawValueNode(ValueBool, 0x100, 0)
		paddedHead := rawValueNode(ValueInt, 0, 0)
		paddedHead[1] = 1
		nullNode := rawValueNode(ValueNull, 1, 0)
		paddedString := rawValueNode(ValueString, 0, 1)
		farString := rawValueNode(ValueString, 1, 0)
		badFloat := rawValueNode(ValueFloat, 0, 0x80000000)
		testCases := []struct {
			want error
			name string
			node []byte
		}{
			{name: "bool above one", node: boolNode, want: ErrInvalidValue},
			{name: "bool padding", node: paddedBool, want: ErrNonCanonical},
			{name: "head padding", node: paddedHead, want: ErrNonCanonical},
			{name: "null payload", node: nullNode, want: ErrNonCanonical},
			{name: "string padding", node: paddedString, want: ErrNonCanonical},
			{name: "string out of range", node: farString, want: ErrBoundsViolation},
			{name: "negative zero float", node: badFloat, want: ErrInvalidValue},
			{name: "unknown kind", node: rawValueNode(ValueKind(42), 0, 0), want: ErrInvalidValue},
			{name: "list too long", node: rawValueNode(ValueList, 0, 3), want: ErrBoundsViolation},
			{name: "empty list with start", node: rawValueNode(ValueList, 1, 0), want: ErrBoundsViolation},
			{name: "map too long", node: rawValueNode(ValueMap, 0, 3), want: ErrBoundsViolation},
			{name: "empty map with start", node: rawValueNode(ValueMap, 1, 0), want: ErrBoundsViolation},
		}
		for _, testCase := range testCases {
			t.Run(testCase.name, func(t *testing.T) {
				t.Parallel()
				var verifier ValueVerifier
				require.ErrorIs(t, verifier.Init(rawValueTable([][]byte{testCase.node}, nil), nil, nil), testCase.want)
			})
		}
	})

	t.Run("slice length limit", func(t *testing.T) {
		t.Parallel()
		table := rawValueTable([][]byte{rawValueNode(ValueList, 1, 2), rawValueNode(ValueNull, 0, 0), rawValueNode(ValueNull, 0, 0)}, nil)
		tight := VerifyLimits{MaxSliceLength: 1}
		var verifier ValueVerifier
		require.ErrorIs(t, verifier.Init(table, &tight, nil), ErrLimitExceeded)
	})

	t.Run("blob order", func(t *testing.T) {
		t.Parallel()
		table := rawValueTable([][]byte{
			rawValueNode(ValueList, 1, 2),
			rawValueNode(ValueBytes, 2, 0),
			rawValueNode(ValueBytes, 1, 0),
		}, nil)
		table.BlobCount = 2
		require.ErrorIs(t, verifyValueTable(table, 1, nil), ErrNonCanonical)
	})

	t.Run("reference outside the table", func(t *testing.T) {
		t.Parallel()
		table := rawValueTable([][]byte{rawValueNode(ValueNull, 0, 0)}, nil)
		var verifier ValueVerifier
		require.NoError(t, verifier.Init(table, nil, nil))
		_, err := verifier.VerifyRef(2, 0)
		require.ErrorIs(t, err, ErrBoundsViolation)
	})

	t.Run("wrong section length", func(t *testing.T) {
		t.Parallel()
		table := rawValueTable([][]byte{rawValueNode(ValueNull, 0, 0)}, nil)
		table.NodeCount = 2
		var verifier ValueVerifier
		require.ErrorIs(t, verifier.Init(table, nil, nil), ErrBoundsViolation)
	})
}

func TestValueVerifierUsesHeapForLargeTables(t *testing.T) {
	t.Parallel()

	items := make([]Value, 3000)
	entries := make(map[string]Value, 3000)
	for index := range items {
		items[index] = ListValue(IntValue(int64(index)))
		entries[fmt.Sprintf("key_%05d", index)] = NullValue()
	}
	value := ListValue(ListValue(items...), MapValue(entries))
	table, ref := encodeTestValue(t, value, nil)

	var verifier ValueVerifier
	for range 2 {
		require.NoError(t, verifier.Init(&table, nil, nil))
		_, err := verifier.VerifyRef(ref, 0)
		require.NoError(t, err)
		require.NoError(t, verifier.Finish())
	}
	decoded, err := NewValueView(&table, ref).DecodeWithLimits(nil)
	require.NoError(t, err)
	assert.Equal(t, value, decoded)
}

func TestValueWriterReplacesInvalidUTF8(t *testing.T) {
	t.Parallel()

	value := ListValue(StringValue("a\xffb"), StringValue("ok"))
	table, ref := encodeTestValueWithPolicy(t, value, nil, UTF8Replace)
	require.NoError(t, verifyValueTable(&table, ref, nil))
	text, ok := NewValueView(&table, ref).ListAt(0).AsString()
	require.True(t, ok)
	assert.Equal(t, "a�b", text)
}

func TestValueWriterRejectsUncollectedStrings(t *testing.T) {
	t.Parallel()

	var stringsTable StringTable
	stringsTable.Finalise()
	writer := ValueWriter{
		Strings:    &stringsTable,
		Nodes:      make([]byte, 2*ValueNodeStride),
		MapEntries: make([]byte, ValueMapEntryStride),
	}
	_, err := writer.Write(StringValue("missing"), nil)
	require.ErrorIs(t, err, ErrInvalidValue)

	writer.Reset()
	writer.Strings = &stringsTable
	writer.Nodes = make([]byte, 2*ValueNodeStride)
	writer.MapEntries = make([]byte, ValueMapEntryStride)
	_, err = writer.Write(MapValue(map[string]Value{"missing": NullValue()}), nil)
	require.ErrorIs(t, err, ErrInvalidValue)
}

func TestValueWriterRejectsShortSections(t *testing.T) {
	t.Parallel()

	var stringsTable StringTable
	stringsTable.Finalise()
	writer := ValueWriter{Strings: &stringsTable, Nodes: make([]byte, ValueNodeStride)}
	_, err := writer.Write(ListValue(IntValue(1), IntValue(2)), nil)
	require.ErrorIs(t, err, ErrBoundsViolation)

	writer = ValueWriter{Strings: &stringsTable, Nodes: make([]byte, ValueNodeStride)}
	_, err = writer.Write(MapValue(map[string]Value{"": IntValue(1)}), nil)
	require.ErrorIs(t, err, ErrBoundsViolation)

	writer = ValueWriter{Strings: &stringsTable}
	_, err = writer.Write(IntValue(1), nil)
	require.ErrorIs(t, err, ErrBoundsViolation)

	writer = ValueWriter{Strings: &stringsTable, Nodes: make([]byte, ValueNodeStride)}
	_, err = writer.Write(BytesValue([]byte{1}), nil)
	require.ErrorIs(t, err, ErrBoundsViolation)

	writer = ValueWriter{Strings: &stringsTable, Nodes: make([]byte, ValueNodeStride)}
	_, err = writer.Write(Value{kind: ValueKind(42)}, nil)
	require.ErrorIs(t, err, ErrInvalidValue)
}

func TestValueWriterResetKeepsScratch(t *testing.T) {
	t.Parallel()

	table, _ := encodeTestValue(t, sampleTestValue(), nil)
	writer := ValueWriter{
		Nodes:      table.Nodes,
		MapEntries: table.MapEntries,
		mapOrder:   make([]uint64, 3, 8),
		mapValues:  []Value{IntValue(1)},
		NextNode:   4,
	}
	writer.Reset()
	assert.Nil(t, writer.Nodes)
	assert.Nil(t, writer.MapEntries)
	assert.Empty(t, writer.mapOrder)
	assert.Equal(t, 8, cap(writer.mapOrder))
	assert.Empty(t, writer.mapValues)
	assert.Zero(t, writer.NextNode)
}

func TestValueWriterFindsStringsInLargeTables(t *testing.T) {
	t.Parallel()

	items := make([]Value, 0, 5000)
	entries := make(map[string]Value, 5000)
	for index := range 5000 {
		text := fmt.Sprintf("s%05d", 4999-index)
		items = append(items, StringValue(text))
		entries[text] = IntValue(int64(index))
	}
	value := ListValue(ListValue(items...), MapValue(entries))
	table, ref := encodeTestValue(t, value, nil)
	require.NoError(t, verifyValueTable(&table, ref, nil))

	view := NewValueView(&table, ref)
	text, ok := view.ListAt(0).ListAt(10).AsString()
	require.True(t, ok)
	assert.Equal(t, "s04989", text)
	found, ok := view.ListAt(1).FindMapKey("s01234")
	require.True(t, ok)
	number, ok := found.AsInt()
	require.True(t, ok)
	assert.Equal(t, int64(3765), number)
}

func TestCollectValueLimits(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		value  Value
		limits VerifyLimits
		name   string
	}{
		{name: "string bytes", value: StringValue("abc"), limits: VerifyLimits{MaxStringBytes: 2}},
		{name: "key bytes", value: MapValue(map[string]Value{"abc": NullValue()}), limits: VerifyLimits{MaxStringBytes: 2}},
		{name: "blob bytes", value: BytesValue([]byte{1, 2, 3}), limits: VerifyLimits{MaxBlobBytes: 2}},
		{name: "list length", value: ListValue(NullValue(), NullValue()), limits: VerifyLimits{MaxSliceLength: 1}},
		{name: "map length", value: MapValue(map[string]Value{"a": NullValue(), "b": NullValue()}), limits: VerifyLimits{MaxSliceLength: 1}},
		{name: "list records", value: ListValue(NullValue(), NullValue()), limits: VerifyLimits{MaxRecordsTotal: 2}},
		{name: "map records", value: MapValue(map[string]Value{"a": NullValue(), "b": NullValue()}), limits: VerifyLimits{MaxRecordsTotal: 2}},
		{name: "nested map value", value: MapValue(map[string]Value{"a": nestedTestList(3)}), limits: VerifyLimits{MaxDepth: 3}},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			var stringsTable StringTable
			var counts ValueCounts
			require.ErrorIs(t, CollectValue(testCase.value, &stringsTable, &counts, &testCase.limits), ErrLimitExceeded)
		})
	}

	var stringsTable StringTable
	var counts ValueCounts
	require.ErrorIs(t, CollectValue(Value{kind: ValueKind(42)}, &stringsTable, &counts, nil), ErrInvalidValue)
	var nullCounts ValueCounts
	require.NoError(t, CollectValue(NullValue(), &stringsTable, &nullCounts, nil))
	assert.Zero(t, nullCounts.Nodes)
}

func TestValueViewDecodeFollowsTableDepth(t *testing.T) {
	t.Parallel()

	const levels = 300
	deepLimits := VerifyLimits{MaxDepth: 1000}
	value := nestedTestList(levels)
	table, ref := encodeTestValue(t, value, &deepLimits)
	require.NoError(t, verifyValueTable(&table, ref, &deepLimits))
	view := NewValueView(&table, ref)

	decoded, err := view.DecodeWithLimits(&deepLimits)
	require.NoError(t, err)
	assert.Equal(t, value, decoded)

	_, err = view.DecodeWithLimits(nil)
	require.ErrorIs(t, err, ErrLimitExceeded, "the default depth of 256 is too small")

	table.MaxDepth = deepLimits.MaxDepth
	assert.Equal(t, value, view.Decode())
}

func TestValueViewDecodeWithLimitsBoundsBytes(t *testing.T) {
	t.Parallel()

	shared := StringValue("0123456789")
	value := ListValue(shared, shared, shared, MapValue(map[string]Value{"key": BytesValue([]byte{1, 2})}))
	table, ref := encodeTestValue(t, value, nil)
	view := NewValueView(&table, ref)

	_, err := view.DecodeWithLimits(&VerifyLimits{MaxBytes: 25})
	require.ErrorIs(t, err, ErrLimitExceeded)
	_, err = view.DecodeWithLimits(&VerifyLimits{MaxBytes: 32})
	require.ErrorIs(t, err, ErrLimitExceeded, "the key and blob also count")
	decoded, err := view.DecodeWithLimits(&VerifyLimits{MaxBytes: 35})
	require.NoError(t, err)
	assert.Equal(t, value, decoded)
}

func TestValueViewDecodeReportsBrokenTables(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		want  error
		table *ValueTable
		name  string
	}{
		{
			name:  "list outside the table",
			table: rawValueTable([][]byte{rawValueNode(ValueList, 0, 4)}, nil),
			want:  ErrBoundsViolation,
		},
		{
			name:  "map outside the table",
			table: rawValueTable([][]byte{rawValueNode(ValueMap, 0, 4)}, nil),
			want:  ErrBoundsViolation,
		},
		{
			name:  "string reference outside the slab",
			table: rawValueTable([][]byte{rawValueNode(ValueString, 3, 0)}, nil),
			want:  ErrBoundsViolation,
		},
		{
			name:  "blob reference outside the slab",
			table: rawValueTable([][]byte{rawValueNode(ValueBytes, 3, 0)}, nil),
			want:  ErrBoundsViolation,
		},
		{
			name:  "map key outside the slab",
			table: rawValueTable([][]byte{rawValueNode(ValueMap, 0, 1)}, []byte{9, 0, 0, 0, 0, 0, 0, 0}),
			want:  ErrBoundsViolation,
		},
		{
			name:  "map value outside the table",
			table: rawValueTable([][]byte{rawValueNode(ValueMap, 0, 1)}, []byte{0, 0, 0, 0, 9, 0, 0, 0}),
			want:  ErrBoundsViolation,
		},
		{
			name:  "unknown kind",
			table: rawValueTable([][]byte{rawValueNode(ValueKind(42), 0, 0)}, nil),
			want:  ErrInvalidValue,
		},
		{
			name: "shared child range",
			table: rawValueTable([][]byte{
				rawValueNode(ValueList, 0, 2),
				rawValueNode(ValueList, 0, 2),
			}, nil),
			want: ErrCycleOrDAGBomb,
		},
		{
			name: "shared map entries",
			table: rawValueTable([][]byte{
				rawValueNode(ValueList, 1, 2),
				rawValueNode(ValueMap, 0, 1),
				rawValueNode(ValueMap, 0, 1),
			}, make([]byte, ValueMapEntryStride)),
			want: ErrCycleOrDAGBomb,
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			view := NewValueView(testCase.table, 1)
			decoded, err := view.DecodeWithLimits(nil)
			require.ErrorIs(t, err, testCase.want)
			assert.Equal(t, ValueNull, decoded.Kind())
			assert.NotPanics(t, func() { _ = view.Decode() })
		})
	}

	_, err := NewValueView(rawValueTable(nil, nil), 0).DecodeWithLimits(nil)
	require.NoError(t, err)
	decoded, err := ValueView{table: rawValueTable(nil, nil), ref: 1}.DecodeWithLimits(nil)
	require.ErrorIs(t, err, ErrBoundsViolation)
	assert.Equal(t, ValueNull, decoded.Kind())
	assert.Equal(t, ValueNull, NewValueView(nil, 1).Decode().Kind())
	decoded, err = NewValueView(nil, 1).DecodeWithLimits(nil)
	require.NoError(t, err)
	assert.Equal(t, ValueNull, decoded.Kind())
}

func FuzzVerifyValueSectionsNoPanic(f *testing.F) {
	f.Add(rawValueNode(ValueInt, 1, 0), []byte{})
	f.Add(append(rawValueNode(ValueList, 1, 1), rawValueNode(ValueMap, 0, 1)...), make([]byte, ValueMapEntryStride))
	f.Add(append(rawValueNode(ValueList, 0, 2), rawValueNode(ValueList, 0, 2)...), []byte{})
	f.Fuzz(func(t *testing.T, nodes, mapEntries []byte) {
		nodeCount := uint32(len(nodes) / int(ValueNodeStride))
		mapCount := uint32(len(mapEntries) / int(ValueMapEntryStride))
		table := ValueTable{
			Nodes:         nodes[:uint64(nodeCount)*uint64(ValueNodeStride)],
			MapEntries:    mapEntries[:uint64(mapCount)*uint64(ValueMapEntryStride)],
			NodeCount:     nodeCount,
			MapEntryCount: mapCount,
		}
		view := NewValueView(&table, 1)
		_ = view.Decode()
		if verifyValueTable(&table, 1, nil) != nil {
			return
		}
		decoded, err := view.DecodeWithLimits(nil)
		require.NoError(t, err, "a verified table always decodes")

		var stringsTable StringTable
		var counts ValueCounts
		require.NoError(t, CollectValue(decoded, &stringsTable, &counts, nil))
		require.LessOrEqual(t, counts.Nodes, uint64(nodeCount), "decoding never adds nodes")
		require.LessOrEqual(t, counts.MapEntries, uint64(mapCount), "decoding never adds map entries")
	})
}

func TestValueTimeRoundTripKeepsOffset(t *testing.T) {
	t.Parallel()

	tests := []struct {
		when time.Time
		name string
	}{
		{name: "positive offset", when: time.Date(2026, 1, 2, 3, 4, 5, 6, time.FixedZone("CET", 3600))},
		{name: "negative offset with seconds", when: time.Date(1900, 5, 6, 7, 8, 9, 0, time.FixedZone("", -17762))},
		{name: "utc", when: time.Date(2262, 4, 11, 23, 47, 16, 854775807, time.UTC)},
		{name: "earliest", when: time.Unix(0, math.MinInt64)},
		{name: "largest offset", when: time.Unix(0, 0).In(time.FixedZone("", MaxValueTimeOffset))},
		{name: "smallest offset", when: time.Unix(0, 0).In(time.FixedZone("", -MaxValueTimeOffset))},
	}
	for _, testCase := range tests {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()

			value := TimeValue(testCase.when)
			assert.Equal(t, ValueTime, value.Kind())
			owned, ok := value.AsTime()
			require.True(t, ok)
			assert.True(t, owned.Equal(testCase.when))
			_, wantOffset := testCase.when.Zone()
			_, gotOffset := owned.Zone()
			assert.Equal(t, wantOffset, gotOffset)

			table, ref := encodeTestValue(t, ListValue(value), nil)
			require.NoError(t, verifyValueTable(&table, ref, nil))
			view := NewValueView(&table, ref).ListAt(0)
			assert.Equal(t, ValueTime, view.Kind())
			nanos, offset, ok := view.AsTimeParts()
			require.True(t, ok)
			assert.Equal(t, testCase.when.UnixNano(), nanos)
			assert.Equal(t, int32(wantOffset), offset)
			read, ok := view.AsTime()
			require.True(t, ok)
			assert.True(t, read.Equal(testCase.when))
			decoded, ok := view.Decode().AsTime()
			require.True(t, ok)
			assert.True(t, decoded.Equal(testCase.when))
			_, decodedOffset := decoded.Zone()
			assert.Equal(t, wantOffset, decodedOffset)
		})
	}
}

func TestValueTimeZeroOffsetReadsAsUTC(t *testing.T) {
	t.Parallel()

	read, ok := TimeValue(time.Unix(5, 0).In(time.FixedZone("GMT", 0))).AsTime()
	require.True(t, ok)
	assert.Equal(t, time.UTC, read.Location())
	_, _, ok = NewValueView(nil, 0).AsTimeParts()
	assert.False(t, ok)
	_, ok = IntValue(1).AsTime()
	assert.False(t, ok)
	_, ok = NewValueView(nil, 0).AsTime()
	assert.False(t, ok)
}

func TestValueTimeOutOfRangeIsRejected(t *testing.T) {
	t.Parallel()

	for name, when := range map[string]time.Time{
		"before 1678":      time.Date(1600, 1, 1, 0, 0, 0, 0, time.UTC),
		"after 2262":       time.Date(2300, 1, 1, 0, 0, 0, 0, time.UTC),
		"offset too large": time.Unix(0, 0).In(time.FixedZone("", MaxValueTimeOffset+1)),
	} {
		value := TimeValue(when)
		assert.Equal(t, ValueTime, value.Kind(), name)
		_, ok := value.AsTime()
		assert.False(t, ok, name)
		var stringsTable StringTable
		var counts ValueCounts
		require.ErrorIs(t, CollectValue(value, &stringsTable, &counts, nil), ErrInvalidValue, name)
		writer := ValueWriter{Nodes: make([]byte, ValueNodeStride)}
		_, err := writer.Write(value, nil)
		require.ErrorIs(t, err, ErrInvalidValue, name)
	}
}

func TestValueTimeNodeEncodingIsCanonical(t *testing.T) {
	t.Parallel()

	when := time.Date(2026, 1, 2, 3, 4, 5, 6, time.FixedZone("", -3600))
	table, ref := encodeTestValue(t, TimeValue(when), nil)
	require.Equal(t, uint32(1), ref)
	node := table.Nodes
	assert.Equal(t, byte(ValueTime), node[0])
	assert.Equal(t, []byte{0, 0, 0}, node[1:4])
	assert.Equal(t, uint32(0xffff_f1f0), binary.LittleEndian.Uint32(node[4:8]))
	assert.Equal(t, uint64(when.UnixNano()), binary.LittleEndian.Uint64(node[8:16]))

	tests := []struct {
		want   error
		mutate func([]byte)
		name   string
	}{
		{name: "padding", want: ErrNonCanonical, mutate: func(node []byte) { node[2] = 1 }},
		{name: "offset above range", want: ErrInvalidValue, mutate: func(node []byte) {
			binary.LittleEndian.PutUint32(node[4:8], MaxValueTimeOffset+1)
		}},
		{name: "offset below range", want: ErrInvalidValue, mutate: func(node []byte) {
			below := int32(-MaxValueTimeOffset - 1)
			binary.LittleEndian.PutUint32(node[4:8], uint32(below))
		}},
	}
	for _, testCase := range tests {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()

			broken, _ := encodeTestValue(t, TimeValue(when), nil)
			testCase.mutate(broken.Nodes)
			require.ErrorIs(t, verifyValueTable(&broken, 1, nil), testCase.want)
			if errors.Is(testCase.want, ErrInvalidValue) {
				view := NewValueView(&broken, 1)
				_, err := view.DecodeWithLimits(nil)
				require.ErrorIs(t, err, ErrInvalidValue)
				_, _, ok := view.AsTimeParts()
				assert.False(t, ok)
				_, ok = view.AsTime()
				assert.False(t, ok)
			}
		})
	}
}

func TestValueViewDecodesNullMapEntryAtMaxDepth(t *testing.T) {
	t.Parallel()
	limits := DefaultVerifyLimits(WithMaxDepth(1))
	value := MapValue(map[string]Value{"k": NullValue()})
	table, ref := encodeTestValue(t, value, &limits)
	view := NewValueView(&table, ref)
	require.True(t, view.Valid())
	decoded, err := view.DecodeWithLimits(&limits)
	require.NoError(t, err)
	require.Equal(t, value, decoded)
	require.False(t, NewValueView(&table, 999).Valid(), "a reference past the table must not be valid")
}
