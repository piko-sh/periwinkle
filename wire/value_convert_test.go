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
	"errors"
	"fmt"
	"math"
	"net/netip"
	"reflect"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type convertTextKey string

type convertNamedBytes []byte

type convertCyclicPointer *convertCyclicPointer

type convertPlainStruct struct {
	Name string
}

type convertFailingText struct{}

var (
	errConvertText = errors.New("text failed")
)

func (convertFailingText) MarshalText() ([]byte, error) {
	return nil, errConvertText
}

func convertRoundTrip(t *testing.T, input any, options ...ValueOption) any {
	t.Helper()
	value, err := ValueFromAny(input, options...)
	require.NoError(t, err)
	owned, err := value.ToAny(options...)
	require.NoError(t, err)
	table, ref := encodeTestValue(t, value, nil)
	require.NoError(t, verifyValueTable(&table, ref, nil))
	borrowed, err := NewValueView(&table, ref).ToAny(options...)
	require.NoError(t, err)
	assert.Equal(t, owned, borrowed)
	return borrowed
}

func TestValueConvertRoundTripKeepsEveryKind(t *testing.T) {
	t.Parallel()

	when := time.Date(2026, 1, 2, 3, 4, 5, 6, time.FixedZone("", 3600))
	value := map[string]any{
		"null":     nil,
		"bool":     true,
		"int":      int64(-7),
		"uint":     uint64(math.MaxUint64),
		"float":    2.5,
		"string":   "text",
		"bytes":    []byte{1, 2, 3},
		"empty":    []byte{},
		"time":     when,
		"utc":      when.UTC(),
		"list":     []any{int64(1), "two", nil},
		"map":      map[string]any{"nested": map[string]any{"deep": false}},
		"emptyMap": map[string]any{},
		"":         "empty key",
	}
	assert.Equal(t, any(value), convertRoundTrip(t, value))
}

func TestValueConvertRules(t *testing.T) {
	t.Parallel()

	address := netip.MustParseAddr("192.0.2.1")
	text := "pointed"
	when := time.Unix(9, 0).UTC()
	tests := []struct {
		input any
		want  any
		name  string
	}{
		{name: "int widens", input: 3, want: int64(3)},
		{name: "small ints widen", input: int8(-3), want: int64(-3)},
		{name: "small uint fits an int", input: uint32(9), want: int64(9)},
		{name: "large uint stays unsigned", input: uint64(math.MaxInt64) + 1, want: uint64(math.MaxInt64) + 1},
		{name: "float32 widens", input: float32(1.5), want: 1.5},
		{name: "duration is nanoseconds", input: time.Second, want: int64(time.Second)},
		{name: "named string keeps its text", input: convertTextKey("k"), want: "k"},
		{name: "string slice becomes a list", input: []string{"a", "b"}, want: []any{"a", "b"}},
		{name: "array becomes a list", input: [2]int{1, 2}, want: []any{int64(1), int64(2)}},
		{name: "string map becomes a map", input: map[string]string{"a": "b"}, want: map[string]any{"a": "b"}},
		{name: "named keys are strings", input: map[convertTextKey]int{"a": 1}, want: map[string]any{"a": int64(1)}},
		{name: "pointer is followed", input: &text, want: "pointed"},
		{name: "nil pointer is null", input: (*string)(nil), want: nil},
		{name: "nil map is null", input: map[string]any(nil), want: nil},
		{name: "nil slice is null", input: []any(nil), want: nil},
		{name: "nil bytes are null", input: []byte(nil), want: nil},
		{name: "nil string slice is null", input: []string(nil), want: nil},
		{name: "nil named map is null", input: map[string]string(nil), want: nil},
		{name: "text marshaler becomes its text", input: address, want: "192.0.2.1"},
		{name: "byte array becomes bytes", input: [2]byte{4, 5}, want: []byte{4, 5}},
		{name: "named byte slice becomes bytes", input: convertNamedBytes{6, 7, 8}, want: []byte{6, 7, 8}},
		{name: "pre-built Value passes through", input: MapValue(map[string]Value{"k": IntValue(7)}), want: map[string]any{"k": int64(7)}},
		{name: "pointer to Value passes through", input: new(StringValue("ok")), want: "ok"},
		{name: "double pointer to Value passes through", input: new(new(IntValue(9))), want: int64(9)},
		{name: "nil pointer to Value is null", input: (*Value)(nil), want: nil},
		{name: "list of maps", input: []map[string]any{{"a": true}}, want: []any{map[string]any{"a": true}}},
		{name: "interface holding a value", input: []any{any(int16(2))}, want: []any{int64(2)}},
		{name: "time pointer stays a time", input: &when, want: when},
		{name: "times in a slice", input: []time.Time{when}, want: []any{when}},
		{name: "durations in a slice", input: []time.Duration{time.Millisecond}, want: []any{int64(time.Millisecond)}},
	}
	for _, testCase := range tests {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()

			assert.Equal(t, testCase.want, convertRoundTrip(t, testCase.input))
		})
	}
}

func TestValueConvertRejectsUnsupportedTypes(t *testing.T) {
	t.Parallel()

	for name, input := range map[string]any{
		"plain struct":        convertPlainStruct{Name: "x"},
		"struct in a map":     map[string]any{"a": convertPlainStruct{}},
		"struct in a list":    []any{convertPlainStruct{}},
		"channel":             make(chan int),
		"function":            func() {},
		"complex":             complex(1, 2),
		"int keys":            map[int]string{1: "a"},
		"failing marshaler":   convertFailingText{},
		"time before 1678":    time.Date(1600, 1, 1, 0, 0, 0, 0, time.UTC),
		"offset too large":    time.Unix(0, 0).In(time.FixedZone("", MaxValueTimeOffset+1)),
		"struct in a slice":   []convertPlainStruct{{}},
		"struct in a str map": map[string]convertPlainStruct{"a": {}},
	} {
		_, err := ValueFromAny(input)
		require.ErrorIs(t, err, ErrValueUnsupported, name)
	}
	_, err := ValueFromAny(convertPlainStruct{})
	require.ErrorIs(t, err, ErrValueStruct)
	_, err = ValueFromAny(convertFailingText{})
	require.ErrorIs(t, err, errConvertText)
	_, err = ValueFromAny(map[string]any{"bad": []any{1, convertPlainStruct{}}})
	require.ErrorContains(t, err, `key "bad": index 1:`)
}

func TestValueConvertStructHandler(t *testing.T) {
	t.Parallel()

	handler := WithValueStructHandler(func(value reflect.Value) (any, error) {
		plain, ok := reflect.TypeAssert[convertPlainStruct](value)
		if !ok {
			return nil, fmt.Errorf("unexpected %s", value.Type())
		}
		if plain.Name == "loop" {
			return plain, nil
		}
		if plain.Name == "fail" {
			return nil, errConvertText
		}
		return map[string]any{"name": plain.Name, "child": []convertPlainStruct{}}, nil
	})
	got := convertRoundTrip(t, []any{convertPlainStruct{Name: "a"}, &convertPlainStruct{Name: "b"}}, handler)
	assert.Equal(t, []any{
		map[string]any{"name": "a", "child": []any{}},
		map[string]any{"name": "b", "child": []any{}},
	}, got)

	_, err := ValueFromAny(convertPlainStruct{Name: "loop"}, handler)
	require.ErrorIs(t, err, ErrValueStruct)
	_, err = ValueFromAny(convertPlainStruct{Name: "fail"}, handler)
	require.ErrorIs(t, err, errConvertText)
	require.ErrorIs(t, err, ErrValueUnsupported)
	_, err = ValueFromAny(struct{ X int }{}, handler)
	require.ErrorIs(t, err, ErrValueUnsupported)
}

func TestValueConvertOptions(t *testing.T) {
	t.Parallel()

	address := netip.MustParseAddr("192.0.2.1")
	_, err := ValueFromAny(address, WithValueTextMarshaler(false))
	require.ErrorIs(t, err, ErrValueStruct)

	got := convertRoundTrip(t, map[string]any{"list": []string(nil), "map": map[string]int(nil), "bytes": []byte(nil), "pointer": (*int)(nil)},
		WithValueNilAsNull(false))
	assert.Equal(t, map[string]any{"list": []any{}, "map": map[string]any{}, "bytes": []byte{}, "pointer": nil}, got)

	assert.Equal(t, uint64(9), convertRoundTrip(t, uint8(9), WithValueUintAsInt(false)))
	assert.Equal(t, "1.5s", convertRoundTrip(t, 1500*time.Millisecond, WithValueDurationAsInt(false)))
	assert.Equal(t, int64(5), convertRoundTrip(t, time.Duration(5), nil))
}

func TestValueConvertZeroCopy(t *testing.T) {
	t.Parallel()

	value, err := ValueFromAny(map[string]any{"s": "text", "b": []byte("data")})
	require.NoError(t, err)
	table, ref := encodeTestValue(t, value, nil)
	view := NewValueView(&table, ref)

	copied, err := view.ToAny()
	require.NoError(t, err)
	shared, err := view.ToAny(WithValueZeroCopy(true))
	require.NoError(t, err)
	assert.Equal(t, copied, shared)

	frameBytes, _ := view.FindMapKey("b")
	raw, _ := frameBytes.AsBytes()
	copiedMap, ok := copied.(map[string]any)
	require.True(t, ok)
	sharedMap, ok := shared.(map[string]any)
	require.True(t, ok)
	copiedBytes, ok := copiedMap["b"].([]byte)
	require.True(t, ok)
	sharedBytes, ok := sharedMap["b"].([]byte)
	require.True(t, ok)
	assert.NotSame(t, &raw[0], &copiedBytes[0])
	assert.Same(t, &raw[0], &sharedBytes[0])

	emptyCopied, err := BytesValue(nil).ToAny()
	require.NoError(t, err)
	assert.Equal(t, []byte{}, emptyCopied)
	emptyShared, err := BytesValue(nil).ToAny(WithValueZeroCopy(true))
	require.NoError(t, err)
	assert.Equal(t, []byte{}, emptyShared)

	named := convertNamedBytes{1, 2, 3}
	namedValue, err := ValueFromAny(named)
	require.NoError(t, err)
	named[0] = 9
	gotBytes, ok := namedValue.AsBytes()
	require.True(t, ok)
	assert.Equal(t, []byte{1, 2, 3}, gotBytes, "named byte slices are copied")
}

func TestValueConvertLimits(t *testing.T) {
	t.Parallel()

	deep := any("leaf")
	for range 10 {
		deep = []any{deep}
	}
	_, err := ValueFromAny(deep, WithValueMaxDepth(5))
	require.ErrorIs(t, err, ErrValueTooDeep)
	require.ErrorIs(t, err, ErrLimitExceeded)
	value, err := ValueFromAny(deep)
	require.NoError(t, err)
	_, err = value.ToAny(WithValueMaxDepth(5))
	require.ErrorIs(t, err, ErrValueTooDeep)
	table, ref := encodeTestValue(t, value, nil)
	_, err = NewValueView(&table, ref).ToAny(WithValueMaxDepth(5))
	require.ErrorIs(t, err, ErrValueTooDeep)

	deepMap := any("leaf")
	for range 10 {
		deepMap = map[string]any{"a": deepMap}
	}
	_, err = ValueFromAny(deepMap, WithValueMaxDepth(5))
	require.ErrorIs(t, err, ErrValueTooDeep)
	_, err = ValueFromAny(map[string]map[string]any{"a": {"b": map[string]any{"c": 1}}}, WithValueMaxDepth(1))
	require.ErrorIs(t, err, ErrValueTooDeep)
	_, err = ValueFromAny([][]int{{1}}, WithValueMaxDepth(1))
	require.ErrorIs(t, err, ErrValueTooDeep)
	_, err = ValueFromAny([]any{[]any{1}}, WithValueMaxDepth(1))
	require.ErrorIs(t, err, ErrValueTooDeep)

	_, err = ValueFromAny([]any{1, 2, 3}, WithValueMaxNodes(3))
	require.ErrorIs(t, err, ErrValueTooManyNodes)
	list, err := ValueFromAny([]any{1, 2, 3})
	require.NoError(t, err)
	_, err = list.ToAny(WithValueMaxNodes(3))
	require.ErrorIs(t, err, ErrValueTooManyNodes)
	listTable, listRef := encodeTestValue(t, list, nil)
	_, err = NewValueView(&listTable, listRef).ToAny(WithValueMaxNodes(3))
	require.ErrorIs(t, err, ErrValueTooManyNodes)
	_, err = list.ToAny(WithValueMaxNodes(4))
	require.NoError(t, err)

	_, err = ValueFromAny(1, WithValueMaxDepth(0), WithValueMaxNodes(-1), nil)
	require.NoError(t, err, "out-of-range options keep the defaults")
	resolved := resolveValueOptions([]ValueOption{WithValueMaxDepth(math.MaxInt), WithValueMaxNodes(math.MaxInt)})
	assert.Equal(t, MaxValueMaxDepth, resolved.maxDepth)
	assert.Equal(t, MaxValueMaxNodes, resolved.maxNodes)

	var cyclic convertCyclicPointer
	cyclic = &cyclic
	_, err = ValueFromAny(cyclic)
	require.ErrorIs(t, err, ErrValueTooDeep)

	huge := make([]any, 100_000)
	_, err = ValueFromAny(huge, WithValueMaxNodes(5))
	require.ErrorIs(t, err, ErrValueTooManyNodes)

	ownedList := ListValue(make([]Value, 100)...)
	_, err = ValueFromAny(ownedList, WithValueMaxNodes(5))
	require.ErrorIs(t, err, ErrValueTooManyNodes)
	_, err = ValueFromAny(ListValue(ListValue(IntValue(1))), WithValueMaxDepth(1))
	require.ErrorIs(t, err, ErrValueTooDeep)
	_, err = ValueFromAny(TimeValue(time.Date(1500, 1, 1, 0, 0, 0, 0, time.UTC)))
	require.ErrorIs(t, err, ErrValueUnsupported)
	_, err = ValueFromAny(Value{kind: ValueKind(42)})
	require.ErrorIs(t, err, ErrInvalidValue)
}

func TestValueToAnyRejectsInvalidValues(t *testing.T) {
	t.Parallel()

	_, err := TimeValue(time.Date(1500, 1, 1, 0, 0, 0, 0, time.UTC)).ToAny()
	require.ErrorIs(t, err, ErrInvalidValue)
	_, err = Value{kind: ValueKind(42)}.ToAny()
	require.ErrorIs(t, err, ErrInvalidValue)
	got, err := NewValueView(nil, 0).ToAny()
	require.NoError(t, err)
	assert.Nil(t, got)

	badKindTable := rawValueTable([][]byte{rawValueNode(ValueKind(99), 0, 0)}, nil)
	_, err = NewValueView(badKindTable, 1).ToAny()
	require.ErrorIs(t, err, ErrInvalidValue)
	_, err = ValueView{table: rawValueTable(nil, nil), ref: 1}.ToAny()
	require.ErrorIs(t, err, ErrBoundsViolation)

	boolTwoTable := rawValueTable([][]byte{rawValueNode(ValueBool, 2, 0)}, nil)
	gotBool, err := NewValueView(boolTwoTable, 1).ToAny()
	require.NoError(t, err)
	assert.Equal(t, true, gotBool)

	for name, table := range map[string]*ValueTable{
		"string ref out of bounds": rawValueTable([][]byte{rawValueNode(ValueString, 3, 0)}, nil),
		"blob ref out of bounds":   rawValueTable([][]byte{rawValueNode(ValueBytes, 3, 0)}, nil),
		"list range out of bounds": rawValueTable([][]byte{rawValueNode(ValueList, 0, 4)}, nil),
		"map range out of bounds":  rawValueTable([][]byte{rawValueNode(ValueMap, 0, 4)}, nil),
		"map key out of bounds":    rawValueTable([][]byte{rawValueNode(ValueMap, 0, 1)}, []byte{9, 0, 0, 0, 0, 0, 0, 0}),
	} {
		_, err = NewValueView(table, 1).ToAny()
		require.ErrorIs(t, err, ErrBoundsViolation, name)
	}
}

func TestValueConvertEncodingIsDeterministic(t *testing.T) {
	t.Parallel()

	input := map[string]any{}
	for key := range strings.SplitSeq("q w e r t y u i o p a s d f g h j k l", " ") {
		input[key] = map[string]any{key: key}
	}
	value, err := ValueFromAny(input)
	require.NoError(t, err)
	first, _ := encodeTestValue(t, value, nil)
	for range 20 {
		again, _ := encodeTestValue(t, value, nil)
		require.Equal(t, first.Nodes, again.Nodes)
		require.Equal(t, first.MapEntries, again.MapEntries)
	}
}

func FuzzValueToAny(f *testing.F) {
	f.Add(append(rawValueNode(ValueList, 1, 1), rawValueNode(ValueTime, 0, 0)...), make([]byte, ValueMapEntryStride))
	f.Fuzz(func(t *testing.T, nodes, mapEntries []byte) {
		nodeCount := uint32(len(nodes) / int(ValueNodeStride))
		mapCount := uint32(len(mapEntries) / int(ValueMapEntryStride))
		table := &ValueTable{
			Nodes:         nodes[:uint64(nodeCount)*uint64(ValueNodeStride)],
			MapEntries:    mapEntries[:uint64(mapCount)*uint64(ValueMapEntryStride)],
			NodeCount:     nodeCount,
			MapEntryCount: mapCount,
		}
		if verifyValueTable(table, min(nodeCount, 1), nil) != nil {
			return
		}
		got, err := NewValueView(table, min(nodeCount, 1)).ToAny()
		if err != nil {
			return
		}
		value, err := ValueFromAny(got, WithValueUintAsInt(false))
		require.NoError(t, err)
		again, err := value.ToAny()
		require.NoError(t, err)
		require.Equal(t, got, again)
	})
}
