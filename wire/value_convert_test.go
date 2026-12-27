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

//rocq:generator []ValueOption generateConversionOptions inputs=all
//rocq:generator map[string]Value generateConversionMap inputs=all
//rocq:generator time.Time generateConversionTime inputs=all
//rocq:generator []any generateConversionItems inputs=all
//rocq:generator map[string]any generateConversionEntries inputs=all
//rocq:generator reflect.Value generateConversionReflection inputs=all
package wire

import (
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"math"
	"net/netip"
	"reflect"
	"strings"
	"testing"
	"time"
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
	assert.Equal(t, min(uint64(math.MaxInt), uint64(MaxValueMaxNodes)), uint64(resolved.maxNodes))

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

//rocq:generator *valueConverter generateValueConverter inputs=all
func generateValueConverter(limit, used uint8, asNull, asInt, shared bool) *valueConverter {
	options := defaultValueOptions()
	options.maxDepth = 1 + int(limit%4)
	options.maxNodes = 1 + int(limit%5)
	options.nilAsNull, options.uintAsInt, options.zeroCopy = asNull, asInt, shared
	if limit&8 != 0 {
		options.structHandler = func(reflect.Value) (any, error) { return "handled", nil }
	}
	if limit == 255 {
		options.maxNodes = int(min(uint64(math.MaxInt), uint64(MaxValueMaxNodes)))
	}
	return &valueConverter{options: options, nodes: options.maxNodes - min(options.maxNodes, int(used%5))}
}

func generateConversionOptions(flags uint8) []ValueOption {
	if flags == 0 {
		return nil
	}
	return []ValueOption{WithValueMaxDepth(1 + int(flags%3)), nil, WithValueMaxNodes(1 + int(flags%7)), WithValueNilAsNull(flags&1 != 0),
		WithValueDurationAsInt(flags&2 != 0), WithValueUintAsInt(flags&4 != 0), WithValueZeroCopy(flags&8 != 0), WithValueTextMarshaler(flags&16 != 0)}
}

//rocq:generator Value generateConversionValue inputs=all
func generateConversionValue(shape uint8) Value {
	switch shape % 13 {
	case 0:
		return NullValue()
	case 1:
		return BoolValue(shape != 1)
	case 2:
		return IntValue(-int64(shape))
	case 3:
		return UintValue(math.MaxUint64 - uint64(shape))
	case 4:
		return FloatValue(math.Float64frombits(uint64(shape)))
	case 5:
		return StringValue("π")
	case 6:
		return BytesValue([]byte{shape})
	case 7:
		return ListValue(IntValue(1), NullValue())
	case 8:
		return MapValue(map[string]Value{"k": ListValue(BytesValue([]byte{shape}))})
	case 9:
		return TimeValue(time.Unix(0, int64(shape)).UTC())
	case 10:
		return TimeValue(time.Time{})
	case 11:
		return ListValue(ListValue(ListValue(NullValue())))
	default:
		return Value{kind: ValueKind(255)}
	}
}

func generateConversionList(shape uint8) []Value {
	if shape == 0 {
		return nil
	}
	return []Value{generateConversionValue(shape), IntValue(1)}
}

func generateConversionMap(shape uint8) map[string]Value {
	if shape == 0 {
		return nil
	}
	return map[string]Value{"entry": generateConversionValue(shape)}
}

func generateConversionTime(nanos int64, zone int32, invalid bool) time.Time {
	if invalid {
		return time.Time{}
	}
	return time.Unix(0, nanos).In(time.FixedZone("", int(zone)))
}

func generateConversionItems(shape uint8) []any {
	switch shape % 4 {
	case 0:
		return nil
	case 1:
		return []any{1, false, nil}
	case 2:
		return []any{[]int{1, 2}, "value"}
	default:
		return []any{1, make(chan int)}
	}
}

func generateConversionEntries(shape uint8) map[string]any {
	switch shape % 4 {
	case 0:
		return nil
	case 1:
		return map[string]any{"first": 1}
	case 2:
		return map[string]any{"nested": []int{1, 2}, "nil": nil}
	default:
		return map[string]any{"unsupported": make(chan int)}
	}
}

//rocq:ensures result.0 claim=P-VALUE-CONVERT
//rocq:ensures result.1 claim=P-VALUE-CONVERT
//rocq:ensures result.2 claim=P-VALUE-CONVERT
func probeConversionNumbers(bits uint64, coerce bool) (bool, bool, bool) {
	unsigned, err := ValueFromAny(bits, WithValueUintAsInt(coerce))
	if err != nil {
		return false, false, false
	}
	result, err := unsigned.ToAny()
	uintOK := err == nil && unsigned.Kind() == ValueUint && result == bits
	if coerce && bits <= math.MaxInt64 {
		uintOK = err == nil && unsigned.Kind() == ValueInt && result == int64(bits)
	}
	number, err := ValueFromAny(math.Float64frombits(bits))
	if err != nil {
		return false, false, false
	}
	result, err = number.ToAny()
	f, ok := result.(float64)
	floatOK := ok && err == nil && math.Float64bits(f) == bits
	signed := int64(bits)
	duration, err := ValueFromAny(time.Duration(signed), WithValueDurationAsInt(coerce))
	if err != nil {
		return uintOK, floatOK, false
	}
	result, err = duration.ToAny()
	if coerce {
		return uintOK, floatOK, err == nil && result == signed
	}
	return uintOK, floatOK, err == nil && result == time.Duration(signed).String()
}

//rocq:ensures result claim=P-VALUE-CONVERT
func probeConversionTime(nanos int64, offset int32) bool {
	instant := generateConversionTime(nanos, offset, false)
	converted, err := ValueFromAny(instant)
	if offset < -MaxValueTimeOffset || offset > MaxValueTimeOffset {
		return converted.Kind() == ValueNull && errors.Is(err, ErrValueUnsupported)
	}
	if err != nil || converted.Kind() != ValueTime {
		return false
	}
	result, err := converted.ToAny()
	received, ok := result.(time.Time)
	if !ok || err != nil {
		return false
	}
	_, zone := received.Zone()
	return received.UnixNano() == nanos && zone == int(offset) && (offset != 0 || received.Location() == time.UTC)
}

func TestValueConvertNumericEdges(t *testing.T) {
	t.Parallel()
	node := rawValueNode(ValueTime, 0, 0)
	binary.LittleEndian.PutUint32(node[valueTimeOffsetOffset:], MaxValueTimeOffset+1)
	view := NewValueView(rawValueTable([][]byte{node}, nil), 1)
	plain, err := view.ToAny()
	assert.ErrorIs(t, err, ErrInvalidValue, "an invalid zone offset must fail")
	assert.Nil(t, plain)

	for _, bits := range []uint64{0, 1, math.MaxInt64, 1 << 63, math.MaxUint64, 0x7ff0000000000001, 0x7ff8000000000000} {
		for _, coerce := range []bool{false, true} {
			u, f, d := probeConversionNumbers(bits, coerce)
			assert.True(t, u && f && d, "wrong number for bits %x, coerce %t uint %t float %t duration %t", bits, coerce, u, f, d)
		}
	}
	for _, nanos := range []int64{math.MinInt64, -1, 0, 1, math.MaxInt64} {
		for _, offset := range []int32{-MaxValueTimeOffset - 1, -MaxValueTimeOffset, 0, MaxValueTimeOffset, MaxValueTimeOffset + 1} {
			assert.True(t, probeConversionTime(nanos, offset), "wrong time for nanos %d offset %d", nanos, offset)
		}
	}
	for _, instant := range []time.Time{time.Unix(0, math.MinInt64).Add(-1), time.Unix(0, math.MaxInt64).Add(1)} {
		result, err := ValueFromAny(instant)
		assert.ErrorIs(t, err, ErrValueUnsupported, "time %v is out of range", instant)
		assert.Equal(t, ValueNull, result.Kind(), "time %v is out of range", instant)
	}
}

type conversionCallback struct {
	calls   *int
	text    []byte
	failure error
}

func (c conversionCallback) MarshalText() ([]byte, error) {
	*c.calls++
	return c.text, c.failure
}

//rocq:ensures result.0 claim=P-VALUE-CONVERT
//rocq:ensures result.1 claim=P-VALUE-CONVERT
//rocq:ensures result.2 claim=P-VALUE-CONVERT
func probeConversionCallback(enabled, cancelled, reflected bool) (bool, bool, bool) {
	var textCalls, structCalls int
	field := conversionCallback{calls: &textCalls, text: []byte("original")}
	if cancelled {
		field.failure = context.Canceled
	}
	option := WithValueStructHandler(func(value reflect.Value) (any, error) {
		structCalls++
		item, ok := reflect.TypeAssert[conversionCallback](value)
		if !ok {
			return nil, ErrValueStruct
		}
		return "replacement", item.failure
	})
	var input any = map[string]any{"item": []any{field}}
	if reflected {
		input = map[convertTextKey][]conversionCallback{"item": {field}}
	}
	value, err := ValueFromAny(input, WithValueTextMarshaler(enabled), option, WithValueMaxNodes(3))
	callsOK := textCalls+structCalls == 1 && (textCalls == 1) == enabled
	if cancelled {
		return callsOK, value.Kind() == ValueNull && errors.Is(err, context.Canceled) && errors.Is(err, ErrValueUnsupported), err != nil && strings.HasPrefix(err.Error(), "key \"item\": index 0: ")
	}
	if err != nil {
		return callsOK, false, false
	}
	field.text[0] = 'X'
	result, err := value.ToAny()
	want := "replacement"
	if enabled {
		want = "original"
	}
	return callsOK, err == nil, reflect.DeepEqual(result, map[string]any{"item": []any{want}})
}

//rocq:ensures result claim=P-VALUE-CONVERT
func probeConversionRefusal(depth, replace bool) bool {
	calls := 0
	option := WithValueStructHandler(func(reflect.Value) (any, error) {
		calls++
		return convertPlainStruct{}, nil
	})
	if replace {
		value, err := ValueFromAny(convertPlainStruct{}, option)
		return calls == 1 && value.Kind() == ValueNull && errors.Is(err, ErrValueStruct)
	}
	options := []ValueOption{option, WithValueMaxNodes(2)}
	want := ErrValueTooManyNodes
	if depth {
		options = []ValueOption{option, WithValueMaxDepth(1)}
		want = ErrValueTooDeep
	}
	value, err := ValueFromAny([]any{[]any{convertPlainStruct{}}}, options...)
	return calls == 0 && value.Kind() == ValueNull && errors.Is(err, want) && errors.Is(err, ErrLimitExceeded)
}

//rocq:ensures result claim=P-VALUE-CONVERT
func probeConversionHops(layers uint8) bool {
	layers %= 40
	var value any = 42
	for range layers {
		previous := value
		value = &previous
	}
	result, err := ValueFromAny(value, WithValueMaxDepth(1), WithValueMaxNodes(1))
	if int(layers)*2 > maxPointerIndirections {
		return result.Kind() == ValueNull && errors.Is(err, ErrValueTooDeep) && errors.Is(err, ErrLimitExceeded)
	}
	n, ok := result.AsInt()
	return err == nil && ok && n == 42
}

func TestValueConvertCallbackPaths(t *testing.T) {
	t.Parallel()
	for mode := range 8 {
		calls, causes, detail := probeConversionCallback(mode&1 != 0, mode&2 != 0, mode&4 != 0)
		assert.True(t, calls && causes && detail, "wrong callback for mode %d, calls %t causes %t detail %t", mode, calls, causes, detail)
	}
	for mode := range 4 {
		assert.True(t, probeConversionRefusal(mode&1 != 0, mode&2 != 0), "wrong refusal for mode %d", mode)
	}
	for layers := range uint8(40) {
		assert.True(t, probeConversionHops(layers), "wrong result for %d pointer and interface layers", layers)
	}
}

func generateConversionReflection(shape uint8) reflect.Value {
	switch shape % 9 {
	case 0:
		return reflect.ValueOf(time.Unix(0, 42))
	case 1:
		return reflect.ValueOf(time.Duration(-9))
	case 2:
		return reflect.ValueOf(convertPlainStruct{})
	case 3:
		return reflect.ValueOf(convertFailingText{})
	case 4:
		return reflect.ValueOf(&conversionText{"text"})
	case 5:
		return reflect.ValueOf(conversionOctets{9, 8, 7, 6})
	case 6:
		return reflect.ValueOf(map[convertTextKey]uint16{"entry": 42})
	case 7:
		return reflect.ValueOf(complex(3, 4))
	default:
		return reflect.ValueOf((*conversionText)(nil))
	}
}

//rocq:ensures result.0 claim=P-VALUE-CONVERT
//rocq:ensures result.1 claim=P-VALUE-CONVERT
func probeConversionOptionOrder(depth, nodes int) (bool, bool) {
	opts := resolveValueOptions([]ValueOption{
		WithValueMaxDepth(7), WithValueMaxNodes(11), nil,
		WithValueMaxDepth(depth), WithValueMaxNodes(nodes),
	})
	if depth <= 0 {
		depth = 7
	}
	if nodes <= 0 {
		nodes = 11
	}
	return opts.maxDepth == min(depth, MaxValueMaxDepth),
		uint64(opts.maxNodes) == min(uint64(nodes), uint64(MaxValueMaxNodes))
}

func TestValueConvertOptionOrder(t *testing.T) {
	t.Parallel()
	depths := []int{math.MinInt, -1, 0, 1, MaxValueMaxDepth - 1, MaxValueMaxDepth, MaxValueMaxDepth + 1, math.MaxInt}
	ceiling := int(min(uint64(math.MaxInt), uint64(MaxValueMaxNodes)))
	counts := []int{math.MinInt, -1, 0, 1, ceiling - 1, ceiling, math.MaxInt}
	if ceiling < math.MaxInt {
		counts = append(counts, ceiling+1)
	}
	for _, depth := range depths {
		for _, nodes := range counts {
			d, n := probeConversionOptionOrder(depth, nodes)
			assert.True(t, d, "wrong depth limit for depth %d nodes %d", depth, nodes)
			assert.True(t, n, "wrong node limit for depth %d nodes %d", depth, nodes)
		}
	}
}

type conversionScalar int

func (v conversionScalar) MarshalText() ([]byte, error) {
	if v < 0 {
		return nil, context.Canceled
	}
	return []byte("named value"), nil
}

type conversionIndirect int

func (*conversionIndirect) MarshalText() ([]byte, error) { return []byte("pointer"), nil }

type conversionPointer *conversionIndirect

//rocq:ensures result.0 claim=P-VALUE-CONVERT
//rocq:ensures result.1 claim=P-VALUE-CONVERT
func probeConversionListItems(mode uint8) (bool, bool) {
	p := conversionIndirect(7)
	var source any
	switch mode & 15 {
	case 0:
		source = []conversionScalar{1, -2}
	case 1:
		source = []conversionIndirect{p, 8}
	case 2:
		source = []*conversionIndirect{nil, &p}
	case 3:
		source = []conversionPointer{&p, nil}
	case 4:
		source = []convertPlainStruct{{Name: "copy"}}
	case 5:
		source = []time.Duration{0, -42}
	case 6:
		source = []uint64{1, math.MaxUint64}
	case 7:
		source = [][]byte{nil, {}, {255}}
	case 8:
		source = [][]any{{nil, "text"}, nil}
	case 9:
		source = []map[string]any{{"key": false}, nil}
	case 10:
		source = []conversionOctets{{1, 2, 3, 4}}
	case 11:
		source = [][]conversionScalar{{1}, {-1}}
	case 12:
		source = []conversionTextSlice{nil, {"entry"}}
	case 13:
		source = []any{nil, 1, "text"}
	case 14:
		source = []Value{BoolValue(false), ListValue(IntValue(2))}
	default:
		source = []chan int{nil}
	}
	list := reflect.ValueOf(source)
	items := make([]any, list.Len())
	for i := range items {
		items[i] = list.Index(i).Interface()
	}
	detached := true
	opts := []ValueOption{
		WithValueTextMarshaler(mode&16 != 0), WithValueNilAsNull(mode&32 != 0),
		WithValueUintAsInt(mode&64 != 0), WithValueDurationAsInt(mode&64 == 0),
		WithValueStructHandler(func(v reflect.Value) (any, error) {
			detached = detached && !v.CanAddr() && !v.CanSet()
			return v.FieldByName("Name").String(), nil
		}),
	}
	if mode&128 != 0 {
		opts = append(opts, WithValueMaxNodes(1+len(items)))
	}
	reference, expected := ValueFromAny(items, opts...)
	actual, err := ValueFromAny(source, opts...)
	if expected == nil {
		return reflect.DeepEqual(actual, reference), detached && err == nil
	}
	return actual.Kind() == ValueNull && err != nil && err.Error() == expected.Error(),
		detached && errors.Is(err, context.Canceled) == errors.Is(expected, context.Canceled) &&
			errors.Is(err, ErrValueTooManyNodes) == errors.Is(expected, ErrValueTooManyNodes) &&
			errors.Is(err, ErrValueUnsupported) == errors.Is(expected, ErrValueUnsupported)
}

func TestValueConvertListItems(t *testing.T) {
	t.Parallel()
	for i := range 256 {
		values, causes := probeConversionListItems(uint8(i))
		assert.True(t, values, "wrong result for mode %d", i)
		assert.True(t, causes, "wrong handler input or error causes for mode %d", i)
	}
}

func generateReflectedList(shape uint8) reflect.Value {
	switch shape % 8 {
	case 0:
		return reflect.ValueOf([]string(nil))
	case 1:
		return reflect.ValueOf(conversionOctets{1, 2, 3, 4})
	case 2:
		return reflect.ValueOf([]byte(nil))
	case 3:
		return reflect.ValueOf([]conversionScalar{1, -2})
	case 4:
		return reflect.ValueOf([2]bool{true, false})
	case 5:
		return reflect.ValueOf([]uint64{math.MaxUint64})
	case 6:
		return reflect.ValueOf([][]int{{1}, {}})
	default:
		return reflect.ValueOf([]chan int{nil})
	}
}

func generateReflectedMap(shape uint8) reflect.Value {
	switch shape % 6 {
	case 0:
		return reflect.ValueOf(map[string]bool(nil))
	case 1:
		return reflect.ValueOf(map[convertTextKey]int{"k": 3})
	case 2:
		return reflect.ValueOf(map[int]bool{})
	case 3:
		return reflect.ValueOf(map[string]chan int{"unsupported": nil})
	case 4:
		return reflect.ValueOf(map[string][]bool{"nested": {true, false}})
	default:
		return reflect.ValueOf(map[string]int{})
	}
}

type conversionTextOnlyMap map[int]string

func (conversionTextOnlyMap) MarshalText() ([]byte, error) { return []byte("custom"), nil }

//rocq:ensures result claim=P-VALUE-CONVERT
func probeConversionMarshaler(shape uint8) bool {
	var value reflect.Value
	var accepts bool
	switch shape % 9 {
	case 0:
		value = reflect.ValueOf(struct{ hidden conversionScalar }{7}).Field(0)
	case 1:
		value = reflect.ValueOf((*conversionText)(nil))
	case 2:
		value = reflect.ValueOf(new(conversionTextMap))
	case 3:
		value = reflect.ValueOf(conversionTextSlice(nil))
	case 4:
		value, accepts = reflect.ValueOf(conversionTextMap{}), true
	case 5:
		value, accepts = reflect.ValueOf(&conversionText{"text"}), true
	case 6:
		value, accepts = reflect.ValueOf(conversionTextOnlyMap(nil)), true
	case 7:
		value, accepts = reflect.ValueOf(new(conversionTextOnlyMap)), true
	}
	marshaler, ok := valueTextMarshaler(value)
	return (marshaler != nil) == accepts && ok == accepts
}

func TestValueConvertMarshaler(t *testing.T) {
	t.Parallel()
	for _, input := range []any{conversionTextOnlyMap(nil), new(conversionTextOnlyMap)} {
		v, err := ValueFromAny(input)
		assert.NoError(t, err, "%T must have a text form", input)
		assert.Equal(t, StringValue("custom"), v, "%T did not use its text form", input)
		_, err = ValueFromAny(input, WithValueTextMarshaler(false))
		assert.ErrorIs(t, err, ErrValueUnsupported, "%T unexpectedly supports integer keys", input)
	}
	for i := range uint8(9) {
		assert.True(t, probeConversionMarshaler(i), "wrong marshaler eligibility for shape %d", i)
	}
}

//rocq:ensures result.0 claim=P-VALUE-CONVERT
//rocq:ensures result.1 claim=P-VALUE-CONVERT
func probeConversionPrebuilt(shape uint8, pointer bool) (bool, bool) {
	items := generateConversionList(shape)
	value := ListValue(items...)
	var input any = value
	if pointer {
		input = &value
	}
	converted, err := ValueFromAny(input)
	plain, decodeErr := value.ToAny()
	switch shape % 13 {
	case 10, 12:
		want := ErrInvalidValue
		if shape%13 == 10 {
			want = ErrValueUnsupported
		}
		return converted.Kind() == ValueNull && errors.Is(err, want) && strings.HasPrefix(err.Error(), "index 0: "),
			plain == nil && errors.Is(decodeErr, ErrInvalidValue)
	}
	stored, ok := converted.AsList()
	aliases := ok && len(stored) == len(items) && (len(items) == 0 || &stored[0] == &items[0])
	values, ok := plain.([]any)
	return aliases && err == nil, decodeErr == nil && ok && values != nil && len(values) == len(items)
}

func TestValueConvertPrebuilt(t *testing.T) {
	t.Parallel()
	for i := range 256 {
		for _, pointer := range []bool{false, true} {
			stored, decoded := probeConversionPrebuilt(uint8(i), pointer)
			assert.True(t, stored, "wrong prebuilt value for shape %d pointer %t", i, pointer)
			assert.True(t, decoded, "wrong decoded value for shape %d pointer %t", i, pointer)
		}
	}
}

func generateConversionInput(shape uint8) any {
	switch shape % 12 {
	case 0:
		return nil
	case 1:
		return shape != 1
	case 2:
		return "π"
	case 3:
		return []any{1, 2}
	case 4:
		return map[string]any{"item": true}
	case 5:
		return time.Time{}
	case 6:
		return time.Unix(0, int64(shape))
	case 7:
		return Value{kind: ValueKind(255)}
	case 8:
		return uint64(math.MaxUint64)
	case 9:
		return (*Value)(nil)
	case 10:
		return complex(3, 4)
	default:
		return map[string]any{"unsupported": make(chan int)}
	}
}

func conversionBudgetInput(route uint8, mapped bool) (any, ValueKind) {
	var owned Value
	kind := ValueList
	if mapped {
		switch route % 4 {
		case 0:
			return map[string]any{"a": []any{1}, "b": []any{2}}, ValueMap
		case 1:
			return map[string][]int{"a": {1}, "b": {2}}, ValueMap
		}
		owned = MapValue(map[string]Value{"a": ListValue(IntValue(1)), "b": ListValue(IntValue(2))})
		kind = ValueMap
	} else {
		switch route % 4 {
		case 0:
			return []any{[]any{1}, []any{2}}, ValueList
		case 1:
			return [][]int{{1}, {2}}, ValueList
		}
		owned = ListValue(ListValue(IntValue(1)), ListValue(IntValue(2)))
	}
	if route%4 == 3 {
		return &owned, kind
	}
	return owned, kind
}

//rocq:ensures result claim=P-VALUE-CONVERT
func probeConversionExhaustion(route uint8, mapped bool) bool {
	input, kind := conversionBudgetInput(route, mapped)
	allowed, err := ValueFromAny(input, WithValueMaxNodes(5))
	if err != nil || allowed.Kind() != kind {
		return false
	}
	early, err := ValueFromAny(input, WithValueMaxNodes(2))
	if early.Kind() != ValueNull || !errors.Is(err, ErrValueTooManyNodes) || !errors.Is(err, ErrLimitExceeded) ||
		strings.HasPrefix(err.Error(), "index ") || strings.HasPrefix(err.Error(), "key ") {
		return false
	}
	denied, err := ValueFromAny(input, WithValueMaxNodes(3))
	if denied.Kind() != ValueNull || !errors.Is(err, ErrValueTooManyNodes) || !errors.Is(err, ErrLimitExceeded) {
		return false
	}
	path := err.Error()
	if mapped {
		return strings.HasPrefix(path, "key \"a\": ") || strings.HasPrefix(path, "key \"b\": ")
	}
	return strings.HasPrefix(path, "index 1: ")
}

func TestValueConvertLimitPaths(t *testing.T) {
	t.Parallel()
	for _, mapped := range []bool{false, true} {
		for route := range 4 {
			assert.True(t, probeConversionExhaustion(uint8(route), mapped), "missing failure path for route %d, map %t", route, mapped)
		}
		input, _ := conversionBudgetInput(2, mapped)
		owned, ok := input.(Value)
		require.True(t, ok, "expected a prebuilt value")
		table, ref := encodeTestValue(t, owned, nil)
		plain, err := owned.ToAny(WithValueMaxNodes(3))
		assert.ErrorIs(t, err, ErrValueTooManyNodes)
		assert.Nil(t, plain, "partial owned output, map %t", mapped)
		plain, err = NewValueView(&table, ref).ToAny(WithValueMaxNodes(3))
		assert.ErrorIs(t, err, ErrValueTooManyNodes)
		assert.Nil(t, plain, "partial view output, map %t", mapped)
	}
	invalid := MapValue(map[string]Value{"bad": TimeValue(time.Time{})})
	_, err := ValueFromAny(invalid)
	require.ErrorIs(t, err, ErrValueUnsupported)
	assert.True(t, strings.HasPrefix(err.Error(), "key \"bad\": "), "missing key on nested time failure %v", err)
	nested := []map[string]int{{"a": 1}}
	_, err = ValueFromAny(nested, WithValueMaxDepth(1))
	assert.ErrorIs(t, err, ErrValueTooDeep, "a nested map must count towards the depth limit")
	_, err = ValueFromAny(nested, WithValueMaxNodes(2))
	assert.ErrorIs(t, err, ErrValueTooManyNodes, "a nested map must count towards the node limit")
}

func TestValueConvertErrorsNameTheEntry(t *testing.T) {
	t.Parallel()
	invalid := TimeValue(time.Time{})
	for _, testCase := range []struct {
		input any
		name  string
		want  string
	}{
		{name: "map of values", input: map[string]Value{"bad": invalid}, want: `key "bad": `},
		{name: "map of any", input: map[string]any{"bad": invalid}, want: `key "bad": `},
		{name: "reflected map", input: map[string]complex64{"bad": 1}, want: `key "bad": `},
		{name: "list of any", input: []any{1, invalid}, want: "index 1: "},
		{name: "reflected list", input: []complex64{1}, want: "index 0: "},
	} {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			_, err := ValueFromAny(testCase.input)
			require.ErrorIs(t, err, ErrValueUnsupported)
			require.True(t, strings.HasPrefix(err.Error(), testCase.want), "got %q, want prefix %q", err, testCase.want)
		})
	}
}
