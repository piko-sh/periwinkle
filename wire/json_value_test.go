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
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type jsonValueFixture struct {
	walker jsonWalker
	spec   JSONTypeSpec
}

func newJSONValueFixture(t *testing.T, table *ValueTable, ref uint32, maxDepth uint32) *jsonValueFixture {
	t.Helper()
	buffer := binary.LittleEndian.AppendUint32(nil, ref)
	nodesOffset := uint32(len(buffer))
	buffer = append(buffer, table.Nodes...)
	mapOffset := uint32(len(buffer))
	buffer = append(buffer, table.MapEntries...)
	frame := &JSONFrame{
		Buffer: buffer,
		Sections: []SectionMeta{
			{Offset: nodesOffset, ByteLength: uint32(len(table.Nodes)), Count: table.NodeCount, Stride: ValueNodeStride, Present: true},
			{Offset: mapOffset, ByteLength: uint32(len(table.MapEntries)), Count: table.MapEntryCount, Stride: ValueMapEntryStride, Present: true},
		},
		StringOffsets:   table.StringOffsets,
		StringData:      table.StringData,
		BlobOffsets:     table.BlobOffsets,
		BlobData:        table.BlobData,
		StringCount:     table.StringCount,
		BlobCount:       table.BlobCount,
		StringOffsets16: table.StringOffsets16,
		BlobOffsets16:   table.BlobOffsets16,
	}
	return &jsonValueFixture{
		walker: jsonWalker{frame: frame, maxBytes: DefaultMaxJSONBytes, maxDepth: maxDepth},
		spec:   JSONTypeSpec{Kind: JSONKindValue, TargetIndex: 0, TargetSlot: 1},
	}
}

func (f *jsonValueFixture) render(depth uint32) (string, error) {
	output, err := f.walker.appendWireDynamicValue(&f.spec, 0, nil, depth)
	return string(output), err
}

func TestJSONDynamicValueFormatsEveryKind(t *testing.T) {
	t.Parallel()

	table, ref := encodeTestValue(t, sampleTestValue(), nil)
	fixture := newJSONValueFixture(t, &table, ref, DefaultMaxDepth)
	output, err := fixture.render(1)
	require.NoError(t, err)
	assert.JSONEq(t, `{
		"": null,
		"bool": true,
		"bytes": "3q2+7w==",
		"float": 0,
		"int": -42,
		"list": [null, 1, "two", {"k": false}],
		"nested": {"a": 7, "b": ""},
		"str": "hello",
		"uint": 9001
	}`, output)
}

func TestJSONDynamicValueNullReference(t *testing.T) {
	t.Parallel()

	table, _ := encodeTestValue(t, IntValue(1), nil)
	fixture := newJSONValueFixture(t, &table, 0, DefaultMaxDepth)
	output, err := fixture.render(1)
	require.NoError(t, err)
	assert.Equal(t, "null", output)

	fixture.walker.maxBytes = 3
	_, err = fixture.render(1)
	require.ErrorIs(t, err, ErrLimitExceeded)
}

func TestJSONDynamicValueCountsDepthFromTheValue(t *testing.T) {
	t.Parallel()

	const maxDepth = 8
	value := nestedTestList(maxDepth)
	table, ref := encodeTestValue(t, value, nil)
	fixture := newJSONValueFixture(t, &table, ref, maxDepth)

	output, err := fixture.render(maxDepth)
	require.NoError(t, err, "the record depth does not count against the value")
	assert.Equal(t, "[[[[[[[42]]]]]]]", output)

	_, err = fixture.render(MaxJSONDepth - 2)
	require.ErrorIs(t, err, ErrJSONDepthExceeded, "the whole path still stays within MaxJSONDepth")

	tooDeep, tooDeepRef := encodeTestValue(t, nestedTestList(maxDepth+1), nil)
	fixture = newJSONValueFixture(t, &tooDeep, tooDeepRef, maxDepth)
	_, err = fixture.render(1)
	require.ErrorIs(t, err, ErrLimitExceeded)
}

func TestJSONDynamicValueByteLimit(t *testing.T) {
	t.Parallel()

	table, ref := encodeTestValue(t, sampleTestValue(), nil)
	fixture := newJSONValueFixture(t, &table, ref, DefaultMaxDepth)
	full, err := fixture.render(1)
	require.NoError(t, err)
	for limit := range len(full) {
		fixture.walker.maxBytes = limit
		_, err = fixture.render(1)
		require.ErrorIs(t, err, ErrLimitExceeded, "limit %d", limit)
	}
}

func TestJSONDynamicValueReportsBrokenTables(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		want  error
		table *ValueTable
		name  string
		ref   uint32
	}{
		{name: "reference outside the table", table: rawValueTable([][]byte{rawValueNode(ValueNull, 0, 0)}, nil), ref: 2, want: ErrBoundsViolation},
		{name: "list outside the table", table: rawValueTable([][]byte{rawValueNode(ValueList, 0, 4)}, nil), ref: 1, want: ErrBoundsViolation},
		{name: "map outside the table", table: rawValueTable([][]byte{rawValueNode(ValueMap, 0, 4)}, nil), ref: 1, want: ErrBoundsViolation},
		{name: "unknown kind", table: rawValueTable([][]byte{rawValueNode(ValueKind(42), 0, 0)}, nil), ref: 1, want: ErrInvalidValue},
		{name: "string past the slab", table: rawValueTable([][]byte{rawValueNode(ValueString, 1, 0)}, nil), ref: 1, want: ErrBoundsViolation},
		{name: "blob past the slab", table: rawValueTable([][]byte{rawValueNode(ValueBytes, 1, 0)}, nil), ref: 1, want: ErrBoundsViolation},
		{
			name:  "map key past the slab",
			table: rawValueTable([][]byte{rawValueNode(ValueMap, 0, 1)}, []byte{1, 0, 0, 0, 0, 0, 0, 0}),
			ref:   1,
			want:  ErrBoundsViolation,
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			fixture := newJSONValueFixture(t, testCase.table, testCase.ref, DefaultMaxDepth)
			_, err := fixture.render(1)
			require.ErrorIs(t, err, testCase.want)
		})
	}

	nullNode := newJSONValueFixture(t, rawValueTable([][]byte{rawValueNode(ValueNull, 0, 0)}, nil), 1, DefaultMaxDepth)
	output, err := nullNode.render(1)
	require.NoError(t, err)
	assert.Equal(t, "null", output)
}

func TestJSONDynamicValueChecksSections(t *testing.T) {
	t.Parallel()

	table, ref := encodeTestValue(t, ListValue(IntValue(1)), nil)
	fixture := newJSONValueFixture(t, &table, ref, DefaultMaxDepth)

	fixture.spec.TargetSlot = 9
	_, err := fixture.render(1)
	require.ErrorIs(t, err, ErrInvalidValue)

	fixture.spec.TargetSlot = 1
	fixture.walker.frame.Sections[0].ByteLength = 1 << 20
	_, err = fixture.render(1)
	require.ErrorIs(t, err, ErrBoundsViolation)

	fixture.walker.frame.Sections[0].ByteLength = uint32(len(table.Nodes))
	fixture.walker.frame.Sections[1] = SectionMeta{Offset: 0, ByteLength: 1 << 20, Present: true}
	_, err = fixture.render(1)
	require.ErrorIs(t, err, ErrBoundsViolation)

	_, err = fixture.walker.appendWireDynamicValue(&fixture.spec, uint64(len(fixture.walker.frame.Buffer)), nil, 1)
	require.ErrorIs(t, err, ErrBoundsViolation)
}

func TestJSONDynamicValueFormatsTimes(t *testing.T) {
	t.Parallel()

	tests := []struct {
		when time.Time
		want string
		name string
	}{
		{name: "utc", when: time.Date(2026, 1, 2, 3, 4, 5, 0, time.UTC), want: `"2026-01-02T03:04:05Z"`},
		{name: "nanoseconds and positive offset", when: time.Date(2026, 1, 2, 3, 4, 5, 6, time.FixedZone("", 5*3600+30*60)), want: `"2026-01-02T03:04:05.000000006+05:30"`},
		{name: "negative offset", when: time.Date(1999, 12, 31, 23, 59, 59, 500000000, time.FixedZone("", -8*3600)), want: `"1999-12-31T23:59:59.5-08:00"`},
		{name: "offset with seconds keeps the instant", when: time.Date(1900, 1, 1, 0, 19, 32, 0, time.FixedZone("", 19*60+32)), want: `"1900-01-01T00:19:00+00:19"`},
		{name: "offset below one minute", when: time.Date(2000, 1, 1, 0, 0, 30, 0, time.FixedZone("", 30)), want: `"2000-01-01T00:00:00Z"`},
	}
	for _, testCase := range tests {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()

			table, ref := encodeTestValue(t, TimeValue(testCase.when), nil)
			fixture := newJSONValueFixture(t, &table, ref, DefaultMaxDepth)
			output, err := fixture.render(1)
			require.NoError(t, err)
			assert.Equal(t, testCase.want, output)
			parsed, err := time.Parse(time.RFC3339Nano, output[1:len(output)-1])
			require.NoError(t, err)
			assert.True(t, parsed.Equal(testCase.when))
		})
	}
}

func TestJSONDynamicValueRejectsBadTimeOffset(t *testing.T) {
	t.Parallel()

	table, ref := encodeTestValue(t, TimeValue(time.Unix(0, 0).UTC()), nil)
	binary.LittleEndian.PutUint32(table.Nodes[4:8], MaxValueTimeOffset+1)
	fixture := newJSONValueFixture(t, &table, ref, DefaultMaxDepth)
	_, err := fixture.render(1)
	require.ErrorIs(t, err, ErrInvalidValue)
}

func TestJSONDynamicValueNullMapEntryAtMaxDepth(t *testing.T) {
	t.Parallel()
	limits := DefaultVerifyLimits(WithMaxDepth(1))
	table, ref := encodeTestValue(t, MapValue(map[string]Value{"k": NullValue()}), &limits)
	frame := JSONFrame{
		StringOffsets:   table.StringOffsets,
		StringData:      table.StringData,
		StringCount:     table.StringCount,
		StringOffsets16: table.StringOffsets16,
	}
	walk := jsonValueWalk{walker: &jsonWalker{frame: &frame, maxDepth: 1, maxBytes: 1024}, table: &table}
	output, err := walk.appendValue(ref, nil, 1)
	require.NoError(t, err)
	require.Equal(t, `{"k":null}`, string(output))
}
