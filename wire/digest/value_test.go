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

package digest

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"math"
	"piko.sh/periwinkle/wire"
	"strings"
	"testing"
	"time"
)

func encodeDigestTestValue(tb testing.TB, value wire.Value) (wire.ValueTable, uint32) {
	tb.Helper()
	table, ref, err := buildDigestTestValue(value)
	require.NoError(tb, err)
	return table, ref
}

//rocq:ensures result.2 != nil ==> result.1 == 0 && result.0.NodeCount == 0 claim=P-DIGEST-ENCODE
//rocq:ensures result.2 == nil ==> result.1 <= 1 && result.1 <= result.0.NodeCount claim=P-DIGEST-ENCODE
//rocq:ensures result.1 == 0 ==> len(result.0.Nodes) == 0 && len(result.0.MapEntries) == 0 claim=P-DIGEST-ENCODE
func buildDigestTestValue(value wire.Value) (wire.ValueTable, uint32, error) {
	var stringsTable wire.StringTable
	var counts wire.ValueCounts
	if err := wire.CollectValue(value, &stringsTable, &counts, nil); err != nil {
		return wire.ValueTable{}, 0, err
	}
	stringsTable.Finalise()
	stringSlab := make([]byte, stringsTable.SlabLength())
	if len(stringSlab) > 0 {
		if err := stringsTable.WriteSlab(stringSlab); err != nil {
			return wire.ValueTable{}, 0, err
		}
	}
	stringFlags := stringsTable.SlabFlags()
	stringOffsets, stringData, ok := digestTestSlabSlices(stringSlab, uint32(stringsTable.Len()), stringFlags)
	if !ok {
		return wire.ValueTable{}, 0, wire.ErrBoundsViolation
	}

	var blobSlab []byte
	var blobs wire.BlobWriter
	var blobFlags uint8
	if counts.Blobs > 0 {
		size, flags := wire.CompactSlabLength(counts.Blobs, counts.BlobBytes)
		blobSlab, blobFlags = make([]byte, size), flags
		blobs.ResetWithFlags(blobSlab, counts.Blobs, flags)
	}
	writer := wire.ValueWriter{
		Strings:    &stringsTable,
		Nodes:      make([]byte, counts.Nodes*uint64(wire.ValueNodeStride)),
		MapEntries: make([]byte, counts.MapEntries*uint64(wire.ValueMapEntryStride)),
	}
	ref, err := writer.Write(value, &blobs)
	if err != nil {
		return wire.ValueTable{}, 0, err
	}
	if counts.Nodes != uint64(writer.NextNode) || counts.MapEntries != uint64(writer.NextMapEntry) {
		return wire.ValueTable{}, 0, wire.ErrInvalidValue
	}
	if err := blobs.Finish(); err != nil {
		return wire.ValueTable{}, 0, err
	}
	blobOffsets, blobData, ok := digestTestSlabSlices(blobSlab, uint32(counts.Blobs), blobFlags)
	if !ok {
		return wire.ValueTable{}, 0, wire.ErrBoundsViolation
	}
	return wire.ValueTable{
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
		StringOffsets16: stringFlags&wire.SectionFlagOffsets16 != 0,
		BlobOffsets16:   blobFlags&wire.SectionFlagOffsets16 != 0,
	}, ref, nil
}

//rocq:ensures count == 0 ==> result.2 && len(result.0) == 0 && len(result.1) == 0 claim=P-DIGEST-ENCODE
//rocq:ensures !result.2 ==> len(result.0) == 0 && len(result.1) == 0 claim=P-DIGEST-ENCODE
//rocq:ensures count != 0 && result.2 ==> len(result.0) + len(result.1) == len(slab) claim=P-DIGEST-ENCODE
func digestTestSlabSlices(slab []byte, count uint32, flags uint8) (offsets, data []byte, ok bool) {
	if count == 0 {
		return nil, nil, true
	}
	if uint64(len(slab)) > math.MaxUint32 {
		return nil, nil, false
	}
	meta := wire.SectionMeta{ByteLength: uint32(len(slab)), Count: count, Present: true, Flags: flags}
	return wire.TrustedSlabSlices(slab, meta, flags&wire.SectionFlagOffsets16 != 0)
}

func TestDigesterValueEncodingErrors(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		value wire.Value
		want  error
	}{
		{wire.TimeValue(time.Time{}), wire.ErrInvalidValue},
		{wire.StringValue("\xff"), wire.ErrInvalidUTF8},
		{wire.MapValue(map[string]wire.Value{"\xff": wire.NullValue()}), wire.ErrInvalidUTF8},
	} {
		table, ref, err := buildDigestTestValue(tc.value)
		require.ErrorIs(t, err, tc.want)
		require.Zero(t, ref)
		require.Empty(t, table)
	}
	for _, flags := range []uint8{0, wire.SectionFlagOffsets16} {
		offsets, data, ok := digestTestSlabSlices(nil, 0, flags)
		require.True(t, ok)
		require.Nil(t, offsets)
		require.Nil(t, data)
		offsets, data, ok = digestTestSlabSlices([]byte{0, 0, 0}, 1, flags)
		require.False(t, ok)
		require.Nil(t, offsets)
		require.Nil(t, data)
	}
}

func digestTestSampleValue() wire.Value {
	return wire.MapValue(map[string]wire.Value{
		"":       wire.NullValue(),
		"bool":   wire.BoolValue(true),
		"int":    wire.IntValue(-42),
		"uint":   wire.UintValue(9001),
		"float":  wire.FloatValue(math.Copysign(0, -1)),
		"str":    wire.StringValue("hello"),
		"bytes":  wire.BytesValue([]byte{0xDE, 0xAD}),
		"list":   wire.ListValue(wire.NullValue(), wire.IntValue(1), wire.MapValue(map[string]wire.Value{"k": wire.BoolValue(false)})),
		"nested": wire.MapValue(map[string]wire.Value{"a": wire.UintValue(7), "b": wire.StringValue("")}),
	})
}

func digestTestNestedList(levels int) wire.Value {
	value := wire.IntValue(1)
	for range levels - 1 {
		value = wire.ListValue(value)
	}
	return value
}

func digestOwned(value wire.Value, maxDepth, depth uint32) (Digest, error) {
	digester := AcquireDigesterFor(nil, maxDepth)
	defer ReleaseDigester(digester)
	WriteValue(digester, value, depth)
	return digester.Sum()
}

func digestView(view wire.ValueView, maxDepth, depth uint32) (Digest, error) {
	digester := AcquireDigesterFor(nil, maxDepth)
	defer ReleaseDigester(digester)
	WriteValueView(digester, view, depth)
	return digester.Sum()
}

func TestWriteValueMatchesWriteValueView(t *testing.T) {
	t.Parallel()

	values := map[string]wire.Value{
		"sample":      digestTestSampleValue(),
		"null":        wire.NullValue(),
		"empty list":  wire.ListValue(),
		"empty map":   wire.MapValue(nil),
		"empty bytes": wire.BytesValue(nil),
		"long string": wire.StringValue(fmt.Sprintf("%0200d", 7)),
		"nested":      digestTestNestedList(20),
	}
	for name, value := range values {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			table, ref := encodeDigestTestValue(t, value)
			owned, err := digestOwned(value, 0, 1)
			require.NoError(t, err)
			borrowed, err := digestView(wire.NewValueView(&table, ref), 0, 1)
			require.NoError(t, err)
			assert.Equal(t, owned, borrowed)
		})
	}

	first, err := digestOwned(wire.IntValue(1), 0, 1)
	require.NoError(t, err)
	second, err := digestOwned(wire.IntValue(2), 0, 1)
	require.NoError(t, err)
	assert.NotEqual(t, first, second)
}

func TestWriteValueCountsDepthFromTheValue(t *testing.T) {
	t.Parallel()

	const maxDepth = 6
	value := digestTestNestedList(maxDepth)
	table, ref := encodeDigestTestValue(t, value)
	view := wire.NewValueView(&table, ref)

	_, err := digestOwned(value, maxDepth, maxDepth)
	require.NoError(t, err, "the record depth does not count against the value")
	_, err = digestView(view, maxDepth, maxDepth)
	require.NoError(t, err)

	_, err = digestOwned(value, maxDepth, maxDepth+1)
	require.ErrorIs(t, err, ErrDepth)
	_, err = digestView(view, maxDepth, maxDepth+1)
	require.ErrorIs(t, err, ErrDepth)

	tooDeep := digestTestNestedList(maxDepth + 1)
	tooDeepTable, tooDeepRef := encodeDigestTestValue(t, tooDeep)
	_, err = digestOwned(tooDeep, maxDepth, 1)
	require.ErrorIs(t, err, ErrDepth)
	_, err = digestView(wire.NewValueView(&tooDeepTable, tooDeepRef), maxDepth, 1)
	require.ErrorIs(t, err, ErrDepth)
}

func TestWriteValueRejectsInvalidUTF8(t *testing.T) {
	t.Parallel()

	_, err := digestOwned(wire.StringValue("a\xffb"), 0, 1)
	require.ErrorIs(t, err, wire.ErrInvalidUTF8)
}

func TestDigestValueTimeMatchesView(t *testing.T) {
	t.Parallel()

	when := time.Date(2026, 1, 2, 3, 4, 5, 6, time.FixedZone("", -3600))
	value := wire.ListValue(wire.TimeValue(when), wire.TimeValue(when.UTC()))
	table, ref := encodeDigestTestValue(t, value)

	ownedSum, err := digestOwned(value, wire.DefaultMaxDepth, 1)
	require.NoError(t, err)
	borrowedSum, err := digestView(wire.NewValueView(&table, ref), wire.DefaultMaxDepth, 1)
	require.NoError(t, err)
	assert.Equal(t, ownedSum, borrowedSum)

	otherSum, err := digestOwned(wire.ListValue(wire.TimeValue(when.UTC()), wire.TimeValue(when.UTC())), wire.DefaultMaxDepth, 1)
	require.NoError(t, err)
	assert.NotEqual(t, ownedSum, otherSum, "the offset is part of the digest")

	_, err = digestOwned(wire.TimeValue(time.Date(1500, 1, 1, 0, 0, 0, 0, time.UTC)), wire.DefaultMaxDepth, 1)
	require.ErrorIs(t, err, wire.ErrInvalidValue)

	badNode := make([]byte, wire.ValueNodeStride)
	badNode[0] = byte(wire.ValueTime)
	badNode[4] = byte((wire.MaxValueTimeOffset + 1) & 0xff)
	badNode[5] = byte(((wire.MaxValueTimeOffset + 1) >> 8) & 0xff)
	badNode[6] = byte(((wire.MaxValueTimeOffset + 1) >> 16) & 0xff)
	badTable := wire.ValueTable{Nodes: badNode, NodeCount: 1}
	_, err = digestView(wire.NewValueView(&badTable, 1), wire.DefaultMaxDepth, 1)
	require.ErrorIs(t, err, wire.ErrInvalidValue)
}

func TestDigesterBlobOffsetBoundary(t *testing.T) {
	t.Parallel()
	for _, total := range []int{math.MaxUint16 - 1, math.MaxUint16, math.MaxUint16 + 1} {
		t.Run(fmt.Sprint(total), func(t *testing.T) {
			t.Parallel()
			tail := make([]byte, total-1)
			tail[0], tail[len(tail)-1] = 'a', 'z'
			value := wire.ListValue(wire.BytesValue([]byte{7}), wire.BytesValue(tail))
			table, ref := encodeDigestTestValue(t, value)
			require.Equal(t, total <= math.MaxUint16, table.BlobOffsets16)
			view := wire.NewValueView(&table, ref)
			payload, ok := view.ListAt(1).AsBytes()
			require.True(t, ok)
			require.Equal(t, tail, payload)
			owned, err := digestOwned(value, 0, 1)
			require.NoError(t, err)
			borrowed, err := digestView(view, 0, 1)
			require.NoError(t, err)
			assert.Equal(t, owned, borrowed)
		})
	}
}

//rocq:ensures result claim=P-DIGEST-ENCODE
func probeWriterMapStop(borrowed, nested, invalid, trusted bool) bool {
	key := "a0"
	if invalid && !borrowed {
		key = "a\xff"
	}
	tail := strings.Repeat("z", bufferSize)
	value := wire.MapValue(map[string]wire.Value{key: wire.BoolValue(true), tail: wire.BoolValue(false)})
	d := NewDigester()
	d.Begin(nil)
	d.SetTrustedUTF8(trusted)
	d.SetMaxDepth(1)
	d.keys = make([]string, 1, 8)
	d.keys[0] = "caller"
	want := []byte{KindMap, 2, 2, 'a', '0'}
	if invalid {
		want[4] = 0xff
	}
	if nested {
		d.SetMaxDepth(2)
		value = wire.MapValue(map[string]wire.Value{"A": value, tail: wire.BoolValue(true)})
		want = append([]byte{KindMap, 2, 1, 'A'}, want...)
	}
	if borrowed {
		table, ref, err := buildDigestTestValue(value)
		if err != nil {
			return false
		}
		if invalid {
			pos := bytes.Index(table.StringData, []byte(key))
			if pos < 0 {
				return false
			}
			table.StringData[pos+1] = 0xff
		}
		WriteValueView(d, wire.NewValueView(&table, ref), 1)
	} else {
		WriteValue(d, value, 1)
	}
	if d.flushed || d.length != rootPrefixZeroDomainBytes+uint(len(want)) || !bytes.Equal(d.buffer[rootPrefixZeroDomainBytes:d.length], want) {
		return false
	}
	if len(d.keys) != 1 || d.keys[0] != "caller" {
		return false
	}
	for _, held := range d.keys[1:cap(d.keys)] {
		if held != "" {
			return false
		}
	}
	wantErr := ErrDepth
	if invalid && !trusted {
		wantErr = ErrInvalidUTF8
	}
	sum, err := d.Sum()
	return sum == (Digest{}) && errors.Is(err, wantErr)
}

func TestDigesterWriterMapStop(t *testing.T) {
	t.Parallel()
	for mode := range 16 {
		assert.True(t, probeWriterMapStop(mode&1 != 0, mode&2 != 0, mode&4 != 0, mode&8 != 0), "wrong map error, output prefix or held keys for mode %04b", mode)
	}
}

//rocq:ensures result claim=P-DIGEST-ENCODE
func probeTimeEncoding(nanos int64, offset int32) bool {
	offset %= wire.MaxValueTimeOffset + 2
	stamp := wire.TimeValue(time.Unix(0, nanos).In(time.FixedZone("", int(offset))))
	var node [wire.ValueNodeStride]byte
	node[0] = byte(wire.ValueTime)
	binary.LittleEndian.PutUint32(node[4:8], uint32(offset))
	binary.LittleEndian.PutUint64(node[8:], uint64(nanos))
	table := wire.ValueTable{Nodes: node[:], NodeCount: 1}
	view := wire.NewValueView(&table, 1)
	want := [13]byte{0x11}
	binary.BigEndian.PutUint64(want[1:9], uint64(nanos))
	binary.BigEndian.PutUint32(want[9:], uint32(offset))
	d := NewDigester()
	for _, borrowed := range []bool{false, true} {
		d.Begin(nil)
		start := d.length
		if borrowed {
			WriteValueView(d, view, 1)
		} else {
			WriteValue(d, stamp, 1)
		}
		if offset < -wire.MaxValueTimeOffset || offset > wire.MaxValueTimeOffset {
			if !errors.Is(d.Err(), wire.ErrInvalidValue) || d.length != start {
				return false
			}
		} else if d.Err() != nil || d.flushed || !bytes.Equal(d.buffer[start:d.length], want[:]) {
			return false
		}
	}
	return true
}

func TestDigesterTimeEncoding(t *testing.T) {
	t.Parallel()
	for _, nanos := range []int64{math.MinInt64, -123456789, -1, 0, 1, 987654321, math.MaxInt64} {
		for _, offset := range []int32{-86400, -86399, -43200, -256, -1, 0, 1, 17, 19800, 20700, 86399, 86400} {
			assert.True(t, probeTimeEncoding(nanos, offset), "wrong timestamp encoding for %d ns, offset %d", nanos, offset)
		}
	}
}

func TestDigesterTimeAllocations(t *testing.T) {
	if raceEnabled {
		t.Skip("allocation counts are not meaningful under the race detector")
	}
	d := NewDigester()
	for _, offset := range []int{-86399, -43200, 0, 17, 19800, 20700, 86399} {
		stamp := wire.TimeValue(time.Unix(-23, 456).In(time.FixedZone("", offset)))
		table, ref := encodeDigestTestValue(t, stamp)
		view := wire.NewValueView(&table, ref)
		got := testing.AllocsPerRun(256, func() {
			d.Begin(nil)
			WriteValue(d, stamp, 0)
			WriteValueView(d, view, 0)
			if d.Err() != nil {
				panic(d.Err())
			}
		})
		assert.Zero(t, got, "an owned and borrowed pair allocated at offset %d", offset)
	}
}

func TestWriteValueAcceptsNullMapEntryAtMaxDepth(t *testing.T) {
	t.Parallel()
	value := wire.MapValue(map[string]wire.Value{"k": wire.NullValue()})
	limits := wire.DefaultVerifyLimits(wire.WithMaxDepth(1))
	require.NoError(t, wire.CollectValue(value, new(wire.StringTable), new(wire.ValueCounts), &limits))
	table, ref := encodeDigestTestValue(t, value)

	owned := AcquireDigesterFor(nil, 1)
	defer ReleaseDigester(owned)
	WriteValue(owned, value, 0)
	ownedSum, err := owned.Sum()
	require.NoError(t, err)

	borrowed := AcquireDigesterFor(nil, 1)
	defer ReleaseDigester(borrowed)
	WriteValueView(borrowed, wire.NewValueView(&table, ref), 0)
	borrowedSum, err := borrowed.Sum()
	require.NoError(t, err)
	require.Equal(t, ownedSum, borrowedSum, "owned and borrowed digests must agree")
}

func TestWriteValueViewRejectsOutOfRangeReference(t *testing.T) {
	t.Parallel()
	table, _ := encodeDigestTestValue(t, wire.MapValue(map[string]wire.Value{"k": wire.NullValue()}))
	d := AcquireDigesterFor(nil, 4)
	defer ReleaseDigester(d)
	WriteValueView(d, wire.NewValueView(&table, 999), 0)
	_, err := d.Sum()
	require.ErrorIs(t, err, wire.ErrInvalidValue, "a missing node must not hash as a unit")
}
