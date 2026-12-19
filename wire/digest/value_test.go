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
	"fmt"
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/wire"
)

func encodeDigestTestValue(tb testing.TB, value wire.Value) (wire.ValueTable, uint32) {
	tb.Helper()
	var stringsTable wire.StringTable
	var counts wire.ValueCounts
	require.NoError(tb, wire.CollectValue(value, &stringsTable, &counts, nil))
	stringsTable.Finalise()
	stringSlab := make([]byte, stringsTable.SlabLength())
	if len(stringSlab) > 0 {
		require.NoError(tb, stringsTable.WriteSlab(stringSlab))
	}
	stringFlags := stringsTable.SlabFlags()
	stringOffsets, stringData := digestTestSlabSlices(tb, stringSlab, uint32(stringsTable.Len()), stringFlags)

	blobSlab := make([]byte, wire.SlabLength16(counts.Blobs, counts.BlobBytes))
	var blobs wire.BlobWriter
	blobs.ResetWithFlags(blobSlab, counts.Blobs, wire.SectionFlagOffsets16)
	writer := wire.ValueWriter{
		Strings:    &stringsTable,
		Nodes:      make([]byte, counts.Nodes*uint64(wire.ValueNodeStride)),
		MapEntries: make([]byte, counts.MapEntries*uint64(wire.ValueMapEntryStride)),
	}
	ref, err := writer.Write(value, &blobs)
	require.NoError(tb, err)
	blobOffsets, blobData := digestTestSlabSlices(tb, blobSlab, uint32(counts.Blobs), wire.SectionFlagOffsets16)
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
		BlobOffsets16:   true,
	}, ref
}

func digestTestSlabSlices(tb testing.TB, slab []byte, count uint32, flags uint8) (offsets, data []byte) {
	tb.Helper()
	if count == 0 {
		return nil, nil
	}
	meta := wire.SectionMeta{ByteLength: uint32(len(slab)), Count: count, Present: true, Flags: flags}
	offsets, data, ok := wire.TrustedSlabSlices(slab, meta, flags&wire.SectionFlagOffsets16 != 0)
	require.True(tb, ok)
	return offsets, data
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
