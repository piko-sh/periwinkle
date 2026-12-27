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

package zstd

import (
	"encoding/binary"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/wire"
)

func largeShuffledFrame(t *testing.T, rows int) []byte {
	t.Helper()
	descriptors := []wire.SectionDescriptor{
		{ID: wire.SectionIDFirstSchema, Kind: wire.SectionKindRecordTable, ByteLength: 8, RecordCount: 1, RecordStride: 8},
		{ID: wire.SectionIDFirstSchema + 1, Kind: wire.SectionKindFixedVector, ByteLength: uint32(rows * 8), RecordCount: uint32(rows), RecordStride: 8},
	}
	offsets := make([]uint32, 2)
	size, err := wire.LayoutFrameWithFlags(0, descriptors, []uint16{0, 1}, offsets, 0)
	require.NoError(t, err)
	frame := make([]byte, size)
	header := wire.Header{
		FormatVersion: wire.FormatVersionV1, SectionCount: 2,
		RootSectionID: wire.SectionIDFirstSchema, TotalByteLength: uint32(size),
	}
	require.NoError(t, wire.WriteFrameDirectory(frame, header, descriptors))
	for index := range rows {
		binary.LittleEndian.PutUint64(frame[int(offsets[1])+index*8:], uint64(index))
	}
	return frame
}

func TestScratchRetentionIsBounded(t *testing.T) {
	t.Parallel()
	const threshold = 64 << 10
	small := largeShuffledFrame(t, 256)
	large := largeShuffledFrame(t, 64<<10)
	codec, err := NewShuffled(nil, WithMaxRetainedScratch(threshold))
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, codec.Close()) })

	compressedLarge, err := codec.Compress(nil, large)
	require.NoError(t, err)
	require.LessOrEqual(t, cap(codec.scratch), threshold, "compressing a large frame must not pin its buffer")
	restored, err := codec.Decompress(nil, compressedLarge)
	require.NoError(t, err)
	require.Equal(t, large, restored)
	require.LessOrEqual(t, cap(codec.scratch), threshold, "decompressing a large frame must not pin its buffer")

	compressedSmall, err := codec.Compress(nil, small)
	require.NoError(t, err)
	require.NotZero(t, cap(codec.scratch), "small frames keep their scratch for reuse")
	_, err = codec.Decompress(nil, compressedSmall)
	require.NoError(t, err)
	require.NotZero(t, cap(codec.scratch))

	_, err = codec.Decompress(nil, compressedLarge[:len(compressedLarge)/2])
	require.Error(t, err)
	require.LessOrEqual(t, cap(codec.scratch), threshold, "a failed call must not pin its buffer")
}

func TestScratchRetentionDefaultsWhenUnsetOrNotPositive(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		construct func() (*Codec, error)
		name      string
	}{
		{name: "zero limit", construct: func() (*Codec, error) { return NewShuffled(nil, WithMaxRetainedScratch(0)) }},
		{name: "negative limit", construct: func() (*Codec, error) { return NewShuffled(nil, WithMaxRetainedScratch(-1)) }},
		{name: "no option", construct: func() (*Codec, error) { return New(nil) }},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			codec, err := testCase.construct()
			require.NoError(t, err)
			require.Equal(t, DefaultMaxRetainedScratch, codec.maxRetainedScratch)
			require.NoError(t, codec.Close())
		})
	}
}

func TestEncodeShuffledReportsUnreadableDescriptors(t *testing.T) {
	t.Parallel()
	frame := largeShuffledFrame(t, 16)
	codec, err := NewShuffled(nil)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, codec.Close()) })
	corrupted := append([]byte(nil), frame...)
	corrupted[wire.HeaderSize+wire.SectionDescriptorSize+1] = 0x80
	_, err = codec.encodeShuffled(corrupted, wire.HeaderSize, wire.HeaderSize+2*wire.SectionDescriptorSize, 2)
	require.ErrorIs(t, err, wire.ErrUnsupportedFlags, "a section must never be skipped silently")
}

func TestFrameWriterKeepsShuffledBytesOutOfDestination(t *testing.T) {
	t.Parallel()
	const stream = shuffledMagic + "payload"
	for split := range len(stream) {
		storage := make([]byte, 32)
		copy(storage, "prefix")
		writer := frameWriter{
			data:           storage[:len("prefix")],
			prefixLen:      len("prefix"),
			remaining:      16,
			shuffledBudget: 16,
			allowShuffled:  true,
		}
		for _, block := range []string{stream[:split], stream[split:]} {
			_, err := writer.Write([]byte(block))
			require.NoError(t, err, "split %d", split)
		}
		require.True(t, writer.switchedScratch, "split %d", split)
		require.Equal(t, stream, string(writer.data), "split %d", split)
		require.Equal(t, uint64(16-len(stream)), writer.remaining, "split %d", split)
		want := make([]byte, len(storage))
		copy(want, "prefix")
		require.Equal(t, want, storage, "PWS1 bytes reached the caller's buffer, split %d", split)
	}
}
