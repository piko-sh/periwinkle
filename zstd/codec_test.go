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

package zstd_test

import (
	"bytes"
	"encoding/binary"
	"io"
	"math"
	"math/rand/v2"
	"slices"
	"testing"

	kzstd "github.com/klauspost/compress/zstd"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/wire"
	"piko.sh/periwinkle/zstd"
)

const (
	checksumOffset = 24
)

func testCodec(t testing.TB, limits *wire.VerifyLimits, options ...zstd.Option) *zstd.Codec {
	t.Helper()
	codec, err := zstd.New(limits, options...)
	require.NoError(t, err)
	t.Cleanup(func() {
		assert.NoError(t, codec.Close())
	})
	return codec
}

func frameWithBlob(t testing.TB, blob []byte, checksum bool) []byte {
	t.Helper()
	return frameWithBlobFlags(t, blob, checksum, false)
}

func frameWithBlobFlags(t testing.TB, blob []byte, checksum, shortHeader bool) []byte {
	t.Helper()
	var slabFlags uint8
	tableBytes := 8
	if wire.UseOffsets16(uint64(len(blob))) {
		slabFlags = wire.SectionFlagOffsets16
		tableBytes = 4
	}
	descriptors := []wire.SectionDescriptor{
		{
			ID: wire.SectionIDBlobSlab, Kind: wire.SectionKindBlobSlab, Flags: slabFlags,
			ByteLength: uint32(len(blob) + tableBytes), RecordCount: 1,
		},
		{
			ID: wire.SectionIDFirstSchema, Kind: wire.SectionKindRecordTable,
			ByteLength: 8, RecordCount: 1, RecordStride: 8,
		},
	}
	var headerFlags uint16
	if checksum {
		headerFlags |= wire.FlagHasChecksum
	}
	if shortHeader {
		headerFlags |= wire.FlagShortHeader
	}
	offsets := make([]uint32, 2)
	size, err := wire.LayoutFrameWithFlags(headerFlags, descriptors, []uint16{0, 1}, offsets, 0)
	require.NoError(t, err)
	frame := make([]byte, size)
	header := wire.Header{
		FormatVersion: wire.FormatVersionV1, Flags: headerFlags, SectionCount: 2,
		RootSectionID: wire.SectionIDFirstSchema, TotalByteLength: uint32(size),
	}
	require.NoError(t, wire.WriteFrameDirectory(frame, header, descriptors))
	var writer wire.BlobWriter
	writer.ResetWithFlags(frame[offsets[0]:offsets[0]+descriptors[0].ByteLength], 1, slabFlags)
	binary.LittleEndian.PutUint32(frame[offsets[1]:], writer.Append(blob))
	require.NoError(t, writer.Err())
	if checksum {
		binary.LittleEndian.PutUint32(frame[checksumOffset:checksumOffset+4], wire.ComputeCRC32C(frame))
	}
	return frame
}

func TestCodecRoundTripAppendsToDestinationPrefix(t *testing.T) {
	t.Parallel()
	random := make([]byte, 512<<10)
	_, _ = rand.NewChaCha8([32]byte{42}).Read(random)
	testCases := []struct {
		name string
		blob []byte
	}{
		{name: "small blob", blob: []byte("small")},
		{name: "repetitive blob", blob: bytes.Repeat([]byte("abc"), 150000)},
		{name: "random blob", blob: random},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			frame := frameWithBlob(t, testCase.blob, true)
			limits := wire.DefaultVerifyLimits(wire.WithMaxBytes(uint64(len(frame))))
			codec := testCodec(t, &limits)
			prefix := []byte("prefix")
			storage := make([]byte, len(prefix), len(prefix)+codec.MaxCompressedSize())
			copy(storage, prefix)
			compressed, err := codec.Compress(storage, frame)
			require.NoError(t, err, "compress with prefix failed")
			require.True(t, bytes.HasPrefix(compressed, prefix), "compress lost the destination prefix")
			require.Same(t, &storage[0], &compressed[0], "compress did not append into the destination")
			destination := make([]byte, len(prefix), len(prefix)+len(frame))
			copy(destination, prefix)
			got, err := codec.Decompress(destination, compressed[len(prefix):])
			require.NoError(t, err, "decompress with prefix failed")
			require.True(t, bytes.HasPrefix(got, prefix), "decompress lost the destination prefix")
			require.Same(t, &destination[0], &got[0], "decompress did not append into the destination")
			clear(compressed)
			require.NoError(t, codec.Close())
			require.Equal(t, frame, got[len(prefix):], "decoded frame differs from the input")
		})
	}
}

func TestCodecAcceptsNilLimitsAndOptions(t *testing.T) {
	t.Parallel()
	frame := frameWithBlob(t, bytes.Repeat([]byte("hello world periwinkle "), 200), true)
	shortFrame := frameWithBlobFlags(t, []byte("short-header-blob"), false, true)
	testCases := []struct {
		construct func() (*zstd.Codec, error)
		name      string
	}{
		{
			name: "plain codec",
			construct: func() (*zstd.Codec, error) {
				return zstd.New(nil, nil, zstd.WithLevel(zstd.LevelDefault))
			},
		},
		{
			name: "shuffled codec",
			construct: func() (*zstd.Codec, error) {
				return zstd.NewShuffled(nil, nil, zstd.WithLevel(zstd.LevelDefault))
			},
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			codec, err := testCase.construct()
			require.NoError(t, err)
			for _, input := range [][]byte{frame, shortFrame} {
				compressed, err := codec.Compress(nil, input)
				require.NoError(t, err)
				got, err := codec.Decompress(nil, compressed)
				require.NoError(t, err, "round trip failed with nil limits")
				require.Equal(t, input, got, "round trip with nil limits changed the frame")
			}
			require.NoError(t, codec.Close())
		})
	}
}

func TestConstructorsRejectInvalidEncoderLevels(t *testing.T) {
	t.Parallel()
	_, err := zstd.New(nil, zstd.WithLevel(zstd.EncoderLevel(99)))
	require.ErrorIs(t, err, zstd.ErrInvalidLevel, "invalid level")
	_, err = zstd.NewShuffled(nil, zstd.WithLevel(zstd.EncoderLevel(99)))
	require.ErrorIs(t, err, zstd.ErrInvalidLevel, "shuffled invalid level")
}

func TestCodecRoundTripsAtEveryEncoderLevel(t *testing.T) {
	t.Parallel()
	frame := frameWithBlob(t, bytes.Repeat([]byte("alpha-beta-gamma-delta-0123456789 "), 400), true)
	testCases := []struct {
		name  string
		level zstd.EncoderLevel
	}{
		{name: "fastest", level: zstd.LevelFastest},
		{name: "default", level: zstd.LevelDefault},
		{name: "better", level: zstd.LevelBetter},
		{name: "best", level: zstd.LevelBest},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			codec := testCodec(t, nil, zstd.WithLevel(testCase.level))
			compressed, err := codec.Compress(nil, frame)
			require.NoError(t, err, "compress failed")
			got, err := codec.Decompress(nil, compressed)
			require.NoError(t, err, "decompress failed")
			require.Equal(t, frame, got, "round trip changed the frame")
		})
	}
}

func TestRawDictionaryShrinksStreamsAndMustMatchToDecode(t *testing.T) {
	t.Parallel()
	phrase := []byte("https://api.example.com/v1/telemetry/events?service=billing&region=eu-west-2&status=200")
	dictionary := bytes.Repeat(phrase, 4)
	mutatedDictionary := slices.Clone(dictionary)
	option := zstd.WithRawDictionary(mutatedDictionary)
	for index := range mutatedDictionary {
		mutatedDictionary[index] ^= 0xff
	}

	frame := frameWithBlob(t, bytes.Repeat(phrase, 2), true)
	plain := testCodec(t, nil)
	withDictionary := testCodec(t, nil, option)
	otherDictionary := testCodec(t, nil, zstd.WithRawDictionary(bytes.Repeat([]byte("completely-different-history"), 8)))
	clearedDictionary := testCodec(t, nil, option, zstd.WithRawDictionary(nil))

	plainCompressed, err := plain.Compress(nil, frame)
	require.NoError(t, err)
	dictionaryCompressed, err := withDictionary.Compress(nil, frame)
	require.NoError(t, err)
	require.Less(t, len(dictionaryCompressed), len(plainCompressed), "expected raw dictionary to shrink stream")
	got, err := withDictionary.Decompress(nil, dictionaryCompressed)
	require.NoError(t, err, "raw dictionary round trip failed")
	require.Equal(t, frame, got, "raw dictionary round trip changed the frame")
	_, err = otherDictionary.Decompress(nil, dictionaryCompressed)
	require.Error(t, err, "expected mismatching dictionary to reject frame")
	clearedCompressed, err := clearedDictionary.Compress(nil, frame)
	require.NoError(t, err)
	gotCleared, err := plain.Decompress(nil, clearedCompressed)
	require.NoError(t, err, "empty dictionary did not clear previous option")
	require.Equal(t, frame, gotCleared, "empty dictionary did not clear previous option")
}

func TestCodecInteroperatesWithIndependentZstandardImplementation(t *testing.T) {
	t.Parallel()
	frame := frameWithBlob(t, []byte("data"), false)
	limits := wire.DefaultVerifyLimits(wire.WithMaxBytes(uint64(len(frame))))
	codec := testCodec(t, &limits)
	compressed, err := codec.Compress(nil, frame)
	require.NoError(t, err)
	reader, err := kzstd.NewReader(nil, kzstd.WithDecoderConcurrency(1))
	require.NoError(t, err)
	defer reader.Close()
	got, err := reader.DecodeAll(compressed, nil)
	require.NoError(t, err, "independent decode failed")
	require.Equal(t, frame, got, "independent decode changed the frame")
	for _, single := range []bool{true, false} {
		writer, err := kzstd.NewWriter(nil, kzstd.WithEncoderConcurrency(1), kzstd.WithSingleSegment(single))
		require.NoError(t, err)
		encoded := writer.EncodeAll(frame, nil)
		var header kzstd.Header
		require.NoError(t, header.Decode(encoded))
		require.Equal(t, single, header.HasFCS, "content size presence in %+v", header)
		split := writer.EncodeAll(frame[40:], writer.EncodeAll(frame[:40], nil))
		require.NoError(t, writer.Close())
		for _, stream := range [][]byte{encoded, split} {
			got, err := codec.Decompress(nil, stream)
			require.NoError(t, err, "decompress failed")
			require.Equal(t, frame, got, "decompress changed the frame")
		}
	}
}

func TestDecompressSkipsSkippableFramesAndRejectsTruncatedOnes(t *testing.T) {
	t.Parallel()
	frame := frameWithBlob(t, []byte("data"), true)
	codec := testCodec(t, nil)
	compressed, err := codec.Compress(nil, frame)
	require.NoError(t, err)
	payload := []byte("metadata")
	header := kzstd.Header{Skippable: true, SkippableSize: uint32(len(payload))}
	skippable, err := header.AppendTo(nil)
	require.NoError(t, err)
	skippable = append(skippable, payload...)
	for size := 1; size < len(skippable); size++ {
		stream := slices.Concat(compressed, skippable[:size])
		got, err := codec.Decompress(nil, stream)
		require.Error(t, err, "truncated skippable frame of length %d", size)
		require.Nil(t, got, "truncated skippable frame of length %d returned bytes", size)
	}
	stream := slices.Concat(skippable, compressed, skippable)
	got, err := codec.Decompress(nil, stream)
	require.NoError(t, err, "stream with skippable frames")
	require.Equal(t, frame, got, "stream with skippable frames changed the frame")
}

func TestDecompressRestoresFramesLargerThanTheWindow(t *testing.T) {
	t.Parallel()
	frame := frameWithBlob(t, bytes.Repeat([]byte("a"), 9<<20), true)
	limits := wire.DefaultVerifyLimits(wire.WithRequireChecksum(true))
	codec := testCodec(t, &limits)
	encoded, err := codec.Compress(nil, frame)
	require.NoError(t, err)
	writer, err := kzstd.NewWriter(nil, kzstd.WithEncoderConcurrency(1), kzstd.WithEncoderCRC(false))
	require.NoError(t, err)
	defer writer.Close()
	for _, stream := range [][]byte{encoded, writer.EncodeAll(frame, nil)} {
		got, err := codec.Decompress(nil, stream)
		require.NoError(t, err)
		require.Equal(t, frame, got, "decoded %d of %d bytes", len(got), len(frame))
	}
}

func TestCodecRejectsFramesAndStreamsOverTheByteLimit(t *testing.T) {
	t.Parallel()
	frame := frameWithBlob(t, bytes.Repeat([]byte("A"), 200000), false)
	unlimited := testCodec(t, nil)
	compressed, err := unlimited.Compress(nil, frame)
	require.NoError(t, err)
	smallLimits := wire.DefaultVerifyLimits(wire.WithMaxBytes(uint64(len(frame) - 1)))
	small := testCodec(t, &smallLimits)
	got, err := small.Compress(nil, frame)
	require.ErrorIs(t, err, wire.ErrLimitExceeded, "oversized frame")
	require.Nil(t, got, "oversized frame returned %d bytes", len(got))
	damaged := slices.Clone(compressed)
	damaged[len(damaged)-1] ^= 1
	for _, data := range [][]byte{compressed, damaged, make([]byte, small.MaxCompressedSize()+1)} {
		got, err := small.Decompress(nil, data)
		require.ErrorIs(t, err, wire.ErrLimitExceeded, "oversized stream")
		require.Nil(t, got, "oversized stream returned %d bytes", len(got))
	}
	exactLimits := wire.DefaultVerifyLimits(wire.WithMaxBytes(uint64(len(frame))))
	exact := testCodec(t, &exactLimits)
	_, err = exact.Decompress(nil, slices.Concat(compressed, compressed))
	require.ErrorIs(t, err, wire.ErrLimitExceeded, "concatenated frames")
	_, err = unlimited.Decompress(nil, slices.Concat(compressed, compressed))
	require.ErrorIs(t, err, wire.ErrBoundsViolation, "two PWK1 frames")
	_, err = exact.Decompress(nil, compressed)
	require.NoError(t, err, "exact limit failed after rejected input")
}

func TestMaxCompressedSizeFollowsTheFrameByteLimit(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name     string
		maxBytes uint64
		want     uint64
	}{
		{name: "zero selects the default", maxBytes: 0, want: wire.DefaultMaxBytes},
		{name: "odd limit", maxBytes: 127, want: 127},
		{name: "block-aligned limit", maxBytes: 128, want: 128},
		{name: "limit above the format maximum", maxBytes: math.MaxUint64, want: wire.MaxWireBytesV1},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			limits := wire.VerifyLimits{MaxBytes: testCase.maxBytes}
			codec := testCodec(t, &limits)
			want := min(testCase.want+testCase.want/128+1024, math.MaxInt)
			assert.Equal(t, want, uint64(codec.MaxCompressedSize()), "compressed limit for MaxBytes %d", testCase.maxBytes)
		})
	}
}

func TestDecompressRejectsOversizedWindowsAsLimitErrors(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		want   error
		name   string
		header kzstd.Header
	}{
		{
			name:   "window larger than the decoder allows",
			want:   kzstd.ErrWindowSizeExceeded,
			header: kzstd.Header{WindowSize: 16 << 20},
		},
		{
			name:   "single segment content larger than the decoder allows",
			want:   kzstd.ErrDecoderSizeExceeded,
			header: kzstd.Header{SingleSegment: true, HasFCS: true, FrameContentSize: 8<<20 + 1},
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			codec := testCodec(t, nil)
			stream, err := testCase.header.AppendTo(nil)
			require.NoError(t, err)
			got, err := codec.Decompress(nil, stream)
			require.ErrorIs(t, err, testCase.want, "oversized window")
			require.ErrorIs(t, err, wire.ErrLimitExceeded, "a window refusal is a size limit")
			require.NotErrorIs(t, err, zstd.ErrCorrupt)
			require.Nil(t, got, "oversized window returned %d bytes", len(got))
		})
	}
}

func TestCodecRejectsTruncatedDamagedAndInvalidFrames(t *testing.T) {
	t.Parallel()
	limits := wire.DefaultVerifyLimits(wire.WithRequireChecksum(true))
	codec := testCodec(t, &limits)
	frame := frameWithBlob(t, []byte("value"), true)
	compressed, err := codec.Compress(nil, frame)
	require.NoError(t, err)
	for size := range len(compressed) {
		got, err := codec.Decompress(nil, compressed[:size])
		require.Error(t, err, "truncated stream of length %d", size)
		require.Nil(t, got, "truncated stream of length %d returned bytes", size)
	}
	damaged := slices.Clone(compressed)
	damaged[len(damaged)-1] ^= 1
	_, err = codec.Decompress(nil, damaged)
	require.ErrorIs(t, err, kzstd.ErrCRCMismatch, "bad outer checksum")
	garbage := []byte{1, 2, 3, 4}
	for size := 1; size <= len(garbage); size++ {
		stream := slices.Concat(compressed, garbage[:size])
		got, err := codec.Decompress(nil, stream)
		require.Error(t, err, "%d trailing garbage bytes", size)
		require.Nil(t, got, "%d trailing garbage bytes returned bytes", size)
	}
	writer, err := kzstd.NewWriter(nil, kzstd.WithEncoderConcurrency(1))
	require.NoError(t, err)
	defer writer.Close()
	frame[len(frame)-1] ^= 1
	uncheckedLimits := wire.DefaultVerifyLimits(wire.WithVerifyChecksum(false))
	unchecked := testCodec(t, &uncheckedLimits)
	accepted, err := unchecked.Compress(nil, frame)
	require.NoError(t, err)
	got, err := unchecked.Decompress(nil, accepted)
	require.NoError(t, err, "disabled PWK1 checksum check")
	require.Equal(t, frame, got, "disabled PWK1 checksum check changed the frame")
	badMagic := slices.Clone(frame)
	badMagic[0] ^= 1
	testCases := []struct {
		want error
		name string
		data []byte
	}{
		{name: "bad magic", want: wire.ErrInvalidMagic, data: badMagic},
		{name: "checksum mismatch", want: wire.ErrChecksumMismatch, data: frame},
		{name: "missing required checksum", want: wire.ErrNonCanonical, data: frameWithBlob(t, []byte("no checksum"), false)},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			_, err := codec.Compress(nil, testCase.data)
			require.ErrorIs(t, err, testCase.want, "compress")
			prefix := []byte("abc")
			got, err := codec.Decompress(prefix, writer.EncodeAll(testCase.data, nil))
			require.ErrorIs(t, err, testCase.want, "decompress")
			require.Nil(t, got, "decompress returned %d bytes", len(got))
			require.Equal(t, "abc", string(prefix), "decompress changed the destination prefix")
		})
	}
	_, err = codec.Decompress(nil, compressed)
	require.NoError(t, err, "valid data after error")
}

func TestClosedAndZeroValueCodecsReturnErrClosed(t *testing.T) {
	t.Parallel()
	limits := wire.VerifyLimits{}
	closed := testCodec(t, &limits)
	require.NoError(t, closed.Close())
	testCases := []struct {
		codec *zstd.Codec
		name  string
	}{
		{name: "closed codec", codec: closed},
		{name: "zero value codec", codec: &zstd.Codec{}},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			_, err := testCase.codec.Compress(nil, nil)
			require.ErrorIs(t, err, zstd.ErrClosed, "compress")
			_, err = testCase.codec.Decompress(nil, nil)
			require.ErrorIs(t, err, zstd.ErrClosed, "decompress")
		})
	}
}

func TestReusedCodecCompressesAndDecompressesWithoutAllocating(t *testing.T) {
	if raceEnabled {
		t.Skip("the race detector adds allocations of its own")
	}
	testCases := []struct {
		name string
		size int
	}{
		{name: "128 bytes", size: 128},
		{name: "64 KiB", size: 64 << 10},
		{name: "1 MiB", size: 1 << 20},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			frame := frameWithBlob(t, bytes.Repeat([]byte("abcd"), testCase.size/4), true)
			limits := wire.DefaultVerifyLimits(wire.WithMaxBytes(uint64(len(frame))))
			codec := testCodec(t, &limits)
			compressed := make([]byte, 0, codec.MaxCompressedSize())
			decoded := make([]byte, 0, len(frame))
			var err error
			encode := func() {
				compressed, err = codec.Compress(compressed[:0], frame)
				require.NoError(t, err)
			}
			decode := func() {
				decoded, err = codec.Decompress(decoded[:0], compressed)
				require.NoError(t, err)
			}
			assert.Zero(t, testing.AllocsPerRun(10, encode), "compressing %d bytes allocated", len(frame))
			assert.Zero(t, testing.AllocsPerRun(10, decode), "decompressing %d bytes allocated", len(frame))
			require.Equal(t, frame, decoded, "round trip changed the %d-byte frame", len(frame))
		})
	}
}

func FuzzDecompress(f *testing.F) {
	limits := wire.DefaultVerifyLimits(wire.WithMaxBytes(32 << 10))
	codec := testCodec(f, &limits)
	stream, err := codec.Compress(nil, frameWithBlob(f, []byte("data"), true))
	require.NoError(f, err)
	f.Add(stream)
	f.Add(stream[:len(stream)-1])
	f.Add(slices.Concat(stream, stream))
	f.Add([]byte{})
	f.Fuzz(func(t *testing.T, compressed []byte) {
		prefix := []byte("prefix")
		got, err := codec.Decompress(prefix, compressed)
		require.Equal(t, "prefix", string(prefix), "changed the destination prefix")
		if err != nil {
			require.Nil(t, got, "returned a partial frame")
			return
		}
		require.True(t, bytes.HasPrefix(got, prefix), "invalid prefix")
		require.LessOrEqual(t, uint64(len(got)-len(prefix)), limits.MaxBytes, "invalid decoded size")
		_, err = wire.OpenHeaderAndVerifyChecksum(got[len(prefix):], &limits)
		require.NoError(t, err, "accepted an invalid frame")
	})
}

func TestDecoderErrorsAreCorrupt(t *testing.T) {
	t.Parallel()
	codec := testCodec(t, nil)
	frame := frameWithBlob(t, []byte("value"), true)
	compressed, err := codec.Compress(nil, frame)
	require.NoError(t, err)

	_, err = codec.Decompress(nil, compressed[:len(compressed)-3])
	require.ErrorIs(t, err, zstd.ErrCorrupt, "truncated stream")
	require.ErrorIs(t, err, io.ErrUnexpectedEOF, "the decoder's cause stays in the chain")
	require.NotErrorIs(t, err, wire.ErrLimitExceeded)

	garbage := append([]byte{0x01, 0x02, 0x03, 0x04}, compressed[4:]...)
	_, err = codec.Decompress(nil, garbage)
	require.ErrorIs(t, err, zstd.ErrCorrupt, "bad magic")
	require.ErrorIs(t, err, kzstd.ErrMagicMismatch)
}
