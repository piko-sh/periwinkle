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

package bench

import (
	"bytes"
	"compress/gzip"
	"fmt"
	"io"
	"os"
	"slices"
	"strings"
	"testing"

	"capnproto.org/go/capnp/v3/packed"
	"github.com/klauspost/compress/zstd"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/tests/bench/internal/benchdoc"
	"piko.sh/periwinkle/wire"
	pwkzstd "piko.sh/periwinkle/zstd"
)

type wireSample struct {
	workload string
	format   string
	frame    []byte
}

func wireSamples(t testing.TB) []wireSample {
	t.Helper()
	return slices.Concat(
		encodeSamples(t, "Reading", sampleReading(), readingCodecs),
		encodeSamples(t, "EventBatch", sampleBatch(), batchCodecs),
		encodeSamples(t, "DistinctBatch", sampleDistinctBatch(), batchCodecs),
		encodeSamples(t, "Attachment", sampleAttachment(), attachmentCodecs),
	)
}

func encodeSamples[T any](t testing.TB, name string, value T, codecs []codec[T]) []wireSample {
	t.Helper()
	samples := make([]wireSample, len(codecs))
	for index, format := range codecs {
		frame, err := format.encode(value)
		require.NoError(t, err, "%s/%s", name, format.name)
		samples[index] = wireSample{workload: name, format: format.name, frame: frame}
	}
	return samples
}

func BenchmarkWireSize(b *testing.B) {
	for _, sample := range wireSamples(b) {
		b.Run(sample.workload+"/"+sample.format, func(b *testing.B) {
			encoder := newSizeEncoder(b)
			compressed := encoder.EncodeAll(sample.frame, nil)
			for b.Loop() {
				compressed = encoder.EncodeAll(sample.frame, compressed[:0])
			}
			checkZstd(b, sample.format, sample.frame, compressed)
			if b.N == 1 {
				b.ReportMetric(0, "ns/op")
			}
			b.ReportMetric(float64(len(sample.frame)), "wire-B")
			b.ReportMetric(float64(len(compressed)), "zstd-B")
		})
	}
}

func TestPublishedWireSizes(t *testing.T) {
	results, err := os.ReadFile("../../docs/reference/benchmarks.md")
	require.NoError(t, err)
	table := strings.ReplaceAll(string(results), ",", "")
	frames := make(map[string][]byte)
	for _, sample := range wireSamples(t) {
		frames[sample.workload+"/"+sample.format] = sample.frame
	}
	encoder := newSizeEncoder(t)
	for _, workload := range benchdoc.Workloads {
		for _, format := range benchdoc.Formats {
			name := workload.Name + "/" + format.Name
			frame, ok := frames[name]
			require.True(t, ok, "missing wire sample for %s", name)
			size := len(encoder.EncodeAll(frame, nil))
			row := fmt.Sprintf("| %s | %s | %d | %d |", workload.Label, format.Label, len(frame), size)
			assert.True(t, strings.Contains(table, row), "expected published sizes for %s to be %d raw bytes and %d Zstd bytes", name, len(frame), size)
		}
	}
}

func newSizeEncoder(t testing.TB) *zstd.Encoder {
	t.Helper()
	const windowSize = 8 << 20
	encoder, err := zstd.NewWriter(nil, zstd.WithEncoderConcurrency(1), zstd.WithWindowSize(windowSize))
	require.NoError(t, err)
	t.Cleanup(func() {
		assert.NoError(t, encoder.Close())
	})
	return encoder
}

func checkZstd(t testing.TB, format string, frame, compressed []byte) {
	t.Helper()
	decoder, err := zstd.NewReader(nil, zstd.WithDecoderConcurrency(1))
	require.NoError(t, err)
	defer decoder.Close()
	decoded, err := decoder.DecodeAll(compressed, nil)
	require.NoError(t, err, "Zstandard round trip failed")
	require.Equal(t, frame, decoded, "Zstandard round trip changed the frame")
	if format != "Periwinkle" {
		return
	}
	native := newPeriwinkleCodec(t, false)
	encoded, err := native.Compress(nil, frame)
	require.NoError(t, err, "Periwinkle Zstandard compression failed")
	require.Equal(t, compressed, encoded, "Periwinkle Zstandard output differs")
}

func newPeriwinkleCodec(t testing.TB, shuffled bool) *pwkzstd.Codec {
	t.Helper()
	create := pwkzstd.New
	if shuffled {
		create = pwkzstd.NewShuffled
	}
	limits := wire.DefaultVerifyLimits()
	native, err := create(&limits)
	require.NoError(t, err)
	t.Cleanup(func() {
		assert.NoError(t, native.Close())
	})
	return native
}

func BenchmarkPeriwinkleZstd(b *testing.B) {
	for _, sample := range wireSamples(b) {
		if sample.format != "Periwinkle" {
			continue
		}
		for _, mode := range []string{"Plain", "Shuffled"} {
			b.Run(sample.workload+"/"+mode, func(b *testing.B) {
				codec := newPeriwinkleCodec(b, mode == "Shuffled")
				benchmarkPeriwinkleZstd(b, codec, sample.frame)
			})
		}
	}
}

func TestPublishedShuffledSizes(t *testing.T) {
	readme, err := os.ReadFile("README.md")
	require.NoError(t, err)
	table := strings.ReplaceAll(string(readme), ",", "")
	frames := make(map[string][]byte)
	for _, sample := range wireSamples(t) {
		if sample.format == "Periwinkle" {
			frames[sample.workload] = sample.frame
		}
	}
	plain := newPeriwinkleCodec(t, false)
	shuffled := newPeriwinkleCodec(t, true)
	for _, workload := range benchdoc.Workloads {
		frame := frames[workload.Name]
		standard, err := plain.Compress(nil, frame)
		require.NoError(t, err)
		encoded, err := shuffled.Compress(nil, frame)
		require.NoError(t, err)
		decoded, err := shuffled.Decompress(nil, encoded)
		require.NoError(t, err, "%s round trip failed", workload.Name)
		require.Equal(t, frame, decoded, "%s round trip changed the frame", workload.Name)
		row := fmt.Sprintf("| %s | %d | %d |", workload.Label, len(standard), len(encoded))
		assert.True(t, strings.Contains(table, row), "expected README sizes for %s to be %d plain bytes and %d shuffled bytes", workload.Name, len(standard), len(encoded))
	}
}

func benchmarkPeriwinkleZstd(b *testing.B, codec *pwkzstd.Codec, frame []byte) {
	b.Helper()
	b.Run("Compress", func(b *testing.B) {
		compressed, err := codec.Compress(nil, frame)
		require.NoError(b, err)
		b.ReportAllocs()
		for b.Loop() {
			compressed, err = codec.Compress(compressed[:0], frame)
			if err != nil {
				b.Fatal(err)
			}
		}
		decoded, err := codec.Decompress(nil, compressed)
		require.NoError(b, err, "Periwinkle round trip failed")
		require.Equal(b, frame, decoded, "Periwinkle round trip changed the frame")
		b.ReportMetric(float64(len(compressed)), "zstd-B")
	})
	b.Run("Decompress", func(b *testing.B) {
		compressed, err := codec.Compress(nil, frame)
		require.NoError(b, err)
		decoded, err := codec.Decompress(nil, compressed)
		require.NoError(b, err)
		b.ReportAllocs()
		for b.Loop() {
			decoded, err = codec.Decompress(decoded[:0], compressed)
			if err != nil {
				b.Fatal(err)
			}
		}
		require.Equal(b, frame, decoded, "decompression changed the frame")
		b.ReportMetric(float64(len(compressed)), "zstd-B")
	})
}

func TestBatchWireSizes(t *testing.T) {
	for _, variants := range []int{1, 2, 3, 4, 8, 16, 32, 64} {
		batch := sampleBatch()
		visits := make(map[string]int)
		names := make(map[string]bool)
		rename := func(name string) string {
			suffix := visits[name] % variants
			visits[name]++
			result := fmt.Sprintf("%s%02d", name[:len(name)-2], suffix)
			names[result] = true
			return result
		}
		for i := range batch.Events {
			item := &batch.Events[i]
			item.Service = rename(item.Service)
			item.Operation = rename(item.Operation)
		}
		require.Len(t, names, len(visits)*variants, "distinct names")
		for _, format := range batchCodecs {
			frame, err := format.encode(batch)
			require.NoError(t, err)
			t.Logf("%3d distinct names  %-12s %5d bytes", len(names), format.name, len(frame))
		}
	}
}

func TestCompressedSizes(t *testing.T) {
	for _, sample := range wireSamples(t) {
		t.Run(sample.workload+"/"+sample.format, func(t *testing.T) {
			frame := sample.frame
			var compressed bytes.Buffer
			writer := gzip.NewWriter(&compressed)
			_, err := writer.Write(frame)
			require.NoError(t, err)
			require.NoError(t, writer.Close())
			size := compressed.Len()
			reader, err := gzip.NewReader(&compressed)
			require.NoError(t, err)
			decoded, err := io.ReadAll(reader)
			require.NoError(t, err, "gzip round-trip failed")
			require.Equal(t, frame, decoded, "gzip round-trip changed the frame")
			require.NoError(t, reader.Close())
			zipped := newSizeEncoder(t).EncodeAll(frame, nil)
			checkZstd(t, sample.format, frame, zipped)
			t.Logf("raw %d bytes, zstd %d bytes, gzip %d bytes", len(frame), len(zipped), size)
			if sample.format == "CapnProto" {
				data := packed.Pack(nil, frame)
				decoded, err := packed.Unpack(nil, data)
				require.NoError(t, err, "packing round-trip failed")
				require.Equal(t, frame, decoded, "packing round-trip changed the frame")
				t.Logf("packed %d bytes", len(data))
			}
		})
	}
}
