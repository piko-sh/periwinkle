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
	"fmt"
	"os"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/tests/bench/internal/pwkmessage"
	"piko.sh/periwinkle/wire"
)

func TestCompactReading(t *testing.T) {
	message := pwkmessage.Reading(sampleReading())
	readme, err := os.ReadFile("README.md")
	require.NoError(t, err)
	plain := newPeriwinkleCodec(t, false)
	shuffled := newPeriwinkleCodec(t, true)
	standard, err := pwkmessage.EncodeReading(nil, &message)
	require.NoError(t, err)
	standardZstd, err := plain.Compress(nil, standard)
	require.NoError(t, err)
	checkSizes := func(layout string, frame, compressed []byte) {
		t.Helper()
		row := fmt.Sprintf("| %s | %d | %d |", layout, len(frame), len(compressed))
		assert.True(t, bytes.Contains(readme, []byte(row)), "expected benchmark README row %q", row)
	}
	checkSizes("Default directory", standard, standardZstd)
	for _, checksum := range []bool{false, true} {
		options := wire.EncodeOptions{CompactRoot: true, Checksum: checksum}
		frame, err := pwkmessage.EncodeReadingWithOptions(nil, &message, options)
		require.NoError(t, err)
		require.Len(t, frame, 80, "compact reading size")
		limits := wire.DefaultVerifyLimits(wire.WithStrictCompactRoot(), wire.WithRequireChecksum(checksum))
		view, err := pwkmessage.OpenReading(frame, &limits)
		require.NoError(t, err, "compact reading failed to open")
		require.Equal(t, message, view.Decode(), "compact reading failed to round-trip")
		compressed, err := shuffled.Compress(nil, frame)
		require.NoError(t, err)
		restored, err := plain.Decompress(nil, compressed)
		require.NoError(t, err, "compact reading failed to decompress")
		require.Equal(t, frame, restored, "compact reading changed during compression")
		if !checksum {
			checkSizes("Compact root", frame, compressed)
		}
		t.Logf("CRC32C %t, %d raw bytes, %d Zstandard bytes", checksum, len(frame), len(compressed))
	}
	shortOptions := wire.EncodeOptions{CompactRoot: true, ShortHeader: true}
	shortFrame, err := pwkmessage.EncodeReadingWithOptions(nil, &message, shortOptions)
	require.NoError(t, err)
	require.Len(t, shortFrame, 56, "short-header compact reading size")
	shortLimits := wire.DefaultVerifyLimits(wire.WithStrictCompactRoot(), wire.WithStrictShortHeader())
	shortView, err := pwkmessage.OpenReading(shortFrame, &shortLimits)
	require.NoError(t, err, "short-header compact reading failed to open")
	require.Equal(t, message, shortView.Decode(), "short-header compact reading failed to round-trip")
	shortCompressed, err := shuffled.Compress(nil, shortFrame)
	require.NoError(t, err)
	shortRestored, err := plain.Decompress(nil, shortCompressed)
	require.NoError(t, err, "short-header compact reading failed to decompress")
	require.Equal(t, shortFrame, shortRestored, "short-header compact reading changed during compression")
	checkSizes("Compact root + short header", shortFrame, shortCompressed)
	t.Logf("Short header compact root, %d raw bytes, %d Zstandard bytes", len(shortFrame), len(shortCompressed))
}

func BenchmarkCompactRoot(b *testing.B) {
	input := sampleReading()
	message := pwkmessage.Reading(input)
	for _, layout := range []string{"Directory", "Compact"} {
		options := wire.EncodeOptions{CompactRoot: layout == "Compact"}
		encode := func(value reading) ([]byte, error) {
			root := pwkmessage.Reading(value)
			return pwkmessage.EncodeReadingWithOptions(nil, &root, options)
		}
		benchmarkCodecs(b, input, input.ID, []codec[reading]{{
			name: layout, encode: encode, decode: decodePWKReading,
			readID: readPWKReadingID, projectID: projectPWKReadingID,
			openID: openPWKReadingID, trustedID: readTrustedPWKReadingID,
		}})
		b.Run(layout+"/EncodeReuse", func(b *testing.B) {
			var encoder pwkmessage.ReadingEncoder
			frame, err := encoder.EncodeWithOptions(nil, &message, options)
			require.NoError(b, err)
			b.ReportAllocs()
			for b.Loop() {
				frame, err = encoder.EncodeWithOptions(frame[:0], &message, options)
				if err != nil {
					b.Fatal(err)
				}
			}
			b.ReportMetric(float64(len(frame)), "wire-B")
		})
		b.Run(layout+"/Verify", func(b *testing.B) {
			benchmarkVerify(b, message, func(dst []byte, root *pwkmessage.Reading, opts ...wire.EncodeOption) ([]byte, error) {
				settings := wire.ApplyEncodeOptions(opts...)
				settings.CompactRoot = options.CompactRoot
				return pwkmessage.EncodeReadingWithOptions(dst, root, settings)
			}, pwkmessage.VerifyReading)
		})
	}
}
