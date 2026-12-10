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
	"bytes"
	"math/rand/v2"
	"slices"
	"strconv"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestDeltaSIMDMatchesPortableGoForEveryLength(t *testing.T) {
	t.Parallel()
	storage := make([]byte, 4096)
	_, _ = rand.NewChaCha8([32]byte{23}).Read(storage)
	for length := 0; length <= 4096; length++ {
		checkDeltaParity(t, storage[:length])
	}
}

func TestDeltaSIMDMatchesPortableGoOnEdgePatterns(t *testing.T) {
	t.Parallel()
	wrap := make([]byte, 513)
	for index := range wrap {
		wrap[index] = byte(index)
	}
	testCases := []struct {
		name    string
		pattern []byte
	}{
		{name: "all zero", pattern: bytes.Repeat([]byte{0x00}, 97)},
		{name: "all ones", pattern: bytes.Repeat([]byte{0xff}, 97)},
		{name: "alternating extremes", pattern: bytes.Repeat([]byte{0x00, 0xff}, 65)},
		{name: "signed boundaries", pattern: bytes.Repeat([]byte{0xff, 0x00, 0x80, 0x7f, 0x01}, 37)},
		{name: "wrapping ramp", pattern: wrap},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			checkDeltaParity(t, testCase.pattern)
		})
	}
}

func TestDeltaRoundTripDoesNotAllocate(t *testing.T) {
	data := make([]byte, 1025)
	_, _ = rand.NewChaCha8([32]byte{23}).Read(data)
	allocs := testing.AllocsPerRun(50, func() {
		deltaEncodeBytes(data)
		deltaDecodeBytes(data)
	})
	assert.Zero(t, allocs, "delta round trip allocated")
}

func checkDeltaParity(t *testing.T, original []byte) {
	t.Helper()
	gotEncoded := slices.Clone(original)
	wantEncoded := slices.Clone(original)
	deltaEncodeBytes(gotEncoded)
	deltaEncodeBytesGo(wantEncoded)
	require.Equal(t, wantEncoded, gotEncoded, "length %d: SIMD delta encode differs from pure Go", len(original))
	gotDecoded := slices.Clone(gotEncoded)
	wantDecoded := slices.Clone(wantEncoded)
	deltaDecodeBytes(gotDecoded)
	deltaDecodeBytesGo(wantDecoded)
	require.Equal(t, wantDecoded, gotDecoded, "length %d: SIMD delta decode differs from pure Go", len(original))
	require.Equal(t, original, gotDecoded, "length %d: delta round trip changed bytes", len(original))
}

func BenchmarkDeltaBytes(b *testing.B) {
	for _, length := range []int{64, 256, 1024, 4096} {
		data := make([]byte, length)
		for index := range data {
			data[index] = byte(index * 7)
		}
		name := strconv.Itoa(length) + "B/"
		b.Run(name+"Encode", func(b *testing.B) {
			b.SetBytes(int64(length))
			b.ReportAllocs()
			for b.Loop() {
				deltaEncodeBytes(data)
			}
		})
		b.Run(name+"Decode", func(b *testing.B) {
			b.SetBytes(int64(length))
			b.ReportAllocs()
			for b.Loop() {
				deltaDecodeBytes(data)
			}
		})
	}
}
