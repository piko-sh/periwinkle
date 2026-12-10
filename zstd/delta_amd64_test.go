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

//go:build !safe && !purego && !race && !asan && !msan && amd64

package zstd

import (
	"math/rand/v2"
	"slices"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestDeltaAVX512MatchesAVX2AndGo(t *testing.T) {
	t.Parallel()
	if !useAVX512BW {
		t.Skip("AVX-512BW disabled or unavailable")
	}

	rng := rand.NewChaCha8([32]byte{41})
	source := make([]byte, 4096)
	_, _ = rng.Read(source)

	for _, length := range []int{64, 128, 192, 256, 512, 1024, 4096} {
		goEncoded := slices.Clone(source[:length])
		avx2Encoded := slices.Clone(source[:length])
		avx512Encoded := slices.Clone(source[:length])

		deltaEncodeBytesGo(goEncoded)
		deltaEncodeAVX2(avx2Encoded)
		deltaEncodeAVX512(avx512Encoded)
		require.Equal(t, goEncoded, avx2Encoded, "length %d: AVX2 encode mismatch", length)
		require.Equal(t, goEncoded, avx512Encoded, "length %d: AVX-512 encode mismatch", length)

		goDecoded := slices.Clone(goEncoded)
		avx2Decoded := slices.Clone(avx2Encoded)
		avx512Decoded := slices.Clone(avx512Encoded)

		deltaDecodeBytesGo(goDecoded)
		deltaDecodeAVX2(avx2Decoded)
		deltaDecodeAVX512(avx512Decoded)
		require.Equal(t, source[:length], goDecoded, "length %d: Go round-trip mismatch", length)
		require.Equal(t, goDecoded, avx2Decoded, "length %d: AVX2 decode mismatch", length)
		require.Equal(t, goDecoded, avx512Decoded, "length %d: AVX-512 decode mismatch", length)
	}

	for _, length := range []int{0, 1, 3, 15, 16, 31, 32, 63, 64, 65, 127, 128, 129, 255, 256, 4096} {
		checkDeltaParity(t, source[:length])
	}
}
