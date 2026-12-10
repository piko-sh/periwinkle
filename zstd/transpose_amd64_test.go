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
	"testing"

	"github.com/stretchr/testify/require"
)

func TestTransposeAVX512MatchesAVX2AndGo(t *testing.T) {
	t.Parallel()
	if !useAVX512BW {
		t.Skip("AVX-512BW disabled or unavailable")
	}

	rng := rand.NewChaCha8([32]byte{43})
	dims := []int{32, 33, 47, 48, 49, 63, 64, 65, 127, 128, 129, 256}
	cols := []int{16, 17, 24, 31, 32, 33, 47, 48, 49, 63, 64, 65, 128}
	for _, rows := range dims {
		for _, columns := range cols {
			input := make([]byte, rows*columns)
			_, _ = rng.Read(input)

			want := make([]byte, len(input))
			transposeGo(want, input, rows, columns)

			gotAVX2 := make([]byte, len(input))
			transposeSIMDAVX2(gotAVX2, input, rows, columns)
			transposeTail(gotAVX2, input, rows, columns, rows&^(tileWidth-1), columns&^(tileWidth-1))
			require.Equal(t, want, gotAVX2, "%dx%d: AVX2 transpose mismatch", rows, columns)

			gotAVX512 := make([]byte, len(input))
			transposeSIMDAVX512(gotAVX512, input, rows, columns)
			transposeTail(gotAVX512, input, rows, columns, rows&^(tileWidth-1), columns&^(tileWidth-1))
			require.Equal(t, want, gotAVX512, "%dx%d: AVX-512 transpose mismatch", rows, columns)
		}
	}
}
