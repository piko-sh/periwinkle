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
	"math/rand/v2"
	"strconv"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestTransposeMatchesReferenceAndInvertsAcrossShapes(t *testing.T) {
	t.Parallel()
	dimensions := []int{0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 23, 24, 25, 31, 32, 33, 40, 48, 63, 64, 65, 127, 128, 129, 255, 256, 257, 511, 512}
	fewElements := []int{1, 2, 4, 8, 16, 24, 32, 33}
	t.Run("rows and columns over tile boundaries", func(t *testing.T) {
		t.Parallel()
		random := rand.NewChaCha8([32]byte{5})
		for _, rows := range dimensions {
			for _, columns := range dimensions {
				checkTransposeCase(t, random, rows, columns)
			}
		}
	})
	t.Run("few rows at every shuffle stride", func(t *testing.T) {
		t.Parallel()
		random := rand.NewChaCha8([32]byte{6})
		for _, rows := range fewElements {
			for columns := 0; columns <= maxShuffleStride; columns++ {
				checkTransposeCase(t, random, rows, columns)
			}
		}
	})
	t.Run("few columns at every shuffle stride", func(t *testing.T) {
		t.Parallel()
		random := rand.NewChaCha8([32]byte{7})
		for _, columns := range fewElements {
			for rows := 0; rows <= maxShuffleStride; rows++ {
				checkTransposeCase(t, random, rows, columns)
			}
		}
	})
}

func checkTransposeCase(t *testing.T, random *rand.ChaCha8, rows, columns int) {
	t.Helper()
	input := make([]byte, rows*columns)
	_, _ = random.Read(input)
	shuffled := make([]byte, len(input))
	transpose(shuffled, input, rows, columns)
	want := make([]byte, len(input))
	for index, value := range input {
		want[index%columns*rows+index/columns] = value
	}
	require.Equal(t, want, shuffled, "%dx%d transpose misplaced bytes", rows, columns)
	portable := make([]byte, len(input))
	if rows > 0 && columns > 0 {
		transposeGo(portable, input, rows, columns)
		require.Equal(t, portable, shuffled, "%dx%d SIMD transpose differs from portable Go", rows, columns)
	}
	result := make([]byte, len(input))
	transpose(result, shuffled, columns, rows)
	require.Equal(t, input, result, "%dx%d inverse changed the matrix", rows, columns)
}

func TestTransposeRoundTripDoesNotAllocate(t *testing.T) {
	const count = 257
	for _, width := range []int{2, 4, 8, 16, 24, 32, 40, 64, 128, 256, 512} {
		data := make([]byte, width*count)
		columns := make([]byte, len(data))
		allocs := testing.AllocsPerRun(50, func() {
			transpose(columns, data, count, width)
			transpose(data, columns, width, count)
		})
		assert.Zero(t, allocs, "round trip for %d-byte elements allocated", width)
	}
}

func BenchmarkTranspose(b *testing.B) {
	const count = 4096
	for _, width := range []int{2, 4, 8, 16, 24, 32, 40, 64} {
		name := strconv.Itoa(width) + "B/"
		data := make([]byte, width*count)
		columns := make([]byte, len(data))
		b.Run(name+"Shuffle", func(b *testing.B) {
			b.SetBytes(int64(len(data)))
			b.ReportAllocs()
			for b.Loop() {
				transpose(columns, data, count, width)
			}
		})
		b.Run(name+"Restore", func(b *testing.B) {
			b.SetBytes(int64(len(data)))
			b.ReportAllocs()
			for b.Loop() {
				transpose(data, columns, width, count)
			}
		})
	}
}
