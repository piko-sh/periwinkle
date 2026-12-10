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

//go:build !safe && !purego && !race && !asan && !msan && (amd64 || arm64)

package wire

import (
	"encoding/binary"
	"math"
	"testing"

	"github.com/stretchr/testify/require"
)

func checkWordMasks(
	t *testing.T, name string, enabled bool, block int, masks func([]byte, uint32) (uint32, uint32),
) {
	t.Helper()

	t.Run(name, func(t *testing.T) {
		if !enabled {
			t.Skip("vector kernel unavailable")
		}
		storage := make([]byte, 3*block+12)
		for _, limit := range []uint32{0, 1, math.MaxInt32, 1 << 31, math.MaxUint32} {
			for _, align := range []int{0, 1, 3} {
				for _, size := range []int{0, 1, block - 1, block, block + 7, 3*block + 5} {
					table := storage[align : align+size]
					values := [...]uint32{0, limit, 0, 1 << 31, 0, math.MaxUint32, 1}
					for word := range len(table) / 4 {
						value := values[(word+word/24)%len(values)]
						binary.LittleEndian.PutUint32(table[word*4:], value)
					}
					wantWithin, wantZero := referenceWordMasks(table, block, limit)
					within, zero := masks(table, limit)
					require.Equal(t, wantWithin, within, "size %d offset %d limit %#x within", size, align, limit)
					require.Equal(t, wantZero, zero, "size %d offset %d limit %#x zero", size, align, limit)
				}
			}
		}

		table := storage[1 : 1+2*block]
		clear(table)
		for word := range len(table) / 4 {
			lane := table[word*4:][:4]
			binary.LittleEndian.PutUint32(lane, math.MaxUint32)
			want := uint32(0xffffff) &^ (1 << (word % 24))
			within, zero := masks(table, 0)
			require.Equal(t, want, within, "word %d within", word)
			require.Equal(t, want, zero, "word %d zero", word)
			clear(lane)
		}
	})
}

func referenceWordMasks(table []byte, block int, limit uint32) (uint32, uint32) {
	within, zero := uint32(0xffffff), uint32(0xffffff)
	for word := range len(table) / block * (block / 4) {
		value := binary.LittleEndian.Uint32(table[word*4:])
		bit := uint32(1) << (word % 24)
		if value > limit {
			within &^= bit
		}
		if value != 0 {
			zero &^= bit
		}
	}
	return within, zero
}

func TestVerifiedRecordPrefixBoundaries(t *testing.T) {
	t.Parallel()

	for _, size := range []int{minVectorBytes - 1, minVectorBytes, minVectorBytes + 5} {
		checkVerifiedRecordPrefix(t, size)
	}
}

func checkVerifiedRecordPrefix(t *testing.T, size int) {
	t.Helper()

	const (
		limit   = 1 << 31
		bounded = 1 << 23
		padding = 1
		high    = 0xff000000
	)
	table := make([]byte, size+3)[3:]
	want := expectedVerifiedRecordPrefix(size)
	if want != 0 {
		for offset := 0; offset < want; offset += RecordBlockSize {
			binary.LittleEndian.PutUint32(table[offset+4:], math.MaxUint32)
			binary.LittleEndian.PutUint32(table[offset+23*4:], limit)
		}
		for offset := want; offset < size; offset++ {
			table[offset] = 0xff
		}
	}
	require.Equal(t, want, verifiedRecordBlockPrefix(table, limit, bounded|high, padding|high), "valid table of %d bytes", size)
	if want == 0 {
		return
	}
	last := table[want-RecordBlockSize : want]
	binary.LittleEndian.PutUint32(last[23*4:], limit+1)
	require.Zero(t, verifiedRecordBlockPrefix(table, limit, bounded, padding), "out-of-bounds word in final block of %d bytes", size)
	binary.LittleEndian.PutUint32(last[23*4:], limit)
	binary.LittleEndian.PutUint32(last, 1)
	require.Zero(t, verifiedRecordBlockPrefix(table, limit, bounded, padding), "nonzero padding in final block of %d bytes", size)
}

func TestVerifiedRecordPrefixAllocations(t *testing.T) {
	table := make([]byte, 48*RecordBlockSize)
	require.Zero(t, testing.AllocsPerRun(5, func() {
		_ = verifiedRecordBlockPrefix(table, 1, 1<<23, 1)
	}))
}
