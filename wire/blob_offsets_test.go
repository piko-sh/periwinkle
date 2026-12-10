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
	"fmt"
	"math"
	"testing"

	"github.com/stretchr/testify/require"
)

func blobOffsetsForTest(count int) []byte {
	return make([]byte, (count+1)*int(slabEntrySize)+1)[1:]
}

func putBlobOffset(offsets []byte, index int, value uint32) {
	binary.LittleEndian.PutUint32(offsets[index*int(slabEntrySize):], value)
}

func getBlobOffset(offsets []byte, index int) uint32 {
	return binary.LittleEndian.Uint32(offsets[index*int(slabEntrySize):])
}

func blobOffsetPairsValid(offsets []byte, maxEntryBytes uint32) bool {
	const entrySize = int(slabEntrySize)
	previous := binary.LittleEndian.Uint32(offsets)
	for part := offsets[entrySize:]; len(part) >= entrySize; part = part[entrySize:] {
		end := binary.LittleEndian.Uint32(part)
		if end <= previous || uint64(end)-uint64(previous) > uint64(maxEntryBytes) {
			return false
		}
		previous = end
	}
	return true
}

func checkBlobOffsetKernel(
	t *testing.T,
	name string,
	available bool,
	lanes int,
	check func([]byte, uint32) bool,
) {
	t.Helper()
	t.Run(name, func(t *testing.T) {
		if !available {
			t.Skip("vector checks disabled or unavailable")
		}
		for _, count := range []int{lanes, 3 * lanes} {
			offsets := blobOffsetsForTest(count)
			for index := 1; index <= count; index++ {
				putBlobOffset(offsets, index, math.MaxInt32-5+uint32(2*index))
			}
			for _, limit := range []uint32{0, 1, 2, math.MaxInt32, math.MaxUint32} {
				want := blobOffsetPairsValid(offsets, limit)
				require.Equal(t, want, check(offsets, limit), "count=%d limit=%d", count, limit)
			}
			for index := range count + 1 {
				putBlobOffset(offsets, index, math.MaxUint32-uint32(2*(count-index)))
			}
			require.True(t, check(offsets, 2), "valid high offsets were rejected")
			for index := 1; index < count; index++ {
				original := getBlobOffset(offsets, index)
				putBlobOffset(offsets, index, original+1)
				require.False(t, check(offsets, 2), "count=%d lane=%d: failed to detect an oversized entry", count, index)
				require.True(t, check(offsets, 3), "count=%d lane=%d: rejected entry within limit", count, index)
				putBlobOffset(offsets, index, original)
			}
			for index := 1; index <= count; index++ {
				original := getBlobOffset(offsets, index)
				previous := getBlobOffset(offsets, index-1)
				for _, offset := range []uint32{0, previous, previous - 1, previous + 3, math.MaxUint32} {
					putBlobOffset(offsets, index, offset)
					for _, limit := range []uint32{math.MaxInt32, math.MaxUint32} {
						want := blobOffsetPairsValid(offsets, limit)
						require.Equal(t, want, check(offsets, limit), "count=%d lane=%d offset=%d limit=%d", count, index, offset, limit)
					}
				}
				putBlobOffset(offsets, index, original)
			}
		}
	})
}

func blobOffsets16ForTest(count int) []byte {
	return make([]byte, (count+1)*int(slabEntrySize16)+1)[1:]
}

func putBlobOffset16(offsets []byte, index int, value uint16) {
	binary.LittleEndian.PutUint16(offsets[index*int(slabEntrySize16):], value)
}

func getBlobOffset16(offsets []byte, index int) uint16 {
	return binary.LittleEndian.Uint16(offsets[index*int(slabEntrySize16):])
}

func blobOffsetPairs16Valid(offsets []byte, maxEntryBytes uint32) bool {
	const entrySize = int(slabEntrySize16)
	previous := binary.LittleEndian.Uint16(offsets)
	for part := offsets[entrySize:]; len(part) >= entrySize; part = part[entrySize:] {
		end := binary.LittleEndian.Uint16(part)
		if end <= previous || uint32(end)-uint32(previous) > maxEntryBytes {
			return false
		}
		previous = end
	}
	return true
}

func checkBlobOffset16Kernel(
	t *testing.T,
	name string,
	available bool,
	lanes int,
	check func([]byte, uint32) bool,
) {
	t.Helper()
	t.Run(name, func(t *testing.T) {
		if !available {
			t.Skip("vector checks disabled or unavailable")
		}
		for _, count := range []int{lanes, 3 * lanes} {
			offsets := blobOffsets16ForTest(count)
			putBlobOffset16(offsets, 0, math.MaxInt16-5)
			for index := 1; index <= count; index++ {
				putBlobOffset16(offsets, index, math.MaxInt16-5+uint16(2*index))
			}
			for _, limit := range []uint32{0, 1, 2, math.MaxInt16, math.MaxUint16} {
				want := blobOffsetPairs16Valid(offsets, limit)
				require.Equal(t, want, check(offsets, limit), "count=%d limit=%d", count, limit)
			}
			for index := range count + 1 {
				putBlobOffset16(offsets, index, math.MaxUint16-uint16(2*(count-index)))
			}
			require.True(t, check(offsets, 2), "valid high 16-bit offsets were rejected")
			for index := 1; index < count; index++ {
				original := getBlobOffset16(offsets, index)
				putBlobOffset16(offsets, index, original+1)
				require.False(t, check(offsets, 2), "count=%d lane=%d: failed to detect oversized entry", count, index)
				require.True(t, check(offsets, 3), "count=%d lane=%d: rejected entry within limit", count, index)
				putBlobOffset16(offsets, index, original)
			}
			for index := 1; index <= count; index++ {
				original := getBlobOffset16(offsets, index)
				previous := getBlobOffset16(offsets, index-1)
				for _, offset := range []uint16{0, previous, previous - 1, previous + 3, math.MaxUint16} {
					putBlobOffset16(offsets, index, offset)
					for _, limit := range []uint32{math.MaxInt16, math.MaxUint16} {
						want := blobOffsetPairs16Valid(offsets, limit)
						require.Equal(t, want, check(offsets, limit), "count=%d lane=%d offset=%d limit=%d", count, index, offset, limit)
					}
				}
				putBlobOffset16(offsets, index, original)
			}
		}
	})
}

func TestBlobOffsetsValidatesWholeTable(t *testing.T) {
	if expectedVerifiedRecordPrefix(8192) == 0 {
		t.Skip("vector checks disabled or unavailable")
	}
	for _, count := range []int{64, 65, 71, 128, 1024, 1025, 1038} {
		offsets := blobOffsetsForTest(count)
		for index := 1; index <= count; index++ {
			putBlobOffset(offsets, index, uint32(3*index))
		}
		length := uint32(count * 3)
		require.True(t, validBlobOffsets(offsets, length, 3), "valid table with %d offsets was rejected", count)
		for _, limit := range []uint32{0, 1, 2} {
			require.False(t, validBlobOffsets(offsets, length, limit), "count=%d: accepted length limit %d", count, limit)
		}
		require.False(t, validBlobOffsets(offsets, length-1, math.MaxUint32), "count=%d", count)
		require.False(t, validBlobOffsets(offsets, length+1, math.MaxUint32), "count=%d", count)
		require.False(t, validBlobOffsets(offsets[:len(offsets)-1], length, math.MaxUint32), "count=%d", count)
		for _, index := range []int{0, 1, 7, 8, 15, 16, count - 1, count} {
			original := getBlobOffset(offsets, index)
			putBlobOffset(offsets, index, original+1)
			require.False(t, validBlobOffsets(offsets, length, 3), "count=%d: accepted invalid offset at %d", count, index)
			putBlobOffset(offsets, index, original)
		}
	}
}

func TestBlobOffsets16ValidatesWholeTable(t *testing.T) {
	if expectedVerifiedRecordPrefix(8192) == 0 {
		t.Skip("vector checks disabled or unavailable")
	}
	for _, count := range []int{32, 33, 47, 64, 256, 1024, 1039} {
		offsets := blobOffsets16ForTest(count)
		for index := 1; index <= count; index++ {
			putBlobOffset16(offsets, index, uint16(3*index))
		}
		length := uint16(count * 3)
		require.True(t, validBlobOffsets16(offsets, length, 3), "valid 16-bit table with %d offsets was rejected", count)
		for _, limit := range []uint16{0, 1, 2} {
			require.False(t, validBlobOffsets16(offsets, length, limit), "count=%d: accepted length limit %d", count, limit)
		}
		require.False(t, validBlobOffsets16(offsets, length-1, math.MaxUint16), "count=%d", count)
		require.False(t, validBlobOffsets16(offsets, length+1, math.MaxUint16), "count=%d", count)
		require.False(t, validBlobOffsets16(offsets[:len(offsets)-1], length, math.MaxUint16), "count=%d", count)
		for _, index := range []int{0, 1, 15, 16, count - 1, count} {
			original := getBlobOffset16(offsets, index)
			putBlobOffset16(offsets, index, original+1)
			require.False(t, validBlobOffsets16(offsets, length, 3), "count=%d: accepted invalid 16-bit offset at %d", count, index)
			putBlobOffset16(offsets, index, original)
		}
	}
}

func TestVectorBlobOffsetsShort(t *testing.T) {
	offsets := blobOffsetsForTest(8)
	for size := range len(offsets) {
		require.Zero(t, vectorBlobOffsets(offsets[:size:size], math.MaxUint32), "size=%d", size)
	}
	offsets16 := blobOffsets16ForTest(16)
	for size := range len(offsets16) {
		require.Zero(t, vectorBlobOffsets16(offsets16[:size:size], math.MaxUint16), "size16=%d", size)
	}
}

func TestBlobOffsetsShortAndAllocations(t *testing.T) {
	short := blobOffsetsForTest(63)
	for index := range 64 {
		putBlobOffset(short, index, uint32(index))
	}
	require.False(t, validBlobOffsets(nil, 0, 1))
	require.False(t, validBlobOffsets(short, 63, 1))

	short16 := blobOffsets16ForTest(31)
	for index := range 32 {
		putBlobOffset16(short16, index, uint16(index))
	}
	require.False(t, validBlobOffsets16(nil, 0, 1))
	require.False(t, validBlobOffsets16(short16, 31, 1))

	offsets := blobOffsetsForTest(4097)
	for index := range 4098 {
		putBlobOffset(offsets, index, uint32(index))
	}
	require.Zero(t, testing.AllocsPerRun(20, func() {
		_ = validBlobOffsets(offsets, 4097, 1)
	}))

	offsets16 := blobOffsets16ForTest(1025)
	for index := range 1026 {
		putBlobOffset16(offsets16, index, uint16(index))
	}
	require.Zero(t, testing.AllocsPerRun(20, func() {
		_ = validBlobOffsets16(offsets16, 1025, 1)
	}))
}

func TestBlobOffsetsReplayInEntryOrder(t *testing.T) {
	const count = 1025
	const size = 8
	limits := DefaultVerifyLimits(WithMaxBlobBytes(size + 1))
	for _, test := range []struct {
		want error
		edit func([]byte)
		name string
	}{
		{
			name: "length before later bounds",
			edit: func(slab []byte) {
				putBlobOffset(slab, 2, 2*size+2)
				putBlobOffset(slab, count-1, (count-2)*size)
			},
			want: ErrLimitExceeded,
		},
		{
			name: "bounds before length",
			edit: func(slab []byte) {
				putBlobOffset(slab, 1, math.MaxUint32)
			},
			want: ErrBoundsViolation,
		},
		{
			name: "tail length",
			edit: func(slab []byte) {
				putBlobOffset(slab, count-1, (count-1)*size-2)
			},
			want: ErrLimitExceeded,
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			slab := makeBlobSlab(count, size)
			test.edit(slab)
			require.ErrorIs(t, VerifyBlobSlabLimits(slab, count, &limits), test.want)
		})
	}
}

func BenchmarkVerifyBlobOffsets16(b *testing.B) {
	for _, count := range []int{64, 256, 1024, 4096} {
		offsets := blobOffsets16ForTest(count)
		for index := 1; index <= count; index++ {
			putBlobOffset16(offsets, index, uint16(index*8))
		}
		length := uint16(count * 8)
		b.Run(fmt.Sprintf("%dEntries", count), func(b *testing.B) {
			b.SetBytes(int64(len(offsets)))
			b.ReportAllocs()
			for b.Loop() {
				if !validBlobOffsets16(offsets, length, 8) {
					b.Fatal("expected valid 16-bit offsets")
				}
			}
		})
	}
}
