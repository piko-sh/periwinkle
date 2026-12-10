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

package wire

import (
	"bytes"
	"encoding/binary"
	"math"
	"strconv"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestScalarVector(t *testing.T) {
	checkScalarVector(t, []int8{math.MinInt8, -1, 0, math.MaxInt8})
	checkScalarVector(t, []byte{0, 1, math.MaxUint8})
	checkScalarVector(t, []int16{math.MinInt16, -129, 0, math.MaxInt16})
	checkScalarVector(t, []uint16{0, 0x1122, math.MaxUint16})
	checkScalarVector(t, []int32{math.MinInt32, -32769, 0, math.MaxInt32, -1})
	type word = uint32
	words := []word{0, 0x11223344, math.MaxUint32, 1, 2, 3, 4, 5, 6, 7, 8}
	for length := 1; length <= len(words); length++ {
		checkScalarVector(t, words[:length])
	}
	checkScalarVector(t, []int64{math.MinInt64, -2147483649, 0, math.MaxInt64})
	checkScalarVector(t, []uint64{0, 0x1122334455667788, math.MaxUint64})
	checkScalarVector(t, []float32{math.Float32frombits(negativeZero32Bits), 1.5, math.Float32frombits(0x7f800001)})
	checkScalarVector(t, []float64{math.Inf(-1), math.Copysign(0, -1), 1.5, math.Float64frombits(0xfff0000000000001)})
}

func checkScalarVector[T VectorNumber](t *testing.T, values []T) {
	t.Helper()

	require.NoError(t, PutScalarVector[T](nil, nil))
	require.NoError(t, ReadScalarVector[T](nil, nil))
	want, err := binary.Append(nil, binary.LittleEndian, values)
	require.NoError(t, err)
	decoded := make([]T, len(values))
	for prefix := range 8 {
		buffer := bytes.Repeat([]byte{0xed}, prefix+len(want)+1)
		require.NoError(t, PutScalarVector(buffer[prefix:], values))
		require.Equal(t, bytes.Repeat([]byte{0xed}, prefix), buffer[:prefix])
		require.Equal(t, want, buffer[prefix:prefix+len(want)])
		require.Equal(t, byte(0xed), buffer[len(buffer)-1])
		require.NoError(t, ReadScalarVector(decoded, buffer[prefix:]))
		clear(buffer)
		got, appendErr := binary.Append(nil, binary.LittleEndian, decoded)
		require.NoError(t, appendErr)
		require.Equal(t, want, got)
	}
	short := bytes.Repeat([]byte{0xed}, len(want))
	require.ErrorIs(t, PutScalarVector(short[:len(short)-1], values), ErrTruncated)
	require.Equal(t, bytes.Repeat([]byte{0xed}, len(short)), short)
	sentinel := make([]T, len(values))
	for index := range sentinel {
		sentinel[index] = T(42)
	}
	copy(decoded, sentinel)
	require.ErrorIs(t, ReadScalarVector(decoded, want[:len(want)-1]), ErrTruncated)
	require.Equal(t, sentinel, decoded)
	assertZeroAllocations(t, "PutScalarVector", func() { _ = PutScalarVector(short, values) })
	assertZeroAllocations(t, "ReadScalarVector", func() { _ = ReadScalarVector(decoded, short) })
}

func BenchmarkScalarVector(b *testing.B) {
	for _, count := range []int{1, 64, 4096, 65536} {
		b.Run(strconv.Itoa(count), func(b *testing.B) {
			values := make([]uint32, count)
			for index := range values {
				values[index] = uint32(index + 1)
			}
			data := make([]byte, binary.Size(values)+1)[1:]
			if err := PutScalarVector(data, values); err != nil {
				require.NoError(b, err)
			}
			b.Run("Write", func(b *testing.B) {
				b.SetBytes(int64(len(data)))
				b.ReportAllocs()
				for b.Loop() {
					_ = PutScalarVector(data, values)
				}
			})
			b.Run("Read", func(b *testing.B) {
				b.SetBytes(int64(len(data)))
				b.ReportAllocs()
				for b.Loop() {
					_ = ReadScalarVector(values, data)
				}
			})
		})
	}
}

func TestReadVerifiedScalarVector(t *testing.T) {
	source := []byte{1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0}

	destination := make([]uint32, 3)
	ReadVerifiedScalarVector(destination, source)
	require.Equal(t, []uint32{1, 2, 3}, destination)

	stale := []uint32{9, 9, 9, 9}
	ReadVerifiedScalarVector(stale, source)
	require.Equal(t, []uint32{0, 0, 0, 0}, stale, "a short source must zero every element instead of leaving stale values")

	empty := []float64{}
	ReadVerifiedScalarVector(empty, nil)
	require.Empty(t, empty)

	allocations := testing.AllocsPerRun(100, func() {
		ReadVerifiedScalarVector(destination, source)
	})
	require.Zero(t, allocations)
}
