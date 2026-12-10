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

//go:build safe || purego || race || asan || msan || (!amd64 && !arm64)

package wire

import (
	"encoding/binary"
	"math"
)

const (
	// scalar32Bytes gives the wire width of a 32-bit number.
	scalar32Bytes = 4

	// scalar64Bytes gives the wire width of a 64-bit number.
	scalar64Bytes = 8

	// int32Block groups four integers under one pair of bounds checks.
	int32Block = 4

	// int32BlockBytes counts the bytes in one group of integers.
	int32BlockBytes = int32Block * scalar32Bytes
)

// putScalarVector encodes numbers explicitly in little-endian order.
//
// Takes destination ([]byte) which receives the wire bytes.
// Takes source ([]T) which supplies the numbers.
//
// Returns error which is ErrTruncated, before any write, for an undersized destination.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func putScalarVector[T VectorNumber](destination []byte, source []T) error {
	if len(source) > len(destination)/scalarVectorWidth[T]() {
		return ErrTruncated
	}
	switch values := any(source).(type) {
	case []uint8:
		copy(destination, values)
	case []int8:
		for index, value := range source {
			destination[index] = byte(value)
		}
	case []uint16, []int16:
		for index, value := range source {
			binary.LittleEndian.PutUint16(destination[2*index:2*index+2], uint16(value))
		}
	case []uint32:
		putInt32Vector(destination, values)
	case []int32:
		putInt32Vector(destination, values)
	case []uint64, []int64:
		for index, value := range source {
			offset := scalar64Bytes * index
			binary.LittleEndian.PutUint64(destination[offset:offset+scalar64Bytes], uint64(value))
		}
	case []float32:
		for index, value := range values {
			offset := scalar32Bytes * index
			binary.LittleEndian.PutUint32(destination[offset:offset+scalar32Bytes], math.Float32bits(value))
		}
	case []float64:
		for index, value := range values {
			offset := scalar64Bytes * index
			binary.LittleEndian.PutUint64(destination[offset:offset+scalar64Bytes], math.Float64bits(value))
		}
	}
	return nil
}

// readScalarVector decodes exactly the bytes needed to fill destination.
//
// Takes destination ([]T) which receives the numbers.
// Takes source ([]byte) which supplies the wire bytes.
//
// Returns error which is ErrTruncated, before any write, for an undersized source.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func readScalarVector[T VectorNumber](destination []T, source []byte) error {
	if len(destination) > len(source)/scalarVectorWidth[T]() {
		return ErrTruncated
	}
	switch values := any(destination).(type) {
	case []uint8:
		copy(values, source)
	case []int8:
		for index := range destination {
			destination[index] = T(source[index])
		}
	case []uint16, []int16:
		for index := range destination {
			destination[index] = T(binary.LittleEndian.Uint16(source[2*index : 2*index+2]))
		}
	case []uint32:
		readInt32Vector(values, source)
	case []int32:
		readInt32Vector(values, source)
	case []uint64, []int64:
		for index := range destination {
			offset := scalar64Bytes * index
			destination[index] = T(binary.LittleEndian.Uint64(source[offset : offset+scalar64Bytes]))
		}
	case []float32:
		for index := range values {
			offset := scalar32Bytes * index
			values[index] = math.Float32frombits(binary.LittleEndian.Uint32(source[offset : offset+scalar32Bytes]))
		}
	case []float64:
		for index := range values {
			offset := scalar64Bytes * index
			values[index] = math.Float64frombits(binary.LittleEndian.Uint64(source[offset : offset+scalar64Bytes]))
		}
	}
	return nil
}

// putInt32Vector writes signed or unsigned words in little-endian order.
//
// Takes destination ([]byte) which has room for four bytes per integer.
// Takes source ([]T) which supplies the integers.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func putInt32Vector[T int32 | uint32](destination []byte, source []T) {
	const last = int32Block - 1
	for len(destination) >= int32BlockBytes && len(source) >= int32Block {
		binary.LittleEndian.PutUint32(destination, uint32(source[0]))
		binary.LittleEndian.PutUint32(destination[scalar32Bytes:], uint32(source[1]))
		binary.LittleEndian.PutUint32(destination[2*scalar32Bytes:], uint32(source[2]))
		binary.LittleEndian.PutUint32(destination[last*scalar32Bytes:], uint32(source[last]))
		destination = destination[int32BlockBytes:]
		source = source[int32Block:]
	}
	for index, value := range source {
		offset := scalar32Bytes * index
		binary.LittleEndian.PutUint32(destination[offset:offset+scalar32Bytes], uint32(value))
	}
}

// readInt32Vector reads signed or unsigned words in little-endian order.
//
// Takes destination ([]T) which receives one integer per slot.
// Takes source ([]byte) which holds at least four bytes per slot.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func readInt32Vector[T int32 | uint32](destination []T, source []byte) {
	const last = int32Block - 1
	for len(destination) >= int32Block && len(source) >= int32BlockBytes {
		destination[0] = T(binary.LittleEndian.Uint32(source))
		destination[1] = T(binary.LittleEndian.Uint32(source[scalar32Bytes:]))
		destination[2] = T(binary.LittleEndian.Uint32(source[2*scalar32Bytes:]))
		destination[last] = T(binary.LittleEndian.Uint32(source[last*scalar32Bytes:]))
		destination = destination[int32Block:]
		source = source[int32BlockBytes:]
	}
	for index := range destination {
		offset := scalar32Bytes * index
		destination[index] = T(binary.LittleEndian.Uint32(source[offset : offset+scalar32Bytes]))
	}
}

// scalarVectorWidth gives the wire byte width of one vector element.
//
// Returns int which is 1, 2, 4 or 8.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-PERF-ZEROALLOC
func scalarVectorWidth[T VectorNumber]() int {
	var zero T
	switch any(zero).(type) {
	case int8, uint8:
		return 1
	case int16, uint16:
		return 2
	case int32, uint32, float32:
		return scalar32Bytes
	default:
		return scalar64Bytes
	}
}
