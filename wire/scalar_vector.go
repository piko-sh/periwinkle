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

// VectorNumber lists the built-in numbers that occupy one fixed-width vector slot.
type VectorNumber interface {
	int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | float32 | float64
}

// PutScalarVector copies source into the start of destination in little-endian order.
//
// The copy preserves all floating-point bits, including negative zero and NaN payloads.
// Extra destination bytes stay unchanged. The slices must not overlap.
//
// Takes destination ([]byte) which receives the wire bytes.
// Takes source ([]T) which supplies the numbers in vector order.
//
// Returns error which is ErrTruncated, before any write, when the vector does not fit.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func PutScalarVector[T VectorNumber](destination []byte, source []T) error {
	return putScalarVector(destination, source)
}

// ReadVerifiedScalarVector copies verified little-endian numbers into destination.
//
// The slices must not overlap. The copy preserves all floating-point bits. If source is
// too short, the function clears the entire destination.
//
// Takes destination ([]T) which receives the decoded numbers.
// Takes source ([]byte) which supplies at least len(destination) verified elements.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-PERF-ZEROALLOC
func ReadVerifiedScalarVector[T VectorNumber](destination []T, source []byte) {
	if readScalarVector(destination, source) != nil {
		clear(destination)
	}
}

// ReadScalarVector fills destination with little-endian numbers from source.
//
// The copy preserves all floating-point bits and ignores trailing bytes. The slices must
// not overlap.
//
// Takes destination ([]T) which receives the decoded numbers.
// Takes source ([]byte) which supplies the wire bytes at any alignment.
//
// Returns error which is ErrTruncated, before any write, when source holds too few bytes.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func ReadScalarVector[T VectorNumber](destination []T, source []byte) error {
	return readScalarVector(destination, source)
}
