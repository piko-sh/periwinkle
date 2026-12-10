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

// putScalarVector copies the native bytes of a little-endian vector.
//
// Takes destination ([]byte) which receives the wire bytes.
// Takes source ([]T) which supplies the numbers.
//
// Returns error which is ErrTruncated, before any write, for an undersized destination.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func putScalarVector[T VectorNumber](destination []byte, source []T) error {
	data := vectorBytes(source)
	if len(data) > len(destination) {
		return ErrTruncated
	}
	copy(destination, data)
	return nil
}

// readScalarVector copies little-endian wire bytes into native numeric storage.
//
// Takes destination ([]T) which receives the numbers.
// Takes source ([]byte) which supplies the wire bytes.
//
// Returns error which is ErrTruncated, before any write, for an undersized source.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func readScalarVector[T VectorNumber](destination []T, source []byte) error {
	data := vectorBytes(destination)
	if len(data) > len(source) {
		return ErrTruncated
	}
	copy(data, source)
	return nil
}
