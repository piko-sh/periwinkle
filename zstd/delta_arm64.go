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

//go:build !safe && !purego && !race && !asan && !msan && arm64

package zstd

const (
	// deltaSIMDBlock sets the smallest block size in bytes for NEON.
	deltaSIMDBlock = 16
)

// deltaEncodeSIMD computes wrapping byte differences in place using NEON.
//
// Takes data ([]byte) which supplies one transposed column in row order.
//
// Returns bool which reports whether NEON processed the column.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func deltaEncodeSIMD(data []byte) bool {
	if !useNEON || len(data) < deltaSIMDBlock {
		return false
	}
	full := len(data) &^ (deltaSIMDBlock - 1)
	for index := len(data) - 1; index >= full; index-- {
		data[index] -= data[index-1]
	}
	deltaEncodeNEON(data[:full])
	return true
}

// deltaDecodeSIMD computes wrapping byte prefix sums in place using NEON.
//
// Takes data ([]byte) which holds one delta-encoded column in row order.
//
// Returns bool which reports whether NEON processed the column.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func deltaDecodeSIMD(data []byte) bool {
	if !useNEON || len(data) < deltaSIMDBlock {
		return false
	}
	full := len(data) &^ (deltaSIMDBlock - 1)
	deltaDecodeNEON(data[:full])
	for index := full; index < len(data); index++ {
		data[index] += data[index-1]
	}
	return true
}

// deltaEncodeNEON replaces each byte after the first with its wrapping difference from
// the previous byte.
//
// The length must be a nonzero multiple of 16. The assembly kernel does not check bounds.
//
// Takes data ([]byte) which holds the column bytes to transform in place.
//
//go:noescape
func deltaEncodeNEON(data []byte)

// deltaDecodeNEON restores the column with wrapping byte prefix sums.
//
// The length must be a nonzero multiple of 16. The assembly kernel does not check bounds.
//
// Takes data ([]byte) which holds the delta bytes to restore in place.
//
//go:noescape
func deltaDecodeNEON(data []byte)
