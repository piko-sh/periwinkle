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

const (
	// deltaSIMDBlock sets the smallest block size in bytes for AVX2.
	deltaSIMDBlock = 16

	// deltaAVX512Block sets the smallest block size in bytes for AVX-512BW.
	deltaAVX512Block = 64
)

// deltaEncodeSIMD computes wrapping byte differences in place using AVX-512BW or AVX2.
//
// Takes data ([]byte) which supplies one transposed column in row order.
//
// Returns bool which reports whether SIMD processed the column.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func deltaEncodeSIMD(data []byte) bool {
	if !useAVX2 || len(data) < deltaSIMDBlock {
		return false
	}
	if useAVX512BW && len(data) >= deltaAVX512Block {
		full := len(data) &^ (deltaAVX512Block - 1)
		tail := data[full:]
		tailAligned := len(tail) &^ (deltaSIMDBlock - 1)
		for index := len(data) - 1; index >= full+tailAligned; index-- {
			data[index] -= data[index-1]
		}
		if tailAligned > 0 {
			previous := data[full-1]
			deltaEncodeAVX2(tail[:tailAligned])
			tail[0] -= previous
		}
		deltaEncodeAVX512(data[:full])
		return true
	}
	full := len(data) &^ (deltaSIMDBlock - 1)
	for index := len(data) - 1; index >= full; index-- {
		data[index] -= data[index-1]
	}
	deltaEncodeAVX2(data[:full])
	return true
}

// deltaDecodeSIMD computes wrapping byte prefix sums in place using AVX-512BW or AVX2.
//
// Takes data ([]byte) which holds one delta-encoded column in row order.
//
// Returns bool which reports whether SIMD processed the column.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func deltaDecodeSIMD(data []byte) bool {
	if !useAVX2 || len(data) < deltaSIMDBlock {
		return false
	}
	if useAVX512BW && len(data) >= deltaAVX512Block {
		full := len(data) &^ (deltaAVX512Block - 1)
		deltaDecodeAVX512(data[:full])
		tail := data[full:]
		tailAligned := len(tail) &^ (deltaSIMDBlock - 1)
		if tailAligned > 0 {
			tail[0] += data[full-1]
			deltaDecodeAVX2(tail[:tailAligned])
		}
		for index := full + tailAligned; index < len(data); index++ {
			data[index] += data[index-1]
		}
		return true
	}
	full := len(data) &^ (deltaSIMDBlock - 1)
	deltaDecodeAVX2(data[:full])
	for index := full; index < len(data); index++ {
		data[index] += data[index-1]
	}
	return true
}

// deltaEncodeAVX2 replaces each byte after the first with its wrapping difference from
// the previous byte.
//
// The length must be a nonzero multiple of 16. The assembly kernel does not check bounds.
//
// Takes data ([]byte) which holds the column bytes to transform in place.
//
//go:noescape
func deltaEncodeAVX2(data []byte)

// deltaDecodeAVX2 restores the column with wrapping byte prefix sums.
//
// The length must be a nonzero multiple of 16. The assembly kernel does not check bounds.
//
// Takes data ([]byte) which holds the delta bytes to restore in place.
//
//go:noescape
func deltaDecodeAVX2(data []byte)

// deltaEncodeAVX512 replaces each byte after the first with its wrapping difference from
// the previous byte using 64-byte AVX-512BW blocks.
//
// The length must be a nonzero multiple of 64. The assembly kernel does not check bounds.
//
// Takes data ([]byte) which holds the column bytes to transform in place.
//
//go:noescape
func deltaEncodeAVX512(data []byte)

// deltaDecodeAVX512 restores the column with wrapping byte prefix sums using 64-byte
// AVX-512BW blocks.
//
// The length must be a nonzero multiple of 64. The assembly kernel does not check bounds.
//
// Takes data ([]byte) which holds the delta bytes to restore in place.
//
//go:noescape
func deltaDecodeAVX512(data []byte)
