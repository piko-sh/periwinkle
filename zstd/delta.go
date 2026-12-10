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

// deltaEncodeBytes replaces data[1:] in place with wrapping byte differences.
//
// Takes data ([]byte) which supplies one transposed column in row order.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
//rocq:agrees reference=linux/amd64@default claim=P-ZSTD-SIMD
func deltaEncodeBytes(data []byte) {
	if deltaEncodeSIMD(data) {
		return
	}
	deltaEncodeBytesGo(data)
}

// deltaDecodeBytes restores data[1:] in place via wrapping byte prefix sums.
//
// Takes data ([]byte) which holds one delta-encoded column in row order.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
//rocq:agrees reference=linux/amd64@default claim=P-ZSTD-SIMD
func deltaDecodeBytes(data []byte) {
	if deltaDecodeSIMD(data) {
		return
	}
	deltaDecodeBytesGo(data)
}

// deltaEncodeBytesGo computes wrapping byte differences in place in Go.
//
// Takes data ([]byte) which supplies one transposed column in row order.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
//rocq:nopanic claim=P-ZSTD-SIMD
//rocq:terminates claim=P-ZSTD-SIMD
//rocq:proof rocq/proofs/deltaEncodeBytesGo.v#deltaEncodeBytesGo_contract
func deltaEncodeBytesGo(data []byte) {
	for index := len(data) - 1; index > 0; index-- {
		data[index] -= data[index-1]
	}
}

// deltaDecodeBytesGo restores wrapping byte prefix sums in place in Go.
//
// Takes data ([]byte) which holds one delta-encoded column in row order.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
//rocq:nopanic claim=P-ZSTD-SIMD
//rocq:terminates claim=P-ZSTD-SIMD
//rocq:proof rocq/proofs/deltaDecodeBytesGo.v#deltaDecodeBytesGo_contract
func deltaDecodeBytesGo(data []byte) {
	for index := 1; index < len(data); index++ {
		data[index] += data[index-1]
	}
}
