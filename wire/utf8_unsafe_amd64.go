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

package wire

const (
	// minUTF8AVX512Bytes requires at least two ZMM vectors so 64-byte strings stay on AVX2.
	minUTF8AVX512Bytes = 2 * avx512Width
)

// validateUTF8 checks whether data holds valid UTF-8 and whether every byte is ASCII.
//
// Takes data ([]byte) which holds the bytes to check.
//
// Returns valid (bool) which reports whether data is valid UTF-8.
// Returns allASCII (bool) which is true when valid is true and every byte is below 0x80.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
//rocq:borrows data claim=P-SLAB-STRING
func validateUTF8(data []byte) (valid, allASCII bool) {
	if len(data) < avx2Width || wordVectorWidth < avx2Width {
		return validateUTF8Pure(data)
	}
	if wordAVX512BW && len(data) >= minUTF8AVX512Bytes {
		return utf8ValidateAVX512(data)
	}
	return utf8ValidateAVX2(data)
}

// utf8ValidateAVX2 validates at least 32 bytes of UTF-8 with AVX2 instructions.
//
// Takes data ([]byte) which holds at least 32 bytes to check.
//
// Returns valid (bool) which reports whether data is valid UTF-8.
// Returns allASCII (bool) which is true when valid is true and every byte is below 0x80.
//
//go:noescape
func utf8ValidateAVX2(data []byte) (valid, allASCII bool)

// utf8ValidateAVX512 validates at least 64 bytes of UTF-8 with AVX-512BW instructions.
//
// Takes data ([]byte) which holds at least 64 bytes to check.
//
// Returns valid (bool) which reports whether data is valid UTF-8.
// Returns allASCII (bool) which is true when valid is true and every byte is below 0x80.
//
//go:noescape
func utf8ValidateAVX512(data []byte) (valid, allASCII bool)
