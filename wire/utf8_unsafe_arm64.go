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

package wire

const (
	// neonUTF8Width gives the byte width of one NEON UTF-8 validation vector.
	neonUTF8Width = 16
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
	if len(data) < neonUTF8Width || !useNEON {
		return validateUTF8Pure(data)
	}
	return utf8ValidateNEON(data)
}

// utf8ValidateNEON validates at least 16 bytes of UTF-8 with NEON instructions.
//
// Takes data ([]byte) which holds at least 16 bytes to check.
//
// Returns valid (bool) which reports whether data is valid UTF-8.
// Returns allASCII (bool) which is true when valid is true and every byte is below 0x80.
//
//go:noescape
func utf8ValidateNEON(data []byte) (valid, allASCII bool)
