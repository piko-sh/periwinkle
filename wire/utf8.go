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
	"encoding/binary"
	"unicode/utf8"
)

const (
	// utf8ASCIIWordMask selects the high bit of every byte in a 64-bit word.
	utf8ASCIIWordMask uint64 = 0x8080808080808080

	// utf8ASCIIWordBytes gives the byte width of a 64-bit word.
	utf8ASCIIWordBytes = 8

	// utf8ASCIIThirdWordOffset locates the third word of an ASCII block.
	utf8ASCIIThirdWordOffset = 2 * utf8ASCIIWordBytes

	// utf8ASCIIFourthWordOffset locates the fourth word of an ASCII block.
	utf8ASCIIFourthWordOffset = 3 * utf8ASCIIWordBytes

	// utf8ASCIIBlockBytes counts the bytes in a four-word ASCII block.
	utf8ASCIIBlockBytes = 4 * utf8ASCIIWordBytes
)

// ValidUTF8 reports whether data consists entirely of valid UTF-8 encoded runes.
//
// Takes data ([]byte) which holds the bytes to check.
//
// Returns bool which is true when data is valid UTF-8.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows data claim=P-SLAB-STRING
func ValidUTF8(data []byte) bool {
	valid, _ := validateUTF8(data)
	return valid
}

// validateUTF8Pure checks UTF-8 validity and detects ASCII in portable Go.
//
// Takes data ([]byte) which holds the bytes to check.
//
// Returns valid (bool) which reports whether data is valid UTF-8.
// Returns allASCII (bool) which is true when valid is true and every byte is below 0x80.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows data claim=P-SLAB-STRING
func validateUTF8Pure(data []byte) (valid, allASCII bool) {
	index, allASCII := isAllASCIIPure(data)
	if allASCII {
		return true, true
	}
	return utf8.Valid(data[index:]), false
}

// isAllASCIIPure scans data for the first non-ASCII byte and reports whether every byte
// is below utf8.RuneSelf.
//
// Takes data ([]byte) which holds the bytes to check.
//
// Returns index (int) which locates an ASCII boundary at or before the first non-ASCII
// byte, or len(data) when every byte is below 0x80.
// Returns allASCII (bool) which is true when every byte in data is below 0x80.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows data claim=P-SLAB-STRING
//rocq:nopanic claim=P-SLAB-STRING
//rocq:terminates claim=P-SLAB-STRING
//rocq:ensures 0 <= result.0 && result.0 <= len(data) claim=P-SLAB-STRING
//rocq:ensures result.1 ==> (forall i in [0, len(data)): old(data[i]) < 128) claim=P-SLAB-STRING
func isAllASCIIPure(data []byte) (index int, allASCII bool) {
	remaining := data
	for len(remaining) >= utf8ASCIIBlockBytes {
		block := (*[utf8ASCIIBlockBytes]byte)(remaining)
		first := binary.LittleEndian.Uint64(block[0:])
		second := binary.LittleEndian.Uint64(block[utf8ASCIIWordBytes:])
		third := binary.LittleEndian.Uint64(block[utf8ASCIIThirdWordOffset:])
		fourth := binary.LittleEndian.Uint64(block[utf8ASCIIFourthWordOffset:])
		if (first|second|third|fourth)&utf8ASCIIWordMask != 0 {
			return index, false
		}
		remaining = remaining[utf8ASCIIBlockBytes:]
		index += utf8ASCIIBlockBytes
	}
	for len(remaining) >= utf8ASCIIWordBytes {
		if binary.LittleEndian.Uint64(remaining)&utf8ASCIIWordMask != 0 {
			return index, false
		}
		remaining = remaining[utf8ASCIIWordBytes:]
		index += utf8ASCIIWordBytes
	}
	for _, value := range remaining {
		if value >= utf8.RuneSelf {
			return index, false
		}
		index++
	}
	return index, true
}
