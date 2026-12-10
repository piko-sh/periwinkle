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

//go:build safe

package wire

import (
	"reflect"
	"unicode/utf8"
)

// BytesToStringPinned copies data into a string in safe builds.
//
// Takes data ([]byte) which supplies the string contents.
//
// Returns string which contains a copy of data.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
//rocq:compiler-differential reference=noopt claim=P-SAFE-UNSAFE
//rocq:nopanic claim=P-SAFE-UNSAFE
//rocq:ensures len(result) == len(data) claim=P-SAFE-UNSAFE
//rocq:ensures forall index in [0, len(data)): result[index] == data[index] claim=P-SAFE-UNSAFE
func BytesToStringPinned(data []byte) string {
	return string(data)
}

// CompareBytesString compares left and right in byte order without allocating.
//
// Takes left ([]byte) which supplies the first operand.
// Takes right (string) which supplies the second operand.
//
// Returns int which is -1, 0 or 1 when left sorts before, equals or follows right.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:agrees reference=linux/amd64@default domain="len(left) <= 16 && len(right) <= 16" claim=P-SAFE-UNSAFE
//rocq:compiler-differential reference=noopt domain="len(left) <= 16 && len(right) <= 16" claim=P-SAFE-UNSAFE
//rocq:borrows left claim=P-SAFE-UNSAFE
//rocq:ensures result == -1 || result == 0 || result == 1 claim=P-SAFE-UNSAFE
//rocq:ensures result == 0 ==> len(left) == len(right) claim=P-SAFE-UNSAFE
//rocq:ensures result == 0 ==> (forall index in [0, len(left)): left[index] == right[index]) claim=P-SAFE-UNSAFE
func CompareBytesString(left []byte, right string) int {
	for index := range min(len(left), len(right)) {
		if left[index] != right[index] {
			if left[index] < right[index] {
				return -1
			}
			return 1
		}
	}
	if len(left) < len(right) {
		return -1
	}
	if len(left) > len(right) {
		return 1
	}
	return 0
}

// MapIdentity identifies a live map.
//
// Copies of a map value share its identity. An identity is meaningful only while the map
// remains live.
//
// Takes m (M) which is the map to identify.
//
// Returns uintptr which is the map's runtime address, or zero for a nil map.
func MapIdentity[M ~map[K]V, K comparable, V any](m M) uintptr {
	return reflect.ValueOf(m).Pointer()
}

// ValidUTF8String reports whether text consists entirely of valid UTF-8 encoded runes.
//
// Takes text (string) which holds the string to check.
//
// Returns bool which is true when text is valid UTF-8.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func ValidUTF8String(text string) bool {
	return utf8.ValidString(text)
}

// sameStringBacking leaves string equality to byte comparison in safe builds.
//
// Returns bool which is always false.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func sameStringBacking(_, _ string) bool {
	return false
}

// stringBytesReadOnly returns nil in safe builds so callers use string paths.
//
// Returns []byte which is always nil.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func stringBytesReadOnly(_ string) []byte {
	return nil
}
