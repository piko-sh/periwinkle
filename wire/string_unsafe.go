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

//go:build !safe

package wire

import (
	"strings"
	"unsafe"
)

// BytesToStringPinned borrows data as a string without copying.
//
// Keep the bytes unchanged for as long as any copy of the string remains live. A small
// substring can retain the entire backing array.
//
// Takes data ([]byte) which supplies the string contents.
//
// Returns string which aliases data.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
//rocq:compiler-differential reference=noopt claim=P-SAFE-UNSAFE
//rocq:borrows result from=data claim=P-SAFE-UNSAFE
//rocq:ensures len(result) == len(data) claim=P-SAFE-UNSAFE
//rocq:ensures forall index in [0, len(data)): result[index] == data[index] claim=P-SAFE-UNSAFE
func BytesToStringPinned(data []byte) string {
	return unsafe.String(unsafe.SliceData(data), len(data))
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
	return strings.Compare(unsafe.String(unsafe.SliceData(left), len(left)), right)
}

// MapIdentity identifies a live map.
//
// Copies of a map value share its identity. An identity is meaningful only while the map
// remains live.
//
// Takes m (M) which is the map to identify.
//
// Returns uintptr which is the map's runtime address, or zero for a nil map.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func MapIdentity[M ~map[K]V, K comparable, V any](m M) uintptr {
	return uintptr(*(*unsafe.Pointer)(unsafe.Pointer(&m)))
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
	valid, _ := validateUTF8(stringBytesReadOnly(text))
	return valid
}

// vectorBytes borrows the native bytes of a pointer-free numeric slice.
//
// The conversion starts with typed storage because wire bytes can be unaligned.
//
// Takes values ([]T) which supplies the numeric elements.
//
// Returns []byte which aliases exactly the live elements of values.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows result from=values claim=P-SAFE-UNSAFE
func vectorBytes[T VectorNumber](values []T) []byte {
	var element T
	length := len(values) * int(unsafe.Sizeof(element))
	return unsafe.Slice((*byte)(unsafe.Pointer(unsafe.SliceData(values))), length)
}

// sameStringBacking reports whether left and right share the same backing pointer and
// length.
//
// Takes left (string) which supplies the first string.
// Takes right (string) which supplies the second string.
//
// Returns bool which is true when both strings point to the exact same bytes.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func sameStringBacking(left, right string) bool {
	return len(left) == len(right) && unsafe.StringData(left) == unsafe.StringData(right)
}

// stringBytesReadOnly borrows the bytes of text without copying.
//
// Treat the returned slice as read-only.
//
// Takes text (string) which supplies the bytes.
//
// Returns []byte which aliases text.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows result from=text claim=P-SAFE-UNSAFE
func stringBytesReadOnly(text string) []byte {
	return unsafe.Slice(unsafe.StringData(text), len(text))
}
