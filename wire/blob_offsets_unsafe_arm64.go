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

// vectorBlobOffsets checks whole vectors of adjacent blob offset pairs.
//
// Takes offsets ([]byte) which holds the leading zero and each end offset.
// Takes maxEntryBytes (uint32) which bounds the length of each blob.
//
// Returns int which counts verified bytes after the first offset, or zero if a check
// fails, the table is too short or NEON is disabled.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func vectorBlobOffsets(offsets []byte, maxEntryBytes uint32) int {
	const entrySize = int(slabEntrySize)
	const blockSize = 8 * entrySize
	if !useNEON || len(offsets) < entrySize+blockSize {
		return 0
	}
	checked := (len(offsets) - entrySize) / blockSize * blockSize
	if blobOffsetsNEON(offsets[:checked+entrySize], maxEntryBytes) {
		return checked
	}
	return 0
}

// blobOffsetsNEON checks order and length in groups of eight offset pairs.
//
// Takes offsets ([]byte) which holds the first offset and one or more full groups of end
// offsets.
// Takes maxEntryBytes (uint32) which bounds the length of each blob.
//
// Returns valid (bool) which reports whether all pairs passed.
//
//go:noescape
func blobOffsetsNEON(offsets []byte, maxEntryBytes uint32) (valid bool)

// vectorBlobOffsets16 checks whole vectors of adjacent 16-bit offset pairs.
//
// Takes offsets ([]byte) which holds the leading zero and each 16-bit end offset.
// Takes maxEntryBytes (uint32) which bounds the length of each entry.
//
// Returns int which counts verified bytes after the first offset, or zero if a check
// fails, the table is too short or NEON is disabled.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func vectorBlobOffsets16(offsets []byte, maxEntryBytes uint32) int {
	const entrySize = int(slabEntrySize16)
	const blockSize = 16 * entrySize
	if !useNEON || len(offsets) < entrySize+blockSize {
		return 0
	}
	checked := (len(offsets) - entrySize) / blockSize * blockSize
	if blobOffsets16NEON(offsets[:checked+entrySize], maxEntryBytes) {
		return checked
	}
	return 0
}

// blobOffsets16NEON checks 16-bit order and length in groups of sixteen offset pairs.
//
// Takes offsets ([]byte) which holds the first offset and one or more full groups of
// 16-bit end offsets.
// Takes maxEntryBytes (uint32) which bounds the length of each entry.
//
// Returns valid (bool) which reports whether all pairs passed.
//
//go:noescape
func blobOffsets16NEON(offsets []byte, maxEntryBytes uint32) (valid bool)
