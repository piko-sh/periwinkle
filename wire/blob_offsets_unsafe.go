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

import (
	"encoding/binary"
)

// validBlobOffsets checks whether the offsets cover all blob data with non-empty entries.
// A false result leaves all offsets for the scalar verifier to check in order.
//
// Takes offsets ([]byte) which holds the leading zero and each little-endian end offset.
// Takes dataLength (uint32) which counts bytes available for blobs.
// Takes maxEntryBytes (uint32) which bounds the length of each blob.
//
// Returns bool which reports whether the accelerated checks accepted all offsets.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func validBlobOffsets(offsets []byte, dataLength, maxEntryBytes uint32) bool {
	const entrySize = int(slabEntrySize)
	if len(offsets) < (minVectorBlobEntries+1)*entrySize || len(offsets)%entrySize != 0 ||
		binary.LittleEndian.Uint32(offsets) != 0 ||
		binary.LittleEndian.Uint32(offsets[len(offsets)-entrySize:]) != dataLength {
		return false
	}

	checked := vectorBlobOffsets(offsets, maxEntryBytes)
	if checked == 0 {
		return false
	}

	tail := offsets[checked:]
	previous := binary.LittleEndian.Uint32(tail)
	for tail = tail[entrySize:]; len(tail) >= entrySize; tail = tail[entrySize:] {
		end := binary.LittleEndian.Uint32(tail)
		if end <= previous || end-previous > maxEntryBytes {
			return false
		}
		previous = end
	}
	return true
}

// validBlobOffsets16 checks whether 16-bit offsets cover all data with non-empty entries.
// A false result leaves all offsets for the scalar verifier to check in order.
//
// Takes offsets ([]byte) which holds the leading zero and each little-endian end offset.
// Takes dataLength (uint16) which counts bytes available for entries.
// Takes maxEntryBytes (uint16) which bounds the length of each entry.
//
// Returns bool which reports whether the accelerated checks accepted all offsets.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func validBlobOffsets16(offsets []byte, dataLength, maxEntryBytes uint16) bool {
	const entrySize = int(slabEntrySize16)
	if len(offsets) < (minVectorBlobEntries16+1)*entrySize || len(offsets)%entrySize != 0 ||
		binary.LittleEndian.Uint16(offsets) != 0 ||
		binary.LittleEndian.Uint16(offsets[len(offsets)-entrySize:]) != dataLength {
		return false
	}

	checked := vectorBlobOffsets16(offsets, uint32(maxEntryBytes))
	if checked == 0 {
		return false
	}

	tail := offsets[checked:]
	previous := binary.LittleEndian.Uint16(tail)
	for tail = tail[entrySize:]; len(tail) >= entrySize; tail = tail[entrySize:] {
		end := binary.LittleEndian.Uint16(tail)
		if end <= previous || end-previous > maxEntryBytes {
			return false
		}
		previous = end
	}
	return true
}
