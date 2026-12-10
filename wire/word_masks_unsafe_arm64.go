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

// verifiedRecordPrefix checks all complete blocks of a large record table with NEON.
//
// Takes table ([]byte) which holds at least minVectorBytes of records.
// Takes limit (uint32) which bounds string references.
// Takes bounded (uint32) which selects reference words.
// Takes padding (uint32) which selects zero words.
//
// Returns int which counts checked bytes or is zero for a failed or skipped scan.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func verifiedRecordPrefix(table []byte, limit, bounded, padding uint32) int {
	if !useNEON {
		return 0
	}
	blockBytes := len(table) / RecordBlockSize * RecordBlockSize
	within, zero := wordMasksNEON(table[:blockBytes], limit)
	return verifiedBytes(blockBytes, bounded, padding, within, zero)
}

// wordMasksNEON reduces complete blocks to two 24-bit masks.
//
// Takes table ([]byte) which holds the record bytes.
// Takes limit (uint32) which bounds the unsigned words.
//
// Returns within (uint32) which marks words at most limit in every block.
// Returns zero (uint32) which marks words equal to zero in every block.
//
//go:noescape
func wordMasksNEON(table []byte, limit uint32) (within, zero uint32)
