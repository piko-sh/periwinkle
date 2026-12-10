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

// verifiedRecordPrefix accepts full blocks whose word maxima meet both masks.
//
// Takes table ([]byte) which holds at least minVectorBytes of records.
// Takes limit (uint32) which bounds string references.
// Takes bounded (uint32) which selects reference words.
// Takes padding (uint32) which selects zero words.
//
// Returns int which counts the checked bytes or is zero for a failed or skipped scan.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func verifiedRecordPrefix(table []byte, limit, bounded, padding uint32) int {
	if wordVectorWidth == 0 {
		return 0
	}
	var within, zero uint32
	blockBytes := len(table) / RecordBlockSize * RecordBlockSize
	if wordVectorWidth == avx512Width && len(table) >= minWideVectorBytes {
		blockBytes = len(table) / (2 * RecordBlockSize) * (2 * RecordBlockSize)
		within, zero = wordMasksAVX512(table[:blockBytes], limit)
	} else {
		within, zero = wordMasksAVX2(table[:blockBytes], limit)
	}
	return verifiedBytes(blockBytes, bounded, padding, within, zero)
}

// wordMasksAVX2 reduces complete blocks to one pair of 24-bit masks.
//
// Takes table ([]byte) which holds the record bytes.
// Takes limit (uint32) which bounds the unsigned words.
//
// Returns within (uint32) which marks words at most limit in every block.
// Returns zero (uint32) which marks words equal to zero in every block.
//
//go:noescape
func wordMasksAVX2(table []byte, limit uint32) (within, zero uint32)

// wordMasksAVX512 reduces pairs of complete blocks to one pair of 24-bit masks.
//
// Takes table ([]byte) which holds the record bytes.
// Takes limit (uint32) which bounds the unsigned words.
//
// Returns within (uint32) which marks words at most limit in every pair.
// Returns zero (uint32) which marks words equal to zero in every pair.
//
//go:noescape
func wordMasksAVX512(table []byte, limit uint32) (within, zero uint32)
