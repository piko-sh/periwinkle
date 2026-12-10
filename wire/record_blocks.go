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

const (
	// RecordBlockSize is the byte width of a block of 24 little-endian uint32 words.
	RecordBlockSize = 96

	// minVectorBytes keeps short tables in the generated Go verifier.
	minVectorBytes = 8 * RecordBlockSize
)

// verifiedRecordBlockPrefix checks selected words in whole blocks at the start of table.
//
// Bit i selects word i in every block, starting at bit zero. Only the low 24 bits select
// words. Callers must check the remaining bytes in record order. A failed or skipped scan
// leaves the entire table for the caller.
//
// Takes table ([]byte) which holds records whose layout repeats every 96 bytes.
// Takes limit (uint32) which sets the largest allowed reference.
// Takes bounded (uint32) which selects words that must be at most limit.
// Takes padding (uint32) which selects words that must be zero.
//
// Returns int which counts verified bytes in multiples of RecordBlockSize.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func verifiedRecordBlockPrefix(table []byte, limit, bounded, padding uint32) int {
	if len(table) < minVectorBytes {
		return 0
	}
	return verifiedRecordPrefix(table, limit, bounded, padding)
}
