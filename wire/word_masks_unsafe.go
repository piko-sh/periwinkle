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

const (
	// recordWordMask selects the 24 words in one record block.
	recordWordMask = 1<<(RecordBlockSize/4) - 1
)

// verifiedBytes accepts a block prefix only when all selected words pass both checks.
//
// Takes blockBytes (int) which counts the bytes checked in complete blocks.
// Takes bounded (uint32) which selects the string references.
// Takes padding (uint32) which selects the padding words.
// Takes within (uint32) which marks positions within the reference limit.
// Takes zero (uint32) which marks positions that are zero in every block.
//
// Returns int which is blockBytes on success or zero to retry in record order.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func verifiedBytes(blockBytes int, bounded, padding, within, zero uint32) int {
	if (bounded&^within|padding&^zero)&recordWordMask != 0 {
		return 0
	}
	return blockBytes
}
