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

import (
	"testing"
)

func TestWordMasks(t *testing.T) {
	t.Parallel()

	checkWordMasks(t, "AVX2", wordVectorWidth >= avx2Width, RecordBlockSize, wordMasksAVX2)
	checkWordMasks(t, "AVX512", wordVectorWidth >= avx512Width, 2*RecordBlockSize, wordMasksAVX512)
}

func TestVerifiedRecordPrefixWideBoundaries(t *testing.T) {
	t.Parallel()

	for _, size := range []int{
		minWideVectorBytes - RecordBlockSize, minWideVectorBytes,
		minWideVectorBytes + RecordBlockSize, minWideVectorBytes + 2*RecordBlockSize,
	} {
		checkVerifiedRecordPrefix(t, size)
	}
}

func simdActiveForTest() bool {
	return wordVectorWidth != 0
}

func simdRecordPrefixLengthForTest(size int) int {
	if wordVectorWidth == 0 {
		return 0
	}
	block := RecordBlockSize
	if wordVectorWidth == avx512Width && size >= minWideVectorBytes {
		block *= 2
	}
	return size / block * block
}

func expectedVerifiedRecordPrefix(size int) int {
	if size < minVectorBytes {
		return 0
	}
	return simdRecordPrefixLengthForTest(size)
}
