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

//go:build safe || purego || race || asan || msan || (!amd64 && !arm64)

package wire

import (
	"testing"

	"github.com/stretchr/testify/require"
)

func simdActiveForTest() bool {
	return false
}

func simdRecordPrefixLengthForTest(_ int) int {
	return 0
}

func TestVerifiedRecordPrefixFallback(t *testing.T) {
	t.Parallel()

	table := make([]byte, 48*RecordBlockSize)
	require.Zero(t, verifiedRecordBlockPrefix(table, 1, 1<<23, 1))
}

func TestBlobOffsetsFallback(t *testing.T) {
	offsets := makeBlobSlab(128, 256)[:(128+1)*slabEntrySize]
	require.False(t, validBlobOffsets(offsets, 128*256, 256))
	require.False(t, validBlobOffsets16(make([]byte, (64+1)*slabEntrySize16), 64, 1))
}
