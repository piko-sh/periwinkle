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

import (
	"encoding/binary"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestVerifiedRecordBlockPrefixStopsBeforeTail(t *testing.T) {
	t.Parallel()

	const (
		count   = 183
		stride  = 24
		limit   = 2
		bounded = 0x30C30C
		padding = 0x820820
	)
	table := make([]byte, count*stride)
	for record := range count {
		binary.LittleEndian.PutUint32(table[record*stride+8:], 1)
		binary.LittleEndian.PutUint32(table[record*stride+12:], 2)
	}
	prefix := verifiedRecordBlockPrefix(table, limit, bounded, padding)
	require.Zero(t, prefix%RecordBlockSize)
	const earlier = count - 2
	require.LessOrEqual(t, prefix, earlier*stride, "the prefix must not reach the tail records")

	binary.LittleEndian.PutUint32(table[(count-1)*stride+12:], limit+1)
	binary.LittleEndian.PutUint32(table[earlier*stride+8:], limit+1)
	table[earlier*stride+20] = 1
	require.Equal(t, prefix, verifiedRecordBlockPrefix(table, limit, bounded, padding), "tail faults must not change the prefix")

	require.Zero(t, verifiedRecordBlockPrefix(table[:minVectorBytes-1], limit, bounded, padding))
}
