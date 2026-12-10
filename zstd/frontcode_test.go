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

package zstd

import (
	"encoding/binary"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestShuffleOffsetsStoresLengthColumnsAndRestoresOffsets(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name      string
		lengths   []uint32
		offsets16 bool
	}{
		{name: "32-bit small lengths", lengths: []uint32{0, 1, 2, 255, 255, 1, 33, 82, 0}},
		{name: "32-bit lengths across byte boundaries", lengths: []uint32{0, 255, 256, 65536, 1 << 24, 0xffffffff, 16, 0, 2}},
		{name: "16-bit small lengths", lengths: []uint32{0, 1, 2, 255, 255, 1, 33, 82, 0}, offsets16: true},
		{name: "16-bit lengths across byte boundaries", lengths: []uint32{0, 255, 256, 1024, 0xffff, 16, 0, 2}, offsets16: true},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			width := offsetWidth32
			if testCase.offsets16 {
				width = offsetWidth16
			}
			count := len(testCase.lengths)
			source := make([]byte, width*count)
			want := make([]byte, len(source))
			var offset uint32
			for index, length := range testCase.lengths {
				offset += length
				var raw [offsetWidth32]byte
				if testCase.offsets16 {
					binary.LittleEndian.PutUint16(source[index*width:], uint16(offset))
					binary.LittleEndian.PutUint16(raw[:], uint16(length))
				} else {
					binary.LittleEndian.PutUint32(source[index*width:], offset)
					binary.LittleEndian.PutUint32(raw[:], length)
				}
				for column, value := range raw[:width] {
					want[column*count+index] = value
				}
			}
			shuffled := make([]byte, len(source))
			shuffleOffsets(shuffled, source, testCase.offsets16)
			require.Equal(t, want, shuffled, "offset length columns")
			got := make([]byte, len(source))
			restoreOffsets(got, shuffled, testCase.offsets16)
			require.Equal(t, source, got, "restored offsets")
		})
	}
}
