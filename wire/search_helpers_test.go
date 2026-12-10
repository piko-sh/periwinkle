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

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func buildTestStringSlabSplit(t *testing.T, entries []string, offsets16 bool) (offsets, data []byte) {
	t.Helper()
	var total int
	for _, s := range entries {
		total += len(s)
	}
	if offsets16 {
		offsets = make([]byte, (len(entries)+1)*2)
	} else {
		offsets = make([]byte, (len(entries)+1)*4)
	}
	data = make([]byte, 0, total)
	for index, s := range entries {
		data = append(data, s...)
		if offsets16 {
			binary.LittleEndian.PutUint16(offsets[(index+1)*2:], uint16(len(data)))
		} else {
			binary.LittleEndian.PutUint32(offsets[(index+1)*4:], uint32(len(data)))
		}
	}
	return offsets, data
}

func TestSearchStringKeys(t *testing.T) {
	words := []string{"alpha", "beta", "delta", "gamma", "omega"}
	for _, offsets16 := range []bool{true, false} {
		name := "offsets32"
		if offsets16 {
			name = "offsets16"
		}
		t.Run(name, func(t *testing.T) {
			offsets, data := buildTestStringSlabSplit(t, words, offsets16)

			buffer := make([]byte, 16+5*16+5*4)
			for index := range 5 {
				binary.LittleEndian.PutUint32(buffer[16+index*16+4:], uint32(index+1))
			}
			refVecOffset := uint32(16 + 5*16)
			binary.LittleEndian.PutUint32(buffer[refVecOffset+0:], 1)
			binary.LittleEndian.PutUint32(buffer[refVecOffset+4:], 3)
			binary.LittleEndian.PutUint32(buffer[refVecOffset+8:], 5)

			direct := StringKeyIndex{
				Buffer:        buffer,
				StringOffsets: offsets,
				StringData:    data,
				Section:       SectionMeta{Offset: 16, ByteLength: 80, Count: 5, Stride: 16, Present: true},
				Start:         1,
				Count:         3,
				KeyOffset:     4,
				StringCount:   uint32(len(words)),
				Offsets16:     offsets16,
			}

			pos, ok := FindStringKey(direct, "delta")
			require.True(t, ok)
			assert.Equal(t, 1, pos)

			_, ok = FindStringKey(direct, "alpha")
			assert.False(t, ok)

			assert.Equal(t, 0, LowerBoundStringKey(direct, "a"))
			assert.Equal(t, 1, LowerBoundStringKey(direct, "d"))
			assert.Equal(t, 3, LowerBoundStringKey(direct, "z"))

			pos, ok = FindStringKeyBytes(direct, []byte("gamma"))
			require.True(t, ok)
			assert.Equal(t, 2, pos)

			assert.Equal(t, 1, LowerBoundStringKeyBytes(direct, []byte("de")))
			assert.Equal(t, 2, LowerBoundStringKeyBytes(direct, []byte("delta1")))

			indirect := direct
			indirect.RefVector = SectionMeta{Offset: refVecOffset, ByteLength: 12, Count: 3, Stride: 4, Present: true}
			indirect.Start = 0
			indirect.Count = 3

			pos, ok = FindStringKey(indirect, "omega")
			require.True(t, ok)
			assert.Equal(t, 2, pos)
			assert.Equal(t, 1, LowerBoundStringKey(indirect, "c"))

			if !raceEnabled {
				keyBytes := []byte("delta")
				assert.Zero(t, testing.AllocsPerRun(20, func() {
					_, _ = FindStringKey(direct, "delta")
					_ = LowerBoundStringKey(direct, "de")
					_, _ = FindStringKeyBytes(direct, keyBytes)
					_ = LowerBoundStringKeyBytes(direct, keyBytes)
				}))
			}
		})
	}
}
