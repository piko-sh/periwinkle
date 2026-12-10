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

package compatibility

import (
	"math"
	"testing"

	"github.com/stretchr/testify/assert"

	"piko.sh/periwinkle/internal/schema"
)

func TestOptimalAlignedSizeIsDecidedWithoutSortingWhenSizesMatchAlignments(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name       string
		sizes      []uint32
		alignments []uint32
		expected   uint32
		decided    bool
	}{
		{name: "no fields has size zero", sizes: nil, alignments: nil, expected: 0, decided: true},
		{name: "total rounds up to the widest alignment", sizes: []uint32{1, 8, 1}, alignments: []uint32{1, 8, 1}, expected: 16, decided: true},
		{name: "size that is not a multiple of its alignment needs sorting", sizes: []uint32{1, 9, 1}, alignments: []uint32{1, 8, 1}, expected: 0, decided: false},
		{name: "zero alignment gives size zero", sizes: []uint32{4}, alignments: []uint32{0}, expected: 0, decided: true},
		{name: "alignment that is not a power of two gives size zero", sizes: []uint32{6}, alignments: []uint32{3}, expected: 0, decided: true},
		{name: "total above the uint32 range gives size zero", sizes: []uint32{math.MaxUint32, 8}, alignments: []uint32{1, 8}, expected: 0, decided: true},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			size, decided := optimalAlignedWireSizeCore(testCase.sizes, testCase.alignments)
			assert.Equal(t, testCase.decided, decided)
			assert.Equal(t, testCase.expected, size)
		})
	}
}

func TestOptimalAlignedSizeHandlesMoreFieldsThanFitOnTheStack(t *testing.T) {
	t.Parallel()
	manyFields := make([]schema.StructField, maximumStackStructFields+4)
	for index := range manyFields {
		manyFields[index] = schema.StructField{Size: 4, Alignment: 4}
	}
	size, decided := optimalAlignedStructWireSize(manyFields)
	assert.True(t, decided)
	assert.Equal(t, uint32(len(manyFields)*4), size)
}
