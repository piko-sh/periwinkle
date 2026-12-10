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
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
)

func TestFloatCanonicality(t *testing.T) {
	t.Parallel()

	negativeZero32 := math.Float32frombits(negativeZero32Bits)
	assert.Equal(t, uint32(0), CanonicalF32Bits(0))
	assert.Equal(t, uint32(0), CanonicalF32Bits(negativeZero32))
	assert.Equal(t, canonicalNaN32Bits, CanonicalF32Bits(float32(math.NaN())))
	assert.Equal(t, canonicalNaN32Bits, CanonicalF32Bits(math.Float32frombits(0x7F800001)))
	assert.Equal(t, canonicalNaN32Bits, CanonicalF32Bits(math.Float32frombits(0xFFC00000)))
	assert.Equal(t, canonicalNaN32Bits, CanonicalF32Bits(math.Float32frombits(0x7FC01234)))
	assert.Equal(t, math.Float32bits(float32(math.Inf(1))), CanonicalF32Bits(float32(math.Inf(1))))
	assert.Equal(t, math.Float32bits(float32(math.Inf(-1))), CanonicalF32Bits(float32(math.Inf(-1))))
	assert.Equal(t, math.Float32bits(3.5), CanonicalF32Bits(3.5))

	assert.True(t, IsCanonicalF32Bits(0))
	assert.False(t, IsCanonicalF32Bits(negativeZero32Bits))
	assert.True(t, IsCanonicalF32Bits(math.Float32bits(float32(math.Inf(1)))))
	assert.True(t, IsCanonicalF32Bits(math.Float32bits(float32(math.Inf(-1)))))
	assert.True(t, IsCanonicalF32Bits(canonicalNaN32Bits))
	assert.False(t, IsCanonicalF32Bits(0x7F800001))
	assert.False(t, IsCanonicalF32Bits(0xFFC00000))
	assert.False(t, IsCanonicalF32Bits(0x7FC00001))
	assert.True(t, IsCanonicalF32Bits(math.Float32bits(-42.25)))
	assert.True(t, IsCanonicalF32Bits(1))

	negativeZero64 := math.Float64frombits(negativeZero64Bits)
	assert.Equal(t, uint64(0), CanonicalF64Bits(0))
	assert.Equal(t, uint64(0), CanonicalF64Bits(negativeZero64))
	assert.Equal(t, canonicalNaN64Bits, CanonicalF64Bits(math.NaN()))
	assert.Equal(t, canonicalNaN64Bits, CanonicalF64Bits(math.Float64frombits(0x7FF0000000000001)))
	assert.Equal(t, canonicalNaN64Bits, CanonicalF64Bits(math.Float64frombits(0xFFF8000000000000)))
	assert.Equal(t, canonicalNaN64Bits, CanonicalF64Bits(math.Float64frombits(0x7FF8000000001234)))
	assert.Equal(t, math.Float64bits(math.Inf(1)), CanonicalF64Bits(math.Inf(1)))
	assert.Equal(t, math.Float64bits(math.Inf(-1)), CanonicalF64Bits(math.Inf(-1)))
	assert.Equal(t, math.Float64bits(3.141592653589793), CanonicalF64Bits(3.141592653589793))

	assert.True(t, IsCanonicalF64Bits(0))
	assert.False(t, IsCanonicalF64Bits(negativeZero64Bits))
	assert.True(t, IsCanonicalF64Bits(math.Float64bits(math.Inf(1))))
	assert.True(t, IsCanonicalF64Bits(math.Float64bits(math.Inf(-1))))
	assert.True(t, IsCanonicalF64Bits(canonicalNaN64Bits))
	assert.False(t, IsCanonicalF64Bits(0x7FF0000000000001))
	assert.False(t, IsCanonicalF64Bits(0xFFF8000000000000))
	assert.False(t, IsCanonicalF64Bits(0x7FF8000000000001))
	assert.True(t, IsCanonicalF64Bits(math.Float64bits(-1234.5)))
	assert.True(t, IsCanonicalF64Bits(1))
}

func TestCanonicalFloatRawHelpers(t *testing.T) {
	t.Parallel()

	assert.Equal(t, uint32(0), canonicalF32Raw(negativeZero32Bits))
	assert.Equal(t, canonicalNaN32Bits, canonicalF32Raw(0x7FC00001))
	assert.Equal(t, canonicalNaN32Bits, canonicalF32Raw(0xFF800001))
	assert.Equal(t, uint32(0x3F800000), canonicalF32Raw(0x3F800000))
	assert.Equal(t, uint32(0x7F800000), canonicalF32Raw(0x7F800000))

	assert.Equal(t, uint64(0), canonicalF64Raw(negativeZero64Bits))
	assert.Equal(t, canonicalNaN64Bits, canonicalF64Raw(0x7FF8000000000001))
	assert.Equal(t, canonicalNaN64Bits, canonicalF64Raw(0xFFF0000000000001))
	assert.Equal(t, uint64(0x3FF0000000000000), canonicalF64Raw(0x3FF0000000000000))
	assert.Equal(t, uint64(0x7FF0000000000000), canonicalF64Raw(0x7FF0000000000000))
}

func TestIsCanonicalFloatBitsMatchesClassification(t *testing.T) {
	t.Parallel()

	patterns32 := []uint32{
		0, 1, negativeZero32Bits, canonicalNaN32Bits, canonicalNaN32Bits + 1, exponentMask32,
		exponentMask32 | 1, exponentMask32 | fractionMask32, 0xFF800000, 0xFF800001, 0xFFC00000,
		0x3F800000, 0x80000001, math.MaxUint32,
	}
	for _, raw := range patterns32 {
		assert.Equal(t, isCanonicalF32BitsReference(raw), isCanonicalF32BitsForEquivalence(raw), "0x%08X", raw)
	}
	patterns64 := []uint64{
		0, 1, negativeZero64Bits, canonicalNaN64Bits, canonicalNaN64Bits + 1, exponentMask64,
		exponentMask64 | 1, exponentMask64 | fractionMask64, 0xFFF0000000000000, 0xFFF0000000000001,
		0xFFF8000000000000, 0x3FF0000000000000, 0x8000000000000001, math.MaxUint64,
	}
	for _, raw := range patterns64 {
		assert.Equal(t, isCanonicalF64BitsReference(raw), isCanonicalF64BitsForEquivalence(raw), "0x%016X", raw)
	}
}

func FuzzIsCanonicalFloatBitsMatchesClassification(f *testing.F) {
	f.Add(negativeZero32Bits, negativeZero64Bits)
	f.Add(uint32(0x7F800001), uint64(0x7FF0000000000001))
	f.Fuzz(func(t *testing.T, raw32 uint32, raw64 uint64) {
		assert.Equal(t, isCanonicalF32BitsReference(raw32), IsCanonicalF32Bits(raw32))
		assert.Equal(t, isCanonicalF64BitsReference(raw64), IsCanonicalF64Bits(raw64))
	})
}
