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
	"fmt"
	"math"
	"math/rand/v2"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func stringFieldMask(offsets []uint32, stride uint32) uint32 {
	var mask uint32
	for start := uint32(0); start < RecordBlockSize; start += stride {
		for _, offset := range offsets {
			mask |= 1 << ((start + offset) / verifyRefWidth)
		}
	}
	return mask
}

func TestBoundedMaskCoversStrings(t *testing.T) {
	t.Parallel()

	for _, test := range []struct {
		name       string
		offsets    [verifyMaxStringGroupFields]uint32
		stride     uint32
		mask       uint32
		fieldCount int
		want       bool
	}{
		{name: "one field per record", offsets: [4]uint32{0}, stride: 8, mask: stringFieldMask([]uint32{0}, 8), fieldCount: 1, want: true},
		{name: "two fields per record", offsets: [4]uint32{4, 12}, stride: 16, mask: stringFieldMask([]uint32{4, 12}, 16), fieldCount: 2, want: true},
		{name: "extra selected words", offsets: [4]uint32{0}, stride: 24, mask: 1<<24 - 1, fieldCount: 1, want: true},
		{name: "missing field", offsets: [4]uint32{0, 4}, stride: 8, mask: stringFieldMask([]uint32{0}, 8), fieldCount: 2, want: false},
		{name: "missing later record", offsets: [4]uint32{0}, stride: 8, mask: 1, fieldCount: 1, want: false},
		{name: "zero stride", offsets: [4]uint32{0}, stride: 0, mask: 1<<24 - 1, fieldCount: 1, want: false},
		{name: "stride below word", offsets: [4]uint32{0}, stride: 2, mask: 1<<24 - 1, fieldCount: 1, want: false},
		{name: "stride not dividing block", offsets: [4]uint32{0}, stride: 40, mask: 1<<24 - 1, fieldCount: 1, want: false},
		{name: "unaligned field", offsets: [4]uint32{2}, stride: 8, mask: 1<<24 - 1, fieldCount: 1, want: false},
		{name: "field beyond record", offsets: [4]uint32{8}, stride: 8, mask: 1<<24 - 1, fieldCount: 1, want: false},
		{name: "no fields", offsets: [4]uint32{0}, stride: 8, mask: 1<<24 - 1, fieldCount: 0, want: false},
		{name: "too many fields", offsets: [4]uint32{0, 4, 8, 12}, stride: 96, mask: 1<<24 - 1, fieldCount: 5, want: false},
	} {
		spec := StringRecordSpec{StrOffsets: test.offsets, Stride: test.stride, BoundedMask: test.mask}
		assert.Equal(t, test.want, boundedMaskCoversStrings(&spec, test.fieldCount), test.name)
	}
}

func TestVerifyStringRecordsRejectsUncoveredMask(t *testing.T) {
	t.Parallel()

	const (
		stride      = 8
		count       = 128
		stringCount = 100
	)
	table := make([]byte, stride*count)
	for index := range count {
		binary.LittleEndian.PutUint32(table[index*stride:], uint32(index%stringCount)+1)
	}
	binary.LittleEndian.PutUint32(table[stride:], stringCount+1)
	meta := SectionMeta{Offset: 0, ByteLength: uint32(len(table)), Count: count, Stride: stride, Present: true}
	spec := StringRecordSpec{
		StrOffsets:  [4]uint32{0},
		Stride:      stride,
		BoundedMask: stringFieldMask([]uint32{4}, stride),
		SectionID:   9,
	}
	var diagnostic VerifyDiagnostic
	require.NotPanics(t, func() {
		err := VerifyStringRecords1(table, meta, spec, stringCount, nil, &diagnostic)
		require.ErrorIs(t, err, ErrBoundsViolation, "compatible mode must check fields outside BoundedMask")
	})
	assert.Equal(t, uint32(1), diagnostic.RecordIndex)

	seen := make([]uint64, stringCount/bitsPerWord+1)
	require.NotPanics(t, func() {
		err := VerifyStringRecords1(table, meta, spec, stringCount, seen, &diagnostic)
		require.ErrorIs(t, err, ErrBoundsViolation, "strict mode must check fields outside BoundedMask")
	})
}

func TestVerifyStringRecordsRejectsNarrowStride(t *testing.T) {
	t.Parallel()

	table := make([]byte, 4*8)
	meta := SectionMeta{Offset: 0, ByteLength: uint32(len(table)), Count: 4, Stride: 8, Present: true}
	for _, spec := range []StringRecordSpec{
		{StrOffsets: [4]uint32{0}, Stride: 16, SectionID: 4},
		{StrOffsets: [4]uint32{0}, Stride: 0, SectionID: 4},
	} {
		var diagnostic VerifyDiagnostic
		err := VerifyStringRecords1(table, meta, spec, 1, nil, &diagnostic)
		require.ErrorIs(t, err, ErrInvalidValue, "stride %d", spec.Stride)
		assert.Equal(t, uint16(4), diagnostic.SectionID)
		require.ErrorIs(t, VerifyStringRecords2(table, meta, spec, 1, nil, nil), ErrInvalidValue)
		require.ErrorIs(t, VerifyStringRecords3(table, meta, spec, 1, nil, nil), ErrInvalidValue)
		require.ErrorIs(t, VerifyStringRecords4(table, meta, spec, 1, nil, nil), ErrInvalidValue)
	}
	absent := SectionMeta{}
	require.NoError(t, VerifyStringRecords1(table, absent, StringRecordSpec{}, 1, nil, nil))
	empty := SectionMeta{Present: true}
	require.NoError(t, VerifyStringRecords1(table, empty, StringRecordSpec{}, 1, nil, nil))
}

func expectedStringBits(table []byte, offsets []uint32, stride, words int) []uint64 {
	bits := make([]uint64, words)
	for base := 0; base+stride <= len(table); base += stride {
		for _, offset := range offsets {
			reference := binary.LittleEndian.Uint32(table[base+int(offset):])
			bits[reference>>verifyBitsetShift] |= 1 << (reference & verifyBitsetMask)
		}
	}
	return bits
}

func TestMarkVerifiedStringPrefixMatchesRecordOrder(t *testing.T) {
	t.Parallel()

	layouts := [][]uint32{{0}, {0, 4}, {4, 12}, {0, 4, 8}, {0, 4, 8, 12}, {0, 8, 16, 28}}
	random := rand.New(rand.NewPCG(1, 2))
	for _, stride := range []int{8, 16, 24, 32, 48, 96} {
		for _, offsets := range layouts {
			if int(offsets[len(offsets)-1])+verifyRefWidth > stride {
				continue
			}
			for _, stringCount := range []uint32{10, 63, 500, 1023, 5000} {
				for _, records := range []int{1, 3, 4, 7, 40, 41} {
					name := fmt.Sprintf("stride %d offsets %v strings %d records %d", stride, offsets, stringCount, records)
					table := make([]byte, stride*records)
					for base := 0; base < len(table); base += stride {
						for _, offset := range offsets {
							binary.LittleEndian.PutUint32(table[base+int(offset):], random.Uint32N(stringCount+1))
						}
					}
					var fields [verifyMaxStringGroupFields]uint32
					copy(fields[:], offsets)
					words := int(stringCount>>verifyBitsetShift) + 1
					if stringCount < verifySmallStringMax {
						words = max(words, verifySmallBitsetWords)
					}
					seen := make([]uint64, words)
					markVerifiedStringPrefix(table, fields, len(offsets), stride, stringCount, seen)
					want := expectedStringBits(table, offsets, stride, words)
					want[0] &^= 1
					seen[0] &^= 1
					require.Equal(t, want, seen, name)
				}
			}
		}
	}
}

func TestVerifyStringRecordsPrefixMatchesTail(t *testing.T) {
	t.Parallel()

	random := rand.New(rand.NewPCG(3, 4))
	for _, stride := range []uint32{8, 16, 24, 32, 48, 96} {
		for fieldCount := 1; fieldCount <= verifyMaxStringGroupFields; fieldCount++ {
			if uint32(fieldCount)*verifyRefWidth > stride {
				continue
			}
			offsets := make([]uint32, fieldCount)
			var fields [verifyMaxStringGroupFields]uint32
			for index := range offsets {
				offsets[index] = uint32(index) * verifyRefWidth
				fields[index] = offsets[index]
			}
			const stringCount = 300
			records := int(2048 / stride)
			table := make([]byte, int(stride)*records)
			for base := 0; base < len(table); base += int(stride) {
				for _, offset := range offsets {
					binary.LittleEndian.PutUint32(table[base+int(offset):], random.Uint32N(stringCount+1))
				}
			}
			meta := SectionMeta{Offset: 0, ByteLength: uint32(len(table)), Count: uint32(records), Stride: stride, Present: true}
			masked := StringRecordSpec{StrOffsets: fields, Stride: stride, BoundedMask: stringFieldMask(offsets, stride)}
			plain := StringRecordSpec{StrOffsets: fields, Stride: stride}
			name := fmt.Sprintf("stride %d fields %d", stride, fieldCount)

			fast := make([]uint64, verifySmallBitsetWords)
			slow := make([]uint64, verifySmallBitsetWords)
			require.NoError(t, verifyStringRecordsN(table, meta, &masked, fieldCount, stringCount, fast, nil), name)
			require.NoError(t, verifyStringRecordsN(table, meta, &plain, fieldCount, stringCount, slow, nil), name)
			fast[0] &^= 1
			slow[0] &^= 1
			require.Equal(t, slow, fast, name)
			require.NoError(t, verifyStringRecordsN(table, meta, &masked, fieldCount, stringCount, nil, nil), name)

			last := len(table) - int(stride)
			binary.LittleEndian.PutUint32(table[last:], stringCount+1)
			var fastDiagnostic, slowDiagnostic VerifyDiagnostic
			fastErr := verifyStringRecordsN(table, meta, &masked, fieldCount, stringCount, nil, &fastDiagnostic)
			slowErr := verifyStringRecordsN(table, meta, &plain, fieldCount, stringCount, nil, &slowDiagnostic)
			require.ErrorIs(t, fastErr, ErrBoundsViolation, name)
			require.ErrorIs(t, slowErr, ErrBoundsViolation, name)
			require.Equal(t, slowDiagnostic, fastDiagnostic, name)
		}
	}
}

func paddedStringRecords() ([]byte, SectionMeta, StringRecordSpec) {
	const stride, records = 8, 200
	buffer := make([]byte, records*stride)
	meta := SectionMeta{Count: records, ByteLength: uint32(len(buffer)), Stride: stride, Present: true}
	return buffer, meta, StringRecordSpec{
		Stride:      stride,
		SectionID:   2,
		PadOffsets:  [4]uint32{4},
		PadLengths:  [4]uint32{4},
		PadCount:    1,
		BoundedMask: 0x555555,
	}
}

func TestVerifyStringRecordsChecksPaddingOutsideTheMask(t *testing.T) {
	t.Parallel()
	buffer, meta, spec := paddedStringRecords()
	require.NoError(t, VerifyStringRecords1(buffer, meta, spec, 10, nil, nil))
	buffer[10*spec.Stride+4] = 0xff
	require.ErrorIs(t, VerifyStringRecords1(buffer, meta, spec, 10, nil, nil), ErrNonCanonical)
}

func TestVerifyStringRecordsReportsInvalidLayout(t *testing.T) {
	t.Parallel()
	const (
		layoutMessage = "string record layout is invalid"
		strideMessage = "record stride narrower than string record layout"
	)
	for _, testCase := range []struct {
		change  func(*SectionMeta, *StringRecordSpec)
		name    string
		message string
	}{
		{name: "string outside the record", message: layoutMessage, change: func(_ *SectionMeta, spec *StringRecordSpec) { spec.StrOffsets[0] = spec.Stride - 2 }},
		{name: "padding outside the record", message: layoutMessage, change: func(_ *SectionMeta, spec *StringRecordSpec) { spec.PadOffsets[0] = spec.Stride }},
		{name: "zero layout stride", message: layoutMessage, change: func(_ *SectionMeta, spec *StringRecordSpec) { spec.Stride = 0 }},
		{name: "narrow table stride", message: strideMessage, change: func(meta *SectionMeta, _ *StringRecordSpec) { meta.Stride = 4 }},
	} {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			buffer, meta, spec := paddedStringRecords()
			testCase.change(&meta, &spec)
			var diagnostic VerifyDiagnostic
			require.ErrorIs(t, VerifyStringRecords1(buffer, meta, spec, 10, nil, &diagnostic), ErrInvalidValue)
			require.Equal(t, testCase.message, diagnostic.Message)
		})
	}
}

func TestScanCompatibleStringGroupsRejectsHugeStride(t *testing.T) {
	t.Parallel()
	buffer, _, spec := paddedStringRecords()
	require.Zero(t, scanCompatibleStringGroups(buffer, &spec, 1, math.MaxInt/2, 10))
}
