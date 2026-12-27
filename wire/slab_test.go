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
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"math"
	"runtime"
	"slices"
	"testing"
	"weak"
)

func TestStringsStrictlyAscendingEquivalence(t *testing.T) {
	t.Parallel()

	pairs := [][2][]byte{
		{[]byte("a"), []byte("b")},
		{[]byte("b"), []byte("a")},
		{[]byte("a"), []byte("a")},
		{[]byte("ab"), []byte("abc")},
		{[]byte("abc"), []byte("ab")},
		{[]byte("abd"), []byte("abc")},
		{[]byte{0x00, 0xFF}, []byte{0x01, 0x00}},
	}
	for _, pair := range pairs {
		left, right := pair[0], pair[1]
		assert.Equal(
			t,
			stringsStrictlyAscendingReference(left, right, left[0], right[0]),
			stringsStrictlyAscendingForEquivalence(left, right, left[0], right[0]),
		)
	}
}

func TestSlabEntriesBoundBorrowedCapacity(t *testing.T) {
	t.Parallel()

	section := []byte{0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 'a', 'b'}
	text, ok := StringBytesAt(section, 2, 1)
	assert.True(t, ok)
	blob, ok := BlobBytesAt(section, 2, 1)
	assert.True(t, ok)

	for _, entry := range [][]byte{
		text, blob, stringBytesUnchecked(section, 2, 1), stringBytesUnchecked(section, 2, 1),
	} {
		assert.Equal(t, []byte{'a'}, entry)
		assert.Equal(t, len(entry), cap(entry))
	}
}

func TestStringSlabUTF8BoundariesAndOrdering(t *testing.T) {
	t.Parallel()

	validEntries := [][]byte{
		[]byte("alpha"),
		[]byte("caf\xc3\xa9"),
		[]byte("z"),
		[]byte("\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e"),
		[]byte("\xf0\x9f\x8e\x89"),
	}
	validSlab := buildSlabBytes(validEntries)
	require.NoError(t, verifyStringSlabDefaults(validSlab, uint32(len(validEntries)), false))

	unassignedBytes, ok := StringBytesAt(validSlab, uint32(len(validEntries)), 0)
	assert.True(t, ok)
	assert.Nil(t, unassignedBytes)
	assert.Nil(t, stringBytesUnchecked(validSlab, uint32(len(validEntries)), 0))

	for index, want := range validEntries {
		reference := uint32(index + 1)
		got, found := StringBytesAt(validSlab, uint32(len(validEntries)), reference)
		require.True(t, found)
		assert.Equal(t, want, got)
		assert.Equal(t, want, stringBytesUnchecked(validSlab, uint32(len(validEntries)), reference))
	}
	_, ok = StringBytesAt(validSlab, uint32(len(validEntries)), uint32(len(validEntries)+1))
	assert.False(t, ok)
	unassignedBytes, ok = StringBytesAt(nil, math.MaxUint32, 0)
	assert.True(t, ok)
	assert.Nil(t, unassignedBytes)
	_, ok = StringBytesAt(validSlab, math.MaxUint32, math.MaxUint32)
	assert.False(t, ok)

	splitTwoByteRune := buildSlabBytes([][]byte{{0xC3}, {0xA9}})
	require.ErrorIs(t, verifyStringSlabDefaults(splitTwoByteRune, 2, false), ErrInvalidUTF8)

	splitThreeByteRune := buildSlabBytes([][]byte{{0xE6, 0x97}, {0xA5}})
	require.ErrorIs(t, verifyStringSlabDefaults(splitThreeByteRune, 2, false), ErrInvalidUTF8)

	splitFourByteRune := buildSlabBytes([][]byte{{0xF0, 0x9F}, {0x8E, 0x89}})
	require.ErrorIs(t, verifyStringSlabDefaults(splitFourByteRune, 2, false), ErrInvalidUTF8)

	overlong := buildSlabBytes([][]byte{{0xC0, 0xAF}})
	require.ErrorIs(t, verifyStringSlabDefaults(overlong, 1, false), ErrInvalidUTF8)

	surrogate := buildSlabBytes([][]byte{{0xED, 0xA0, 0x80}})
	require.ErrorIs(t, verifyStringSlabDefaults(surrogate, 1, false), ErrInvalidUTF8)

	require.NoError(t, verifyStringSlabDefaults(overlong, 1, true))

	duplicate := buildSlabBytes([][]byte{[]byte("same"), []byte("same")})
	require.ErrorIs(t, verifyStringSlabDefaults(duplicate, 2, false), ErrUnsorted)

	unsorted := buildSlabBytes([][]byte{[]byte("beta"), []byte("alpha")})
	require.ErrorIs(t, verifyStringSlabDefaults(unsorted, 2, false), ErrUnsorted)

	emptyEntry := buildSlabBytes([][]byte{[]byte("")})
	require.ErrorIs(t, verifyStringSlabDefaults(emptyEntry, 1, false), ErrBoundsViolation)

	badStart := slices.Clone(validSlab)
	binary.LittleEndian.PutUint32(badStart[0:4], 1)
	require.ErrorIs(t, verifyStringSlabDefaults(badStart, uint32(len(validEntries)), false), ErrNonCanonical)

	trailing := append(slices.Clone(validSlab), 'x')
	require.ErrorIs(t, verifyStringSlabDefaults(trailing, uint32(len(validEntries)), false), ErrNonCanonical)

	outOfBounds := slices.Clone(validSlab)
	binary.LittleEndian.PutUint32(outOfBounds[4:8], 9999)
	require.ErrorIs(t, verifyStringSlabDefaults(outOfBounds, uint32(len(validEntries)), false), ErrBoundsViolation)
	_, ok = StringBytesAt(outOfBounds, uint32(len(validEntries)), 1)
	assert.False(t, ok)

	_, ok = StringBytesAt([]byte{0, 0}, 1, 1)
	assert.False(t, ok)

	require.NoError(t, verifyStringSlabDefaults(make([]byte, 4), 0, false))
	require.ErrorIs(t, verifyStringSlabDefaults(make([]byte, 5), 0, false), ErrNonCanonical)
}

func TestPackedStringSlabOrdering(t *testing.T) {
	entries := [][]byte{[]byte("\x00"), []byte("\x00\x00")}
	for index := range minPackedSlabEntries {
		entries = append(entries, fmt.Appendf(nil, "a%02d", index))
	}
	entries = append(entries, []byte("long-key-a"), []byte("long-key-b"),
		[]byte("z"), []byte("z\x00"), []byte("z\x00\x00"))
	count := uint32(len(entries))
	frame := buildSlabBytes(entries)
	require.NoError(t, VerifyStringSlabLimits(frame, count, nil))
	require.Zero(t, testing.AllocsPerRun(10, func() {
		_ = VerifyStringSlabLimits(frame, count, nil)
	}))

	for _, before := range []int{0, len(entries) - 5, len(entries) - 2} {
		unsorted := slices.Clone(entries)
		unsorted[before], unsorted[before+1] = unsorted[before+1], unsorted[before]
		require.ErrorIs(t, VerifyStringSlabLimits(buildSlabBytes(unsorted), count, nil), ErrUnsorted)
	}
	entries = append(entries, []byte("\xff"))
	frame = buildSlabBytes(entries)
	count = uint32(len(entries))
	require.ErrorIs(t, VerifyStringSlabLimits(frame, count, nil), ErrInvalidUTF8)
	skipped := VerifyLimits{SkipUTF8Check: true}
	require.NoError(t, VerifyStringSlabLimits(frame, count, &skipped))

	binary.LittleEndian.PutUint32(frame[slabEntrySize:], 0)
	require.ErrorIs(t, VerifyStringSlabLimits(frame, count, nil), ErrInvalidUTF8)
	require.ErrorIs(t, VerifyStringSlabLimits(frame, count, &skipped), ErrBoundsViolation)
	binary.LittleEndian.PutUint32(frame[:slabEntrySize], 1)
	require.ErrorIs(t, VerifyStringSlabLimits(frame, count, nil), ErrNonCanonical)
}

func TestPackedStringSlabFaultOrder(t *testing.T) {
	t.Parallel()

	entries := make([][]byte, minPackedSlabEntries)
	for index := range entries {
		entries[index] = []byte{byte(' ' + index)}
	}
	entries = append(entries, []byte("\xc3"), []byte("\xa9ab"))
	count := uint32(len(entries))
	frame := buildSlabBytes(entries)
	require.ErrorIs(t, VerifyStringSlabLimits(frame, count, nil), ErrInvalidUTF8)
	skipped := VerifyLimits{SkipUTF8Check: true}
	require.ErrorIs(t, VerifyStringSlabLimits(frame, count, &skipped), ErrUnsorted)
	short := VerifyLimits{MaxStringBytes: 2}
	require.ErrorIs(t, VerifyStringSlabLimits(frame, count, &short), ErrLimitExceeded)
	binary.LittleEndian.PutUint32(frame[uint64(count)*slabEntrySize:], math.MaxUint32)
	require.ErrorIs(t, VerifyStringSlabLimits(frame, count, &short), ErrBoundsViolation)
}

func TestPackedStringSlabLongPrefixesAndTailSplit(t *testing.T) {
	t.Parallel()

	entries := [][]byte{
		[]byte("a"),
		[]byte("a\x00"),
		[]byte("a\x00\x00\x00\x00\x00\x00\x00"),
		[]byte("a\x00\x00\x00\x00\x00\x00\x00b"),
	}
	for index := range 40 {
		entries = append(entries, fmt.Appendf(nil, "shared8!_suffix_%04d_payload_bytes", index))
	}
	entries = append(entries,
		[]byte("t"),
		[]byte("u"),
		[]byte("v"),
		[]byte("w"),
		[]byte("x"),
		[]byte("y"),
		[]byte("z"),
	)
	count := uint32(len(entries))

	for _, offsets16 := range []bool{false, true} {
		var (
			slab  []byte
			flags uint8
		)
		if offsets16 {
			slab = buildSlabBytes16(entries)
			flags = SectionFlagOffsets16
		} else {
			slab = buildSlabBytes(entries)
		}
		require.NoError(t, VerifyStringSlab(slab, count, flags, nil))

		for _, swapIndex := range []int{0, 1, 2, 3, 10, len(entries) - 8, len(entries) - 2} {
			bad := slices.Clone(entries)
			bad[swapIndex], bad[swapIndex+1] = bad[swapIndex+1], bad[swapIndex]
			var badSlab []byte
			if offsets16 {
				badSlab = buildSlabBytes16(bad)
			} else {
				badSlab = buildSlabBytes(bad)
			}
			require.ErrorIs(t, VerifyStringSlab(badSlab, count, flags, nil), ErrUnsorted)
		}

		dup := slices.Clone(entries)
		dup[10] = dup[11]
		var dupSlab []byte
		if offsets16 {
			dupSlab = buildSlabBytes16(dup)
		} else {
			dupSlab = buildSlabBytes(dup)
		}
		require.ErrorIs(t, VerifyStringSlab(dupSlab, count, flags, nil), ErrUnsorted)
	}

	tailSplitEntries := make([][]byte, 0, minPackedSlabEntries+3)
	for index := range minPackedSlabEntries {
		tailSplitEntries = append(tailSplitEntries, fmt.Appendf(nil, "prefix_%04d_long_entry", index))
	}
	tailSplitEntries = append(tailSplitEntries, []byte("z"), []byte{0xC3}, []byte{0xA9})
	tailCount := uint32(len(tailSplitEntries))
	require.ErrorIs(t, VerifyStringSlab(buildSlabBytes(tailSplitEntries), tailCount, 0, nil), ErrInvalidUTF8)
	require.ErrorIs(t, VerifyStringSlab(buildSlabBytes16(tailSplitEntries), tailCount, SectionFlagOffsets16, nil), ErrInvalidUTF8)
}

func FuzzSlabVerification(f *testing.F) {
	f.Add([]byte{}, uint32(0), uint32(0), false)
	f.Add(makeBlobSlab(1, 8), uint32(1), uint32(8), true)
	f.Add(makeBlobSlab(65, 3), uint32(65), uint32(3), true)
	f.Add(makeBlobSlab(1025, 1), uint32(1025), uint32(0), false)
	names := [][]byte{[]byte("a"), []byte("a\x00"), []byte("long-key-a"), []byte("long-key-b")}
	f.Add(buildSlabBytes(names), uint32(len(names)), uint32(12), false)
	f.Fuzz(func(t *testing.T, section []byte, count, limit uint32, skipUTF8 bool) {
		maxBytes := entryLimit(limit, DefaultMaxBlobBytes)
		want := verifyBlobSlabSection(section, count, maxBytes)
		got := VerifyBlobSlabLimits(section, count, &VerifyLimits{MaxBlobBytes: limit})
		require.ErrorIs(t, got, want)
		offsets, data, err := splitSlab(section, count)
		if err != nil {
			return
		}
		want = verifyStringSlabEntries(offsets, data, skipUTF8, maxBytes)
		got = verifyPackedStringSlabEntries(offsets, data, skipUTF8, maxBytes)
		require.ErrorIs(t, got, want)
		if uint64(len(data)) <= maxOffsets16Bytes {
			offsets16 := make([]byte, 0, len(offsets)/2)
			fits16 := true
			for position := 0; position+int(slabEntrySize) <= len(offsets); position += int(slabEntrySize) {
				value := binary.LittleEndian.Uint32(offsets[position:])
				if value > math.MaxUint16 {
					fits16 = false
					break
				}
				offsets16 = binary.LittleEndian.AppendUint16(offsets16, uint16(value))
			}
			if fits16 {
				got16 := verifyPackedStringSlab16(offsets16, data, skipUTF8, maxBytes, false)
				require.ErrorIs(t, got16, want)
			}
		}
	})
}

func TestBlobSlabVerifyAndLookup(t *testing.T) {
	t.Parallel()

	blobs := [][]byte{
		{0xFF, 0xFE, 0x00, 0xED, 0xA0, 0x80},
		{0x01},
		{0x01},
	}
	blobSection := buildSlabBytes(blobs)
	require.NoError(t, VerifyBlobSlabLimits(blobSection, uint32(len(blobs)), nil))

	for index, want := range blobs {
		reference := uint32(index + 1)
		got, ok := BlobBytesAt(blobSection, uint32(len(blobs)), reference)
		require.True(t, ok)
		assert.Equal(t, want, got)
		assert.Equal(t, want, stringBytesUnchecked(blobSection, uint32(len(blobs)), reference))
	}
	zeroBlob, ok := BlobBytesAt(blobSection, uint32(len(blobs)), 0)
	assert.True(t, ok)
	assert.Nil(t, zeroBlob)
	assert.Nil(t, stringBytesUnchecked(blobSection, uint32(len(blobs)), 0))

	badStart := slices.Clone(blobSection)
	binary.LittleEndian.PutUint32(badStart[0:4], 1)
	require.ErrorIs(t, VerifyBlobSlabLimits(badStart, uint32(len(blobs)), nil), ErrNonCanonical)

	emptyBlob := buildSlabBytes([][]byte{{}})
	require.ErrorIs(t, VerifyBlobSlabLimits(emptyBlob, 1, nil), ErrBoundsViolation)

	trailingBlob := append(slices.Clone(blobSection), 0x00)
	require.ErrorIs(t, VerifyBlobSlabLimits(trailingBlob, uint32(len(blobs)), nil), ErrNonCanonical)
}

//rocq:ignore forbidden-call -- collectability test triggers GC cycles to verify weak pointer release
func TestCollectabilityCopyAndCloneStringSlab(t *testing.T) {
	type bigPayload struct {
		data []byte
	}

	makeLargeWire := func() (*bigPayload, SectionSlice) {
		stringSlab := buildSlabBytes([][]byte{
			[]byte("alpha-identifier-longer-than-thirty-two-bytes-for-heap-test"),
			[]byte("beta-identifier-longer-than-thirty-two-bytes-for-heap-test"),
		})
		largeBlob := bytes.Repeat([]byte{0x5A}, 2<<20)
		rootRecord := make([]byte, 16)
		encodedMessage, _, _ := buildTestMessage(t, SectionIDFirstSchema, false, []sectionInput{
			{
				sectionID:    SectionIDStringSlab,
				kind:         SectionKindStringSlab,
				data:         stringSlab,
				recordCount:  2,
				recordStride: 0,
			},
			{
				sectionID:    SectionIDBlobSlab,
				kind:         SectionKindBlobSlab,
				data:         buildSlabBytes([][]byte{largeBlob}),
				recordCount:  1,
				recordStride: 0,
			},
			{
				sectionID:    SectionIDFirstSchema,
				kind:         SectionKindRecordTable,
				data:         rootRecord,
				recordCount:  1,
				recordStride: 16,
			},
		})
		holder := &bigPayload{data: encodedMessage}
		section, err := OpenSection(holder.data, SectionIDStringSlab, nil)
		require.NoError(t, err)
		return holder, section
	}

	holderCopy, copiedSection := makeLargeWire()
	weakCopy := weak.Make(&holderCopy.data[0])
	copied := string(stringBytesUnchecked(copiedSection.Data, copiedSection.Descriptor.RecordCount, 1))
	holderCopy = nil
	copiedSection = SectionSlice{}
	for range 10 {
		runtime.GC()
		if weakCopy.Value() == nil {
			break
		}
	}
	assert.Nil(t, weakCopy.Value(), "string copy must not pin parent wire buffer")
	assert.Equal(t, "alpha-identifier-longer-than-thirty-two-bytes-for-heap-test", copied)

	holderClone, clonedSection := makeLargeWire()
	weakClone := weak.Make(&holderClone.data[0])
	detached := CloneStringSlab(clonedSection.Data, clonedSection.Descriptor.RecordCount)
	holderClone = nil
	clonedSection = SectionSlice{}
	for range 10 {
		runtime.GC()
		if weakClone.Value() == nil {
			break
		}
	}
	assert.Nil(t, weakClone.Value(), "CloneStringSlab must not pin parent wire buffer")
	assert.Equal(t, uint32(2), detached.Count())
	assert.Equal(t, "alpha-identifier-longer-than-thirty-two-bytes-for-heap-test", detached.String(1))
	assert.Equal(t, "beta-identifier-longer-than-thirty-two-bytes-for-heap-test", detached.Pinned(2))
	assert.Equal(t, []byte("beta-identifier-longer-than-thirty-two-bytes-for-heap-test"), detached.Bytes(2))
	assert.Nil(t, detached.Bytes(0))
	assert.Nil(t, detached.Bytes(3))

	emptyDetached := CloneStringSlab(nil, 0)
	assert.Equal(t, uint32(0), emptyDetached.Count())
	assert.Nil(t, emptyDetached.Bytes(1))
}

func TestSlabHotPathsDoNotAllocate(t *testing.T) {
	stringSlab := buildHotPathStringSlab()
	blobSlab := buildSlabBytes([][]byte{{0x01, 0x02, 0x03}, {0xFF, 0xFE}})

	var err error
	assertZeroAllocations(t, "VerifyStringSlab", func() {
		err = verifyStringSlabDefaults(stringSlab, 3, false)
	})
	require.NoError(t, err)

	assertZeroAllocations(t, "VerifyBlobSlab", func() {
		err = VerifyBlobSlabLimits(blobSlab, 2, nil)
	})
	require.NoError(t, err)

	var sinkBytes []byte
	assertZeroAllocations(t, "stringBytesUnchecked", func() {
		sinkBytes = stringBytesUnchecked(stringSlab, 3, 2)
	})
	require.NotEmpty(t, sinkBytes)
}

func TestCloneStringSlabRejectsMalformedOffsets(t *testing.T) {
	t.Parallel()

	valid := buildSlabBytes([][]byte{[]byte("alpha"), []byte("beta")})
	testCases := []struct {
		name    string
		section []byte
		count   uint32
	}{
		{name: "offset past the data", section: []byte{0, 0, 0, 0, 9, 0, 0, 0, 'a'}, count: 1},
		{name: "non-zero first offset", section: []byte{1, 0, 0, 0, 1, 0, 0, 0, 'a'}, count: 1},
		{name: "offsets out of order", section: []byte{0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 'a', 'b'}, count: 2},
		{name: "count above the offset table", section: valid, count: 3},
		{name: "offset table one byte short", section: valid[:11], count: 2},
		{name: "trailing data", section: append(slices.Clone(valid), 'x'), count: 2},
		{name: "empty section", section: nil, count: 1},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			detached := CloneStringSlab(testCase.section, testCase.count)
			assert.Zero(t, detached.Count())
			assert.NotPanics(t, func() {
				for reference := range testCase.count + 2 {
					assert.Nil(t, detached.Bytes(reference))
				}
			})
		})
	}

	detached := CloneStringSlab(valid, 2)
	require.Equal(t, uint32(2), detached.Count())
	assert.Equal(t, []byte("alpha"), detached.Bytes(1))
	assert.Equal(t, "beta", detached.Pinned(2))
	assert.Nil(t, detached.Bytes(3))
}

func TestCloneVerifiedStringSlabMatchesCloneStringSlab(t *testing.T) {
	t.Parallel()

	valid := buildSlabBytes([][]byte{[]byte("alpha"), []byte("beta"), []byte("gamma")})
	require.NoError(t, VerifyBlobSlabLimits(valid, 3, nil))

	checked := CloneStringSlab(valid, 3)
	verified := CloneVerifiedStringSlabWithFlags(valid, 3, 0)
	require.Equal(t, checked.Count(), verified.Count())
	for reference := range uint32(5) {
		assert.Equal(t, checked.Bytes(reference), verified.Bytes(reference))
	}

	valid[16] = 'X'
	assert.Equal(t, []byte("alpha"), verified.Bytes(1), "the clone must not share the original buffer")
}

func TestCloneVerifiedStringSlabWithZeroCountIsEmpty(t *testing.T) {
	t.Parallel()

	detached := CloneVerifiedStringSlabWithFlags(buildSlabBytes([][]byte{[]byte("alpha")}), 0, 0)
	assert.Zero(t, detached.Count())
	assert.Nil(t, detached.Bytes(1))
}

func TestCloneVerifiedStringSlabChecksOffsets(t *testing.T) {
	t.Parallel()

	for _, test := range []struct {
		name    string
		section []byte
		flags   uint8
	}{
		{name: "end past data", section: []byte{0, 0, 0, 0, 9, 0, 0, 0, 'a'}},
		{name: "truncated table", section: []byte{0, 0, 0, 0}},
		{name: "end past data 16", section: []byte{0, 0, 9, 0, 'a'}, flags: SectionFlagOffsets16},
	} {
		t.Run(test.name, func(t *testing.T) {
			t.Parallel()
			detached := CloneVerifiedStringSlabWithFlags(test.section, 1, test.flags)
			assert.Zero(t, detached.Count())
			assert.NotPanics(t, func() { assert.Nil(t, detached.Bytes(1)) })
			assert.Empty(t, detached.Pinned(1))
		})
	}
}

func FuzzCloneStringSlabNeverPanics(f *testing.F) {
	f.Add([]byte{0, 0, 0, 0, 1, 0, 0, 0, 'a'}, uint32(1))
	f.Add([]byte{0, 0, 0, 0, 9, 0, 0, 0, 'a'}, uint32(1))
	f.Add([]byte{0, 0, 0, 0}, uint32(0xFFFFFFFF))
	f.Fuzz(func(t *testing.T, section []byte, count uint32) {
		detached := CloneStringSlab(section, count)
		if detached.Count() == 0 {
			return
		}
		require.NoError(t, VerifyBlobSlabLimits(section, count, nil))
		for reference := range min(detached.Count(), 64) + 1 {
			checked, ok := StringBytesAt(section, count, reference)
			require.True(t, ok)
			require.Equal(t, checked, detached.Bytes(reference))
		}
	})
}

func TestVerifyBlobSlabFaultOrder(t *testing.T) {
	t.Parallel()

	const entryBytes = 4
	limits := VerifyLimits{MaxBlobBytes: entryBytes}
	for _, test := range []struct {
		edits      map[uint32]uint32
		want       error
		name       string
		dataLength int
		count      uint32
	}{
		{name: "empty"},
		{name: "unclaimed bytes without entries", dataLength: 1, want: ErrNonCanonical},
		{name: "single blob at limit", count: 1, dataLength: 4},
		{name: "single empty blob", count: 1, edits: map[uint32]uint32{1: 0}, want: ErrBoundsViolation},
		{name: "single blob past end", count: 1, dataLength: 4, edits: map[uint32]uint32{1: 5}, want: ErrBoundsViolation},
		{name: "single blob over limit", count: 1, dataLength: 5, edits: map[uint32]uint32{1: 5}, want: ErrLimitExceeded},
		{name: "single blob with trailing data", count: 1, dataLength: 5, want: ErrNonCanonical},
		{name: "one full block", count: 4, dataLength: 16},
		{name: "two blocks and tail", count: 9, dataLength: 36},
		{name: "empty first entry", count: 5, dataLength: 20, edits: map[uint32]uint32{1: 0}, want: ErrBoundsViolation},
		{name: "reversed middle offset", count: 5, dataLength: 20, edits: map[uint32]uint32{3: 7}, want: ErrBoundsViolation},
		{name: "oversized before reversal", count: 5, dataLength: 20, edits: map[uint32]uint32{2: 9, 3: 7}, want: ErrLimitExceeded},
		{name: "reversal before oversized", count: 5, dataLength: 20, edits: map[uint32]uint32{2: 3}, want: ErrBoundsViolation},
		{name: "bound before size for one entry", count: 5, dataLength: 20, edits: map[uint32]uint32{3: 21}, want: ErrBoundsViolation},
		{name: "oversized before next block", count: 8, dataLength: 32, edits: map[uint32]uint32{4: 17, 5: 16}, want: ErrLimitExceeded},
		{name: "empty across blocks", count: 8, dataLength: 32, edits: map[uint32]uint32{5: 16}, want: ErrBoundsViolation},
		{name: "oversized in tail", count: 9, dataLength: 37, edits: map[uint32]uint32{9: 37}, want: ErrLimitExceeded},
		{name: "past end in tail", count: 9, dataLength: 36, edits: map[uint32]uint32{9: 37}, want: ErrBoundsViolation},
		{name: "trailing bytes after block", count: 8, dataLength: 33, want: ErrNonCanonical},
		{name: "trailing bytes after tail", count: 9, dataLength: 37, want: ErrNonCanonical},
	} {
		t.Run(test.name, func(t *testing.T) {
			offsetsEnd := (int(test.count) + 1) * entryBytes
			section := make([]byte, offsetsEnd+test.dataLength)
			for entry := uint32(1); entry <= test.count; entry++ {
				end := entry * entryBytes
				if value, ok := test.edits[entry]; ok {
					end = value
				}
				binary.LittleEndian.PutUint32(section[entry*entryBytes:], end)
			}
			require.ErrorIs(t, VerifyBlobSlabLimits(section, test.count, &limits), test.want)
		})
	}
}

func TestVerifyBlobSlabBlocksAgree(t *testing.T) {
	t.Parallel()

	const entryBytes = 16
	limits := VerifyLimits{MaxBlobBytes: entryBytes}
	for _, count := range []int{1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 63, 64, 65, 127, 128, 129} {
		offsetsEnd := (uint64(count) + 1) * slabEntrySize
		section := make([]byte, offsetsEnd+uint64(count*entryBytes))
		offsets := section[slabEntrySize:offsetsEnd]
		for index := range count {
			binary.LittleEndian.PutUint32(offsets[uint64(index)*slabEntrySize:], uint32((index+1)*entryBytes))
		}
		require.NoError(t, verifyBlobSlabBlocks(section, uint32(count), entryBytes))
		for index := range count {
			offset := offsets[uint64(index)*slabEntrySize:]
			original := binary.LittleEndian.Uint32(offset)
			for _, value := range []uint32{0, original - entryBytes, original - 1, original, original + 1, ^uint32(0)} {
				binary.LittleEndian.PutUint32(offset, value)
				want := verifyBlobSlabSection(section, uint32(count), entryBytes)
				err := verifyBlobSlabBlocks(section, uint32(count), entryBytes)
				require.ErrorIs(t, err, want, "entry %d of %d with end %d", index+1, count, value)
				err = VerifyBlobSlabLimits(section, uint32(count), &limits)
				require.ErrorIs(t, err, want, "entry %d of %d with end %d", index+1, count, value)
			}
			binary.LittleEndian.PutUint32(offset, original)
		}
	}
}

func TestSplitSlabAtOffsetTableBoundary(t *testing.T) {
	t.Parallel()

	exact := []byte{0, 0, 0, 0, 0, 0, 0, 0}
	offsets, data, err := splitSlab(exact, 1)
	require.NoError(t, err)
	assert.Len(t, offsets, 4)
	assert.Empty(t, data)

	_, _, err = splitSlab(exact[:7], 1)
	require.ErrorIs(t, err, ErrBoundsViolation)

	_, _, err = splitSlab([]byte{0, 0, 0, 1}, 0)
	require.ErrorIs(t, err, ErrNonCanonical)
}

func TestOffsets16StringAndBlobSlabs(t *testing.T) {
	t.Parallel()

	validStrings := [][]byte{
		[]byte("alpha"),
		[]byte("caf\xc3\xa9"),
		[]byte("z"),
		[]byte("\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e"),
		[]byte("\xf0\x9f\x8e\x89"),
	}
	slab16 := buildSlabBytes16(validStrings)
	count := uint32(len(validStrings))
	require.NoError(t, VerifyStringSlab(slab16, count, SectionFlagOffsets16, nil))
	require.NoError(t, VerifyBlobSlab(slab16, count, SectionFlagOffsets16, nil))

	zeroBytes, ok := StringBytesAt16(slab16, count, 0)
	assert.True(t, ok)
	assert.Nil(t, zeroBytes)
	zeroBlob, ok := BlobBytesAt16(slab16, count, 0)
	assert.True(t, ok)
	assert.Nil(t, zeroBlob)

	for index, want := range validStrings {
		reference := uint32(index + 1)
		got, found := StringBytesAt16(slab16, count, reference)
		require.True(t, found)
		assert.Equal(t, want, got)
		assert.Equal(t, len(got), cap(got))

		gotFlags, found := StringBytesAtFlags(slab16, count, reference, SectionFlagOffsets16)
		require.True(t, found)
		assert.Equal(t, want, gotFlags)

		gotBlob, found := BlobBytesAt16(slab16, count, reference)
		require.True(t, found)
		assert.Equal(t, want, gotBlob)

		gotBlobFlags, found := BlobBytesAtFlags(slab16, count, reference, SectionFlagOffsets16)
		require.True(t, found)
		assert.Equal(t, want, gotBlobFlags)
	}
	_, ok = StringBytesAt16(slab16, count, count+1)
	assert.False(t, ok)
	_, ok = StringBytesAt16([]byte{0}, 1, 1)
	assert.False(t, ok)
	_, ok = BlobBytesAt16(slab16, count, count+1)
	assert.False(t, ok)

	reversed := []byte{0, 0, 2, 0, 1, 0, 'a', 'b'}
	_, ok = StringBytesAt16(reversed, 2, 2)
	assert.False(t, ok)
	pastEnd := []byte{0, 0, 9, 0, 'a'}
	_, ok = StringBytesAt16(pastEnd, 1, 1)
	assert.False(t, ok)

	slab32 := buildSlabBytes(validStrings)
	got32, ok := StringBytesAtFlags(slab32, count, 2, 0)
	require.True(t, ok)
	assert.Equal(t, validStrings[1], got32)
	gotBlob32, ok := BlobBytesAtFlags(slab32, count, 2, 0)
	require.True(t, ok)
	assert.Equal(t, validStrings[1], gotBlob32)

	require.NoError(t, VerifyStringSlab([]byte{0, 0}, 0, SectionFlagOffsets16, nil))
	require.ErrorIs(t, VerifyStringSlab([]byte{0, 0, 'x'}, 0, SectionFlagOffsets16, nil), ErrNonCanonical)
	require.ErrorIs(t, VerifyStringSlab([]byte{1, 0}, 0, SectionFlagOffsets16, nil), ErrNonCanonical)
	require.ErrorIs(t, VerifyStringSlab([]byte{0}, 0, SectionFlagOffsets16, nil), ErrBoundsViolation)
	require.ErrorIs(t, VerifyStringSlab(buildSlabBytes16([][]byte{{0xC3}, {0xA9}}), 2, SectionFlagOffsets16, nil), ErrInvalidUTF8)
	require.ErrorIs(t, VerifyStringSlab(buildSlabBytes16([][]byte{{0xFF}}), 1, SectionFlagOffsets16, nil), ErrInvalidUTF8)
	require.NoError(t, VerifyStringSlab(buildSlabBytes16([][]byte{{0xFF}}), 1, SectionFlagOffsets16, &VerifyLimits{SkipUTF8Check: true}))
	require.ErrorIs(t, VerifyStringSlab(buildSlabBytes16([][]byte{[]byte("beta"), []byte("alpha")}), 2, SectionFlagOffsets16, nil), ErrUnsorted)
	require.ErrorIs(t, VerifyStringSlab(buildSlabBytes16([][]byte{[]byte("same"), []byte("same")}), 2, SectionFlagOffsets16, nil), ErrUnsorted)
	require.ErrorIs(t, VerifyStringSlab(buildSlabBytes16([][]byte{[]byte("")}), 1, SectionFlagOffsets16, nil), ErrBoundsViolation)
	require.ErrorIs(t, VerifyStringSlab(append(slices.Clone(slab16), 'x'), count, SectionFlagOffsets16, nil), ErrNonCanonical)
	require.ErrorIs(t, VerifyStringSlab(slab16, count, SectionFlagOffsets16, &VerifyLimits{MaxStringBytes: 4}), ErrLimitExceeded)

	require.NoError(t, VerifyBlobSlab([]byte{0, 0}, 0, SectionFlagOffsets16, nil))
	require.ErrorIs(t, VerifyBlobSlab([]byte{0, 0, 1}, 0, SectionFlagOffsets16, nil), ErrNonCanonical)
	require.ErrorIs(t, VerifyBlobSlab([]byte{1, 0, 2, 0, 'a', 'b'}, 1, SectionFlagOffsets16, nil), ErrNonCanonical)
	require.ErrorIs(t, VerifyBlobSlab(reversed, 2, SectionFlagOffsets16, nil), ErrBoundsViolation)
	require.ErrorIs(t, VerifyBlobSlab(pastEnd, 1, SectionFlagOffsets16, nil), ErrBoundsViolation)
	require.ErrorIs(t, VerifyBlobSlab(slab16, count, SectionFlagOffsets16, &VerifyLimits{MaxBlobBytes: 4}), ErrLimitExceeded)

	atLimit := buildSlabBytes16([][]byte{bytes.Repeat([]byte{'a'}, math.MaxUint16)})
	require.NoError(t, VerifyStringSlab(atLimit, 1, SectionFlagOffsets16, nil))
	require.NoError(t, VerifyBlobSlab(atLimit, 1, SectionFlagOffsets16, nil))
	overLimit := append(slices.Clone(atLimit), 'b')
	require.ErrorIs(t, VerifyStringSlab(overLimit, 1, SectionFlagOffsets16, nil), ErrBoundsViolation)
	require.ErrorIs(t, VerifyBlobSlab(overLimit, 1, SectionFlagOffsets16, nil), ErrBoundsViolation)

	detached := CloneStringSlabWithFlags(slab16, count, SectionFlagOffsets16)
	require.Equal(t, count, detached.Count())
	for index, want := range validStrings {
		reference := uint32(index + 1)
		assert.Equal(t, want, detached.Bytes(reference))
		assert.Equal(t, string(want), detached.String(reference))
		assert.Equal(t, string(want), detached.Pinned(reference))
		assert.Equal(t, len(want), cap(detached.Bytes(reference)))
	}
	assert.Nil(t, detached.Bytes(0))
	assert.Nil(t, detached.Bytes(count+1))
	assert.Empty(t, detached.Pinned(0))
	assert.Empty(t, detached.Pinned(count+1))

	verified := CloneVerifiedStringSlabWithFlags(slab16, count, SectionFlagOffsets16)
	require.Equal(t, count, verified.Count())
	mutated := slices.Clone(slab16)
	mutated[len(mutated)-1] ^= 0xFF
	assert.Equal(t, validStrings[len(validStrings)-1], verified.Bytes(count))

	assert.Zero(t, CloneStringSlabWithFlags(reversed, 2, SectionFlagOffsets16).Count())
	assert.Zero(t, CloneStringSlabWithFlags(pastEnd, 1, SectionFlagOffsets16).Count())
	assert.Zero(t, CloneStringSlabWithFlags(slab16, 0, SectionFlagOffsets16).Count())
	assert.Zero(t, CloneVerifiedStringSlabWithFlags(slab16, 0, SectionFlagOffsets16).Count())
	if SafeBuild {
		assert.Zero(t, CloneVerifiedStringSlabWithFlags(pastEnd, 1, SectionFlagOffsets16).Count())
	}
}

func TestOffsets16HotPathsDoNotAllocate(t *testing.T) {
	slab16 := buildSlabBytes16([][]byte{
		[]byte("alpha-entry-longer-than-thirty-two-bytes-to-force-escape-check"),
		[]byte("beta-entry-longer-than-thirty-two-bytes-to-force-escape-check"),
		[]byte("gamma-entry-longer-than-thirty-two-bytes-to-force-escape-check"),
	})
	detached := CloneStringSlabWithFlags(slab16, 3, SectionFlagOffsets16)

	var (
		err  error
		text []byte
		ok   bool
	)
	assertZeroAllocations(t, "VerifyStringSlab(16)", func() {
		err = VerifyStringSlab(slab16, 3, SectionFlagOffsets16, nil)
	})
	require.NoError(t, err)

	assertZeroAllocations(t, "VerifyBlobSlab(16)", func() {
		err = VerifyBlobSlab(slab16, 3, SectionFlagOffsets16, nil)
	})
	require.NoError(t, err)

	assertZeroAllocations(t, "StringBytesAt16", func() {
		text, ok = StringBytesAt16(slab16, 3, 2)
	})
	require.True(t, ok)
	require.NotEmpty(t, text)

	assertZeroAllocations(t, "DetachedStrings.Bytes(16)", func() {
		text = detached.Bytes(2)
	})
	require.NotEmpty(t, text)

	if !SafeBuild {
		var pinned string
		assertZeroAllocations(t, "DetachedStrings.Pinned(16)", func() {
			pinned = detached.Pinned(2)
		})
		require.NotEmpty(t, pinned)
	}
}

func verifyStringSlabDefaults(section []byte, count uint32, skipUTF8 bool) error {
	return verifyStringSlabSection(section, count, skipUTF8, uint64(DefaultMaxStringBytes))
}

func buildSlabBytes(entries [][]byte) []byte {
	offsetsLength := (len(entries) + 1) * 4
	totalData := 0
	for _, entry := range entries {
		totalData += len(entry)
	}
	output := make([]byte, offsetsLength+totalData)
	var offset uint32
	binary.LittleEndian.PutUint32(output[0:4], 0)
	dataPosition := offsetsLength
	for index, entry := range entries {
		copy(output[dataPosition:], entry)
		dataPosition += len(entry)
		offset += uint32(len(entry))
		binary.LittleEndian.PutUint32(output[(index+1)*4:(index+2)*4], offset)
	}
	return output
}

func buildSlabBytes16(entries [][]byte) []byte {
	offsetsLength := (len(entries) + 1) * 2
	totalData := 0
	for _, entry := range entries {
		totalData += len(entry)
	}
	output := make([]byte, offsetsLength+totalData)
	var offset uint16
	binary.LittleEndian.PutUint16(output[0:2], 0)
	dataPosition := offsetsLength
	for index, entry := range entries {
		copy(output[dataPosition:], entry)
		dataPosition += len(entry)
		offset += uint16(len(entry))
		binary.LittleEndian.PutUint16(output[(index+1)*2:(index+2)*2], offset)
	}
	return output
}

func buildHotPathStringSlab() []byte {
	return buildSlabBytes([][]byte{
		[]byte("alpha-entry-longer-than-thirty-two-bytes-to-force-escape-check"),
		[]byte("beta-entry-longer-than-thirty-two-bytes-to-force-escape-check"),
		[]byte("gamma-entry-longer-than-thirty-two-bytes-to-force-escape-check"),
	})
}

func makeSortedStringSlab(count int, multiByteUTF8 bool) ([]byte, []string) {
	items := make([]string, count)
	for index := range count {
		if multiByteUTF8 {
			items[index] = fmt.Sprintf("pkg/mod_%04d/caf\xc3\xa9_\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e_sym_%05d", index/32, index)
		} else {
			items[index] = fmt.Sprintf("pkg/module_%04d/internal/symbol_name_%05d", index/32, index)
		}
	}
	slices.Sort(items)
	entries := make([][]byte, count)
	for index, text := range items {
		entries[index] = []byte(text)
	}
	return buildSlabBytes(entries), items
}

func makeBlobSlab(count, blobSize int) []byte {
	entries := make([][]byte, count)
	for index := range count {
		payload := make([]byte, blobSize)
		for position := range payload {
			payload[position] = byte((index*31 + position*17) & 0xFF)
		}
		entries[index] = payload
	}
	return buildSlabBytes(entries)
}

func makeDistinctStringSlab(count int, offsets16 bool) []byte {
	items := make([]string, count)
	for index := range count {
		items[index] = fmt.Sprintf("%08x-service-op-%04d", uint32(index)*2654435761, index)
	}
	slices.Sort(items)
	entries := make([][]byte, count)
	for index, text := range items {
		entries[index] = []byte(text)
	}
	if offsets16 {
		return buildSlabBytes16(entries)
	}
	return buildSlabBytes(entries)
}

func BenchmarkVerifyStringSlab(b *testing.B) {
	cases := []struct {
		name          string
		count         int
		multiByteUTF8 bool
		skipUTF8      bool
	}{
		{name: "ASCII_128", count: 128, multiByteUTF8: false, skipUTF8: false},
		{name: "ASCII_4096", count: 4096, multiByteUTF8: false, skipUTF8: false},
		{name: "ASCII_4096_SkipUTF8", count: 4096, multiByteUTF8: false, skipUTF8: true},
		{name: "UTF8_128", count: 128, multiByteUTF8: true, skipUTF8: false},
		{name: "UTF8_4096", count: 4096, multiByteUTF8: true, skipUTF8: false},
		{name: "UTF8_4096_SkipUTF8", count: 4096, multiByteUTF8: true, skipUTF8: true},
	}

	for _, testCase := range cases {
		slab, _ := makeSortedStringSlab(testCase.count, testCase.multiByteUTF8)
		count := uint32(testCase.count)
		b.Run(testCase.name, func(b *testing.B) {
			b.SetBytes(int64(len(slab)))
			b.ReportAllocs()
			for b.Loop() {
				if err := verifyStringSlabDefaults(slab, count, testCase.skipUTF8); err != nil {
					require.NoError(b, err)
				}
			}
		})
	}

	for _, testCase := range []struct {
		name      string
		count     int
		offsets16 bool
	}{
		{name: "Distinct_1024", count: 1024, offsets16: false},
		{name: "Distinct_1024_Offsets16", count: 1024, offsets16: true},
		{name: "Distinct_4096", count: 4096, offsets16: false},
	} {
		slab := makeDistinctStringSlab(testCase.count, testCase.offsets16)
		count := uint32(testCase.count)
		var flags uint8
		if testCase.offsets16 {
			flags = SectionFlagOffsets16
		}
		b.Run(testCase.name, func(b *testing.B) {
			b.SetBytes(int64(len(slab)))
			b.ReportAllocs()
			for b.Loop() {
				if err := VerifyStringSlab(slab, count, flags, nil); err != nil {
					require.NoError(b, err)
				}
			}
		})
	}
}

func BenchmarkVerifyBlobSlab(b *testing.B) {
	cases := []struct {
		name     string
		count    int
		blobSize int
	}{
		{name: "1x64KiB", count: 1, blobSize: 64 << 10},
		{name: "4x256B", count: 4, blobSize: 256},
		{name: "64x256B", count: 64, blobSize: 256},
		{name: "128x256B", count: 128, blobSize: 256},
		{name: "4096x256B", count: 4096, blobSize: 256},
	}

	for _, testCase := range cases {
		slab := makeBlobSlab(testCase.count, testCase.blobSize)
		count := uint32(testCase.count)
		b.Run(testCase.name, func(b *testing.B) {
			b.SetBytes(int64((uint64(count) + 1) * slabEntrySize))
			b.ReportAllocs()
			for b.Loop() {
				if err := VerifyBlobSlabLimits(slab, count, nil); err != nil {
					require.NoError(b, err)
				}
			}
		})
	}
}

func BenchmarkStringBytesUnchecked(b *testing.B) {
	const count = 4096
	slab, _ := makeSortedStringSlab(count, false)
	references := make([]uint32, count)
	for index := range count {
		references[index] = uint32(((index * 997) % count) + 1)
	}

	b.Run("SingleLookup", func(b *testing.B) {
		b.ReportAllocs()
		var index uint32
		for b.Loop() {
			reference := references[index&(count-1)]
			benchmarkBytes = stringBytesUnchecked(slab, count, reference)
			index++
		}
	})

	b.Run("Scan4096", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			var total int
			for _, reference := range references {
				total += len(stringBytesUnchecked(slab, count, reference))
			}
			benchmarkResult = total
		}
	})
}

func BenchmarkCloneStringSlab(b *testing.B) {
	for _, count := range []int{128, 4096} {
		slab, _ := makeSortedStringSlab(count, false)
		entryCount := uint32(count)
		b.Run(fmt.Sprintf("%d", count), func(b *testing.B) {
			b.SetBytes(int64(len(slab)))
			b.ReportAllocs()
			for b.Loop() {
				benchmarkDetachedStrings = CloneStringSlab(slab, entryCount)
			}
		})
		b.Run(fmt.Sprintf("Verified_%d", count), func(b *testing.B) {
			b.SetBytes(int64(len(slab)))
			b.ReportAllocs()
			for b.Loop() {
				benchmarkDetachedStrings = CloneVerifiedStringSlabWithFlags(slab, entryCount, 0)
			}
		})
	}
}

func packedTailEntries(width int, unicode bool) [][]byte {
	entries := make([][]byte, minPackedSlabEntries, minPackedSlabEntries+2)
	entries[0] = []byte("00000000a")
	for i := 1; i < len(entries); i++ {
		entries[i] = []byte{'0' + byte(i)}
	}
	if unicode {
		entries[1] = append(entries[1], 0xc3, 0xa9)
	}
	entries = append(entries, []byte("yyyyyyyy"))
	if width > 0 {
		entries = append(entries, bytes.Repeat([]byte("z"), width))
	}
	return entries
}

func generateCheckedSlab(size, mode uint8) ([]byte, []byte, packedSlabState) {
	entries := packedTailEntries(int(size%10), false)
	switch mode % 4 {
	case 1:
		entries[1] = []byte("00000000a")
	case 2:
		entries[1] = []byte("00000000b")
	case 3:
		entries[len(entries)-1] = []byte("!")
	}
	slab := buildSlabBytes16(entries)
	base := 2 * (len(entries) + 1)
	data := slab[base:]
	first := uint64(binary.LittleEndian.Uint16(slab[2:4]))
	return slab[4:base], data, packedSlabState{start: 0, end: first, key: binary.BigEndian.Uint64(data[:8])}
}

func generatePackedOffsets16(size, mode uint8, offsets, data []byte, limit uint64, checked bool) ([]byte, []byte, uint64, bool) {
	if !checked {
		return offsets, data, limit, false
	}
	remaining, data, state := generateCheckedSlab(size, mode)
	offsets = binary.LittleEndian.AppendUint16(nil, uint16(state.end))
	return append(offsets, remaining...), data, max(limit, uint64(len(data))), true
}

func generatePackedLoop16(size, mode uint8) ([]byte, []byte, packedSlabState) {
	remaining, data, state := generateCheckedSlab(size, mode)
	switch mode % 8 {
	case 4:
		binary.LittleEndian.PutUint16(remaining, 0)
	case 5:
		binary.LittleEndian.PutUint16(remaining, uint16(len(data)+1))
	case 6:
		remaining = remaining[:len(remaining)-1]
	}
	return remaining, data, state
}

func generatePackedLoop32(size, mode uint8) ([]byte, []byte, packedSlabState) {
	short, data, state := generatePackedLoop16(size, mode)
	long := make([]byte, len(short)*2)
	for i := 0; i+2 <= len(short); i += 2 {
		binary.LittleEndian.PutUint32(long[2*i:], uint32(binary.LittleEndian.Uint16(short[i:])))
	}
	return long, data, state
}

func generateStringEntries(size, mode uint8, offsets, data []byte) ([]byte, []byte) {
	if mode&8 != 0 {
		return offsets, data
	}
	if mode%8 == 7 {
		return nil, make([]byte, int(size&1))
	}
	remaining, data, state := generatePackedLoop32(size, mode)
	offsets = make([]byte, 4, 4+len(remaining))
	binary.LittleEndian.PutUint32(offsets, uint32(state.end))
	return append(offsets, remaining...), data
}

func generateTailSlab(size, mode uint8, small bool) ([]byte, []byte, bool, packedSlabState) {
	data := append([]byte("pa"), bytes.Repeat([]byte("z"), int(size%8))...)
	state := packedSlabState{start: 1, end: 2, key: uint64('a') << 56}
	offsets := make([]byte, slabOffsetStep(small))
	end := uint16(len(data))
	switch mode % 6 {
	case 1:
		end++
	case 2:
		end = 1
	case 3:
		offsets = offsets[:len(offsets)-1]
		return offsets, data, small, state
	case 4:
		if len(data) > 2 {
			data[2] = '!'
		}
	}
	if small {
		binary.LittleEndian.PutUint16(offsets, end)
	} else {
		binary.LittleEndian.PutUint32(offsets, uint32(end))
	}
	return offsets, data, small, state
}

func generateEqualKeyPair(mode uint8, left, right []byte) ([]byte, uint64, uint64, uint64) {
	const prefix = "prefix!!"
	first, second := prefix, prefix
	switch mode % 6 {
	case 0:
		first, second = prefix[:7], "prefix!\x00"
	case 1:
		first, second = "prefix!\x00", prefix[:7]
	case 2:
		first, second = "prefix!!a", "prefix!!b"
	case 3:
		first, second = "prefix!!b", "prefix!!a"
	default:
		first, second = prefix+string(left), prefix+string(right)
	}
	data := append([]byte("p"), first...)
	data = append(data, second...)
	return data, 1, uint64(1 + len(first)), uint64(len(data))
}

//rocq:ensures result claim=P-SLAB-STRING
func probePackedTailWindow(size uint8, small, unicode bool) bool {
	entries := packedTailEntries(int(size%10), unicode)
	count := uint32(len(entries))
	var section []byte
	var flags uint8
	if small {
		section = buildSlabBytes16(entries)
		flags = SectionFlagOffsets16
	} else {
		section = buildSlabBytes(entries)
	}
	if VerifyStringSlab(section, count, flags, nil) != nil {
		return false
	}
	section[len(section)-len(entries[len(entries)-1])] = '!'
	return errors.Is(VerifyStringSlab(section, count, flags, nil), ErrUnsorted)
}

func TestPackedEqualKeyPair(t *testing.T) {
	t.Parallel()
	for mode := range uint8(6) {
		for _, suffix := range []string{"", "x", "xy", "xz", "xyz"} {
			data, start, middle, end := generateEqualKeyPair(mode, []byte("xy"), []byte(suffix))
			want := bytes.Compare(data[start:middle], data[middle:end]) < 0
			assert.Equal(t, want, packedEqualKeyAscending(data, start, middle, end), "wrong order for mode %d, suffix %q", mode, suffix)
		}
	}
}

func TestPackedTailWindow(t *testing.T) {
	t.Parallel()
	for n := range uint8(10) {
		for flags := range 4 {
			small, unicode := flags&1 != 0, flags&2 != 0
			assert.True(t, probePackedTailWindow(n, small, unicode), "wrong tail check for residual %d, flags %d", n, flags)
			remaining, data, state := generateCheckedSlab(n, uint8(flags))
			err := verifyPackedStringSlab16CheckedASCII(remaining, data, state)
			if flags%2 == 0 {
				assert.NoError(t, err, "checked residual %d, flags %d", n, flags)
			} else {
				assert.ErrorIs(t, err, ErrUnsorted, "checked residual %d, flags %d", n, flags)
			}
		}
	}
	data := []byte("012345678")
	state := packedSlabState{start: 0, end: 1, key: uint64('0') << 56}
	for _, small := range []bool{false, true} {
		err := verifyPackedStringSlabTail(nil, data, small, true, 9, state)
		assert.ErrorIs(t, err, ErrNonCanonical, "trailing bytes were accepted, small %t", small)
	}
}
