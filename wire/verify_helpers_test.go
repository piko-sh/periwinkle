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
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestFailVerify(t *testing.T) {
	t.Parallel()

	var diagnostic VerifyDiagnostic
	err := FailVerify(&diagnostic, PhaseRecords, 7, 128, 3, "bad value", ErrInvalidValue)
	require.ErrorIs(t, err, ErrInvalidValue)
	assert.Equal(t, VerifyDiagnostic{
		Message:     "bad value",
		ByteOffset:  128,
		RecordIndex: 3,
		SectionID:   7,
		Phase:       PhaseRecords,
	}, diagnostic)

	assert.ErrorIs(t, FailVerify(nil, PhaseHeader, 0, 0, 0, "ignored", ErrTruncated), ErrTruncated)
}

func TestCheckOrphanStrings(t *testing.T) {
	t.Parallel()

	t.Run("empty slab succeeds", func(t *testing.T) {
		t.Parallel()
		require.NoError(t, CheckOrphanStrings(nil, SectionMeta{Count: 0}, nil))
	})

	t.Run("single word all referenced", func(t *testing.T) {
		t.Parallel()
		seen := []uint64{(uint64(1) << 1) | (uint64(1) << 2) | (uint64(1) << 3)}
		require.NoError(t, CheckOrphanStrings(seen, SectionMeta{Offset: 64, Count: 3, Present: true}, nil))
	})

	t.Run("single word missing one reports diagnostic", func(t *testing.T) {
		t.Parallel()
		seen := []uint64{(uint64(1) << 1) | (uint64(1) << 3)}
		var diagnostic VerifyDiagnostic
		err := CheckOrphanStrings(seen, SectionMeta{Offset: 64, Count: 3, Present: true}, &diagnostic)
		require.ErrorIs(t, err, ErrNonCanonical)
		assert.Equal(t, PhaseOrphanStrings, diagnostic.Phase)
		assert.Equal(t, SectionIDStringSlab, diagnostic.SectionID)
		assert.Equal(t, uint64(64), diagnostic.ByteOffset)
		assert.Equal(t, "orphan string in StringSlab", diagnostic.Message)
	})

	t.Run("exact 63 and 64 boundary", func(t *testing.T) {
		t.Parallel()
		seen63 := []uint64{^uint64(0) ^ 1}
		require.NoError(t, CheckOrphanStrings(seen63, SectionMeta{Offset: 48, Count: 63, Present: true}, nil))

		seen64 := []uint64{^uint64(0), 1}
		require.NoError(t, CheckOrphanStrings(seen64, SectionMeta{Offset: 48, Count: 64, Present: true}, nil))

		seen64MissingFirstWord := []uint64{^uint64(0) ^ (1 << 5), 1}
		require.ErrorIs(t, CheckOrphanStrings(seen64MissingFirstWord, SectionMeta{Offset: 48, Count: 64, Present: true}, nil), ErrNonCanonical)

		require.ErrorIs(t, CheckOrphanStrings([]uint64{^uint64(0)}, SectionMeta{Offset: 48, Count: 64, Present: true}, nil), ErrNonCanonical)
	})
}

func TestVerifyOwnedAndSharedCursors(t *testing.T) {
	t.Parallel()

	specs := []SectionSpec{
		{ID: SectionIDBlobSlab, Kind: SectionKindBlobSlab},
		{ID: 2, Kind: SectionKindRecordTable, Stride: 16},
		{ID: 3, Kind: SectionKindFixedVector, Stride: 4},
		{ID: 4, Kind: SectionKindRecordTable, Stride: 8},
	}
	sections := []SectionMeta{
		{Offset: 64, Count: 2, Present: true},
		{Offset: 128, Count: 3, Present: true},
		{Offset: 256, Count: 4, Present: true},
		{Offset: 320, Count: 2, Present: true},
	}
	owned := []bool{true, true, true, false}
	shared := []bool{false, false, false, true}

	require.NoError(t, VerifyOwnedCursors(false, specs, owned, sections, []uint64{0, 0, 0, 0}, nil))
	require.NoError(t, VerifyOwnedCursors(true, specs, owned, sections, []uint64{2, 3, 4, 0}, nil))

	var diagnostic VerifyDiagnostic
	err := VerifyOwnedCursors(true, specs, owned, sections, []uint64{1, 3, 4, 0}, &diagnostic)
	require.ErrorIs(t, err, ErrNonCanonical)
	assert.Equal(t, "orphan entries in owned section", diagnostic.Message)
	assert.Equal(t, SectionIDBlobSlab, diagnostic.SectionID)

	err = VerifyOwnedCursors(true, specs, owned, sections, []uint64{2, 2, 4, 0}, &diagnostic)
	require.ErrorIs(t, err, ErrNonCanonical)
	assert.Equal(t, "orphan records in owned table", diagnostic.Message)
	assert.Equal(t, uint16(2), diagnostic.SectionID)

	require.NoError(t, VerifySharedCursors(false, specs, shared, sections, []uint64{0, 0, 0, 0}, nil))
	require.NoError(t, VerifySharedCursors(true, specs, shared, sections, []uint64{0, 0, 0, 2}, nil))

	err = VerifySharedCursors(true, specs, shared, sections, []uint64{0, 0, 0, 1}, &diagnostic)
	require.ErrorIs(t, err, ErrNonCanonical)
	assert.Equal(t, "orphan records in shared table", diagnostic.Message)
	assert.Equal(t, uint16(4), diagnostic.SectionID)
}

func TestCheckOwnedSliceAndRefs(t *testing.T) {
	t.Parallel()

	encodePair := func(start, count uint32) []byte {
		raw := make([]byte, 8)
		binary.LittleEndian.PutUint32(raw[:4], start)
		binary.LittleEndian.PutUint32(raw[4:], count)
		return raw
	}

	var cursor uint64
	var diagnostic VerifyDiagnostic
	site := VerifySite{Diagnostic: &diagnostic, ByteOffset: 96, RecordIndex: 2, SectionID: 5}

	require.NoError(t, CheckOwnedSlice(encodePair(0, 0), 10, &cursor, 100, true, site))
	assert.Equal(t, uint64(0), cursor)

	err := CheckOwnedSlice(encodePair(1, 0), 10, &cursor, 100, true, site)
	require.ErrorIs(t, err, ErrNonCanonical)
	assert.Equal(t, "empty slice has non-zero start", diagnostic.Message)

	err = CheckOwnedSlice(encodePair(8, 3), 10, &cursor, 100, true, site)
	require.ErrorIs(t, err, ErrBoundsViolation)
	assert.Equal(t, "slice reference out of bounds", diagnostic.Message)

	err = CheckOwnedSlice(encodePair(0, 5), 10, &cursor, 4, true, site)
	require.ErrorIs(t, err, ErrLimitExceeded)
	assert.Equal(t, "collection length exceeds limit", diagnostic.Message)

	start, count, err := CheckOwnedSliceRange(encodePair(0, 3), 10, &cursor, 100, true, site)
	require.NoError(t, err)
	assert.Equal(t, uint32(0), start)
	assert.Equal(t, uint32(3), count)
	assert.Equal(t, uint64(3), cursor)

	err = CheckOwnedSlice(encodePair(4, 2), 10, &cursor, 100, true, site)
	require.ErrorIs(t, err, ErrNonCanonical)
	assert.Equal(t, "aliased or out-of-order slice reference", diagnostic.Message)

	require.NoError(t, CheckOwnedSlice(encodePair(4, 2), 10, &cursor, 100, false, site))
	assert.Equal(t, uint64(6), cursor)

	err = CheckOwnedSlice(encodePair(5, 1), 10, &cursor, 100, false, site)
	require.ErrorIs(t, err, ErrNonCanonical)

	var ownedCursor uint64
	require.ErrorIs(t, CheckOwnedRef(0, 5, &ownedCursor, false, true, site), ErrInvalidValue)
	require.NoError(t, CheckOwnedRef(0, 5, &ownedCursor, true, true, site))
	require.ErrorIs(t, CheckOwnedRef(6, 5, &ownedCursor, false, true, site), ErrBoundsViolation)
	require.NoError(t, CheckOwnedRef(1, 5, &ownedCursor, false, true, site))
	assert.Equal(t, uint64(1), ownedCursor)
	require.ErrorIs(t, CheckOwnedRef(3, 5, &ownedCursor, false, true, site), ErrNonCanonical)
	require.NoError(t, CheckOwnedRef(3, 5, &ownedCursor, false, false, site))
	assert.Equal(t, uint64(3), ownedCursor)

	var sharedCursor uint64
	require.ErrorIs(t, CheckSharedRef(0, 5, &sharedCursor, false, true, site), ErrInvalidValue)
	require.NoError(t, CheckSharedRef(0, 5, &sharedCursor, true, true, site))
	require.ErrorIs(t, CheckSharedRef(6, 5, &sharedCursor, false, true, site), ErrBoundsViolation)
	require.NoError(t, CheckSharedRef(1, 5, &sharedCursor, false, true, site))
	assert.Equal(t, uint64(1), sharedCursor)
	require.NoError(t, CheckSharedRef(1, 5, &sharedCursor, false, true, site))
	assert.Equal(t, uint64(1), sharedCursor)
	require.ErrorIs(t, CheckSharedRef(3, 5, &sharedCursor, false, true, site), ErrNonCanonical)
	require.NoError(t, CheckSharedRef(3, 5, &sharedCursor, false, false, site))

	seen := make([]uint64, 2)
	require.NoError(t, CheckStringRef(65, 70, seen, site))
	assert.NotZero(t, seen[1]&(1<<1))
	require.ErrorIs(t, CheckStringRef(71, 70, seen, site), ErrBoundsViolation)

	var blobCursor uint64
	require.NoError(t, CheckBlobRef(0, 4, &blobCursor, true, site))
	require.NoError(t, CheckBlobRef(1, 4, &blobCursor, true, site))
	require.ErrorIs(t, CheckBlobRef(3, 4, &blobCursor, true, site), ErrNonCanonical)
	require.ErrorIs(t, CheckBlobRef(5, 4, &blobCursor, true, site), ErrBoundsViolation)
}

func TestVerifyVectors(t *testing.T) {
	t.Parallel()

	const wideCount = 256
	buffer := make([]byte, wideCount*4)
	for index := range wideCount {
		binary.LittleEndian.PutUint32(buffer[index*4:], uint32(index%10+1))
	}
	meta := SectionMeta{Offset: 0, ByteLength: uint32(len(buffer)), Count: wideCount, Stride: 4, Present: true}
	if verifiedRecordBlockPrefix(buffer, 10, (1<<24)-1, 0) > 0 {
		assert.True(t, verifyWideStringVector(buffer, meta, 10))
	} else {
		assert.False(t, verifyWideStringVector(buffer, meta, 10))
	}
	require.NoError(t, VerifyStringVector(buffer, meta, 6, 10, nil, nil))

	seen := make([]uint64, 1)
	require.NoError(t, VerifyStringVector(buffer, meta, 6, 10, seen, nil))
	require.NoError(t, CheckOrphanStrings(seen, SectionMeta{Count: 10, Present: true}, nil))

	binary.LittleEndian.PutUint32(buffer[(wideCount-1)*4:], 11)
	assert.False(t, verifyWideStringVector(buffer, meta, 10))
	var diagnostic VerifyDiagnostic
	err := VerifyStringVector(buffer, meta, 6, 10, nil, &diagnostic)
	require.ErrorIs(t, err, ErrBoundsViolation)
	assert.Equal(t, uint32(wideCount-1), diagnostic.RecordIndex)

	refBuffer := make([]byte, 12)
	binary.LittleEndian.PutUint32(refBuffer[0:], 1)
	binary.LittleEndian.PutUint32(refBuffer[4:], 1)
	binary.LittleEndian.PutUint32(refBuffer[8:], 2)
	refMeta := SectionMeta{Offset: 0, ByteLength: 12, Count: 3, Stride: 4, Present: true}
	var sharedCursor uint64
	require.NoError(t, VerifyRefVector(refBuffer, refMeta, 7, 3, &sharedCursor, true, &diagnostic))
	assert.Equal(t, uint64(2), sharedCursor)

	binary.LittleEndian.PutUint32(refBuffer[8:], 0)
	require.ErrorIs(t, VerifyRefVector(refBuffer, refMeta, 7, 3, nil, false, &diagnostic), ErrInvalidValue)
	assert.Equal(t, uint32(2), diagnostic.RecordIndex)

	blobBuffer := make([]byte, 12)
	binary.LittleEndian.PutUint32(blobBuffer[0:], 0)
	binary.LittleEndian.PutUint32(blobBuffer[4:], 1)
	binary.LittleEndian.PutUint32(blobBuffer[8:], 2)
	var blobCursor uint64
	require.NoError(t, VerifyBlobVector(blobBuffer, refMeta, 8, 2, &blobCursor, true, &diagnostic))
	assert.Equal(t, uint64(2), blobCursor)

	boolBuffer := make([]byte, 45)
	for index := range boolBuffer {
		boolBuffer[index] = byte(index % 2)
	}
	boolMeta := SectionMeta{Offset: 0, ByteLength: uint32(len(boolBuffer)), Count: uint32(len(boolBuffer)), Stride: 1, Present: true}
	require.NoError(t, VerifyBoolVector(boolBuffer, boolMeta, 9, &diagnostic))
	boolBuffer[43] = 2
	require.ErrorIs(t, VerifyBoolVector(boolBuffer, boolMeta, 9, &diagnostic), ErrInvalidValue)
	assert.Equal(t, uint32(43), diagnostic.RecordIndex)
	assert.Equal(t, uint64(43), diagnostic.ByteOffset)

	enumBuffer := make([]byte, 4)
	binary.LittleEndian.PutUint16(enumBuffer[0:], 1)
	binary.LittleEndian.PutUint16(enumBuffer[2:], 99)
	enumMeta := SectionMeta{Offset: 0, ByteLength: 4, Count: 2, Stride: 2, Present: true}
	validEnum := func(v uint64) bool { return v <= 2 }
	require.NoError(t, VerifyEnumVector(enumBuffer, enumMeta, 10, true, false, validEnum, &diagnostic))
	err = VerifyEnumVector(enumBuffer, enumMeta, 10, true, true, validEnum, &diagnostic)
	require.ErrorIs(t, err, ErrInvalidValue)
	assert.Equal(t, "unknown open enum in vector", diagnostic.Message)
	assert.Equal(t, uint32(1), diagnostic.RecordIndex)
	err = VerifyEnumVector(enumBuffer, enumMeta, 10, false, false, validEnum, &diagnostic)
	require.ErrorIs(t, err, ErrInvalidValue)
	assert.Equal(t, "invalid enum in vector", diagnostic.Message)
}

func TestVerifyStringRecords1Through4(t *testing.T) {
	t.Parallel()

	var bounded, padding uint32
	for r := range uint32(6) {
		bounded |= (1 << (r*4 + 1)) | (1 << (r*4 + 2))
		padding |= 1 << (r*4 + 3)
	}
	spec2 := StringRecordSpec{
		PadOffsets:  [4]uint32{12},
		PadLengths:  [4]uint32{4},
		StrOffsets:  [4]uint32{4, 8},
		Stride:      16,
		BoundedMask: bounded,
		PaddingMask: padding,
		SectionID:   11,
		PadCount:    1,
	}

	const count = 80
	buffer := make([]byte, count*16)
	for index := range count {
		base := index * 16
		binary.LittleEndian.PutUint32(buffer[base+4:], uint32(index%20+1))
		binary.LittleEndian.PutUint32(buffer[base+8:], uint32((index+5)%20+1))
	}
	meta := SectionMeta{Offset: 0, ByteLength: uint32(len(buffer)), Count: count, Stride: 16, Present: true}

	require.NoError(t, VerifyStringRecords2(buffer, meta, spec2, 20, nil, nil))

	seen1 := make([]uint64, 1)
	require.NoError(t, VerifyStringRecords2(buffer, meta, spec2, 20, seen1, nil))
	require.NoError(t, CheckOrphanStrings(seen1, SectionMeta{Count: 20, Present: true}, nil))

	seenSmall := make([]uint64, 16)
	require.NoError(t, VerifyStringRecords2(buffer, meta, spec2, 500, seenSmall, nil))
	assert.NotZero(t, seenSmall[0]&(1<<1))

	seenGeneral := make([]uint64, 32)
	require.NoError(t, VerifyStringRecords2(buffer, meta, spec2, 1500, seenGeneral, nil))
	assert.NotZero(t, seenGeneral[0]&(1<<1))

	buffer4 := make([]byte, 32*16)
	for index := range 32 {
		base := index * 16
		binary.LittleEndian.PutUint32(buffer4[base+0:], 1)
		binary.LittleEndian.PutUint32(buffer4[base+4:], 2)
		binary.LittleEndian.PutUint32(buffer4[base+8:], 3)
		binary.LittleEndian.PutUint32(buffer4[base+12:], 4)
	}
	meta4 := SectionMeta{Offset: 0, ByteLength: uint32(len(buffer4)), Count: 32, Stride: 16, Present: true}
	specAll := StringRecordSpec{
		StrOffsets: [4]uint32{0, 4, 8, 12},
		Stride:     16,
		SectionID:  12,
	}
	require.NoError(t, VerifyStringRecords1(buffer4, meta4, specAll, 4, nil, nil))
	require.NoError(t, VerifyStringRecords3(buffer4, meta4, specAll, 4, nil, nil))
	seen4 := make([]uint64, 1)
	require.NoError(t, VerifyStringRecords4(buffer4, meta4, specAll, 4, seen4, nil))
	require.NoError(t, CheckOrphanStrings(seen4, SectionMeta{Count: 4, Present: true}, nil))

	badPad := bytes.Clone(buffer)
	badPad[77*16+12] = 1
	var diagnostic VerifyDiagnostic
	err := VerifyStringRecords2(badPad, meta, spec2, 20, nil, &diagnostic)
	require.ErrorIs(t, err, ErrNonCanonical)
	assert.Equal(t, uint32(77), diagnostic.RecordIndex)
	assert.Equal(t, uint64(77*16+12), diagnostic.ByteOffset)

	badRef := bytes.Clone(buffer)
	binary.LittleEndian.PutUint32(badRef[78*16+8:], 21)
	err = VerifyStringRecords2(badRef, meta, spec2, 20, nil, &diagnostic)
	require.ErrorIs(t, err, ErrBoundsViolation)
	assert.Equal(t, uint32(78), diagnostic.RecordIndex)
	assert.Equal(t, uint64(78*16+8), diagnostic.ByteOffset)
}

func TestHasNewerRecordStride(t *testing.T) {
	t.Parallel()

	specs := []SectionSpec{
		{ID: SectionIDStringSlab, Kind: SectionKindStringSlab},
		{ID: 2, Kind: SectionKindRecordTable, Stride: 16},
		{ID: 3, Kind: SectionKindFixedVector, Stride: 4},
		{ID: 4, Kind: SectionKindRecordTable, Stride: 32},
	}
	same := []SectionMeta{
		{Present: true},
		{Present: true, Stride: 16},
		{Present: true, Stride: 4},
		{Present: true, Stride: 24},
	}
	assert.False(t, HasNewerRecordStride(specs, same))

	newer := append([]SectionMeta(nil), same...)
	newer[3].Stride = 40
	assert.True(t, HasNewerRecordStride(specs, newer))

	absentNewer := append([]SectionMeta(nil), newer...)
	absentNewer[3].Present = false
	assert.False(t, HasNewerRecordStride(specs, absentNewer))
}
