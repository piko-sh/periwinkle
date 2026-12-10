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

	"github.com/stretchr/testify/require"
)

func TestBlobWriterProducesVerifiedSlab(t *testing.T) {
	blobs := [][]byte{[]byte("alpha"), nil, {0x00, 0xff}, []byte("z")}
	var count, dataLength uint64
	for _, blob := range blobs {
		if len(blob) > 0 {
			count++
			dataLength += uint64(len(blob))
		}
	}
	slab := make([]byte, SlabLength(count, dataLength))
	var writer BlobWriter
	writer.Reset(slab, count)
	references := make([]uint32, len(blobs))
	for index, blob := range blobs {
		references[index] = writer.Append(blob)
	}
	require.Equal(t, []uint32{1, 0, 2, 3}, references)
	require.NoError(t, VerifyBlobSlabLimits(slab, uint32(count), nil))
	for index, blob := range blobs {
		if len(blob) == 0 {
			continue
		}
		got, ok := BlobBytesAt(slab, uint32(count), references[index])
		require.True(t, ok)
		require.Equal(t, blob, got)
	}
	require.Zero(t, testing.AllocsPerRun(20, func() {
		clear(slab)
		writer.Reset(slab, count)
		for _, blob := range blobs {
			writer.Append(blob)
		}
	}))
	require.NoError(t, writer.Err())
	require.NoError(t, writer.Finish())
}

func TestBlobWriterFinish(t *testing.T) {
	var writer BlobWriter
	require.NoError(t, writer.Finish())
	writer.Reset(nil, 2)
	require.ErrorIs(t, writer.Finish(), ErrBoundsViolation)

	slab := []byte{1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1}
	writer.Reset(slab, 2)
	writer.Append([]byte{7})
	require.NoError(t, writer.Err())
	require.ErrorIs(t, writer.Finish(), ErrBoundsViolation)
	writer.Reset(slab, 1)
	writer.Append([]byte{7})
	require.ErrorIs(t, writer.Finish(), ErrBoundsViolation)
	writer.Reset(slab, 1)
	writer.Append([]byte{2, 3, 4, 5, 6})
	require.NoError(t, writer.Finish())
	require.Equal(t, []byte{0, 0, 0, 0, 5, 0, 0, 0, 2, 3, 4, 5, 6}, slab)
	writer.Append([]byte{7})
	require.ErrorIs(t, writer.Finish(), ErrBoundsViolation)
}

func TestBlobWriterResetRecordsShortSlab(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name  string
		slab  []byte
		count uint64
		fails bool
	}{
		{name: "offset table fits exactly", slab: make([]byte, SlabLength(1, 0)), count: 1, fails: false},
		{name: "one offset short", slab: make([]byte, SlabLength(1, 0)), count: 2, fails: true},
		{name: "nil slab", slab: nil, count: 0, fails: true},
		{name: "count overflows the table", slab: make([]byte, 8), count: ^uint64(0), fails: true},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			var writer BlobWriter
			require.NotPanics(t, func() { writer.Reset(testCase.slab, testCase.count) })
			if !testCase.fails {
				require.NoError(t, writer.Err())
				return
			}
			require.ErrorIs(t, writer.Err(), ErrBoundsViolation)
			require.Zero(t, writer.Append([]byte("a")))
			require.Zero(t, writer.Append(nil))
		})
	}
}

func TestBlobWriterAppendRecordsBlobBeyondReservation(t *testing.T) {
	t.Parallel()

	var writer BlobWriter
	slab := make([]byte, SlabLength(1, 2))
	writer.Reset(slab, 1)

	require.Zero(t, writer.Append([]byte("abc")))
	require.ErrorIs(t, writer.Err(), ErrBoundsViolation)
	require.Equal(t, make([]byte, len(slab)), slab, "a blob that does not fit must not be written")

	writer.Reset(slab, 1)
	require.NoError(t, writer.Err())
	require.Equal(t, uint32(1), writer.Append([]byte("ab")))
	require.NoError(t, writer.Err())
	require.NoError(t, VerifyBlobSlabLimits(slab, 1, nil))
}

func TestBlobWriterAppendRecordsMoreBlobsThanCounted(t *testing.T) {
	t.Parallel()

	var writer BlobWriter
	slab := make([]byte, SlabLength(1, 4))
	writer.Reset(slab, 1)

	require.Equal(t, uint32(1), writer.Append([]byte("a")))
	require.NoError(t, writer.Err())
	require.Zero(t, writer.Append([]byte("b")))
	require.ErrorIs(t, writer.Err(), ErrBoundsViolation)
}

func TestBlobWriterAppendRecordsOffsetOverflow(t *testing.T) {
	t.Parallel()

	var writer BlobWriter
	slab := make([]byte, SlabLength(2, 4))
	writer.Reset(slab, 2)
	writer.currentOffset = math.MaxUint32 - 1

	require.Zero(t, writer.Append([]byte("ab")))
	require.ErrorIs(t, writer.Err(), ErrBoundsViolation)
	require.Equal(t, uint32(math.MaxUint32-1), writer.currentOffset, "a wrapped offset must not be recorded")
}

func TestBlobWriterZeroValueAcceptsOnlyEmptyBlobs(t *testing.T) {
	t.Parallel()

	var writer BlobWriter
	require.Zero(t, writer.Append(nil))
	require.NoError(t, writer.Err())
	require.NotPanics(t, func() { require.Zero(t, writer.Append([]byte("x"))) })
	require.ErrorIs(t, writer.Err(), ErrBoundsViolation)
}

func TestBlobWriterOffsets16AndHelpers(t *testing.T) {
	require.True(t, UseOffsets16(0))
	require.True(t, UseOffsets16(65_535))
	require.False(t, UseOffsets16(65_536))

	length, flags := CompactSlabLength(3, 65_535)
	require.Equal(t, SlabLength16(3, 65_535), length)
	require.Equal(t, SectionFlagOffsets16, flags)

	length, flags = CompactSlabLength(3, 65_536)
	require.Equal(t, SlabLength(3, 65_536), length)
	require.Zero(t, flags)

	blobs := [][]byte{[]byte("alpha"), nil, {0x00, 0xff}, []byte("z")}
	var count, dataLength uint64
	for _, blob := range blobs {
		if len(blob) > 0 {
			count++
			dataLength += uint64(len(blob))
		}
	}
	slabLen, slabFlags := CompactSlabLength(count, dataLength)
	require.Equal(t, SectionFlagOffsets16, slabFlags)
	slab := make([]byte, slabLen)
	var writer BlobWriter
	writer.ResetWithFlags(slab, count, slabFlags)
	references := make([]uint32, len(blobs))
	for index, blob := range blobs {
		references[index] = writer.Append(blob)
	}
	require.Equal(t, []uint32{1, 0, 2, 3}, references)
	require.NoError(t, writer.Finish())
	require.NoError(t, VerifyBlobSlab(slab, uint32(count), SectionFlagOffsets16, nil))
	for index, blob := range blobs {
		if len(blob) == 0 {
			continue
		}
		got, ok := BlobBytesAt16(slab, uint32(count), references[index])
		require.True(t, ok)
		require.Equal(t, blob, got)
	}

	require.Zero(t, testing.AllocsPerRun(20, func() {
		clear(slab)
		writer.ResetWithFlags(slab, count, SectionFlagOffsets16)
		for _, blob := range blobs {
			writer.Append(blob)
		}
	}))
	require.NoError(t, writer.Finish())

	writer.ResetWithFlags(make([]byte, 2), 1, SectionFlagOffsets16)
	require.ErrorIs(t, writer.Err(), ErrBoundsViolation)
	require.Zero(t, writer.Append([]byte("a")))

	atLimit := make([]byte, 65_535)
	atLimitSlab := make([]byte, SlabLength16(1, 65_535))
	writer.ResetWithFlags(atLimitSlab, 1, SectionFlagOffsets16)
	require.Equal(t, uint32(1), writer.Append(atLimit))
	require.NoError(t, writer.Finish())
	require.NoError(t, VerifyBlobSlab(atLimitSlab, 1, SectionFlagOffsets16, nil))

	overLimitSlab := make([]byte, SlabLength16(1, 65_536))
	writer.ResetWithFlags(overLimitSlab, 1, SectionFlagOffsets16)
	require.Zero(t, writer.Append(make([]byte, 65_536)))
	require.ErrorIs(t, writer.Err(), ErrBoundsViolation)
}
