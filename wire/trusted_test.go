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
	"math"
	"slices"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestTrustedRootRecordBorrowsFirstRecord(t *testing.T) {
	frame, descriptor := buildTrustedRootFrame(t)
	var record []byte
	var err error
	assertZeroAllocations(t, "TrustedRootRecord", func() {
		record, err = TrustedRootRecord(frame, descriptor.ID, 8)
	})
	require.NoError(t, err)
	require.Len(t, record, int(descriptor.RecordStride))
	require.Equal(t, len(record), cap(record))
	require.Equal(t, "0123456789ABCDEF", string(record))
	require.Same(t, &frame[descriptor.ByteOffset], &record[0])
}

func TestTrustedRootRecordSkipsChecksum(t *testing.T) {
	t.Parallel()
	frame, descriptor := buildTrustedRootFrame(t)
	frame[headerChecksumOffset] ^= 1
	_, err := OpenHeaderAndVerifyChecksum(frame, nil)
	require.ErrorIs(t, err, ErrChecksumMismatch)
	record, err := TrustedRootRecord(frame, descriptor.ID, 8)
	require.NoError(t, err)
	require.Equal(t, "0123456789ABCDEF", string(record))
}

func TestTrustedRootRecordShortHeader(t *testing.T) {
	t.Parallel()

	const rootID = SectionIDFirstSchema + 2
	frame, _, descriptors := buildTestMessageWithFlags(t, rootID, FlagShortHeader, []sectionInput{
		{sectionID: SectionIDFirstSchema, kind: SectionKindRecordTable, data: make([]byte, 8), recordCount: 1, recordStride: 8},
		{sectionID: rootID, kind: SectionKindRecordTable, data: []byte("0123456789ABCDEFfedcba9876543210"), recordCount: 2, recordStride: 16},
	})
	root := descriptors[1]
	record, err := TrustedRootRecord(frame, root.ID, 8)
	require.NoError(t, err)
	require.Equal(t, "0123456789ABCDEF", string(record))
	require.Same(t, &frame[root.ByteOffset], &record[0])
	require.Equal(t, len(record), cap(record))

	_, err = TrustedRootRecord(frame[:ShortHeaderSize-1], root.ID, 8)
	require.ErrorIs(t, err, ErrTruncated)
	_, err = TrustedRootRecord(frame[:ShortHeaderSize+2*SectionDescriptorSize-1], root.ID, 8)
	require.ErrorIs(t, err, ErrTruncated)
}

func TestTrustedRootRecordRejectsInvalidLocation(t *testing.T) {
	t.Parallel()
	frame, root := buildTrustedRootFrame(t)
	const directoryEnd = HeaderSize + 3*SectionDescriptorSize
	t.Run("declared directory excludes root", func(t *testing.T) {
		buffer := slices.Clone(frame)
		binary.LittleEndian.PutUint16(buffer[headerSectionCountOffset:], 2)
		record, err := TrustedRootRecord(buffer, root.ID, 8)
		require.ErrorIs(t, err, ErrInvalidDirectory)
		require.Nil(t, record)
	})
	t.Run("zero stride and minimum", func(t *testing.T) {
		buffer := slices.Clone(frame)
		descriptor := root
		descriptor.RecordStride = 0
		require.NoError(t, writeSectionDescriptor(buffer[directoryEnd-SectionDescriptorSize:], descriptor))
		record, err := TrustedRootRecord(buffer, root.ID, 0)
		require.ErrorIs(t, err, ErrInvalidDirectory)
		require.Nil(t, record)
	})
	for _, test := range []struct {
		want    error
		name    string
		buffer  []byte
		section uint16
	}{
		{ErrInvalidDirectory, "wrong root", frame, SectionIDFirstSchema},
		{ErrTruncated, "short header", frame[:HeaderSize-1], root.ID},
		{ErrTruncated, "short directory", frame[:directoryEnd-1], root.ID},
		{ErrBoundsViolation, "short record", frame[:root.ByteOffset+root.RecordStride-1], root.ID},
	} {
		t.Run(test.name, func(t *testing.T) {
			record, err := TrustedRootRecord(test.buffer, test.section, 8)
			require.ErrorIs(t, err, test.want)
			require.Nil(t, record)
		})
	}

	for _, test := range []struct {
		want   error
		change func(*SectionDescriptor)
		name   string
	}{
		{ErrInvalidDirectory, func(descriptor *SectionDescriptor) { descriptor.Kind = SectionKindFixedVector }, "wrong kind"},
		{ErrInvalidDirectory, func(descriptor *SectionDescriptor) { descriptor.ID++ }, "missing root"},
		{ErrInvalidDirectory, func(descriptor *SectionDescriptor) { descriptor.RecordCount = 0 }, "zero count"},
		{ErrInvalidDirectory, func(descriptor *SectionDescriptor) { descriptor.RecordStride = 4 }, "short stride"},
		{ErrBoundsViolation, func(descriptor *SectionDescriptor) { descriptor.ByteOffset = math.MaxUint32 - 7 }, "offset overflow"},
	} {
		t.Run(test.name, func(t *testing.T) {
			buffer := slices.Clone(frame)
			descriptor := root
			test.change(&descriptor)
			require.NoError(t, writeSectionDescriptor(buffer[directoryEnd-SectionDescriptorSize:], descriptor))
			record, err := TrustedRootRecord(buffer, root.ID, 8)
			require.ErrorIs(t, err, test.want)
			require.Nil(t, record)
		})
	}
}

func FuzzTrustedRootRecord(f *testing.F) {
	frame, root := buildTrustedRootFrame(f)
	f.Add(makeCompactRootFrame(f, 16, false), testCompactRootID, uint32(8))
	f.Add(frame, root.ID, uint32(8))
	f.Add(frame[:HeaderSize-1], root.ID, uint32(8))
	f.Add(frame[:root.ByteOffset], root.ID, uint32(8))
	f.Add(frame, SectionIDFirstSchema, uint32(8))
	f.Add([]byte{}, root.ID, uint32(8))
	f.Fuzz(func(t *testing.T, buffer []byte, sectionID uint16, minimumStride uint32) {
		record, err := TrustedRootRecord(buffer, sectionID, minimumStride)
		if err != nil {
			require.Nil(t, record)
			return
		}
		require.NotEmpty(t, record)
		require.GreaterOrEqual(t, uint64(len(record)), uint64(minimumStride))
		require.LessOrEqual(t, len(record), len(buffer))
		require.Equal(t, len(record), cap(record))
	})
}

func buildTrustedRootFrame(t testing.TB) ([]byte, SectionDescriptor) {
	t.Helper()
	const rootID = SectionIDFirstSchema + 2
	frame, _, descriptors := buildTestMessage(t, rootID, true, []sectionInput{
		{sectionID: SectionIDFirstSchema, kind: SectionKindRecordTable, data: make([]byte, 8), recordCount: 1, recordStride: 8},
		{sectionID: SectionIDFirstSchema + 1, kind: SectionKindFixedVector, data: make([]byte, 4), recordCount: 1, recordStride: 4},
		{sectionID: rootID, kind: SectionKindRecordTable, data: []byte("0123456789ABCDEFfedcba9876543210"), recordCount: 2, recordStride: 16},
	})
	return frame, descriptors[2]
}
