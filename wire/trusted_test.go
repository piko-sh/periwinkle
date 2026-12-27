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

	"github.com/stretchr/testify/assert"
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

type trustedDirectoryFixture struct {
	frame       []byte
	specs       []SectionSpec
	descriptors []SectionDescriptor
}

func newTrustedDirectoryFixture(t testing.TB) trustedDirectoryFixture {
	t.Helper()
	specs := []SectionSpec{
		{ID: SectionIDStringSlab, Kind: SectionKindStringSlab, Stride: 0, Strides: nil},
		{ID: 2, Kind: SectionKindRecordTable, Stride: 16, Strides: []uint32{16}},
	}
	stringData := make([]byte, SlabLength16(1, 5))
	binary.LittleEndian.PutUint16(stringData[0:2], 0)
	binary.LittleEndian.PutUint16(stringData[2:4], 5)
	copy(stringData[4:], "hello")

	descriptors := []SectionDescriptor{
		{ID: SectionIDStringSlab, Kind: SectionKindStringSlab, Flags: SectionFlagOffsets16, RecordCount: 1, ByteLength: uint32(len(stringData))},
		{ID: 2, Kind: SectionKindRecordTable, RecordCount: 1, RecordStride: 16, ByteLength: 16},
	}
	offsets := make([]uint32, 2)
	totalLength, err := LayoutFrame(descriptors, []uint16{0, 1}, offsets, 0)
	require.NoError(t, err)

	frame := make([]byte, totalLength)
	header := Header{
		FormatVersion:         FormatVersionV1,
		TotalByteLength:       uint32(totalLength),
		SectionCount:          2,
		RootSectionID:         2,
		SchemaCompatibilityID: 0x1234,
	}
	require.NoError(t, WriteFrameDirectory(frame, header, descriptors))
	copy(frame[descriptors[0].ByteOffset:], stringData)
	return trustedDirectoryFixture{frame: frame, specs: specs, descriptors: descriptors}
}

func TestOpenTrustedDirectoryAndSlabSlices(t *testing.T) {
	fixture := newTrustedDirectoryFixture(t)
	var sections [2]SectionMeta
	header, err := OpenTrustedDirectory(fixture.frame, fixture.specs, 2, sections[:])
	require.NoError(t, err)
	assert.Equal(t, uint16(2), header.RootSectionID)
	assert.Equal(t, uint64(0x1234), header.SchemaCompatibilityID)
	assert.True(t, sections[0].Present)
	assert.True(t, sections[1].Present)

	slabOffsets, slabPayload, ok := TrustedSlabSlices(fixture.frame, sections[0], true)
	require.True(t, ok)
	assert.Len(t, slabOffsets, 4)
	assert.Equal(t, []byte("hello"), slabPayload)

	_, _, ok = TrustedSlabSlices(fixture.frame, SectionMeta{}, false)
	assert.False(t, ok, "an absent section has no slices")
	tooShort := sections[0]
	tooShort.Count = 10
	_, _, ok = TrustedSlabSlices(fixture.frame, tooShort, true)
	assert.False(t, ok, "the offset table must fit in the section")

	allocs := testing.AllocsPerRun(100, func() {
		if _, openErr := OpenTrustedDirectory(fixture.frame, fixture.specs, 2, sections[:]); openErr != nil {
			t.Fatal(openErr)
		}
		if _, _, slabOK := TrustedSlabSlices(fixture.frame, sections[0], true); !slabOK {
			t.Fatal("expected valid slab")
		}
	})
	assert.Zero(t, allocs)
}

func TestOpenTrustedDirectoryRejectsBrokenFrames(t *testing.T) {
	t.Parallel()

	fixture := newTrustedDirectoryFixture(t)
	withByte := func(offset uint64, value byte) []byte {
		frame := slices.Clone(fixture.frame)
		frame[offset] = value
		return frame
	}
	rootDescriptor := uint64(HeaderSize + SectionDescriptorSize)
	testCases := []struct {
		want   error
		name   string
		frame  []byte
		rootID uint16
	}{
		{name: "wrong root ID", frame: fixture.frame, rootID: 99, want: ErrInvalidDirectory},
		{name: "short header", frame: fixture.frame[:ShortHeaderSize-1], rootID: 2, want: ErrTruncated},
		{name: "one byte short", frame: fixture.frame[:len(fixture.frame)-1], rootID: 2, want: ErrBoundsViolation},
		{name: "trailing bytes", frame: append(slices.Clone(fixture.frame), 0), rootID: 2, want: ErrBoundsViolation},
		{name: "wrong section kind", frame: withByte(rootDescriptor+descriptorKindOffset, SectionKindFixedVector), rootID: 2, want: ErrInvalidDirectory},
		{name: "stride below minimum", frame: withByte(rootDescriptor+descriptorLengthOrStrideOffset, 8), rootID: 2, want: ErrInvalidDirectory},
		{name: "unaligned stride", frame: withByte(rootDescriptor+descriptorLengthOrStrideOffset, 17), rootID: 2, want: ErrInvalidDirectory},
		{name: "empty root", frame: withByte(rootDescriptor+descriptorRecordCountOffset, 0), rootID: 2, want: ErrInvalidDirectory},
		{name: "section beyond the frame", frame: withByte(rootDescriptor+descriptorRecordCountOffset, 200), rootID: 2, want: ErrBoundsViolation},
		{name: "slab offsets beyond its length", frame: withByte(HeaderSize+descriptorRecordCountOffset, 200), rootID: 2, want: ErrBoundsViolation},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			var sections [2]SectionMeta
			_, err := OpenTrustedDirectory(testCase.frame, fixture.specs, testCase.rootID, sections[:])
			require.ErrorIs(t, err, testCase.want)
		})
	}

	var tooFew [1]SectionMeta
	_, err := OpenTrustedDirectory(fixture.frame, fixture.specs, 2, tooFew[:])
	require.ErrorIs(t, err, ErrBoundsViolation)

	var sections [2]SectionMeta
	_, err = OpenTrustedDirectory(fixture.frame, fixture.specs[:1], 2, sections[:])
	require.ErrorIs(t, err, ErrInvalidDirectory, "the root must be a known record table")
}

func TestOpenTrustedDirectoryMatchesSectionsInAnyOrder(t *testing.T) {
	t.Parallel()

	specs := []SectionSpec{
		{ID: 2, Kind: SectionKindRecordTable, Stride: 16, Strides: []uint32{16}},
		{ID: 4, Kind: SectionKindFixedVector, Stride: 8},
		{ID: 6, Kind: SectionKindRecordTable, Stride: 8},
	}
	descriptors := []SectionDescriptor{
		{ID: 3, Kind: SectionKindFixedVector, RecordCount: 1, RecordStride: 8, ByteLength: 8},
		{ID: 4, Kind: SectionKindFixedVector, RecordCount: 2, RecordStride: 8, ByteLength: 16},
		{ID: 5, Kind: SectionKindFixedVector, RecordCount: 1, RecordStride: 8, ByteLength: 8},
		{ID: 2, Kind: SectionKindRecordTable, RecordCount: 1, RecordStride: 16, ByteLength: 16},
		{ID: 7, Kind: SectionKindFixedVector, RecordCount: 1, RecordStride: 8, ByteLength: 8},
	}
	frame := buildTrustedFrame(t, descriptors, 2)
	var sections [3]SectionMeta
	_, err := OpenTrustedDirectory(frame, specs, 2, sections[:])
	require.NoError(t, err)
	assert.True(t, sections[0].Present)
	assert.True(t, sections[1].Present)
	assert.Equal(t, uint32(2), sections[1].Count)
	assert.False(t, sections[2].Present)

	descriptors[1].RecordStride = 4
	descriptors[1].ByteLength = 8
	frame = buildTrustedFrame(t, descriptors, 2)
	_, err = OpenTrustedDirectory(frame, specs, 2, sections[:])
	require.ErrorIs(t, err, ErrInvalidDirectory, "a fixed vector must use the schema stride")

	duplicate := []SectionDescriptor{
		{ID: 2, Kind: SectionKindRecordTable, RecordCount: 1, RecordStride: 16, ByteLength: 16},
		{ID: 2, Kind: SectionKindRecordTable, RecordCount: 1, RecordStride: 16, ByteLength: 16},
	}
	frame = buildTrustedFrame(t, duplicate, 2)
	_, err = OpenTrustedDirectory(frame, specs, 2, sections[:])
	require.ErrorIs(t, err, ErrInvalidDirectory)
}

func TestOpenTrustedDirectoryCompactRoot(t *testing.T) {
	t.Parallel()

	specs := []SectionSpec{{ID: testCompactRootID, Kind: SectionKindRecordTable, Stride: 16, Strides: []uint32{16}}}
	frame := makeCompactRootFrame(t, 16, false)
	var sections [1]SectionMeta
	_, err := OpenTrustedDirectory(frame, specs, testCompactRootID, sections[:])
	require.NoError(t, err)
	assert.Equal(t, SectionMeta{Offset: HeaderSize, ByteLength: 16, Count: 1, Stride: 16, Present: true}, sections[0])

	narrow := []SectionSpec{{ID: testCompactRootID, Kind: SectionKindRecordTable, Stride: 24}}
	_, err = OpenTrustedDirectory(frame, narrow, testCompactRootID, sections[:])
	require.ErrorIs(t, err, ErrInvalidDirectory)

	plain := slices.Clone(frame)
	binary.LittleEndian.PutUint16(plain[headerFlagsOffset:], 0)
	_, err = OpenTrustedDirectory(plain, specs, testCompactRootID, sections[:])
	require.ErrorIs(t, err, ErrInvalidDirectory)
}

func FuzzOpenTrustedDirectoryNoPanic(f *testing.F) {
	fixture := newTrustedDirectoryFixture(f)
	f.Add([]byte{})
	f.Add(make([]byte, ShortHeaderSize))
	f.Add(make([]byte, HeaderSize+32))
	f.Add(fixture.frame)
	f.Fuzz(func(t *testing.T, data []byte) {
		var sections [2]SectionMeta
		_, err := OpenTrustedDirectory(data, fixture.specs, 2, sections[:])
		if err != nil {
			return
		}
		for _, meta := range sections {
			if meta.Present {
				require.LessOrEqual(t, uint64(meta.Offset)+uint64(meta.ByteLength), uint64(len(data)))
			}
		}
		if sections[0].Present {
			_, _, _ = TrustedSlabSlices(data, sections[0], sections[0].Flags&SectionFlagOffsets16 != 0)
		}
	})
}

func buildTrustedFrame(t testing.TB, descriptors []SectionDescriptor, rootID uint16) []byte {
	t.Helper()
	slots := make([]uint16, len(descriptors))
	for index := range slots {
		slots[index] = uint16(index)
	}
	offsets := make([]uint32, len(descriptors))
	totalLength, err := LayoutFrame(descriptors, slots, offsets, 0)
	require.NoError(t, err)
	frame := make([]byte, totalLength)
	header := Header{
		FormatVersion:   FormatVersionV1,
		TotalByteLength: uint32(totalLength),
		SectionCount:    uint16(len(descriptors)),
		RootSectionID:   rootID,
	}
	require.NoError(t, WriteFrameDirectory(frame, header, descriptors))
	return frame
}

//rocq:ensures result.0 claim=P-WIRE-SLAB
//rocq:ensures result.1 claim=P-WIRE-SLAB
//rocq:ensures result.2 claim=P-WIRE-SLAB
func probeTrustedWindow(frame []byte, start, length, count uint32, present, narrow bool) (bool, bool, bool) {
	meta := SectionMeta{Offset: start, ByteLength: length, Count: count, Present: present}
	width := uint32(4)
	if narrow {
		width = 2
		meta.Flags = SectionFlagOffsets16
	}
	offsets, payload, ok := TrustedSlabSlices(frame, meta, narrow)
	want := present && uint64(start) <= uint64(len(frame)) && uint64(length) <= uint64(len(frame))-uint64(start) && count < length/width
	if !want || !ok {
		return ok == want, offsets == nil, payload == nil
	}
	cut := int(count+1) * int(width)
	base := int(start)
	return len(offsets) == cut && len(payload) == int(length)-cut,
		len(offsets) > 0 && &offsets[0] == &frame[base],
		len(payload) == 0 || cut < int(length) && &payload[0] == &frame[base+cut]
}

func TestTrustedWindows(t *testing.T) {
	t.Parallel()
	sizes := [...]uint32{0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 32, 63, 64, 65, math.MaxInt32, math.MaxUint32 - 1, math.MaxUint32}
	var frame [64]byte
	const modes = 4
	for _, size := range []int{0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 32, 63, 64} {
		for index := range len(sizes) * len(sizes) * len(sizes) * modes {
			k := index / modes
			start, length, count := sizes[k%len(sizes)], sizes[k/len(sizes)%len(sizes)], sizes[k/len(sizes)/len(sizes)]
			valid, table, payload := probeTrustedWindow(frame[:size], start, length, count, index&1 != 0, index&2 != 0)
			if !valid || !table || !payload {
				require.Failf(t, "wrong slab window", "size=%d offset=%d length=%d count=%d mode=%d valid=%t table=%t payload=%t", size, start, length, count, index%modes, valid, table, payload)
			}
		}
	}
}

func TestTrustedSlabSlicesClipCapacity(t *testing.T) {
	t.Parallel()
	meta := SectionMeta{Offset: 8, ByteLength: 16, Count: 1, Present: true}
	offsets, data, ok := TrustedSlabSlices(make([]byte, 64), meta, false)
	require.True(t, ok)
	require.Equal(t, len(offsets), cap(offsets), "an append must not reach the string data")
	require.Equal(t, len(data), cap(data), "an append must not reach the next section")
}

func TestTrustedRootRecordScanRejectsMisalignedStride(t *testing.T) {
	t.Parallel()
	directory := make([]byte, SectionDescriptorSize)
	directory[0] = SectionKindRecordTable
	binary.LittleEndian.PutUint16(directory[2:], 2)
	binary.LittleEndian.PutUint32(directory[4:], 32)
	binary.LittleEndian.PutUint32(directory[8:], 1)
	binary.LittleEndian.PutUint32(directory[12:], 12)
	_, err := trustedRootRecordScan(make([]byte, 64), directory, 1, 2, 8)
	require.ErrorIs(t, err, ErrInvalidDirectory)
}
