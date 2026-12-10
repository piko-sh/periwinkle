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
	"slices"
	"testing"

	"github.com/stretchr/testify/require"
)

const (
	testCompactRootID = SectionIDFirstSchema + 3
)

func makeCompactRootFrame(t testing.TB, stride int, checksum bool) []byte {
	t.Helper()
	size := HeaderSize + stride
	frame := make([]byte, size, size+16)
	header := Header{
		TotalByteLength: uint32(size), FormatVersion: FormatVersionV1,
		Flags: FlagCompactRoot, RootSectionID: testCompactRootID,
	}
	if checksum {
		header.Flags |= FlagHasChecksum
	}
	require.NoError(t, WriteFrameHeader(frame, header))
	for i := range stride {
		frame[HeaderSize+i] = byte(1 + i)
	}
	if checksum {
		binary.LittleEndian.PutUint32(frame[headerChecksumOffset:], ComputeCRC32C(frame))
	}
	return frame
}

func TestCompactRootReaders(t *testing.T) {
	const stride = 16
	specs := []SectionSpec{
		{ID: SectionIDStringSlab, Kind: SectionKindStringSlab},
		{ID: testCompactRootID, Kind: SectionKindRecordTable, Stride: stride, Strides: []uint32{8, stride}},
		{ID: testCompactRootID + 1, Kind: SectionKindFixedVector, Stride: 4},
	}
	want := SectionDescriptor{
		ByteOffset: HeaderSize, ByteLength: stride, RecordCount: 1, RecordStride: stride,
		ID: testCompactRootID, Kind: SectionKindRecordTable,
	}
	for _, checksum := range []bool{false, true} {
		frame := makeCompactRootFrame(t, stride, checksum)
		limits := DefaultVerifyLimits(WithStrictCompactRoot(), WithRequireChecksum(checksum))
		limits.MaxRecordsTotal = 1
		limits.MaxSections = 1
		header, err := ParseHeader(frame)
		require.NoError(t, err)
		require.Zero(t, header.SectionCount)
		require.NotZero(t, header.Flags&FlagCompactRoot)
		require.Equal(t, checksum, header.Flags&FlagHasChecksum != 0)
		checkedHeader, err := OpenHeaderAndVerifyChecksum(frame, &limits)
		require.NoError(t, err)
		require.Equal(t, header, checkedHeader)
		root, err := OpenSection(frame, testCompactRootID, &limits)
		require.NoError(t, err)
		require.Equal(t, want, root.Descriptor)
		require.Same(t, &frame[HeaderSize], &root.Data[0])
		require.Len(t, root.Data, stride)
		require.Equal(t, stride, cap(root.Data))
		directory, err := OpenDirectory(frame, &limits)
		require.NoError(t, err)
		require.Equal(t, header, directory.Header())
		got, err := directory.Section(testCompactRootID)
		require.NoError(t, err)
		require.Equal(t, root, got)
		require.Same(t, &frame[HeaderSize], &got.Data[0])
		require.Equal(t, stride, cap(got.Data))
		_, err = directory.Section(testCompactRootID + 1)
		require.ErrorIs(t, err, ErrInvalidDirectory)
		_, err = OpenSection(frame, testCompactRootID+1, &limits)
		require.ErrorIs(t, err, ErrInvalidDirectory)

		record, err := TrustedRootRecord(frame, testCompactRootID, 8)
		require.NoError(t, err)
		require.Same(t, &frame[HeaderSize], &record[0])
		require.Len(t, record, stride)
		require.Equal(t, stride, cap(record))
		_, err = TrustedRootRecord(frame, testCompactRootID, stride+1)
		require.ErrorIs(t, err, ErrInvalidDirectory)

		var metadata [3]SectionMeta
		require.NoError(t, VerifyDirectory(frame, header.SectionCount, &limits, specs, metadata[:], nil))
		require.Equal(t, SectionMeta{Offset: HeaderSize, ByteLength: stride, Count: 1, Stride: stride, Present: true}, metadata[1])
		require.False(t, metadata[0].Present)
		require.False(t, metadata[2].Present)
		assertZeroAllocations(t, "compact verified directory", func() {
			directory, err = OpenDirectory(frame, &limits)
			root, err = directory.Section(testCompactRootID)
		})
		require.NoError(t, err)
		assertZeroAllocations(t, "compact schema directory", func() {
			err = VerifyDirectory(frame, header.SectionCount, &limits, specs, metadata[:], nil)
		})
		require.NoError(t, err)
		assertZeroAllocations(t, "compact trusted root", func() {
			record, err = TrustedRootRecord(frame, testCompactRootID, 8)
		})
		require.NoError(t, err)
	}
}

func TestCompactRootFaults(t *testing.T) {
	limits := DefaultVerifyLimits()
	frame := makeCompactRootFrame(t, 16, false)
	mixed := slices.Clone(frame)
	binary.LittleEndian.PutUint16(mixed[headerSectionCountOffset:], 1)
	unknown := slices.Clone(frame)
	binary.LittleEndian.PutUint16(unknown[headerFlagsOffset:], FlagCompactRoot|0x8000)
	for _, invalid := range [][]byte{mixed, unknown} {
		_, err := ParseHeader(invalid)
		require.ErrorIs(t, err, ErrUnsupportedFlags)
		_, err = OpenDirectory(invalid, &limits)
		require.ErrorIs(t, err, ErrUnsupportedFlags)
	}

	unaligned := makeCompactRootFrame(t, 9, false)
	_, err := OpenDirectory(unaligned, &limits)
	require.ErrorIs(t, err, ErrNonCanonical)
	_, err = TrustedRootRecord(unaligned, testCompactRootID, 0)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	empty := makeCompactRootFrame(t, 0, false)
	header, err := OpenHeader(empty, &limits)
	require.NoError(t, err)
	_, err = OpenDirectory(empty, &limits)
	require.ErrorIs(t, err, ErrInvalidDirectory)
	_, err = TrustedRootRecord(empty, testCompactRootID, 0)
	require.ErrorIs(t, err, ErrInvalidDirectory)
	var diagnostic VerifyDiagnostic
	err = VerifyDirectory(empty, header.SectionCount, &limits, nil, nil, &diagnostic)
	require.ErrorIs(t, err, ErrInvalidDirectory)
	require.Equal(t, PhaseDirectory, diagnostic.Phase)
	require.Equal(t, testCompactRootID, diagnostic.SectionID)
	require.Equal(t, uint64(HeaderSize), diagnostic.ByteOffset)

	reserved := slices.Clone(frame)
	binary.LittleEndian.PutUint16(reserved[headerRootSectionOffset:], SectionIDReservedMax)
	_, err = OpenDirectory(reserved, &limits)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	tail := append(slices.Clone(frame), make([]byte, 8)...)
	_, err = OpenDirectory(tail, &limits)
	require.ErrorIs(t, err, ErrBoundsViolation)
	_, err = OpenDirectory(frame, new(DefaultVerifyLimits(WithMaxBytes(uint64(len(frame)-1)))))
	require.ErrorIs(t, err, ErrLimitExceeded)
	_, err = OpenDirectory(frame, new(DefaultVerifyLimits(WithMaxRecordStride(8))))
	require.ErrorIs(t, err, ErrLimitExceeded)
	spec := SectionSpec{ID: testCompactRootID, Kind: SectionKindRecordTable, Stride: 16, Strides: []uint32{16}}
	var metadata [1]SectionMeta
	for _, limited := range []VerifyLimits{
		DefaultVerifyLimits(WithMaxRecordStride(8)),
		{MaxRecordStride: 16, MaxRecordsTotal: 0},
	} {
		err = VerifyDirectory(frame, 0, &limited, []SectionSpec{spec}, metadata[:], &diagnostic)
		require.ErrorIs(t, err, ErrLimitExceeded)
		require.Equal(t, PhaseDirectory, diagnostic.Phase)
		require.Equal(t, uint64(HeaderSize), diagnostic.ByteOffset)
		require.False(t, metadata[0].Present)
	}
	_, err = OpenDirectory(frame, new(DefaultVerifyLimits(WithRequireChecksum(true))))
	require.ErrorIs(t, err, ErrNonCanonical)
	unexpectedCRC := slices.Clone(frame)
	binary.LittleEndian.PutUint32(unexpectedCRC[headerChecksumOffset:], 1)
	_, err = OpenDirectory(unexpectedCRC, new(DefaultVerifyLimits(WithVerifyChecksum(false))))
	require.ErrorIs(t, err, ErrNonCanonical)

	sealed := makeCompactRootFrame(t, 16, true)
	sealed[HeaderSize] ^= 1
	_, err = OpenDirectory(sealed, &limits)
	require.ErrorIs(t, err, ErrChecksumMismatch)
	_, err = OpenSection(sealed, testCompactRootID, &limits)
	require.ErrorIs(t, err, ErrChecksumMismatch)
	_, err = OpenDirectory(sealed, new(DefaultVerifyLimits(WithVerifyChecksum(false))))
	require.NoError(t, err)
	_, err = TrustedRootRecord(sealed, testCompactRootID, 8)
	require.NoError(t, err)
}

func TestCompactRootLineage(t *testing.T) {
	for _, test := range []struct {
		want   error
		name   string
		spec   SectionSpec
		stride int
		mode   VerifyMode
	}{
		{nil, "earlier epoch", SectionSpec{ID: testCompactRootID, Kind: SectionKindRecordTable, Stride: 16, Strides: []uint32{8, 16}}, 8, VerifyCompatible},
		{ErrNonCanonical, "strict earlier epoch", SectionSpec{ID: testCompactRootID, Kind: SectionKindRecordTable, Stride: 16, Strides: []uint32{8, 16}}, 8, VerifyStrictCanonical},
		{ErrInvalidDirectory, "mid-epoch split", SectionSpec{ID: testCompactRootID, Kind: SectionKindRecordTable, Stride: 24, Strides: []uint32{8, 24}}, 16, VerifyCompatible},
		{nil, "wider revision", SectionSpec{ID: testCompactRootID, Kind: SectionKindRecordTable, Stride: 16, Strides: []uint32{8, 16}}, 24, VerifyCompatible},
		{nil, "unknown slot", SectionSpec{ID: testCompactRootID + 1, Kind: SectionKindRecordTable, Stride: 8, Strides: []uint32{8}}, 8, VerifyCompatible},
		{ErrInvalidDirectory, "strict unknown slot", SectionSpec{ID: testCompactRootID + 1, Kind: SectionKindRecordTable, Stride: 8, Strides: []uint32{8}}, 8, VerifyStrictCanonical},
		{ErrInvalidDirectory, "wrong kind", SectionSpec{ID: testCompactRootID, Kind: SectionKindFixedVector, Stride: 8}, 8, VerifyCompatible},
	} {
		t.Run(test.name, func(t *testing.T) {
			frame := makeCompactRootFrame(t, test.stride, false)
			limits := DefaultVerifyLimits()
			limits.Mode = test.mode
			limits.StrictCompactRoot = true
			var meta [1]SectionMeta
			var diagnostic VerifyDiagnostic
			err := VerifyDirectory(frame, 0, &limits, []SectionSpec{test.spec}, meta[:], &diagnostic)
			require.ErrorIs(t, err, test.want)
			if err != nil {
				require.Equal(t, PhaseDirectory, diagnostic.Phase)
				require.Equal(t, testCompactRootID, diagnostic.SectionID)
				require.Equal(t, uint64(HeaderSize), diagnostic.ByteOffset)
			}
			if err == nil && test.spec.ID == testCompactRootID {
				require.Equal(t, uint32(test.stride), meta[0].Stride)
				require.Equal(t, uint32(1), meta[0].Count)
			} else {
				require.False(t, meta[0].Present)
			}
		})
	}
}

func TestStrictRootLayout(t *testing.T) {
	compact := makeCompactRootFrame(t, 16, false)
	ordinary, _ := buildTrustedRootFrame(t)
	for _, frame := range [][]byte{ordinary, compact} {
		header, err := ParseHeader(frame)
		require.NoError(t, err)
		checksum := WithRequireChecksum(header.Flags&FlagHasChecksum != 0)
		_, err = OpenHeader(frame, new(DefaultVerifyLimits(checksum)))
		require.NoError(t, err)
		wantDirectory := DefaultVerifyLimits(WithStrictCompactRoot(), WithStrictCanonical(), checksum)
		wantCompact := DefaultVerifyLimits(WithStrictCanonical(), WithStrictCompactRoot(), checksum)
		_, directoryErr := OpenHeaderAndVerifyChecksum(frame, &wantDirectory)
		_, compactErr := OpenHeaderAndVerifyChecksum(frame, &wantCompact)
		if header.Flags&FlagCompactRoot != 0 {
			require.ErrorIs(t, directoryErr, ErrNonCanonical)
			require.NoError(t, compactErr)
		} else {
			require.NoError(t, directoryErr)
			require.ErrorIs(t, compactErr, ErrNonCanonical)
		}
	}
}

func makeShortCompactRootFrame(t testing.TB, stride int) []byte {
	t.Helper()
	size := ShortHeaderSize + stride
	frame := make([]byte, size, size+16)
	header := Header{
		SchemaCompatibilityID: 0x0102030405060708,
		TotalByteLength:       uint32(size),
		FormatVersion:         FormatVersionV1,
		Flags:                 FlagCompactRoot | FlagShortHeader,
		RootSectionID:         testCompactRootID,
	}
	require.NoError(t, WriteFrameHeader(frame, header))
	for i := range stride {
		frame[ShortHeaderSize+i] = byte(1 + i)
	}
	return frame
}

func TestShortHeaderCompactRootReaders(t *testing.T) {
	const stride = 16
	frame := makeShortCompactRootFrame(t, stride)
	specs := []SectionSpec{
		{ID: SectionIDStringSlab, Kind: SectionKindStringSlab},
		{ID: testCompactRootID, Kind: SectionKindRecordTable, Stride: stride, Strides: []uint32{8, stride}},
	}
	want := SectionDescriptor{
		ByteOffset: ShortHeaderSize, ByteLength: stride, RecordCount: 1, RecordStride: stride,
		ID: testCompactRootID, Kind: SectionKindRecordTable,
	}

	strictBoth := DefaultVerifyLimits(WithStrictCompactRoot(), WithStrictShortHeader())
	strictCompactOnly := DefaultVerifyLimits(WithStrictCompactRoot())
	strictShortOnly := DefaultVerifyLimits(WithStrictShortHeader())
	strictFull := DefaultVerifyLimits(WithStrictCanonical())

	header, err := ParseHeader(frame)
	require.NoError(t, err)
	require.Equal(t, FlagCompactRoot|FlagShortHeader, header.Flags)
	require.Equal(t, uint64(0x0102030405060708), header.SchemaCompatibilityID)
	require.Zero(t, header.PayloadCRC32C)
	require.Zero(t, header.SchemaFingerprint)

	_, err = OpenHeader(frame, &strictBoth)
	require.NoError(t, err)
	_, err = OpenHeader(frame, &strictCompactOnly)
	require.ErrorIs(t, err, ErrNonCanonical)
	_, err = OpenHeader(frame, &strictShortOnly)
	require.ErrorIs(t, err, ErrNonCanonical)
	_, err = OpenHeader(frame, &strictFull)
	require.ErrorIs(t, err, ErrNonCanonical)

	root, err := OpenSection(frame, testCompactRootID, &strictBoth)
	require.NoError(t, err)
	require.Equal(t, want, root.Descriptor)
	require.Same(t, &frame[ShortHeaderSize], &root.Data[0])
	require.Len(t, root.Data, stride)
	require.Equal(t, stride, cap(root.Data))

	directory, err := OpenDirectory(frame, &strictBoth)
	require.NoError(t, err)
	require.Equal(t, header, directory.Header())
	got, err := directory.Section(testCompactRootID)
	require.NoError(t, err)
	require.Equal(t, root, got)
	_, err = directory.Section(testCompactRootID + 1)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	record, err := TrustedRootRecord(frame, testCompactRootID, 8)
	require.NoError(t, err)
	require.Same(t, &frame[ShortHeaderSize], &record[0])
	require.Len(t, record, stride)
	require.Equal(t, stride, cap(record))

	var metadata [2]SectionMeta
	require.NoError(t, VerifyDirectory(frame, header.SectionCount, &strictBoth, specs, metadata[:], nil))
	require.Equal(t, SectionMeta{Offset: ShortHeaderSize, ByteLength: stride, Count: 1, Stride: stride, Present: true}, metadata[1])

	assertZeroAllocations(t, "short compact verified directory", func() {
		directory, err = OpenDirectory(frame, &strictBoth)
		root, err = directory.Section(testCompactRootID)
	})
	require.NoError(t, err)
	assertZeroAllocations(t, "short compact trusted root", func() {
		record, err = TrustedRootRecord(frame, testCompactRootID, 8)
	})
	require.NoError(t, err)

	emptyShort := makeShortCompactRootFrame(t, 0)
	_, err = OpenHeader(emptyShort, &strictBoth)
	require.NoError(t, err)
	_, err = OpenDirectory(emptyShort, &strictBoth)
	require.ErrorIs(t, err, ErrInvalidDirectory)
	_, err = TrustedRootRecord(emptyShort, testCompactRootID, 0)
	require.ErrorIs(t, err, ErrInvalidDirectory)
}

func TestCompactRootOption(t *testing.T) {
	require.False(t, ApplyEncodeOptions().CompactRoot)
	require.True(t, ApplyEncodeOptions(WithCompactRoot(true)).CompactRoot)
	options := ApplyEncodeOptions(WithCompactRoot(true), WithChecksum(true), WithCompactRoot(false))
	require.False(t, options.CompactRoot)
	require.True(t, options.Checksum)
	assertZeroAllocations(t, "compact encode option", func() {
		options = ApplyEncodeOptions(WithCompactRoot(true))
	})
	require.True(t, options.CompactRoot)
}
