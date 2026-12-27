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
	"math"
	"slices"
	"testing"

	"github.com/stretchr/testify/require"
)

var (
	testDirectorySpecs = []SectionSpec{
		{ID: SectionIDStringSlab, Kind: SectionKindStringSlab},
		{ID: SectionIDBlobSlab, Kind: SectionKindBlobSlab},
		{ID: SectionIDFirstSchema, Kind: SectionKindRecordTable, Stride: 16, Strides: []uint32{8, 16}},
		{ID: SectionIDFirstSchema + 1, Kind: SectionKindFixedVector, Stride: 4},
	}
)

func buildDirectoryFrame(t *testing.T, descriptors []SectionDescriptor) []byte {
	t.Helper()
	slots := make([]uint16, len(descriptors))
	offsets := make([]uint32, len(descriptors))
	for index := range slots {
		slots[index] = uint16(index)
	}
	total, err := LayoutFrame(descriptors, slots, offsets, 0)
	require.NoError(t, err)
	frame := make([]byte, total)
	header := Header{TotalByteLength: uint32(total), FormatVersion: FormatVersionV1, SectionCount: uint16(len(descriptors)), RootSectionID: SectionIDFirstSchema}
	require.NoError(t, WriteFrameDirectory(frame, header, descriptors))
	return frame
}

func validDirectoryDescriptors() []SectionDescriptor {
	return []SectionDescriptor{
		{ByteLength: 10, RecordCount: 2, ID: SectionIDStringSlab, Kind: SectionKindStringSlab, Flags: SectionFlagOffsets16},
		{ByteLength: 32, RecordCount: 2, RecordStride: 16, ID: SectionIDFirstSchema, Kind: SectionKindRecordTable},
		{ByteLength: 12, RecordCount: 3, RecordStride: 4, ID: SectionIDFirstSchema + 1, Kind: SectionKindFixedVector},
	}
}

func TestVerifyDirectoryAcceptsAndRecordsKnownSections(t *testing.T) {
	descriptors := validDirectoryDescriptors()
	frame := buildDirectoryFrame(t, descriptors)
	limits := DefaultVerifyLimits().normalised()
	sections := make([]SectionMeta, len(testDirectorySpecs))
	require.NoError(t, VerifyDirectory(frame, 3, &limits, testDirectorySpecs, sections, nil))
	require.Equal(t, SectionMeta{Offset: descriptors[0].ByteOffset, ByteLength: 10, Count: 2, Present: true, Flags: SectionFlagOffsets16}, sections[0])
	require.False(t, sections[1].Present)
	require.Equal(t, SectionMeta{Offset: descriptors[1].ByteOffset, ByteLength: 32, Count: 2, Stride: 16, Present: true}, sections[2])
	require.Equal(t, SectionMeta{Offset: descriptors[2].ByteOffset, ByteLength: 12, Count: 3, Stride: 4, Present: true}, sections[3])
	require.Zero(t, testing.AllocsPerRun(10, func() {
		_ = VerifyDirectory(frame, 3, &limits, testDirectorySpecs, sections, nil)
	}))

	shortDescriptors := validDirectoryDescriptors()
	shortTotal, err := LayoutFrameWithFlags(FlagShortHeader, shortDescriptors, []uint16{0, 2, 3}, make([]uint32, len(testDirectorySpecs)), 0)
	require.NoError(t, err)
	shortFrame := make([]byte, shortTotal)
	shortHeader := Header{
		TotalByteLength: uint32(shortTotal),
		FormatVersion:   FormatVersionV1,
		Flags:           FlagShortHeader,
		SectionCount:    uint16(len(shortDescriptors)),
		RootSectionID:   SectionIDFirstSchema,
	}
	require.NoError(t, WriteFrameDirectory(shortFrame, shortHeader, shortDescriptors))
	strictShort := DefaultVerifyLimits(WithStrictShortHeader())
	shortSections := make([]SectionMeta, len(testDirectorySpecs))
	require.NoError(t, VerifyDirectory(shortFrame, shortHeader.SectionCount, &strictShort, testDirectorySpecs, shortSections, nil))
	require.Equal(t, SectionMeta{Offset: shortDescriptors[0].ByteOffset, ByteLength: 10, Count: 2, Present: true, Flags: SectionFlagOffsets16}, shortSections[0])
	require.Equal(t, SectionMeta{Offset: shortDescriptors[1].ByteOffset, ByteLength: 32, Count: 2, Stride: 16, Present: true}, shortSections[2])
	require.Equal(t, SectionMeta{Offset: shortDescriptors[2].ByteOffset, ByteLength: 12, Count: 3, Stride: 4, Present: true}, shortSections[3])
}

func TestVerifyDirectoryRejectsMalformedEntries(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		err     error
		mutate  func(descriptors []SectionDescriptor) []SectionDescriptor
		name    string
		message string
		strict  bool
	}{
		{nil, func(descriptors []SectionDescriptor) []SectionDescriptor {
			descriptors[1].RecordStride, descriptors[1].ByteLength = 8, 16
			return descriptors
		}, "older epoch stride", "", false},
		{nil, func(descriptors []SectionDescriptor) []SectionDescriptor {
			descriptors[1].RecordStride, descriptors[1].ByteLength = 24, 48
			return descriptors
		}, "mid-epoch stride", "", false},
		{ErrInvalidDirectory, func(descriptors []SectionDescriptor) []SectionDescriptor {
			descriptors[1].RecordStride = 0
			return descriptors
		}, "split stride", "invalid record table kind or stride", false},
		{ErrNonCanonical, func(descriptors []SectionDescriptor) []SectionDescriptor {
			descriptors[1].RecordStride, descriptors[1].ByteLength = 8, 16
			return descriptors
		}, "strict stride", "non-canonical record stride", true},
		{ErrInvalidDirectory, func(descriptors []SectionDescriptor) []SectionDescriptor {
			descriptors[0].Kind, descriptors[0].Flags, descriptors[0].RecordStride, descriptors[0].ByteLength = SectionKindFixedVector, 0, 4, 8
			return descriptors
		}, "wrong slab kind", "invalid string slab descriptor", false},
		{ErrBoundsViolation, func(descriptors []SectionDescriptor) []SectionDescriptor {
			descriptors[0].RecordCount = 5
			return descriptors
		}, "short slab", "string slab shorter than offset table", false},
		{ErrBoundsViolation, func(descriptors []SectionDescriptor) []SectionDescriptor {
			descriptors[0].Flags = SectionFlagOffsets16
			descriptors[0].RecordCount = 1
			descriptors[0].ByteLength = uint32(SlabLength16(1, 65536))
			return descriptors
		}, "16-bit slab over 65535", "16-bit slab exceeds 65535 data bytes", false},
		{nil, func(descriptors []SectionDescriptor) []SectionDescriptor {
			descriptors[0].Flags = SectionFlagOffsets16
			descriptors[0].RecordCount = 1
			descriptors[0].ByteLength = uint32(SlabLength16(1, 65535))
			return descriptors
		}, "strict 16-bit slab at 65535", "", true},
		{nil, func(descriptors []SectionDescriptor) []SectionDescriptor {
			descriptors[0].Flags = 0
			descriptors[0].RecordCount = 1
			descriptors[0].ByteLength = uint32(SlabLength(1, 65536))
			return descriptors
		}, "strict 32-bit slab at 65536", "", true},
		{ErrNonCanonical, func(descriptors []SectionDescriptor) []SectionDescriptor {
			descriptors[0].Flags = 0
			descriptors[0].RecordCount = 1
			descriptors[0].ByteLength = uint32(SlabLength(1, 65535))
			return descriptors
		}, "strict 32-bit slab at 65535", "non-canonical slab offset width", true},
		{nil, func(descriptors []SectionDescriptor) []SectionDescriptor {
			descriptors[0].Flags = 0
			descriptors[0].RecordCount = 1
			descriptors[0].ByteLength = uint32(SlabLength(1, 65535))
			return descriptors
		}, "compatible 32-bit slab at 65535", "", false},
		{nil, func(descriptors []SectionDescriptor) []SectionDescriptor {
			return append([]SectionDescriptor{
				descriptors[0],
				{ByteLength: uint32(SlabLength16(1, 65535)), RecordCount: 1, ID: SectionIDBlobSlab, Kind: SectionKindBlobSlab, Flags: SectionFlagOffsets16},
			}, descriptors[1:]...)
		}, "strict 16-bit blob slab at 65535", "", true},
		{nil, func(descriptors []SectionDescriptor) []SectionDescriptor {
			return append([]SectionDescriptor{
				descriptors[0],
				{ByteLength: uint32(SlabLength(1, 65536)), RecordCount: 1, ID: SectionIDBlobSlab, Kind: SectionKindBlobSlab},
			}, descriptors[1:]...)
		}, "strict 32-bit blob slab at 65536", "", true},
		{ErrNonCanonical, func(descriptors []SectionDescriptor) []SectionDescriptor {
			return append([]SectionDescriptor{
				descriptors[0],
				{ByteLength: uint32(SlabLength(1, 65535)), RecordCount: 1, ID: SectionIDBlobSlab, Kind: SectionKindBlobSlab},
			}, descriptors[1:]...)
		}, "strict 32-bit blob slab at 65535", "non-canonical slab offset width", true},
		{ErrBoundsViolation, func(descriptors []SectionDescriptor) []SectionDescriptor {
			return append([]SectionDescriptor{
				descriptors[0],
				{ByteLength: uint32(SlabLength16(1, 65536)), RecordCount: 1, ID: SectionIDBlobSlab, Kind: SectionKindBlobSlab, Flags: SectionFlagOffsets16},
			}, descriptors[1:]...)
		}, "16-bit blob slab over 65535", "16-bit slab exceeds 65535 data bytes", false},
		{ErrInvalidDirectory, func(descriptors []SectionDescriptor) []SectionDescriptor {
			descriptors[2].RecordStride, descriptors[2].ByteLength = 8, 24
			return descriptors
		}, "vector stride", "invalid fixed vector kind or stride", false},
		{nil, func(descriptors []SectionDescriptor) []SectionDescriptor {
			return append(descriptors, SectionDescriptor{ByteLength: 8, RecordCount: 1, RecordStride: 8, ID: SectionIDFirstSchema + 9, Kind: SectionKindRecordTable})
		}, "unknown section", "", false},
		{ErrInvalidDirectory, func(descriptors []SectionDescriptor) []SectionDescriptor {
			return append(descriptors, SectionDescriptor{ByteLength: 8, RecordCount: 1, RecordStride: 8, ID: SectionIDFirstSchema + 9, Kind: SectionKindRecordTable})
		}, "unknown strict", "unknown section in strict mode", true},
		{nil, func(descriptors []SectionDescriptor) []SectionDescriptor {
			return append(descriptors, SectionDescriptor{ByteLength: 8, RecordCount: 1, RecordStride: 8, ID: SectionIDFirstSchema + 9, Kind: 9})
		}, "unknown kind", "", false},
		{ErrInvalidDirectory, func(descriptors []SectionDescriptor) []SectionDescriptor {
			return append(descriptors, SectionDescriptor{ByteLength: 8, RecordCount: 1, RecordStride: 8, ID: SectionIDFirstSchema + 9, Kind: 9})
		}, "unknown kind strict", "unknown section in strict mode", true},
	}
	for _, testCase := range testCases {
		frame := buildDirectoryFrame(t, testCase.mutate(validDirectoryDescriptors()))
		header, err := ParseHeader(frame)
		require.NoError(t, err)
		limits := DefaultVerifyLimits()
		if testCase.strict {
			limits.Mode = VerifyStrictCanonical
		}
		limits = limits.normalised()
		sections := make([]SectionMeta, len(testDirectorySpecs))
		var diagnostic VerifyDiagnostic
		err = VerifyDirectory(frame, header.SectionCount, &limits, testDirectorySpecs, sections, &diagnostic)
		if testCase.err == nil {
			require.NoError(t, err, testCase.name)
			continue
		}
		require.ErrorIs(t, err, testCase.err, testCase.name)
		require.Equal(t, testCase.message, diagnostic.Message, testCase.name)
		require.Equal(t, PhaseDirectory, diagnostic.Phase, testCase.name)
	}
}

func TestVerifyDirectoryUnknownKindMatchesOpenSection(t *testing.T) {
	t.Parallel()

	schemaSpecs := testDirectorySpecs[2:]
	testCases := []struct {
		name       string
		descriptor SectionDescriptor
		strict     bool
		accepted   bool
	}{
		{"compatible schema ID", SectionDescriptor{ByteLength: 8, RecordCount: 1, ID: SectionIDFirstSchema + 9, Kind: 9}, false, true},
		{"strict schema ID", SectionDescriptor{ByteLength: 8, RecordCount: 1, ID: SectionIDFirstSchema + 9, Kind: 9}, true, false},
		{"compatible string slab ID", SectionDescriptor{ByteLength: 8, RecordCount: 1, ID: SectionIDStringSlab, Kind: 9}, false, false},
		{"compatible blob slab ID", SectionDescriptor{ByteLength: 8, RecordCount: 1, ID: SectionIDBlobSlab, Kind: 9}, false, false},
	}
	for _, testCase := range testCases {
		descriptors := []SectionDescriptor{
			{ByteLength: 32, RecordCount: 2, RecordStride: 16, ID: SectionIDFirstSchema, Kind: SectionKindRecordTable},
			{ByteLength: 12, RecordCount: 3, RecordStride: 4, ID: SectionIDFirstSchema + 1, Kind: SectionKindFixedVector},
		}
		if testCase.descriptor.ID < SectionIDFirstSchema {
			descriptors = append([]SectionDescriptor{testCase.descriptor}, descriptors...)
		} else {
			descriptors = append(descriptors, testCase.descriptor)
		}
		frame := buildDirectoryFrame(t, descriptors)
		limits := DefaultVerifyLimits()
		if testCase.strict {
			limits.Mode = VerifyStrictCanonical
		}
		limits = limits.normalised()
		sections := make([]SectionMeta, len(schemaSpecs))
		directoryErr := VerifyDirectory(frame, uint16(len(descriptors)), &limits, schemaSpecs, sections, nil)
		_, openErr := OpenSection(frame, testCase.descriptor.ID, &limits)
		if testCase.accepted {
			require.NoError(t, directoryErr, testCase.name)
			require.NoError(t, openErr, testCase.name)
			require.True(t, sections[0].Present, testCase.name)
			require.True(t, sections[1].Present, testCase.name)
			continue
		}
		require.ErrorIs(t, directoryErr, ErrInvalidDirectory, testCase.name)
		require.ErrorIs(t, openErr, ErrInvalidDirectory, testCase.name)
	}
}

func TestVerifyDirectoryEnforcesMaxRecordStrideLikeOpenSection(t *testing.T) {
	t.Parallel()

	vectorOnly := []SectionDescriptor{
		{ByteLength: 10, RecordCount: 2, ID: SectionIDStringSlab, Kind: SectionKindStringSlab, Flags: SectionFlagOffsets16},
		{ByteLength: 12, RecordCount: 3, RecordStride: 4, ID: SectionIDFirstSchema + 1, Kind: SectionKindFixedVector},
	}
	testCases := []struct {
		name        string
		message     string
		descriptors []SectionDescriptor
		maxStride   uint32
		openID      uint16
		strict      bool
	}{
		{"record table", "record stride exceeds MaxRecordStride", validDirectoryDescriptors(), 8, SectionIDFirstSchema, false},
		{"record table strict", "record stride exceeds MaxRecordStride", validDirectoryDescriptors(), 8, SectionIDFirstSchema, true},
		{"fixed vector", "fixed vector stride exceeds MaxRecordStride", vectorOnly, 2, SectionIDFirstSchema + 1, false},
		{"fixed vector strict", "fixed vector stride exceeds MaxRecordStride", vectorOnly, 2, SectionIDFirstSchema + 1, true},
		{"at the limit", "", validDirectoryDescriptors(), 16, SectionIDFirstSchema, true},
	}
	for _, testCase := range testCases {
		frame := buildDirectoryFrame(t, testCase.descriptors)
		options := []VerifyOption{WithMaxRecordStride(testCase.maxStride)}
		if testCase.strict {
			options = append(options, WithStrictCanonical())
		}
		limits := DefaultVerifyLimits(options...).normalised()
		sections := make([]SectionMeta, len(testDirectorySpecs))
		var diagnostic VerifyDiagnostic
		directoryErr := VerifyDirectory(frame, uint16(len(testCase.descriptors)), &limits, testDirectorySpecs, sections, &diagnostic)
		_, openErr := OpenSection(frame, testCase.openID, &limits)
		if testCase.message == "" {
			require.NoError(t, directoryErr, testCase.name)
			require.NoError(t, openErr, testCase.name)
			continue
		}
		require.ErrorIs(t, directoryErr, ErrLimitExceeded, testCase.name)
		require.Equal(t, testCase.message, diagnostic.Message, testCase.name)
		require.ErrorIs(t, openErr, ErrLimitExceeded, testCase.name)
	}
}

func TestVerifyDirectoryRejectsPlacementErrors(t *testing.T) {
	limits := DefaultVerifyLimits().normalised()
	sections := make([]SectionMeta, len(testDirectorySpecs))
	frame := buildDirectoryFrame(t, validDirectoryDescriptors())
	var diagnostic VerifyDiagnostic

	invalidFlag := bytes.Clone(frame)
	invalidFlag[HeaderSize+descriptorFlagsOffset] = 0x02
	require.ErrorIs(t, VerifyDirectory(invalidFlag, 3, &limits, testDirectorySpecs, sections, &diagnostic), ErrUnsupportedFlags)

	invalidTableFlag := bytes.Clone(frame)
	invalidTableFlag[HeaderSize+SectionDescriptorSize+descriptorFlagsOffset] = SectionFlagOffsets16
	require.ErrorIs(t, VerifyDirectory(invalidTableFlag, 3, &limits, testDirectorySpecs, sections, &diagnostic), ErrUnsupportedFlags)

	padded := append(bytes.Clone(frame), make([]byte, 8)...)
	require.ErrorIs(t, VerifyDirectory(padded, 3, &limits, testDirectorySpecs, sections, &diagnostic), ErrNonCanonical)
	require.Equal(t, "non-zero or unaligned tail padding", diagnostic.Message)

	descending := buildDirectoryFrame(t, validDirectoryDescriptors())
	descending[HeaderSize+SectionDescriptorSize+descriptorIDOffset] = 0
	require.ErrorIs(t, VerifyDirectory(descending, 3, &limits, testDirectorySpecs, sections, &diagnostic), ErrInvalidDirectory)
	require.Equal(t, "section IDs not strictly ascending", diagnostic.Message)

	corrupt := buildDirectoryFrame(t, validDirectoryDescriptors())
	corrupt[HeaderSize+descriptorKindOffset] = SectionKindFixedVector
	corrupt[HeaderSize+descriptorFlagsOffset] = 0
	binary.LittleEndian.PutUint32(corrupt[HeaderSize+descriptorLengthOrStrideOffset:], 5)
	require.Zero(t, testing.AllocsPerRun(10, func() {
		_ = VerifyDirectory(corrupt, 3, &limits, testDirectorySpecs, sections, &diagnostic)
	}), "a failing check must not allocate its diagnostic")
	require.Equal(t, "invalid string slab descriptor", diagnostic.Message)

	require.ErrorIs(t, VerifyDirectory(frame[:HeaderSize+SectionDescriptorSize], 3, &limits, testDirectorySpecs, sections, nil), ErrBoundsViolation)
	require.ErrorIs(t, VerifyDirectory(frame, 3, &limits, testDirectorySpecs, sections[:1], nil), ErrBoundsViolation)
}

func FuzzVerifyDirectoryHostileBytes(f *testing.F) {
	f.Add(make([]byte, HeaderSize+3*SectionDescriptorSize), uint16(3), false)
	f.Fuzz(func(t *testing.T, buffer []byte, sectionCount uint16, strict bool) {
		require.True(t, probeVerifyDirectoryHostileBytes(buffer, sectionCount, strict),
			"verified directory describes sections outside the frame")
	})
}

func TestVerifyDirectoryLeavesRoomForStringBitset(t *testing.T) {
	t.Parallel()

	limits := DefaultVerifyLimits(WithMaxStrings(math.MaxUint32)).normalised()
	sections := make([]SectionMeta, len(testDirectorySpecs))
	for _, count := range []uint32{math.MaxUint32, math.MaxUint32 - 1, 1 << 30} {
		descriptors := validDirectoryDescriptors()
		descriptors[0].RecordCount = count
		frame := buildDirectoryFrame(t, descriptors)
		err := VerifyDirectory(frame, 3, &limits, testDirectorySpecs, sections, nil)
		require.ErrorIs(t, err, ErrBoundsViolation, "count %d", count)
	}

	frame := buildDirectoryFrame(t, validDirectoryDescriptors())
	require.NoError(t, VerifyDirectory(frame, 3, &limits, testDirectorySpecs, sections, nil))
	stringMeta := sections[0]
	require.LessOrEqual(t, uint64(stringMeta.Count)+1, uint64(stringMeta.ByteLength)/slabEntrySize16)
	var scratch VerifyScratch
	seen := scratch.EnsureBits(stringMeta.Count + 1)
	require.Len(t, seen, int(stringMeta.Count>>verifyBitsetShift)+1, "one bit for every one-based reference")
}

func TestVerifyDirectoryRejectsNilLimits(t *testing.T) {
	t.Parallel()

	frame := buildDirectoryFrame(t, validDirectoryDescriptors())
	sections := make([]SectionMeta, len(testDirectorySpecs))
	var diagnostic VerifyDiagnostic
	err := VerifyDirectory(frame, 3, nil, testDirectorySpecs, sections, &diagnostic)
	require.ErrorIs(t, err, ErrInvalidValue)
	require.Equal(t, PhaseDirectory, diagnostic.Phase)
}

func FuzzVerifyDirectoryAcceptsOnlyWhatOpenSectionOpens(f *testing.F) {
	seed, _ := buildManySectionFrame(f, 4, false)
	f.Add(seed, uint16(60), uint32(0), false, uint8(0))
	f.Add(seed, uint16(HeaderSize+2*SectionDescriptorSize+16), uint32(24), true, uint8(1))
	f.Add(seed, uint16(0), uint32(0), true, uint8(4))
	specs := []SectionSpec{
		{ID: SectionIDStringSlab, Kind: SectionKindStringSlab},
		{ID: SectionIDBlobSlab, Kind: SectionKindBlobSlab},
		{ID: SectionIDFirstSchema, Kind: SectionKindRecordTable, Stride: 16, Strides: []uint32{8, 16}},
		{ID: SectionIDFirstSchema + 1, Kind: SectionKindRecordTable, Stride: 8, Strides: []uint32{8}},
		{ID: SectionIDFirstSchema + 2, Kind: SectionKindFixedVector, Stride: 4},
	}
	f.Fuzz(func(t *testing.T, frame []byte, position uint16, value uint32, strict bool, limitChoice uint8) {
		frame = slices.Clone(frame)
		if int(position)+4 <= len(frame) {
			binary.LittleEndian.PutUint32(frame[position:], value)
		}
		options := []VerifyOption{WithVerifyChecksum(false)}
		if strict {
			options = append(options, WithStrictCanonical())
		}
		switch limitChoice % 5 {
		case 1:
			options = append(options, WithMaxRecordsTotal(3))
		case 2:
			options = append(options, WithMaxStrings(1), WithMaxBlobs(0))
		case 3:
			options = append(options, WithMaxSections(3))
		case 4:
			options = append(options, WithMaxRecordStride(8))
		}
		limits := DefaultVerifyLimits(options...).normalised()
		header, err := OpenHeaderAndVerifyChecksum(frame, &limits)
		if err != nil {
			return
		}
		sections := make([]SectionMeta, len(specs))
		if VerifyDirectory(frame, header.SectionCount, &limits, specs, sections, nil) != nil {
			return
		}
		if header.RootSectionID != SectionIDFirstSchema || !sections[2].Present || sections[2].Count == 0 {
			return
		}
		_, openErr := OpenSection(frame, header.RootSectionID, &limits)
		require.NoError(t, openErr)
	})
}

func FuzzOpenSectionAndVerifyDirectoryGiveSameVerdict(f *testing.F) {
	seed, _ := buildManySectionFrame(f, 4, false)
	f.Add(makeCompactRootFrame(f, 16, false), uint16(HeaderSize), uint32(42), uint8(4))
	f.Add(seed, uint16(60), uint32(0), uint8(0))
	f.Add(seed, uint16(HeaderSize+2*SectionDescriptorSize+16), uint32(24), uint8(1))
	f.Add(seed, uint16(HeaderSize+descriptorKindOffset), uint32(9), uint8(4))
	f.Add(seed, uint16(HeaderSize+SectionDescriptorSize+descriptorByteOffsetOffset), uint32(1), uint8(2))
	f.Fuzz(func(t *testing.T, frame []byte, position uint16, value uint32, limitChoice uint8) {
		frame = slices.Clone(frame)
		if int(position)+4 <= len(frame) {
			binary.LittleEndian.PutUint32(frame[position:], value)
		}
		options := []VerifyOption{WithVerifyChecksum(false)}
		switch limitChoice % 5 {
		case 1:
			options = append(options, WithMaxRecordsTotal(3))
		case 2:
			options = append(options, WithMaxStrings(1), WithMaxBlobs(0))
		case 3:
			options = append(options, WithMaxSections(3))
		case 4:
			options = append(options, WithMaxRecordStride(8))
		}
		limits := DefaultVerifyLimits(options...).normalised()
		header, err := OpenHeaderAndVerifyChecksum(frame, &limits)
		if err != nil {
			return
		}
		verifyErr := VerifyDirectory(frame, header.SectionCount, &limits, nil, nil, nil)
		_, openErr := OpenSection(frame, header.RootSectionID, &limits)
		if verifyErr != nil {
			require.Equal(t, verifyErr, openErr)
			return
		}
		if openErr != nil {
			require.ErrorIs(t, openErr, ErrInvalidDirectory, "only the root check may fail after the directory passed")
		}
	})
}

func FuzzDirectoryPlacementFastPathMatchesSlowPath(f *testing.F) {
	f.Add(uint64(64), uint64(64), uint64(8), uint16(3), uint16(2), true, uint32(1), false, uint8(0))
	f.Add(uint64(60), uint64(64), uint64(8), uint16(3), uint16(2), true, uint32(1), false, uint8(1))
	f.Add(uint64(64), uint64(72), uint64(8), uint16(3), uint16(4), true, uint32(0), true, uint8(0))
	f.Add(uint64(64), uint64(64), uint64(8), SectionIDReservedMax-1, SectionIDReservedMax, true, uint32(1), false, uint8(0))
	f.Fuzz(func(t *testing.T, cursor, offset, byteLength uint64, id, previousID uint16, hasPrevious bool, recordCount uint32, strict bool, padding uint8) {
		buffer := make([]byte, 128)
		buffer[60+int(padding%8)] = padding >> 3
		limits := DefaultVerifyLimits()
		if strict {
			limits = DefaultVerifyLimits(WithStrictCanonical())
		}
		var totalRecords uint64
		check := directoryCheck{
			limits: &limits, diagnostic: nil, totalRecords: &totalRecords,
			offset: offset, byteLength: byteLength, recordCount: recordCount, recordStride: 0, id: id, kind: 0,
		}
		cursor %= uint64(len(buffer)) + 1
		var minimumID uint32
		if hasPrevious {
			minimumID = uint32(previousID) + 1
		}
		fast := check.fitsPlacement(uint64(len(buffer)), cursor, minimumID) &&
			(check.offset == cursor || AllZero(buffer[cursor:check.offset])) &&
			(check.recordCount != 0 || limits.Mode != VerifyStrictCanonical)
		slow := check.placement(buffer, HeaderSize, cursor, minimumID)
		require.Equal(t, fast, slow == nil, "cursor=%descriptors offset=%descriptors length=%descriptors", cursor, offset, byteLength)
	})
}

func TestShapeRejectsUnknownKindOnlyInStrictMode(t *testing.T) {
	t.Parallel()

	for _, strict := range []bool{false, true} {
		limits := DefaultVerifyLimits()
		if strict {
			limits = DefaultVerifyLimits(WithStrictCanonical())
		}
		var totalRecords uint64
		check := directoryCheck{
			limits: &limits, diagnostic: nil, totalRecords: &totalRecords,
			offset: 64, byteLength: 8, recordCount: 1, recordStride: 0, id: SectionIDFirstSchema, kind: 9,
		}
		if strict {
			require.ErrorIs(t, check.shape(), ErrInvalidDirectory)
			continue
		}
		require.NoError(t, check.shape())
	}
}

func BenchmarkVerifyDirectory(b *testing.B) {
	descriptors := []SectionDescriptor{
		{ByteLength: 12, RecordCount: 2, ID: SectionIDStringSlab, Kind: SectionKindStringSlab},
		{ByteLength: 32, RecordCount: 2, RecordStride: 16, ID: SectionIDFirstSchema, Kind: SectionKindRecordTable},
		{ByteLength: 12, RecordCount: 3, RecordStride: 4, ID: SectionIDFirstSchema + 1, Kind: SectionKindFixedVector},
	}
	specs := []SectionSpec{
		{ID: SectionIDStringSlab, Kind: SectionKindStringSlab},
		{ID: SectionIDBlobSlab, Kind: SectionKindBlobSlab},
		{ID: SectionIDFirstSchema, Kind: SectionKindRecordTable, Stride: 16, Strides: []uint32{8, 16}},
		{ID: SectionIDFirstSchema + 1, Kind: SectionKindFixedVector, Stride: 4},
	}
	slots := []uint16{0, 2, 3}
	total, err := LayoutFrame(descriptors, slots, make([]uint32, len(specs)), 0)
	require.NoError(b, err)
	frame := make([]byte, total)
	header := Header{TotalByteLength: uint32(total), FormatVersion: FormatVersionV1, SectionCount: uint16(len(descriptors)), RootSectionID: SectionIDFirstSchema}
	require.NoError(b, WriteFrameDirectory(frame, header, descriptors))
	limits := DefaultVerifyLimits()
	sections := make([]SectionMeta, len(specs))
	require.NoError(b, VerifyDirectory(frame, uint16(len(descriptors)), &limits, specs, sections, nil))
	b.ReportAllocs()
	for b.Loop() {
		benchmarkCondition = VerifyDirectory(frame, uint16(len(descriptors)), &limits, specs, sections, nil) == nil
	}
}

func TestRecordTableStrideLimitPrecedesEpochMismatch(t *testing.T) {
	t.Parallel()
	limits := DefaultVerifyLimits(WithMaxRecordStride(16))
	var total uint64
	check := directoryCheck{
		limits:       &limits,
		totalRecords: &total,
		directoryEntry: directoryEntry{
			kind:         SectionKindRecordTable,
			id:           2,
			recordStride: 24,
			recordCount:  1,
			byteLength:   24,
		},
	}
	spec := SectionSpec{ID: 2, Kind: SectionKindRecordTable, Stride: 32, Strides: []uint32{16, 32}}
	require.ErrorIs(t, check.recordTable(&spec), ErrLimitExceeded)
}
