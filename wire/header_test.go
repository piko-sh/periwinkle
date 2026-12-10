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
	"slices"
	"sync"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

var (
	largeFrameSectionCounts  = []int{1, 5, 50}
	benchmarkHeader          Header
	benchmarkSection         SectionSlice
	benchmarkDetachedStrings DetachedStrings
	benchmarkBytes           []byte
	benchmarkString          string
	benchmarkCondition       bool
	benchmarkResult          int
)

type largeFrameCase struct {
	name   string
	buffer []byte
}

type sectionInput struct {
	data         []byte
	recordCount  uint32
	recordStride uint32
	sectionID    uint16
	kind         uint8
	flags        uint8
}

func TestValidateSectionBoundsCore(t *testing.T) {
	t.Parallel()

	next, ok := validateSectionBoundsCore(68, 72, 24, 128)
	require.True(t, ok)
	assert.Equal(t, uint64(96), next)

	_, ok = validateSectionBoundsCore(68, 68, 24, 128)
	assert.False(t, ok)

	_, ok = validateSectionBoundsCore(68, 72, 64, 128)
	assert.False(t, ok)

	_, ok = validateSectionBoundsCore(128, 128, 8, 120)
	assert.False(t, ok)
}

func TestOpenSectionRequiresRootRecord(t *testing.T) {
	t.Parallel()

	const stride = 8
	offset := uint32(Align8(HeaderSize + SectionDescriptorSize))
	buffer := make([]byte, offset+stride, offset+stride*2)
	header := generateHeaderForInverse(0, uint32(len(buffer)), 0, 0, 1, SectionIDFirstSchema, 0)
	require.NoError(t, WriteFrameHeader(buffer, header))

	descriptor := SectionDescriptor{
		ByteOffset:   offset,
		ByteLength:   stride,
		RecordCount:  1,
		RecordStride: stride,
		ID:           header.RootSectionID,
		Kind:         SectionKindFixedVector,
	}
	require.NoError(t, writeSectionDescriptor(buffer[HeaderSize:], descriptor))
	limits := DefaultVerifyLimits()
	var normalisedHeader Header
	require.NoError(t, OpenHeaderNormalisedAndVerifyChecksumInto(buffer, &limits, &normalisedHeader))
	require.Equal(t, header, normalisedHeader)
	_, err := OpenSection(buffer, header.RootSectionID, &limits)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	descriptor.Kind = SectionKindRecordTable
	require.NoError(t, writeSectionDescriptor(buffer[HeaderSize:], descriptor))
	section, err := OpenSection(buffer, header.RootSectionID, &limits)
	require.NoError(t, err)
	require.Len(t, section.Data, stride)
	require.Equal(t, stride, cap(section.Data))

	limits.Mode = VerifyStrictCanonical + 1
	_, err = OpenHeader(buffer, &limits)
	require.ErrorIs(t, err, ErrInvalidValue)
}

func TestOverflowArithmeticAndAlignment(t *testing.T) {
	t.Parallel()

	assert.Equal(t, uint64(0x7FFFFFF8), MaxWireBytesV1)
	assert.Equal(t, uint64(0), Align8(0))
	assert.Equal(t, uint64(8), Align8(1))
	assert.Equal(t, uint64(8), Align8(8))
	assert.Equal(t, uint64(16), Align8(9))
	assert.Equal(t, uint64(0x7FFFFFF8), Align8(0x7FFFFFF8))
	assert.Equal(t, uint64(0x80000000), Align8(0x7FFFFFF9))

	small := make([]byte, 16)
	require.ErrorIs(t, verifyStringSlabDefaults(small, 0x40000000, false), ErrBoundsViolation)
	require.ErrorIs(t, verifyStringSlabDefaults(small, 0xFFFFFFFF, false), ErrBoundsViolation)
	require.ErrorIs(t, VerifyBlobSlabLimits(small, 0x40000000, nil), ErrBoundsViolation)
	require.ErrorIs(t, VerifyBlobSlabLimits(small, 0xFFFFFFFF, nil), ErrBoundsViolation)

	buffer, _, _ := buildTestMessage(t, SectionIDFirstSchema, false, []sectionInput{
		{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         make([]byte, 16),
			recordCount:  1,
			recordStride: 16,
		},
	})
	binary.LittleEndian.PutUint32(buffer[HeaderSize+descriptorRecordCountOffset:HeaderSize+descriptorLengthOrStrideOffset], 0x10000001)
	maxRecordsLimits := DefaultVerifyLimits(WithMaxRecordsTotal(math.MaxUint64))
	_, err := OpenSection(
		buffer,
		SectionIDFirstSchema,
		&maxRecordsLimits,
	)
	require.ErrorIs(t, err, ErrBoundsViolation)

	for size := range 25 {
		zeros := make([]byte, size)
		assert.True(t, AllZero(zeros))
		for position := range size {
			dirty := make([]byte, size)
			dirty[position] = 0x01
			assert.False(t, AllZero(dirty))
		}
	}

}

func TestHeaderParsingOpenHeaderAndChecksum(t *testing.T) {
	t.Parallel()

	rootRecord := make([]byte, 16)
	binary.LittleEndian.PutUint64(rootRecord[0:8], 42)
	bufferWithoutChecksum, headerWithoutChecksum, _ := buildTestMessage(t, SectionIDFirstSchema, false, []sectionInput{
		{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         rootRecord,
			recordCount:  1,
			recordStride: 16,
		},
	})
	bufferWithChecksum, headerWithChecksum, _ := buildTestMessage(t, SectionIDFirstSchema, true, []sectionInput{
		{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         rootRecord,
			recordCount:  1,
			recordStride: 16,
		},
	})

	parsed, err := ParseHeader(bufferWithoutChecksum)
	require.NoError(t, err)
	assert.Equal(t, headerWithoutChecksum, parsed)

	defaults := DefaultVerifyLimits()
	opened, err := OpenHeader(bufferWithoutChecksum, &defaults)
	require.NoError(t, err)
	assert.Equal(t, headerWithoutChecksum, opened)

	openedWithChecksum, err := OpenHeader(bufferWithChecksum, nil)
	require.NoError(t, err)
	assert.Equal(t, headerWithChecksum, openedWithChecksum)
	require.NoError(t, VerifyChecksum(bufferWithChecksum, openedWithChecksum, &defaults))
	require.NoError(t, VerifyChecksum(bufferWithoutChecksum, opened, nil))

	require.ErrorIs(t, WriteFrameHeader(make([]byte, HeaderSize-1), headerWithoutChecksum), ErrTruncated)
	require.ErrorIs(t, writeSectionDescriptor(make([]byte, SectionDescriptorSize-1), SectionDescriptor{}), ErrTruncated)
	_, err = ParseSectionDescriptor(make([]byte, SectionDescriptorSize-1))
	require.ErrorIs(t, err, ErrTruncated)

	_, err = ParseHeader(bufferWithoutChecksum[:HeaderSize-1])
	require.ErrorIs(t, err, ErrTruncated)
	_, err = OpenHeader(bufferWithoutChecksum[:ShortHeaderSize-1], &defaults)
	require.ErrorIs(t, err, ErrTruncated)
	_, err = OpenHeader(bufferWithoutChecksum[:HeaderSize-8], &defaults)
	require.ErrorIs(t, err, ErrTruncated)
	_, err = OpenHeader(bufferWithoutChecksum[:HeaderSize-1], &defaults)
	require.ErrorIs(t, err, ErrNonCanonical)

	_, err = OpenHeader(bufferWithoutChecksum, new(DefaultVerifyLimits(WithMaxBytes(48))))
	require.ErrorIs(t, err, ErrLimitExceeded)

	unaligned := append(slices.Clone(bufferWithoutChecksum), 0)
	_, err = OpenHeader(unaligned, &defaults)
	require.ErrorIs(t, err, ErrNonCanonical)

	badMagic := slices.Clone(bufferWithoutChecksum)
	badMagic[3] = '2'
	_, err = OpenHeader(badMagic, &defaults)
	require.ErrorIs(t, err, ErrInvalidMagic)

	invalidVersion := slices.Clone(bufferWithoutChecksum)
	binary.LittleEndian.PutUint16(invalidVersion[4:6], 2)
	_, err = OpenHeader(invalidVersion, &defaults)
	require.ErrorIs(t, err, ErrUnsupportedVersion)

	badFlags := slices.Clone(bufferWithoutChecksum)
	binary.LittleEndian.PutUint16(badFlags[6:8], 0x0002)
	_, err = OpenHeader(badFlags, &defaults)
	require.ErrorIs(t, err, ErrUnsupportedFlags)

	badReserved := slices.Clone(bufferWithoutChecksum)
	binary.LittleEndian.PutUint32(badReserved[headerReservedOffset:headerFingerprintOffset], 1)
	parsed, err = ParseHeader(badReserved)
	require.ErrorIs(t, err, ErrNonCanonical)
	require.Zero(t, parsed)
	opened, err = OpenHeader(badReserved, &defaults)
	require.ErrorIs(t, err, ErrNonCanonical)
	require.Zero(t, opened)

	invalidLength := slices.Clone(bufferWithoutChecksum)
	binary.LittleEndian.PutUint32(invalidLength[8:12], headerWithoutChecksum.TotalByteLength-8)
	opened, err = OpenHeader(invalidLength, &defaults)
	require.ErrorIs(t, err, ErrBoundsViolation)
	require.Zero(t, opened)

	_, err = OpenHeader(bufferWithoutChecksum, new(DefaultVerifyLimits(WithMaxSections(1))))
	require.NoError(t, err)
	invalidSectionCount := slices.Clone(bufferWithoutChecksum)
	binary.LittleEndian.PutUint16(invalidSectionCount[12:14], 5)
	_, err = OpenHeader(invalidSectionCount, new(DefaultVerifyLimits(WithMaxSections(4))))
	require.ErrorIs(t, err, ErrLimitExceeded)

	for _, badRoot := range []uint16{0, 1, SectionIDReservedMax} {
		corrupt := slices.Clone(bufferWithoutChecksum)
		binary.LittleEndian.PutUint16(corrupt[14:16], badRoot)
		_, err = OpenHeader(corrupt, &defaults)
		require.ErrorIs(t, err, ErrInvalidDirectory)
	}

	truncatedDirectory := slices.Clone(bufferWithoutChecksum)
	binary.LittleEndian.PutUint16(truncatedDirectory[12:14], 10)
	_, err = OpenHeader(truncatedDirectory, &defaults)
	require.ErrorIs(t, err, ErrTruncated)

	strictWithoutChecksum := DefaultVerifyLimits(WithStrictCanonical())
	strictWithRequiredChecksum := DefaultVerifyLimits(WithStrictCanonical(), WithRequireChecksum(true))
	_, err = OpenHeader(bufferWithoutChecksum, &strictWithoutChecksum)
	require.NoError(t, err)
	_, err = OpenHeader(bufferWithChecksum, &strictWithoutChecksum)
	require.ErrorIs(t, err, ErrNonCanonical)
	_, err = OpenHeader(bufferWithoutChecksum, &strictWithRequiredChecksum)
	require.ErrorIs(t, err, ErrNonCanonical)
	_, err = OpenHeader(bufferWithChecksum, &strictWithRequiredChecksum)
	require.NoError(t, err)

	compatibleWithRequiredChecksum := DefaultVerifyLimits(WithRequireChecksum(true))
	_, err = OpenHeader(bufferWithoutChecksum, &compatibleWithRequiredChecksum)
	require.ErrorIs(t, err, ErrNonCanonical)
	require.ErrorIs(t, VerifyChecksum(bufferWithoutChecksum, headerWithoutChecksum, &compatibleWithRequiredChecksum), ErrNonCanonical)

	strictSkipUTF8 := DefaultVerifyLimits(WithStrictCanonical(), WithSkipUTF8Check(true))
	_, err = OpenHeader(bufferWithoutChecksum, &strictSkipUTF8)
	require.ErrorIs(t, err, ErrNonCanonical)

	unexpectedChecksum := slices.Clone(bufferWithoutChecksum)
	binary.LittleEndian.PutUint32(unexpectedChecksum[headerChecksumOffset:headerReservedOffset], 0x12345678)
	_, err = OpenHeader(unexpectedChecksum, &defaults)
	require.ErrorIs(t, err, ErrNonCanonical)
	headerWithUnexpectedChecksum := headerWithoutChecksum
	headerWithUnexpectedChecksum.PayloadCRC32C = 0x12345678
	require.ErrorIs(t, VerifyChecksum(unexpectedChecksum, headerWithUnexpectedChecksum, &defaults), ErrNonCanonical)

	corruptPayload := slices.Clone(bufferWithChecksum)
	corruptPayload[len(corruptPayload)-1] ^= 0x01
	require.ErrorIs(t, VerifyChecksum(corruptPayload, headerWithChecksum, &defaults), ErrChecksumMismatch)

	corruptHeader := slices.Clone(bufferWithChecksum)
	corruptHeader[16] ^= 0x80
	require.ErrorIs(t, VerifyChecksum(corruptHeader, headerWithChecksum, &defaults), ErrChecksumMismatch)

	skipChecksum := DefaultVerifyLimits(WithVerifyChecksum(false))
	require.NoError(t, VerifyChecksum(corruptPayload, headerWithChecksum, &skipChecksum))

	require.ErrorIs(t, VerifyChecksum(bufferWithChecksum[:48], headerWithChecksum, &defaults), ErrBoundsViolation)

	_ = ComputeCRC32C([]byte("short"))
	_ = ComputeCRC32C(make([]byte, 26))
	_ = ComputeCRC32C(make([]byte, 42))
}

func TestSaltedFingerprintAndCompatibilityID(t *testing.T) {
	t.Parallel()

	canonical := []byte("schema test; record Root { id: u64; }")
	lineage := []byte("lineage test; Root@0")

	fingerprintWithoutSalt := SaltedFingerprint(canonical, nil)
	fingerprintWithEmptySalt := SaltedFingerprint(canonical, []byte{})
	firstSaltedFingerprint := SaltedFingerprint(canonical, []byte("salt-a"))
	secondSaltedFingerprint := SaltedFingerprint(canonical, []byte("salt-b"))
	assert.Equal(t, fingerprintWithoutSalt, fingerprintWithEmptySalt)
	assert.NotEqual(t, fingerprintWithoutSalt, firstSaltedFingerprint)
	assert.NotEqual(t, firstSaltedFingerprint, secondSaltedFingerprint)

	compatibilityIDWithoutSalt := SaltedCompatibilityID(lineage, nil)
	compatibilityIDWithEmptySalt := SaltedCompatibilityID(lineage, []byte{})
	firstSaltedCompatibilityID := SaltedCompatibilityID(lineage, []byte("salt-a"))
	secondSaltedCompatibilityID := SaltedCompatibilityID(lineage, []byte("salt-b"))
	assert.Equal(t, compatibilityIDWithoutSalt, compatibilityIDWithEmptySalt)
	assert.NotEqual(t, compatibilityIDWithoutSalt, firstSaltedCompatibilityID)
	assert.NotEqual(t, firstSaltedCompatibilityID, secondSaltedCompatibilityID)
}

func TestOpenSectionValidation(t *testing.T) {
	t.Parallel()

	stringSlab16 := buildSlabBytes16([][]byte{[]byte("alpha"), []byte("beta")})
	blobSlab16 := buildSlabBytes16([][]byte{{0xFF, 0x00, 0xFE}})
	stringSlab := buildSlabBytes([][]byte{[]byte("alpha"), []byte("beta")})
	rootRecord := make([]byte, 16)
	binary.LittleEndian.PutUint32(rootRecord[0:4], 1)
	fixedVector := make([]byte, 12)
	binary.LittleEndian.PutUint32(fixedVector[0:4], 100)
	binary.LittleEndian.PutUint32(fixedVector[4:8], 200)
	binary.LittleEndian.PutUint32(fixedVector[8:12], 300)

	buffer, _, descriptors := buildTestMessage(t, SectionIDFirstSchema, true, []sectionInput{
		{
			sectionID:    SectionIDStringSlab,
			kind:         SectionKindStringSlab,
			flags:        SectionFlagOffsets16,
			data:         stringSlab16,
			recordCount:  2,
			recordStride: 0,
		},
		{
			sectionID:    SectionIDBlobSlab,
			kind:         SectionKindBlobSlab,
			flags:        SectionFlagOffsets16,
			data:         blobSlab16,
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
		{
			sectionID:    3,
			kind:         SectionKindFixedVector,
			data:         fixedVector,
			recordCount:  3,
			recordStride: 4,
		},
	})

	defaults := DefaultVerifyLimits()
	strictWithRequiredChecksum := DefaultVerifyLimits(WithStrictCanonical(), WithRequireChecksum(true))
	for index, expected := range descriptors {
		section, err := OpenSection(buffer, expected.ID, &strictWithRequiredChecksum)
		require.NoError(t, err, "section index %d", index)
		assert.Equal(t, expected, section.Descriptor)
		assert.Len(t, section.Data, int(expected.ByteLength))
	}

	_, err := OpenSection(buffer, 99, &defaults)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	invalidChecksum := slices.Clone(buffer)
	invalidChecksum[len(invalidChecksum)-1] ^= 0x01
	_, err = OpenSection(invalidChecksum, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrChecksumMismatch)

	bufferWithoutChecksum, _, _ := buildTestMessage(t, SectionIDFirstSchema, false, []sectionInput{
		{
			sectionID:    SectionIDStringSlab,
			kind:         SectionKindStringSlab,
			data:         stringSlab,
			recordCount:  2,
			recordStride: 0,
		},
		{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         rootRecord,
			recordCount:  1,
			recordStride: 16,
		},
		{
			sectionID:    3,
			kind:         SectionKindFixedVector,
			data:         fixedVector,
			recordCount:  3,
			recordStride: 4,
		},
	})

	invalidFlagBit := slices.Clone(bufferWithoutChecksum)
	invalidFlagBit[HeaderSize+descriptorFlagsOffset] = 0x02
	_, err = OpenSection(invalidFlagBit, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrUnsupportedFlags)

	invalidTableFlag := slices.Clone(bufferWithoutChecksum)
	invalidTableFlag[HeaderSize+SectionDescriptorSize+descriptorFlagsOffset] = SectionFlagOffsets16
	_, err = OpenSection(invalidTableFlag, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrUnsupportedFlags)

	badOrder := slices.Clone(bufferWithoutChecksum)
	binary.LittleEndian.PutUint16(badOrder[HeaderSize+SectionDescriptorSize+descriptorIDOffset:], 0)
	_, err = OpenSection(badOrder, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	reservedSectionID := slices.Clone(bufferWithoutChecksum)
	binary.LittleEndian.PutUint16(reservedSectionID[HeaderSize+2*SectionDescriptorSize+descriptorIDOffset:], SectionIDReservedMax)
	_, err = OpenSection(reservedSectionID, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	invalidOffset := slices.Clone(bufferWithoutChecksum)
	originalOffset := binary.LittleEndian.Uint32(invalidOffset[HeaderSize+descriptorByteOffsetOffset : HeaderSize+descriptorRecordCountOffset])
	binary.LittleEndian.PutUint32(invalidOffset[HeaderSize+descriptorByteOffsetOffset:HeaderSize+descriptorRecordCountOffset], originalOffset+8)
	_, err = OpenSection(invalidOffset, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	invalidSectionPadding := slices.Clone(bufferWithoutChecksum)
	firstSectionOffset := binary.LittleEndian.Uint32(invalidSectionPadding[HeaderSize+descriptorByteOffsetOffset : HeaderSize+descriptorRecordCountOffset])
	firstSectionLength := binary.LittleEndian.Uint32(invalidSectionPadding[HeaderSize+descriptorLengthOrStrideOffset : HeaderSize+SectionDescriptorSize])
	invalidSectionPadding[firstSectionOffset+firstSectionLength] = 0xAA
	_, err = OpenSection(invalidSectionPadding, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrNonCanonical)

	invalidTrailingPadding := slices.Clone(bufferWithoutChecksum)
	invalidTrailingPadding[len(invalidTrailingPadding)-1] = 0x01
	_, err = OpenSection(invalidTrailingPadding, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrNonCanonical)

	invalidByteLength := slices.Clone(bufferWithoutChecksum)
	binary.LittleEndian.PutUint32(invalidByteLength[HeaderSize+descriptorLengthOrStrideOffset:HeaderSize+SectionDescriptorSize], 999_999)
	_, err = OpenSection(invalidByteLength, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrBoundsViolation)

	badStride := slices.Clone(bufferWithoutChecksum)
	secondDescriptorOffset := HeaderSize + SectionDescriptorSize
	binary.LittleEndian.PutUint32(badStride[secondDescriptorOffset+descriptorLengthOrStrideOffset:secondDescriptorOffset+SectionDescriptorSize], 12)
	_, err = OpenSection(badStride, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	zeroStride := slices.Clone(bufferWithoutChecksum)
	binary.LittleEndian.PutUint32(zeroStride[secondDescriptorOffset+descriptorLengthOrStrideOffset:secondDescriptorOffset+SectionDescriptorSize], 0)
	_, err = OpenSection(zeroStride, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	_, err = OpenSection(bufferWithoutChecksum, SectionIDFirstSchema, new(DefaultVerifyLimits(WithMaxRecordStride(8))))
	require.ErrorIs(t, err, ErrLimitExceeded)

	_, err = OpenSection(bufferWithoutChecksum, SectionIDFirstSchema, new(DefaultVerifyLimits(WithMaxRecordsTotal(2))))
	require.ErrorIs(t, err, ErrLimitExceeded)

	_, err = OpenSection(bufferWithoutChecksum, SectionIDFirstSchema, new(DefaultVerifyLimits(WithMaxStrings(1))))
	require.ErrorIs(t, err, ErrLimitExceeded)

	wrongSlabKind := slices.Clone(bufferWithoutChecksum)
	wrongSlabKind[HeaderSize+descriptorKindOffset] = SectionKindFixedVector
	_, err = OpenSection(wrongSlabKind, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	badSlabCount := slices.Clone(bufferWithoutChecksum)
	binary.LittleEndian.PutUint32(badSlabCount[HeaderSize+descriptorRecordCountOffset:HeaderSize+descriptorLengthOrStrideOffset], 100)
	_, err = OpenSection(badSlabCount, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrBoundsViolation)

	emptySectionBuffer, _, _ := buildTestMessage(t, SectionIDFirstSchema, false, []sectionInput{
		{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         rootRecord,
			recordCount:  1,
			recordStride: 16,
		},
		{
			sectionID:    3,
			kind:         SectionKindFixedVector,
			data:         nil,
			recordCount:  0,
			recordStride: 4,
		},
	})
	_, err = OpenSection(emptySectionBuffer, SectionIDFirstSchema, &defaults)
	require.NoError(t, err)
	_, err = OpenSection(emptySectionBuffer, SectionIDFirstSchema, new(DefaultVerifyLimits(WithStrictCanonical())))
	require.ErrorIs(t, err, ErrNonCanonical)

	futureSectionBuffer, _, _ := buildTestMessage(t, SectionIDFirstSchema, false, []sectionInput{
		{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         rootRecord,
			recordCount:  1,
			recordStride: 16,
		},
		{
			sectionID:    4,
			kind:         5,
			data:         make([]byte, 8),
			recordCount:  2,
			recordStride: 0,
		},
	})
	_, err = OpenSection(futureSectionBuffer, SectionIDFirstSchema, &defaults)
	require.NoError(t, err)
	_, err = OpenSection(futureSectionBuffer, SectionIDFirstSchema, new(DefaultVerifyLimits(WithStrictCanonical())))
	require.ErrorIs(t, err, ErrInvalidDirectory)

	zeroKindBuffer := slices.Clone(futureSectionBuffer)
	zeroKindBuffer[HeaderSize+SectionDescriptorSize] = 0
	_, err = OpenSection(zeroKindBuffer, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	for _, reservedID := range []uint16{SectionIDStringSlab, SectionIDBlobSlab} {
		reservedIDBuffer, _, _ := buildTestMessage(t, SectionIDFirstSchema, false, []sectionInput{
			{
				sectionID:    reservedID,
				kind:         5,
				data:         make([]byte, 8),
				recordCount:  2,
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
		_, err = OpenSection(reservedIDBuffer, reservedID, &defaults)
		require.ErrorIs(t, err, ErrInvalidDirectory)
	}

	noRootBuffer, _, _ := buildTestMessage(t, 5, false, []sectionInput{
		{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         rootRecord,
			recordCount:  1,
			recordStride: 16,
		},
	})
	_, err = OpenSection(noRootBuffer, SectionIDFirstSchema, &defaults)
	require.ErrorIs(t, err, ErrInvalidDirectory)
}

func TestOpenHeaderAndVerifyChecksum(t *testing.T) {
	t.Parallel()

	rootRecord := make([]byte, 16)
	bufferWithChecksum, expectedHeaderWithChecksum, _ := buildTestMessage(t, SectionIDFirstSchema, true, []sectionInput{
		{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         rootRecord,
			recordCount:  1,
			recordStride: 16,
		},
	})
	bufferWithoutChecksum, expectedHeaderWithoutChecksum, _ := buildTestMessage(t, SectionIDFirstSchema, false, []sectionInput{
		{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         rootRecord,
			recordCount:  1,
			recordStride: 16,
		},
	})

	zeroLimits := VerifyLimits{VerifyChecksum: true}
	headerWithChecksum, err := OpenHeaderAndVerifyChecksum(bufferWithChecksum, &zeroLimits)
	require.NoError(t, err)
	assert.Equal(t, expectedHeaderWithChecksum, headerWithChecksum)
	assert.Zero(t, zeroLimits.MaxBytes, "caller VerifyLimits must not be mutated")

	var intoHeader Header
	require.NoError(t, OpenHeaderAndVerifyChecksumInto(bufferWithChecksum, &zeroLimits, &intoHeader))
	assert.Equal(t, expectedHeaderWithChecksum, intoHeader)
	assert.Zero(t, zeroLimits.MaxBytes, "caller VerifyLimits must not be mutated")

	var intoPlain Header
	require.NoError(t, OpenHeaderInto(bufferWithoutChecksum, &zeroLimits, &intoPlain))
	assert.Equal(t, expectedHeaderWithoutChecksum, intoPlain)
	assert.Zero(t, zeroLimits.MaxBytes, "caller VerifyLimits must not be mutated")

	headerWithDefaultLimits, err := OpenHeaderAndVerifyChecksum(bufferWithChecksum, nil)
	require.NoError(t, err)
	assert.Equal(t, expectedHeaderWithChecksum, headerWithDefaultLimits)

	compatibleLimits := DefaultVerifyLimits()
	headerWithoutChecksum, err := OpenHeaderAndVerifyChecksum(bufferWithoutChecksum, &compatibleLimits)
	require.NoError(t, err)
	assert.Equal(t, expectedHeaderWithoutChecksum, headerWithoutChecksum)

	tampered := slices.Clone(bufferWithChecksum)
	tampered[len(tampered)-1] ^= 0x01
	verifyLimits := DefaultVerifyLimits(WithVerifyChecksum(true))
	rejected, err := OpenHeaderAndVerifyChecksum(tampered, &verifyLimits)
	require.ErrorIs(t, err, ErrChecksumMismatch)
	require.Zero(t, rejected)

	skipChecksum := DefaultVerifyLimits(WithVerifyChecksum(false))
	_, err = OpenHeaderAndVerifyChecksum(tampered, &skipChecksum)
	require.NoError(t, err)

	strictWithRequiredChecksum := DefaultVerifyLimits(WithStrictCanonical(), WithRequireChecksum(true))
	_, err = OpenHeaderAndVerifyChecksum(bufferWithoutChecksum, &strictWithRequiredChecksum)
	require.ErrorIs(t, err, ErrNonCanonical)
}

func TestHeaderHotPathsDoNotAllocate(t *testing.T) {
	buffer, header := buildHotPathFrame(t)
	limits := DefaultVerifyLimits()
	unnormalised := VerifyLimits{VerifyChecksum: true}

	var (
		parsed Header
		err    error
	)
	assertZeroAllocations(t, "OpenHeader", func() {
		_, err = OpenHeader(buffer, &limits)
	})
	require.NoError(t, err)

	assertZeroAllocations(t, "OpenHeaderInto(normalised)", func() {
		err = OpenHeaderInto(buffer, &limits, &parsed)
	})
	require.NoError(t, err)
	require.Equal(t, header, parsed)

	assertZeroAllocations(t, "OpenHeaderInto(nil)", func() {
		err = OpenHeaderInto(buffer, nil, &parsed)
	})
	require.NoError(t, err)

	assertZeroAllocations(t, "OpenHeaderInto(unnormalised)", func() {
		err = OpenHeaderInto(buffer, &unnormalised, &parsed)
	})
	require.NoError(t, err)
	require.Zero(t, unnormalised.MaxBytes)

	assertZeroAllocations(t, "OpenHeaderAndVerifyChecksum", func() {
		_, err = OpenHeaderAndVerifyChecksum(buffer, &limits)
	})
	require.NoError(t, err)

	assertZeroAllocations(t, "OpenHeaderAndVerifyChecksumInto(normalised)", func() {
		err = OpenHeaderAndVerifyChecksumInto(buffer, &limits, &parsed)
	})
	require.NoError(t, err)
	require.Equal(t, header, parsed)

	assertZeroAllocations(t, "OpenHeaderAndVerifyChecksumInto(nil)", func() {
		err = OpenHeaderAndVerifyChecksumInto(buffer, nil, &parsed)
	})
	require.NoError(t, err)

	assertZeroAllocations(t, "OpenHeaderAndVerifyChecksumInto(unnormalised)", func() {
		err = OpenHeaderAndVerifyChecksumInto(buffer, &unnormalised, &parsed)
	})
	require.NoError(t, err)
	require.Zero(t, unnormalised.MaxBytes)

	assertZeroAllocations(t, "OpenSection", func() {
		_, err = OpenSection(buffer, SectionIDFirstSchema, &limits)
	})
	require.NoError(t, err)

	assertZeroAllocations(t, "VerifyChecksum", func() {
		err = VerifyChecksum(buffer, header, &limits)
	})
	require.NoError(t, err)
}

func TestShortHeaderParsingOpeningAndPolicy(t *testing.T) {
	t.Parallel()

	assert.Equal(t, uint64(HeaderSize), HeaderByteSize(0))
	assert.Equal(t, uint64(HeaderSize), HeaderByteSize(FlagHasChecksum))
	assert.Equal(t, uint64(HeaderSize), HeaderByteSize(FlagCompactRoot))
	assert.Equal(t, uint64(ShortHeaderSize), HeaderByteSize(FlagShortHeader))
	assert.Equal(t, uint64(ShortHeaderSize), HeaderByteSize(FlagShortHeader|FlagCompactRoot))

	stringSlab := buildSlabBytes16([][]byte{[]byte("alpha"), []byte("beta")})
	rootRecord := make([]byte, 16)
	binary.LittleEndian.PutUint64(rootRecord[0:8], 99)

	frame, expectedHeader, descriptors := buildTestMessageWithFlags(t, SectionIDFirstSchema, FlagShortHeader, []sectionInput{
		{
			sectionID:   SectionIDStringSlab,
			kind:        SectionKindStringSlab,
			flags:       SectionFlagOffsets16,
			data:        stringSlab,
			recordCount: 2,
		},
		{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         rootRecord,
			recordCount:  1,
			recordStride: 16,
		},
	})

	require.Equal(t, uint32(ShortHeaderSize+2*SectionDescriptorSize), descriptors[0].ByteOffset)
	require.ErrorIs(t, WriteFrameHeader(make([]byte, ShortHeaderSize-1), expectedHeader), ErrTruncated)
	var rawShort [ShortHeaderSize]byte
	WriteFrameHeaderUnchecked(rawShort[:], &expectedHeader)
	parsed, err := ParseHeader(rawShort[:])
	require.NoError(t, err)
	assert.Equal(t, expectedHeader, parsed)
	assert.Zero(t, parsed.PayloadCRC32C)
	assert.Zero(t, parsed.SchemaFingerprint)

	_, err = ParseHeader(frame[:ShortHeaderSize-1])
	require.ErrorIs(t, err, ErrTruncated)
	_, err = OpenHeader(frame[:ShortHeaderSize-1], nil)
	require.ErrorIs(t, err, ErrTruncated)

	opened, err := OpenHeader(frame, nil)
	require.NoError(t, err)
	assert.Equal(t, expectedHeader, opened)
	var into Header
	require.NoError(t, OpenHeaderInto(frame, nil, &into))
	assert.Equal(t, expectedHeader, into)
	require.NoError(t, OpenHeaderAndVerifyChecksumInto(frame, nil, &into))
	assert.Equal(t, expectedHeader, into)
	require.NoError(t, VerifyChecksum(frame, expectedHeader, nil))

	for _, expected := range descriptors {
		section, sectionErr := OpenSection(frame, expected.ID, nil)
		require.NoError(t, sectionErr)
		assert.Equal(t, expected, section.Descriptor)
	}
	directory, err := OpenDirectory(frame, nil)
	require.NoError(t, err)
	assert.Equal(t, expectedHeader, directory.Header())
	rootSection, err := directory.Section(SectionIDFirstSchema)
	require.NoError(t, err)
	assert.Equal(t, rootRecord, rootSection.Data)

	withCRC := slices.Clone(frame)
	binary.LittleEndian.PutUint16(withCRC[headerFlagsOffset:headerTotalLengthOffset], FlagShortHeader|FlagHasChecksum)
	_, err = ParseHeader(withCRC)
	require.ErrorIs(t, err, ErrUnsupportedFlags)
	_, err = OpenHeader(withCRC, nil)
	require.ErrorIs(t, err, ErrUnsupportedFlags)
	require.ErrorIs(t, OpenHeaderInto(withCRC, nil, &into), ErrUnsupportedFlags)
	require.ErrorIs(t, OpenHeaderAndVerifyChecksumInto(withCRC, nil, &into), ErrUnsupportedFlags)
	_, err = OpenSection(withCRC, SectionIDFirstSchema, nil)
	require.ErrorIs(t, err, ErrUnsupportedFlags)
	_, err = OpenDirectory(withCRC, nil)
	require.ErrorIs(t, err, ErrUnsupportedFlags)

	requireFingerprint := DefaultVerifyLimits(WithRequireFingerprint())
	_, err = OpenHeader(frame, &requireFingerprint)
	require.ErrorIs(t, err, ErrSchemaMismatch)
	require.ErrorIs(t, OpenHeaderInto(frame, &requireFingerprint, &into), ErrSchemaMismatch)
	require.ErrorIs(t, OpenHeaderAndVerifyChecksumInto(frame, &requireFingerprint, &into), ErrSchemaMismatch)
	_, err = OpenSection(frame, SectionIDFirstSchema, &requireFingerprint)
	require.ErrorIs(t, err, ErrSchemaMismatch)
	_, err = OpenDirectory(frame, &requireFingerprint)
	require.ErrorIs(t, err, ErrSchemaMismatch)

	strictFull := DefaultVerifyLimits(WithStrictCanonical())
	strictShort := DefaultVerifyLimits(WithStrictShortHeader())
	strictShortCRC := DefaultVerifyLimits(WithStrictShortHeader(), WithRequireChecksum(true))
	_, err = OpenHeader(frame, &strictFull)
	require.ErrorIs(t, err, ErrNonCanonical)
	_, err = OpenHeader(frame, &strictShort)
	require.NoError(t, err)
	_, err = OpenSection(frame, SectionIDFirstSchema, &strictShort)
	require.NoError(t, err)
	_, err = OpenDirectory(frame, &strictShort)
	require.NoError(t, err)
	_, err = OpenHeader(frame, &strictShortCRC)
	require.ErrorIs(t, err, ErrNonCanonical)

	fullFrame, _, _ := buildTestMessage(t, SectionIDFirstSchema, false, []sectionInput{
		{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         rootRecord,
			recordCount:  1,
			recordStride: 16,
		},
	})
	_, err = OpenHeader(fullFrame, &strictShort)
	require.ErrorIs(t, err, ErrNonCanonical)
}

func padToWord(buffer []byte) []byte {
	return append(buffer, make([]byte, Align8(uint64(len(buffer)))-uint64(len(buffer)))...)
}

func buildTestMessage(
	t testing.TB,
	rootID uint16,
	withChecksum bool,
	sections []sectionInput,
) ([]byte, Header, []SectionDescriptor) {
	t.Helper()
	var flags uint16
	if withChecksum {
		flags = FlagHasChecksum
	}
	return buildTestMessageWithFlags(t, rootID, flags, sections)
}

func buildTestMessageWithFlags(
	t testing.TB,
	rootID uint16,
	headerFlags uint16,
	sections []sectionInput,
) ([]byte, Header, []SectionDescriptor) {
	t.Helper()

	headerSize := HeaderByteSize(headerFlags)
	directoryEnd := headerSize + uint64(len(sections))*uint64(SectionDescriptorSize)
	cursor := Align8(directoryEnd)

	descriptors := make([]SectionDescriptor, len(sections))
	for index, section := range sections {
		offset := Align8(cursor)
		descriptors[index] = SectionDescriptor{
			ByteOffset:   uint32(offset),
			ByteLength:   uint32(len(section.data)),
			RecordCount:  section.recordCount,
			RecordStride: section.recordStride,
			ID:           section.sectionID,
			Kind:         section.kind,
			Flags:        section.flags,
		}
		cursor = offset + uint64(len(section.data))
	}
	totalLength := Align8(cursor)

	buffer := make([]byte, headerSize, totalLength)
	for _, descriptor := range descriptors {
		descriptorBytes := make([]byte, SectionDescriptorSize)
		require.NoError(t, writeSectionDescriptor(descriptorBytes, descriptor))
		buffer = append(buffer, descriptorBytes...)
	}
	buffer = padToWord(buffer)
	for index, section := range sections {
		require.Equal(t, uint64(descriptors[index].ByteOffset), uint64(len(buffer)))
		buffer = append(buffer, section.data...)
		buffer = padToWord(buffer)
	}
	require.Equal(t, totalLength, uint64(len(buffer)))

	var fingerprint [fingerprintSize]byte
	if headerFlags&FlagShortHeader == 0 {
		fingerprint = SaltedFingerprint([]byte("canonical-v1"), nil)
	}
	header := Header{
		SchemaCompatibilityID: SaltedCompatibilityID([]byte("lineage-v1"), nil),
		TotalByteLength:       uint32(totalLength),
		PayloadCRC32C:         0,
		FormatVersion:         FormatVersionV1,
		Flags:                 headerFlags,
		SectionCount:          uint16(len(sections)),
		RootSectionID:         rootID,
		SchemaFingerprint:     fingerprint,
	}
	require.NoError(t, WriteFrameHeader(buffer, header))
	if headerFlags&FlagHasChecksum != 0 {
		header.PayloadCRC32C = ComputeCRC32C(buffer)
		require.NoError(t, WriteFrameHeader(buffer, header))
	}
	return buffer, header, descriptors
}

func buildHotPathFrame(t *testing.T) ([]byte, Header) {
	t.Helper()

	buffer, header, _ := buildTestMessage(t, SectionIDFirstSchema, true, []sectionInput{
		{
			sectionID:    SectionIDStringSlab,
			kind:         SectionKindStringSlab,
			data:         buildHotPathStringSlab(),
			recordCount:  3,
			recordStride: 0,
		},
		{
			sectionID:    SectionIDBlobSlab,
			kind:         SectionKindBlobSlab,
			data:         buildSlabBytes([][]byte{{0x01, 0x02, 0x03}, {0xFF, 0xFE}}),
			recordCount:  2,
			recordStride: 0,
		},
		{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         make([]byte, 16),
			recordCount:  1,
			recordStride: 16,
		},
	})
	return buffer, header
}

func assertZeroAllocations(t *testing.T, name string, callback func()) {
	t.Helper()

	allocations := testing.AllocsPerRun(100, callback)
	assert.Equal(t, float64(0), allocations, "%s must allocate 0 B/op", name)
}

func TestOpenHeaderAndVerifyChecksumSharesNormalisedLimits(t *testing.T) {
	t.Parallel()

	buffer, _ := buildHotPathFrame(t)
	shared := DefaultVerifyLimits()
	before := shared

	var group sync.WaitGroup
	for range 4 {
		group.Go(func() {
			for range 100 {
				_, err := OpenHeaderAndVerifyChecksum(buffer, &shared)
				if !assert.NoError(t, err) {
					return
				}
			}
		})
	}
	group.Wait()
	require.Equal(t, before, shared)
}

func BenchmarkOpenHeader(b *testing.B) {
	sections := []sectionInput{
		{
			sectionID:    SectionIDStringSlab,
			kind:         SectionKindStringSlab,
			data:         buildSlabBytes([][]byte{[]byte("alpha"), []byte("beta")}),
			recordCount:  2,
			recordStride: 0,
		},
		{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         make([]byte, 32),
			recordCount:  1,
			recordStride: 32,
		},
		{
			sectionID:    3,
			kind:         SectionKindFixedVector,
			data:         make([]byte, 4096),
			recordCount:  1024,
			recordStride: 4,
		},
	}
	bufferWithoutChecksum, _, _ := buildTestMessage(b, SectionIDFirstSchema, false, sections)
	bufferWithChecksum, _, _ := buildTestMessage(b, SectionIDFirstSchema, true, sections)

	b.Run("Compatible", func(b *testing.B) {
		limits := DefaultVerifyLimits()
		b.ReportAllocs()
		for b.Loop() {
			header, err := OpenHeader(bufferWithoutChecksum, &limits)
			if err != nil {
				b.Fatal(err)
			}
			benchmarkHeader = header
		}
	})

	b.Run("StrictWithCRCFlag", func(b *testing.B) {
		limits := DefaultVerifyLimits(WithStrictCanonical(), WithRequireChecksum(true))
		b.ReportAllocs()
		for b.Loop() {
			header, err := OpenHeader(bufferWithChecksum, &limits)
			if err != nil {
				b.Fatal(err)
			}
			benchmarkHeader = header
		}
	})
}

func BenchmarkOpenSection(b *testing.B) {
	stringSlab, _ := makeSortedStringSlab(256, false)
	sections := make([]sectionInput, 0, 10)
	sections = append(sections,
		sectionInput{
			sectionID:    SectionIDStringSlab,
			kind:         SectionKindStringSlab,
			data:         stringSlab,
			recordCount:  256,
			recordStride: 0,
		},
		sectionInput{
			sectionID:    SectionIDFirstSchema,
			kind:         SectionKindRecordTable,
			data:         make([]byte, 64),
			recordCount:  1,
			recordStride: 64,
		},
	)
	for index := range 8 {
		sections = append(sections, sectionInput{
			sectionID:    uint16(3 + index),
			kind:         SectionKindRecordTable,
			data:         make([]byte, 1024*32),
			recordCount:  1024,
			recordStride: 32,
		})
	}
	bufferWithoutChecksum, _, _ := buildTestMessage(b, SectionIDFirstSchema, false, sections)
	bufferWithChecksum, _, _ := buildTestMessage(b, SectionIDFirstSchema, true, sections)

	b.Run("10Sections_NoCRC", func(b *testing.B) {
		limits := DefaultVerifyLimits()
		b.ReportAllocs()
		for b.Loop() {
			section, err := OpenSection(bufferWithoutChecksum, 10, &limits)
			if err != nil {
				b.Fatal(err)
			}
			benchmarkSection = section
		}
	})

	b.Run("10Sections_WithCRC", func(b *testing.B) {
		limits := DefaultVerifyLimits(WithRequireChecksum(true))
		b.SetBytes(int64(len(bufferWithChecksum)))
		b.ReportAllocs()
		for b.Loop() {
			section, err := OpenSection(bufferWithChecksum, 10, &limits)
			if err != nil {
				b.Fatal(err)
			}
			benchmarkSection = section
		}
	})
}

func buildLargeFrames(b *testing.B) ([]largeFrameCase, []uint16) {
	b.Helper()
	stringSlab, _ := makeSortedStringSlab(256, false)
	sections := []sectionInput{
		{sectionID: SectionIDStringSlab, kind: SectionKindStringSlab, data: stringSlab, recordCount: 256},
		{sectionID: SectionIDFirstSchema, kind: SectionKindRecordTable, data: make([]byte, 64), recordCount: 1, recordStride: 64},
	}
	for index := range 62 {
		sections = append(sections, sectionInput{
			sectionID:    uint16(3 + index),
			kind:         SectionKindRecordTable,
			data:         make([]byte, 2048*32),
			recordCount:  2048,
			recordStride: 32,
		})
	}
	identifiers := make([]uint16, len(sections))
	for index := range sections {
		identifiers[index] = sections[index].sectionID
	}
	plain, _, _ := buildTestMessage(b, SectionIDFirstSchema, false, sections)
	checksummed, _, _ := buildTestMessage(b, SectionIDFirstSchema, true, sections)
	return []largeFrameCase{{"crc=off", plain}, {"crc=on", checksummed}}, identifiers
}

func BenchmarkLargeFrameOpenSection(b *testing.B) {
	frames, identifiers := buildLargeFrames(b)
	limits := DefaultVerifyLimits()
	for _, frame := range frames {
		for _, count := range largeFrameSectionCounts {
			b.Run(fmt.Sprintf("%s/sections=%d", frame.name, count), func(b *testing.B) {
				b.ReportAllocs()
				for b.Loop() {
					for index := range count {
						section, err := OpenSection(frame.buffer, identifiers[index%len(identifiers)], &limits)
						if err != nil {
							b.Fatal(err)
						}
						benchmarkSection = section
					}
				}
			})
		}
	}
}

func BenchmarkVerifyChecksum(b *testing.B) {
	sizes := []struct {
		name string
		size int
	}{
		{name: "1KiB", size: 1 << 10},
		{name: "64KiB", size: 64 << 10},
		{name: "1MiB", size: 1 << 20},
	}

	limits := DefaultVerifyLimits(WithRequireChecksum(true))

	for _, testCase := range sizes {
		payloadLength := max(testCase.size-128, 64)
		payloadLength &^= 7
		payload := make([]byte, payloadLength)
		for index := range payload {
			payload[index] = byte(index*29 + 7)
		}
		buffer, header, _ := buildTestMessage(b, SectionIDFirstSchema, true, []sectionInput{
			{
				sectionID:    SectionIDFirstSchema,
				kind:         SectionKindRecordTable,
				data:         payload,
				recordCount:  uint32(payloadLength / 8),
				recordStride: 8,
			},
		})

		b.Run(testCase.name, func(b *testing.B) {
			b.SetBytes(int64(len(buffer)))
			b.ReportAllocs()
			for b.Loop() {
				if err := VerifyChecksum(buffer, header, &limits); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkAllZero(b *testing.B) {
	sizes := []int{1, 3, 4, 7, 8, 64, 256}
	for _, size := range sizes {
		zeros := make([]byte, size)
		b.Run(fmt.Sprintf("%dB", size), func(b *testing.B) {
			b.SetBytes(int64(size))
			b.ReportAllocs()
			for b.Loop() {
				benchmarkCondition = AllZero(zeros)
			}
		})
	}
}
