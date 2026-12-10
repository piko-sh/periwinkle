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
	"math"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestLayoutFramePlacesSectionsContiguously(t *testing.T) {
	descriptors := []SectionDescriptor{
		{ByteLength: 13, RecordCount: 2, ID: SectionIDStringSlab, Kind: SectionKindStringSlab},
		{ByteLength: 16, RecordCount: 2, RecordStride: 8, ID: SectionIDFirstSchema, Kind: SectionKindRecordTable},
	}
	slots := []uint16{0, 2}
	sectionOffsets := make([]uint32, 3)
	total, err := LayoutFrame(descriptors, slots, sectionOffsets, 5)
	require.NoError(t, err)
	directoryEnd := uint32(HeaderSize + 2*SectionDescriptorSize)
	require.Equal(t, directoryEnd, descriptors[0].ByteOffset)
	require.Equal(t, uint32(Align8(uint64(directoryEnd)+13)), descriptors[1].ByteOffset)
	require.Equal(t, []uint32{descriptors[0].ByteOffset, 0, descriptors[1].ByteOffset}, sectionOffsets)
	require.Equal(t, Align8(uint64(descriptors[1].ByteOffset)+16), total)

	output := make([]byte, total)
	header := Header{TotalByteLength: uint32(total), FormatVersion: FormatVersionV1, SectionCount: 2, RootSectionID: SectionIDFirstSchema}
	require.NoError(t, WriteFrameDirectory(output, header, descriptors))
	parsed, err := ParseHeader(output)
	require.NoError(t, err)
	require.Equal(t, header.SectionCount, parsed.SectionCount)
	for index := range descriptors {
		descriptor, parseErr := ParseSectionDescriptor(output[HeaderSize+index*SectionDescriptorSize:])
		require.NoError(t, parseErr)
		require.Equal(t, descriptors[index], descriptor)
	}
	require.Error(t, WriteFrameDirectory(output[:HeaderSize+SectionDescriptorSize], header, descriptors))
	require.Zero(t, testing.AllocsPerRun(10, func() {
		_, _ = LayoutFrame(descriptors, slots, sectionOffsets, 0)
	}))

	shortDescriptors := []SectionDescriptor{
		{ByteLength: 10, RecordCount: 2, ID: SectionIDStringSlab, Kind: SectionKindStringSlab, Flags: SectionFlagOffsets16},
		{ByteLength: 16, RecordCount: 2, RecordStride: 8, ID: SectionIDFirstSchema, Kind: SectionKindRecordTable},
	}
	shortOffsets := make([]uint32, 3)
	shortTotal, err := LayoutFrameWithFlags(FlagShortHeader, shortDescriptors, slots, shortOffsets, 0)
	require.NoError(t, err)
	shortDirectoryEnd := uint32(ShortHeaderSize + 2*SectionDescriptorSize)
	require.Equal(t, shortDirectoryEnd, shortDescriptors[0].ByteOffset)
	require.Equal(t, uint32(Align8(uint64(shortDirectoryEnd)+10)), shortDescriptors[1].ByteOffset)
	require.Equal(t, Align8(uint64(shortDescriptors[1].ByteOffset)+16), shortTotal)

	shortOutput := make([]byte, shortTotal)
	shortHeader := Header{
		TotalByteLength: uint32(shortTotal),
		FormatVersion:   FormatVersionV1,
		Flags:           FlagShortHeader,
		SectionCount:    2,
		RootSectionID:   SectionIDFirstSchema,
	}
	require.NoError(t, WriteFrameDirectory(shortOutput, shortHeader, shortDescriptors))
	parsedShort, err := ParseHeader(shortOutput)
	require.NoError(t, err)
	require.Equal(t, shortHeader, parsedShort)
	for index := range shortDescriptors {
		descriptor, parseErr := ParseSectionDescriptor(shortOutput[ShortHeaderSize+index*SectionDescriptorSize:])
		require.NoError(t, parseErr)
		require.Equal(t, shortDescriptors[index], descriptor)
	}
	require.ErrorIs(t, WriteFrameDirectory(shortOutput[:ShortHeaderSize-1], shortHeader, shortDescriptors), ErrTruncated)
	require.ErrorIs(t, WriteFrameDirectory(shortOutput[:ShortHeaderSize+SectionDescriptorSize], shortHeader, shortDescriptors), ErrTruncated)
}

func TestLayoutFrameRejectsOversizedFrames(t *testing.T) {
	t.Parallel()

	sectionOffsets := make([]uint32, 2)
	_, err := LayoutFrame([]SectionDescriptor{{ByteLength: math.MaxUint32}}, []uint16{0}, sectionOffsets, 0)
	require.ErrorIs(t, err, ErrLimitExceeded)
	_, err = LayoutFrame([]SectionDescriptor{{ByteLength: 8}}, []uint16{0}, sectionOffsets, math.MaxInt-8)
	require.ErrorIs(t, err, ErrLimitExceeded)
	_, err = LayoutFrame([]SectionDescriptor{{ByteLength: 8}}, []uint16{2}, sectionOffsets, 0)
	require.ErrorIs(t, err, ErrInvalidDirectory)
	_, err = LayoutFrame([]SectionDescriptor{{ByteLength: 8}}, nil, sectionOffsets, 0)
	require.ErrorIs(t, err, ErrInvalidDirectory)
}

func TestLayoutFrameRejectsTooManySections(t *testing.T) {
	t.Parallel()

	count := math.MaxUint16 + 1
	_, err := LayoutFrame(make([]SectionDescriptor, count), make([]uint16, count), make([]uint32, 1), 0)
	require.ErrorIs(t, err, ErrLimitExceeded)
}

func TestGrowFrameWithBlob(t *testing.T) {
	prefix := []byte("prefix")
	blob := bytes.Repeat([]byte{0x5b}, 64<<10)
	const slabOffset = 128
	const payloadOffset = slabOffset + 8
	frameSize := payloadOffset + len(blob) + 16
	output, payload := GrowFrameWithBlob(prefix, frameSize, slabOffset, blob)
	start := len(prefix) + payloadOffset
	end := start + len(blob)
	require.Len(t, output, len(prefix)+frameSize)
	require.Greater(t, cap(output), len(output)+64)
	require.Equal(t, prefix, output[:len(prefix)])
	require.Equal(t, blob, payload)
	require.Equal(t, len(payload), cap(payload))
	require.Same(t, &output[start], &payload[0])
	require.Equal(t, make([]byte, payloadOffset), output[len(prefix):start])
	require.Equal(t, make([]byte, cap(output)-end), output[end:cap(output)])
	clear(blob)
	clear(prefix)
	require.Equal(t, byte(0x5b), payload[0])
	require.Equal(t, byte('p'), output[0])

	slab := output[len(prefix)+slabOffset : end]
	var writer BlobWriter
	writer.Reset(slab, 1)
	require.Equal(t, uint32(1), writer.Append(payload))
	require.NoError(t, writer.Finish())
	require.NoError(t, VerifyBlobSlabLimits(slab, 1, nil))

	smallBlob := bytes.Repeat([]byte{0x3c}, minPrefilledBlobSize)
	const smallPayloadOffset = slabOffset + 4
	smallFrameSize := smallPayloadOffset + len(smallBlob) + 16
	smallOutput, smallPayload := GrowFrameWithBlob(nil, smallFrameSize, slabOffset, smallBlob)
	require.NotNil(t, smallOutput)
	require.Equal(t, smallBlob, smallPayload)
	smallEnd := smallPayloadOffset + len(smallBlob)
	require.Same(t, &smallOutput[smallPayloadOffset], &smallPayload[0])
	smallSlab := smallOutput[slabOffset:smallEnd]
	writer.ResetWithFlags(smallSlab, 1, SectionFlagOffsets16)
	require.Equal(t, uint32(1), writer.Append(smallPayload))
	require.NoError(t, writer.Finish())
	require.NoError(t, VerifyBlobSlab(smallSlab, 1, SectionFlagOffsets16, nil))
}

func TestGrowFrameWithBlobFallback(t *testing.T) {
	blob := make([]byte, minPrefilledBlobSize)
	frameSize := len(blob) + 64
	for _, test := range []struct {
		name      string
		prefix    []byte
		blob      []byte
		frameSize int
		offset    uint32
	}{
		{"small blob", nil, blob[:1], frameSize, 0},
		{"short frame", nil, blob, len(blob) - 1, 0},
		{"offset outside frame", nil, blob, frameSize, math.MaxUint32},
		{"large overhead", nil, blob, len(blob) + blobFrameGrowthStep + 1, 0},
		{"preserve growth", make([]byte, 3, frameSize-16), blob, frameSize, 0},
		{"length overflow", []byte{7}, blob, math.MaxInt, 0},
	} {
		t.Run(test.name, func(t *testing.T) {
			require.Zero(t, testing.AllocsPerRun(10, func() {
				output, payload := GrowFrameWithBlob(test.prefix, test.frameSize, test.offset, test.blob)
				require.Nil(t, output)
				require.Nil(t, payload)
			}))
		})
	}
}
