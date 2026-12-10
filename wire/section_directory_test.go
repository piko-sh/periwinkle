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
	"slices"
	"sync"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestOpenDirectoryMatchesOpenSection(t *testing.T) {
	t.Parallel()

	buffer, header := buildManySectionFrame(t, 40, true)
	for _, limits := range []VerifyLimits{
		DefaultVerifyLimits(),
		DefaultVerifyLimits(WithVerifyChecksum(false)),
		DefaultVerifyLimits(WithStrictCanonical(), WithRequireChecksum(true)),
	} {
		directory, err := OpenDirectory(buffer, &limits)
		require.NoError(t, err)
		assert.Equal(t, header, directory.Header())
		for sectionID := range uint16(header.SectionCount + 4) {
			expected, expectedErr := OpenSection(buffer, sectionID, &limits)
			actual, actualErr := directory.Section(sectionID)
			require.Equal(t, expectedErr, actualErr, "section %d", sectionID)
			assert.Equal(t, expected.Descriptor, actual.Descriptor, "section %d", sectionID)
			assert.Equal(t, expected.Data, actual.Data, "section %d", sectionID)
			assert.Equal(t, len(actual.Data), cap(actual.Data), "section %d", sectionID)
		}
		_, err = directory.Section(SectionIDReservedMax)
		require.ErrorIs(t, err, ErrInvalidDirectory)
	}
}

func TestOpenDirectoryRejectsWhatOpenSectionRejects(t *testing.T) {
	t.Parallel()

	buffer, header := buildManySectionFrame(t, 5, false)
	checksummed, _ := buildManySectionFrame(t, 5, true)
	descriptor := func(index int) int { return HeaderSize + index*SectionDescriptorSize }
	mutations := map[string]func([]byte){
		"invalid flags":  func(frame []byte) { frame[descriptor(1)+descriptorFlagsOffset] = 0x02 },
		"table flags":    func(frame []byte) { frame[descriptor(2)+descriptorFlagsOffset] = SectionFlagOffsets16 },
		"descending ids": func(frame []byte) { binary.LittleEndian.PutUint16(frame[descriptor(3)+descriptorIDOffset:], 2) },
		"reserved id": func(frame []byte) {
			binary.LittleEndian.PutUint16(frame[descriptor(5)+descriptorIDOffset:], SectionIDReservedMax)
		},
		"gap between sections": func(frame []byte) { addUint32(frame, descriptor(2)+descriptorByteOffsetOffset, 8) },
		"overlapping sections": func(frame []byte) { addUint32(frame, descriptor(2)+descriptorByteOffsetOffset, ^uint32(7)) },
		"length past frame":    func(frame []byte) { addUint32(frame, descriptor(0)+descriptorLengthOrStrideOffset, 1<<20) },
		"length mismatch":      func(frame []byte) { addUint32(frame, descriptor(3)+descriptorRecordCountOffset, 1) },
		"section padding": func(frame []byte) {
			end := binary.LittleEndian.Uint32(frame[descriptor(0)+descriptorByteOffsetOffset:]) +
				binary.LittleEndian.Uint32(frame[descriptor(0)+descriptorLengthOrStrideOffset:])
			frame[end] = 0xAA
		},
		"zero kind": func(frame []byte) { frame[descriptor(4)+descriptorKindOffset] = 0 },
		"zero stride": func(frame []byte) {
			binary.LittleEndian.PutUint32(frame[descriptor(3)+descriptorLengthOrStrideOffset:], 0)
		},
		"slab with wrong kind": func(frame []byte) {
			frame[descriptor(0)+descriptorKindOffset] = SectionKindRecordTable
			frame[descriptor(0)+descriptorFlagsOffset] = 0
		},
		"slab under offset size": func(frame []byte) { addUint32(frame, descriptor(0)+descriptorRecordCountOffset, 1000) },
		"missing root":           func(frame []byte) { binary.LittleEndian.PutUint16(frame[headerRootSectionOffset:], 900) },
		"empty root":             func(frame []byte) { setRootRecordCount(frame, 0) },
		"section count too high": func(frame []byte) {
			binary.LittleEndian.PutUint16(frame[headerSectionCountOffset:], header.SectionCount+1)
		},
		"truncated directory": func(frame []byte) { binary.LittleEndian.PutUint16(frame[headerSectionCountOffset:], 4000) },
	}
	limitSets := map[string]VerifyLimits{
		"compatible":     DefaultVerifyLimits(),
		"strict":         DefaultVerifyLimits(WithStrictCanonical()),
		"few records":    DefaultVerifyLimits(WithMaxRecordsTotal(3)),
		"narrow strides": DefaultVerifyLimits(WithMaxRecordStride(8)),
		"few strings":    DefaultVerifyLimits(WithMaxStrings(1)),
		"few sections":   DefaultVerifyLimits(WithMaxSections(2)),
	}
	for name, mutate := range mutations {
		frame := slices.Clone(buffer)
		mutate(frame)
		for limitsName, limits := range limitSets {
			_, expected := OpenSection(frame, header.RootSectionID, &limits)
			require.Error(t, expected, "%s with %s", name, limitsName)
			_, actual := OpenDirectory(frame, &limits)
			assert.Equal(t, expected, actual, "%s with %s", name, limitsName)
		}
	}
	for limitsName, limits := range limitSets {
		_, expected := OpenSection(buffer, header.RootSectionID, &limits)
		_, actual := OpenDirectory(buffer, &limits)
		assert.Equal(t, expected, actual, limitsName)
	}

	tampered := slices.Clone(checksummed)
	tampered[len(tampered)-8] ^= 1
	_, err := OpenDirectory(tampered, nil)
	require.ErrorIs(t, err, ErrChecksumMismatch)
	_, err = OpenDirectory(tampered, new(DefaultVerifyLimits(WithVerifyChecksum(false))))
	require.NoError(t, err)
	_, err = OpenDirectory(buffer, new(DefaultVerifyLimits(WithRequireChecksum(true))))
	require.ErrorIs(t, err, ErrNonCanonical)
	_, err = OpenDirectory(buffer[:ShortHeaderSize-1], nil)
	require.ErrorIs(t, err, ErrTruncated)
	_, err = OpenDirectory(buffer[:HeaderSize-8], nil)
	require.ErrorIs(t, err, ErrTruncated)
	_, err = OpenDirectory(buffer[:HeaderSize-1], nil)
	require.ErrorIs(t, err, ErrNonCanonical)
}

func TestOpenDirectoryUnknownKindRule(t *testing.T) {
	t.Parallel()

	rootRecord := make([]byte, 16)
	future, _, _ := buildTestMessage(t, SectionIDFirstSchema, false, []sectionInput{
		{sectionID: SectionIDFirstSchema, kind: SectionKindRecordTable, data: rootRecord, recordCount: 1, recordStride: 16},
		{sectionID: 4, kind: 5, data: make([]byte, 8), recordCount: 2, recordStride: 0},
	})
	directory, err := OpenDirectory(future, nil)
	require.NoError(t, err)
	section, err := directory.Section(4)
	require.NoError(t, err)
	assert.Equal(t, uint8(5), section.Descriptor.Kind)
	_, err = OpenDirectory(future, new(DefaultVerifyLimits(WithStrictCanonical())))
	require.ErrorIs(t, err, ErrInvalidDirectory)

	for _, reservedID := range []uint16{SectionIDStringSlab, SectionIDBlobSlab} {
		reserved, _, _ := buildTestMessage(t, SectionIDFirstSchema, false, []sectionInput{
			{sectionID: reservedID, kind: 5, data: make([]byte, 8), recordCount: 2, recordStride: 0},
			{sectionID: SectionIDFirstSchema, kind: SectionKindRecordTable, data: rootRecord, recordCount: 1, recordStride: 16},
		})
		_, err = OpenDirectory(reserved, nil)
		require.ErrorIs(t, err, ErrInvalidDirectory)
	}
}

func TestZeroDirectoryHasNoSections(t *testing.T) {
	t.Parallel()

	var directory Directory
	assert.Equal(t, Header{}, directory.Header())
	for _, sectionID := range []uint16{0, 1, SectionIDFirstSchema, SectionIDReservedMax} {
		_, err := directory.Section(sectionID)
		require.ErrorIs(t, err, ErrInvalidDirectory)
	}
}

func TestDirectorySectionRejectsInconsistentFields(t *testing.T) {
	t.Parallel()

	buffer, header := buildManySectionFrame(t, 4, false)
	directory, err := OpenDirectory(buffer, nil)
	require.NoError(t, err)

	shortBuffer := directory
	shortBuffer.buffer = buffer[:HeaderSize+SectionDescriptorSize]
	_, err = shortBuffer.Section(header.RootSectionID + 1)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	missingDirectory := directory
	missingDirectory.buffer = buffer[:HeaderSize-1]
	_, err = missingDirectory.Section(header.RootSectionID)
	require.ErrorIs(t, err, ErrInvalidDirectory)

	lastSection := header.RootSectionID + uint16(header.SectionCount) - 3
	shortSections := directory
	shortSections.buffer = buffer[:len(buffer)-8]
	_, err = shortSections.Section(lastSection)
	require.ErrorIs(t, err, ErrInvalidDirectory)
}

func TestDirectoryHotPathsDoNotAllocate(t *testing.T) {
	buffer, _ := buildManySectionFrame(t, 12, true)
	limits := DefaultVerifyLimits()

	var (
		directory Directory
		err       error
	)
	assertZeroAllocations(t, "OpenDirectory", func() {
		directory, err = OpenDirectory(buffer, &limits)
	})
	require.NoError(t, err)
	assertZeroAllocations(t, "Directory.Section", func() {
		_, err = directory.Section(SectionIDFirstSchema + 5)
	})
	require.NoError(t, err)
}

func TestDirectorySharedBetweenGoroutines(t *testing.T) {
	t.Parallel()

	buffer, header := buildManySectionFrame(t, 30, true)
	directory, err := OpenDirectory(buffer, nil)
	require.NoError(t, err)

	var group sync.WaitGroup
	failures := make(chan uint16, header.SectionCount)
	for worker := range uint16(4) {
		group.Go(func() {
			for sectionID := worker; sectionID < header.SectionCount; sectionID += 4 {
				section, sectionErr := directory.Section(sectionID)
				if sectionErr != nil || section.Descriptor.ID != sectionID {
					failures <- sectionID
				}
			}
		})
	}
	group.Wait()
	close(failures)
	assert.Empty(t, slices.Collect(func(yield func(uint16) bool) {
		for sectionID := range failures {
			if !yield(sectionID) {
				return
			}
		}
	}))
}

func BenchmarkLargeFrameDirectory(b *testing.B) {
	frames, identifiers := buildLargeFrames(b)
	limits := DefaultVerifyLimits()
	for _, frame := range frames {
		for _, count := range largeFrameSectionCounts {
			b.Run(fmt.Sprintf("%s/sections=%d", frame.name, count), func(b *testing.B) {
				b.ReportAllocs()
				for b.Loop() {
					directory, err := OpenDirectory(frame.buffer, &limits)
					if err != nil {
						b.Fatal(err)
					}
					for index := range count {
						section, err := directory.Section(identifiers[index%len(identifiers)])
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

func FuzzOpenDirectoryMatchesOpenSection(f *testing.F) {
	f.Add(makeCompactRootFrame(f, 16, true), testCompactRootID, uint16(HeaderSize), byte(1))
	seed, _ := buildManySectionFrame(f, 5, true)
	f.Add(seed, uint16(3), uint16(40), byte(0xFF))
	f.Add(seed, uint16(SectionIDFirstSchema), uint16(len(seed)-1), byte(1))
	f.Add(seed, uint16(4), uint16(HeaderSize+2), byte(9))
	f.Fuzz(func(t *testing.T, frame []byte, sectionID uint16, position uint16, value byte) {
		frame = slices.Clone(frame)
		if int(position) < len(frame) {
			frame[position] ^= value
		}
		for _, limits := range []VerifyLimits{
			DefaultVerifyLimits(),
			DefaultVerifyLimits(WithVerifyChecksum(false)),
			DefaultVerifyLimits(WithStrictCanonical()),
		} {
			directory, openErr := OpenDirectory(frame, &limits)
			expected, expectedErr := OpenSection(frame, sectionID, &limits)
			if openErr != nil {
				require.Error(t, expectedErr)
				continue
			}
			actual, actualErr := directory.Section(sectionID)
			require.Equal(t, expectedErr, actualErr)
			require.Equal(t, expected, actual)
		}
	})
}

func buildManySectionFrame(t testing.TB, schemaSections int, withChecksum bool) ([]byte, Header) {
	t.Helper()

	inputs := []sectionInput{
		{sectionID: SectionIDStringSlab, kind: SectionKindStringSlab, flags: SectionFlagOffsets16, data: buildSlabBytes16([][]byte{[]byte("alpha"), []byte("beta")}), recordCount: 2},
		{sectionID: SectionIDBlobSlab, kind: SectionKindBlobSlab, flags: SectionFlagOffsets16, data: buildSlabBytes16([][]byte{{1, 2, 3}}), recordCount: 1},
		{sectionID: SectionIDFirstSchema, kind: SectionKindRecordTable, data: make([]byte, 16), recordCount: 1, recordStride: 16},
	}
	for index := range schemaSections - 1 {
		count := uint32(index%5 + 1)
		stride := uint32(4)
		kind := uint8(SectionKindFixedVector)
		if index%2 == 0 {
			stride, kind = 8, SectionKindRecordTable
		}
		data := make([]byte, count*stride)
		for position := range data {
			data[position] = byte(index + position)
		}
		inputs = append(inputs, sectionInput{
			sectionID:    SectionIDFirstSchema + 1 + uint16(index),
			kind:         kind,
			data:         data,
			recordCount:  count,
			recordStride: stride,
		})
	}
	buffer, header, _ := buildTestMessage(t, SectionIDFirstSchema, withChecksum, inputs)
	return buffer, header
}

func addUint32(frame []byte, position int, delta uint32) {
	binary.LittleEndian.PutUint32(frame[position:], binary.LittleEndian.Uint32(frame[position:])+delta)
}

func setRootRecordCount(frame []byte, count uint32) {
	root := HeaderSize + 2*SectionDescriptorSize
	binary.LittleEndian.PutUint32(frame[root+descriptorRecordCountOffset:], count)
}
