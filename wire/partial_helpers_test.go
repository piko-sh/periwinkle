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
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func buildPartialTestFrame(t *testing.T, compatibilityID uint64, fingerprint [16]byte) ([]byte, []SectionSpec) {
	t.Helper()

	var table StringTable
	table.Intern("alpha")
	table.Intern("beta")
	table.Finalise()
	stringLength := table.SlabLength()
	stringFlags := table.SlabFlags()

	blobData := []byte{0xDE, 0xAD, 0xBE, 0xEF}
	blobLength, blobFlags := CompactSlabLength(1, uint64(len(blobData)))

	specs := []SectionSpec{
		{ID: SectionIDStringSlab, Kind: SectionKindStringSlab},
		{ID: SectionIDBlobSlab, Kind: SectionKindBlobSlab},
		{ID: 2, Kind: SectionKindRecordTable, Stride: 16, Strides: []uint32{8, 16}},
		{ID: 3, Kind: SectionKindRecordTable, Stride: 8, Strides: []uint32{8}},
	}
	descriptors := []SectionDescriptor{
		{ID: SectionIDStringSlab, Kind: SectionKindStringSlab, Flags: stringFlags, RecordCount: 2, ByteLength: uint32(stringLength)},
		{ID: SectionIDBlobSlab, Kind: SectionKindBlobSlab, Flags: blobFlags, RecordCount: 1, ByteLength: uint32(blobLength)},
		{ID: 2, Kind: SectionKindRecordTable, RecordCount: 1, RecordStride: 16, ByteLength: 16},
		{ID: 3, Kind: SectionKindRecordTable, RecordCount: 2, RecordStride: 8, ByteLength: 16},
	}
	slots := []uint16{0, 1, 2, 3}
	var offsets [4]uint32
	totalLength, err := LayoutFrame(descriptors, slots, offsets[:], 0)
	require.NoError(t, err)

	frame := make([]byte, totalLength)
	header := Header{
		SchemaCompatibilityID: compatibilityID,
		TotalByteLength:       uint32(totalLength),
		FormatVersion:         FormatVersionV1,
		SectionCount:          uint16(len(descriptors)),
		RootSectionID:         2,
		SchemaFingerprint:     fingerprint,
	}
	require.NoError(t, WriteFrameDirectory(frame, header, descriptors))
	require.NoError(t, table.WriteSlab(frame[offsets[0]:uint64(offsets[0])+stringLength]))

	var blobWriter BlobWriter
	blobWriter.ResetWithFlags(frame[offsets[1]:uint64(offsets[1])+blobLength], 1, blobFlags)
	assert.Equal(t, uint32(1), blobWriter.Append(blobData))
	require.NoError(t, blobWriter.Finish())

	binary.LittleEndian.PutUint32(frame[offsets[2]+0:], 1)
	binary.LittleEndian.PutUint32(frame[offsets[2]+4:], 1)
	binary.LittleEndian.PutUint32(frame[offsets[2]+8:], 2)
	binary.LittleEndian.PutUint32(frame[offsets[2]+12:], 0x42)

	binary.LittleEndian.PutUint64(frame[offsets[3]+0:], 111)
	binary.LittleEndian.PutUint64(frame[offsets[3]+8:], 222)

	return frame, specs
}

func partialTestConfig(t *testing.T) ([]byte, PartialOpenConfig) {
	t.Helper()

	compatibilityID := uint64(0x1122334455667788)
	fingerprint := [16]byte{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16}
	frame, specs := buildPartialTestFrame(t, compatibilityID, fingerprint)

	return frame, PartialOpenConfig{
		Specs:             specs,
		CompatibilityID:   compatibilityID,
		Fingerprint:       fingerprint,
		RootSectionID:     2,
		RootSlot:          2,
		StringSlot:        0,
		BlobSlot:          1,
		RequireSingleRoot: true,
	}
}

func openPartialTestRoot(t *testing.T) ([4]SectionMeta, *PartialSectionCore) {
	t.Helper()

	frame, config := partialTestConfig(t)
	var sections [4]SectionMeta
	require.NoError(t, OpenDirectoryBase(frame, nil, &config, sections[:]))
	core := new(PartialSectionCore)
	require.NoError(t, OpenSectionBase(frame, 2, nil, &config, sections[:], core))

	return sections, core
}

func TestPartialOpenDirectoryAndSectionReportRootMetadata(t *testing.T) {
	t.Parallel()

	frame, config := partialTestConfig(t)

	var sections [4]SectionMeta
	require.NoError(t, OpenDirectoryBase(frame, nil, &config, sections[:]))
	assert.True(t, sections[2].Present)
	assert.Equal(t, uint32(1), sections[2].Count)

	var core PartialSectionCore
	require.NoError(t, OpenSectionBase(frame, 2, nil, &config, sections[:], &core))
	assert.Equal(t, uint16(2), core.SectionID())
	assert.Equal(t, SectionKindRecordTable, core.Kind())
	assert.Equal(t, uint32(1), core.Count())
	assert.Equal(t, uint32(16), core.Stride())
	assert.Len(t, core.Bytes(), 16)
}

func TestPartialRecordAccessorsStayWithinTheSection(t *testing.T) {
	t.Parallel()

	_, core := openPartialTestRoot(t)

	recordBytes, ok := core.RecordBytesAt(0)
	require.True(t, ok)
	assert.Len(t, recordBytes, 16)
	_, ok = core.RecordBytesAt(1)
	assert.False(t, ok)

	raw, offset, stride, ok := PartialRecordRawAt(core, 2, 0, 8)
	require.True(t, ok)
	assert.Len(t, raw, 8)
	assert.Equal(t, uint32(16), stride)

	extension, ok := PartialEpochBytes(core, offset, stride, 8, 16)
	require.True(t, ok)
	assert.Equal(t, uint32(0x42), binary.LittleEndian.Uint32(extension[4:8]))
	_, ok = PartialEpochBytes(core, offset, 8, 8, 16)
	assert.False(t, ok)
}

func TestPartialStringAndBlobAccessorsReadTheSlabs(t *testing.T) {
	t.Parallel()

	_, core := openPartialTestRoot(t)

	stringValue, ok := PartialStringAt(core, 1)
	require.True(t, ok)
	assert.Equal(t, "alpha", stringValue)
	stringBytes, ok := core.StringBytesAt(2)
	require.True(t, ok)
	assert.Equal(t, "beta", string(stringBytes))
	_, ok = PartialStringAt(core, 3)
	assert.False(t, ok)

	blobBytes, ok := PartialBlobBytesAt(core, 1)
	require.True(t, ok)
	assert.Equal(t, []byte{0xDE, 0xAD, 0xBE, 0xEF}, blobBytes)
	coreBlobBytes, ok := core.BlobBytesAt(1)
	require.True(t, ok)
	assert.Equal(t, blobBytes, coreBlobBytes)
}

func TestPartialReferencesAndSlicesAreBoundedByTheTargetSection(t *testing.T) {
	t.Parallel()

	sections, core := openPartialTestRoot(t)

	childRaw, _, childStride, ok := PartialRefRawAt(core, sections[3], 2, 8)
	require.True(t, ok)
	assert.Equal(t, uint32(8), childStride)
	assert.Equal(t, uint64(222), binary.LittleEndian.Uint64(childRaw))
	_, _, _, ok = PartialRefRawAt(core, sections[3], 0, 8)
	assert.False(t, ok)

	sliceRaw := make([]byte, 8)
	binary.LittleEndian.PutUint32(sliceRaw[:4], 0)
	binary.LittleEndian.PutUint32(sliceRaw[4:], 2)
	start, count, ok := PartialSliceRange(sliceRaw, sections[3])
	require.True(t, ok)
	assert.Equal(t, uint32(0), start)
	assert.Equal(t, uint32(2), count)

	binary.LittleEndian.PutUint32(sliceRaw[:4], 1)
	binary.LittleEndian.PutUint32(sliceRaw[4:], 0)
	_, _, ok = PartialSliceRange(sliceRaw, sections[3])
	assert.False(t, ok)

	assert.True(t, PartialReferenceValid(sections[:], 3, true, 2))
	assert.False(t, PartialReferenceValid(sections[:], 3, true, 3))
	assert.False(t, PartialReferenceValid(sections[:], 3, false, 1))
	assert.True(t, PartialSliceValid(sections[:], 3, true, 0, 2))
	assert.False(t, PartialSliceValid(sections[:], 3, true, 1, 2))
	assert.True(t, PartialSliceValid(sections[:], 99, false, 0, 0))
	assert.False(t, PartialSliceValid(sections[:], 99, false, 1, 0))
}

func TestPartialOpenDirectoryRejectsMismatchedConfig(t *testing.T) {
	t.Parallel()

	frame, config := partialTestConfig(t)
	strictLimits := DefaultVerifyLimits(WithStrictCanonical())

	wrongCompatibility := config
	wrongCompatibility.CompatibilityID++

	wrongFingerprint := config
	wrongFingerprint.Fingerprint[0] ^= 0xFF

	unreachableConfig := config
	unreachableConfig.UnreachableSlots = []uint16{3}

	testCases := []struct {
		limits *VerifyLimits
		config *PartialOpenConfig
		want   error
		name   string
	}{
		{name: "compatibility ID", config: &wrongCompatibility, want: ErrSchemaMismatch},
		{name: "fingerprint", limits: &strictLimits, config: &wrongFingerprint, want: ErrSchemaMismatch},
		{name: "unreachable slot", limits: &strictLimits, config: &unreachableConfig, want: ErrNonCanonical},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()

			var sections [4]SectionMeta
			require.ErrorIs(t, OpenDirectoryBase(frame, testCase.limits, testCase.config, sections[:]), testCase.want)
		})
	}
}

func TestPartialOpenSectionDoesNotAllocate(t *testing.T) {
	if raceEnabled {
		t.Skip("race detector instrumentation allocates")
	}

	frame, config := partialTestConfig(t)
	assert.Zero(t, testing.AllocsPerRun(20, func() {
		var sections [4]SectionMeta
		var core PartialSectionCore
		_ = OpenSectionBase(frame, 2, nil, &config, sections[:], &core)
	}))
}
