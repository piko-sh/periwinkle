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

//rocq:generator map[uint16]periwinkle.SectionInfo generateInspectMap inputs=all
//rocq:generator *periwinkle.Schema generateInspectSchema inputs=all
//rocq:generator wire.VerifyLimits generateWireLimits inputs=all
//rocq:generator wire.SectionMeta generateWireSection inputs=all
//rocq:generator []wire.SectionSpec generateSectionSlots inputs=all
package main

import (
	"bytes"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"io"
	"math"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle"
	"piko.sh/periwinkle/wire"
)

const (
	compactInspectSchema = `package sensor_pwk

schema sensor

@root
type Reading record {
	ID        uint64
	Timestamp uint64
	Value     float64
	Sensor    uint32
	Active    bool
}
`
)

func buildValidWireForSchema(t testing.TB, definition *periwinkle.Schema, withChecksum bool) []byte {
	t.Helper()

	var flags uint16
	if withChecksum {
		flags = wire.FlagHasChecksum
	}
	return buildWireForSchemaWithOptions(t, definition, flags, true)
}

func buildWireForSchemaWithOptions(t testing.TB, definition *periwinkle.Schema, flags uint16, offsets16 bool) []byte {
	t.Helper()

	sections := definition.Sections()
	var (
		stringSection periwinkle.SectionInfo
		blobSection   periwinkle.SectionInfo
		rootSection   periwinkle.SectionInfo
		vectorSection periwinkle.SectionInfo
	)
	for _, section := range sections {
		switch section.Kind {
		case wire.SectionKindStringSlab:
			stringSection = section
		case wire.SectionKindBlobSlab:
			blobSection = section
		case wire.SectionKindRecordTable:
			rootSection = section
		case wire.SectionKindFixedVector:
			vectorSection = section
		}
	}
	require.NotZero(t, rootSection.Stride)
	require.NotZero(t, vectorSection.Stride)

	var (
		stringData []byte
		blobData   []byte
		slabFlags  uint8
	)
	if offsets16 {
		slabFlags = wire.SectionFlagOffsets16
		stringData = make([]byte, wire.SlabLength16(1, 5))
		binary.LittleEndian.PutUint16(stringData[0:2], 0)
		binary.LittleEndian.PutUint16(stringData[2:4], 5)
		copy(stringData[4:], "alpha")

		blobData = make([]byte, wire.SlabLength16(1, 4))
		binary.LittleEndian.PutUint16(blobData[0:2], 0)
		binary.LittleEndian.PutUint16(blobData[2:4], 4)
		copy(blobData[4:], []byte{0xDE, 0xAD, 0xBE, 0xEF})
	} else {
		stringData = make([]byte, 8+5)
		binary.LittleEndian.PutUint32(stringData[0:4], 0)
		binary.LittleEndian.PutUint32(stringData[4:8], 5)
		copy(stringData[8:], "alpha")

		blobData = make([]byte, 8+4)
		binary.LittleEndian.PutUint32(blobData[0:4], 0)
		binary.LittleEndian.PutUint32(blobData[4:8], 4)
		copy(blobData[8:], []byte{0xDE, 0xAD, 0xBE, 0xEF})
	}

	rootData := make([]byte, rootSection.Stride)

	vectorData := make([]byte, 2*vectorSection.Stride)
	binary.LittleEndian.PutUint32(vectorData[0:4], 10)
	binary.LittleEndian.PutUint32(vectorData[4:8], 20)

	type sectionPayload struct {
		data          []byte
		schemaSection periwinkle.SectionInfo
		count         uint32
		flags         uint8
	}
	ordered := []sectionPayload{
		{schemaSection: stringSection, data: stringData, count: 1, flags: slabFlags},
		{schemaSection: blobSection, data: blobData, count: 1, flags: slabFlags},
		{schemaSection: rootSection, data: rootData, count: 1, flags: 0},
		{schemaSection: vectorSection, data: vectorData, count: 2, flags: 0},
	}

	headerSize := wire.HeaderByteSize(flags)
	cursor := headerSize + uint64(len(ordered))*uint64(wire.SectionDescriptorSize)
	descriptors := make([]wire.SectionDescriptor, len(ordered))
	for index, payload := range ordered {
		offset := wire.Align8(cursor)
		stride := payload.schemaSection.Stride
		if payload.schemaSection.Kind == wire.SectionKindStringSlab || payload.schemaSection.Kind == wire.SectionKindBlobSlab {
			stride = 0
		}
		descriptors[index] = wire.SectionDescriptor{
			ByteOffset:   uint32(offset),
			ByteLength:   uint32(len(payload.data)),
			RecordCount:  payload.count,
			RecordStride: stride,
			ID:           payload.schemaSection.ID,
			Kind:         payload.schemaSection.Kind,
			Flags:        payload.flags,
		}
		cursor = offset + uint64(len(payload.data))
	}
	totalLength := wire.Align8(cursor)

	buffer := make([]byte, totalLength)
	header := wire.Header{
		SchemaCompatibilityID: definition.CompatibilityID(),
		TotalByteLength:       uint32(totalLength),
		PayloadCRC32C:         0,
		FormatVersion:         wire.FormatVersionV1,
		Flags:                 flags,
		SectionCount:          uint16(len(descriptors)),
		RootSectionID:         definition.RootSectionID(),
		SchemaFingerprint:     definition.Fingerprint(),
	}
	require.NoError(t, wire.WriteFrameDirectory(buffer, header, descriptors))
	for index, descriptor := range descriptors {
		copy(buffer[descriptor.ByteOffset:descriptor.ByteOffset+descriptor.ByteLength], ordered[index].data)
	}
	if flags&wire.FlagHasChecksum != 0 {
		crc := wire.ComputeCRC32C(buffer)
		binary.LittleEndian.PutUint32(buffer[rawHeaderChecksumOffset:rawHeaderReservedOffset], crc)
	}
	return buffer
}

func buildShortCompactInspectFrame(t testing.TB, definition *periwinkle.Schema) []byte {
	t.Helper()

	var stride uint32
	for _, section := range definition.Sections() {
		if section.ID == definition.RootSectionID() {
			stride = section.Stride
			break
		}
	}
	require.NotZero(t, stride)

	frame := make([]byte, wire.ShortHeaderSize+stride)
	header := wire.Header{
		SchemaCompatibilityID: definition.CompatibilityID(),
		TotalByteLength:       uint32(len(frame)),
		PayloadCRC32C:         0,
		FormatVersion:         wire.FormatVersionV1,
		Flags:                 wire.FlagCompactRoot | wire.FlagShortHeader,
		SectionCount:          0,
		RootSectionID:         definition.RootSectionID(),
		SchemaFingerprint:     [fingerprintLength]byte{},
	}
	require.NoError(t, wire.WriteFrameDirectory(frame, header, nil))
	binary.LittleEndian.PutUint64(frame[wire.ShortHeaderSize:], 42)
	return frame
}

func buildCompactInspectFrame(t testing.TB, definition *periwinkle.Schema, withChecksum bool) []byte {
	t.Helper()

	var stride uint32
	for _, section := range definition.Sections() {
		if section.ID == definition.RootSectionID() {
			stride = section.Stride
			break
		}
	}
	require.NotZero(t, stride)

	frame := make([]byte, wire.HeaderSize+stride)
	flags := wire.FlagCompactRoot
	if withChecksum {
		flags |= wire.FlagHasChecksum
	}
	header := wire.Header{
		SchemaCompatibilityID: definition.CompatibilityID(),
		TotalByteLength:       uint32(len(frame)),
		PayloadCRC32C:         0,
		FormatVersion:         wire.FormatVersionV1,
		Flags:                 flags,
		SectionCount:          0,
		RootSectionID:         definition.RootSectionID(),
		SchemaFingerprint:     definition.Fingerprint(),
	}
	require.NoError(t, wire.WriteFrameDirectory(frame, header, nil))
	binary.LittleEndian.PutUint64(frame[wire.HeaderSize:], 42)
	if withChecksum {
		binary.LittleEndian.PutUint32(frame[rawHeaderChecksumOffset:], wire.ComputeCRC32C(frame))
	}
	return frame
}

func TestInspectCompactRoot(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	schemaPath := writeFixture(t, directory, "sensor.pwk", compactInspectSchema)
	nextSchema := strings.Replace(compactInspectSchema, "\tActive    bool\n", "\tActive    bool\n\tFlags     uint64 @since(1)\n", 1)
	nextSchemaPath := writeFixture(t, directory, "sensor_v1.pwk", nextSchema)
	schema, err := periwinkle.Parse([]byte(compactInspectSchema))
	require.NoError(t, err)
	withChecksum := buildCompactInspectFrame(t, schema, true)
	withoutChecksum := buildCompactInspectFrame(t, schema, false)
	require.Len(t, withChecksum, 80)
	sealed := writeFixture(t, directory, "sealed.pwkbin", string(withChecksum))
	plain := writeFixture(t, directory, "plain.pwkbin", string(withoutChecksum))

	for _, testCase := range []struct {
		name   string
		args   []string
		checks []string
	}{
		{"without schema", []string{plain}, []string{"(absent)", "kind=RecordTable"}},
		{"strict and sealed", []string{"--strict", "--schema", schemaPath, sealed}, []string{"(PASS)", "name=Reading"}},
		{"compatible older stride", []string{"--schema", nextSchemaPath, plain}, []string{"name=Reading"}},
	} {
		t.Run(testCase.name, func(t *testing.T) {
			code, output, report := runCLI(append([]string{"inspect"}, testCase.args...), "")
			require.Equal(t, exitSuccess, code, "stderr: %s", report)
			assert.Contains(t, output, "Directory (0 sections):")
			assert.Contains(t, output, "implicit root id="+strconv.Itoa(int(schema.RootSectionID())))
			assert.Contains(t, output, "offset=48 len=32 count=1 stride=32")
			assert.Contains(t, output, "structure: OK")
			for _, want := range testCase.checks {
				assert.Contains(t, output, want)
			}
		})
	}

	code, _, report := runCLI([]string{"inspect", "--strict", "--schema", nextSchemaPath, plain}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, report, "phase=header")
	assert.Contains(t, report, "schemaFingerprint does not match schema")

	limits := wire.DefaultVerifyLimits()
	limits.MaxRecordStride = 16
	diagnostic, err := verifyWireForInspect(t.Context(), withoutChecksum, decodeRawHeader(withoutChecksum), nil, nil, nil, limits)
	require.ErrorIs(t, err, wire.ErrLimitExceeded)
	assert.Equal(t, wire.PhaseDirectory, diagnostic.Phase)
	assert.Contains(t, diagnostic.Message, "stride exceeds")
}

func TestInspectMalformedCompactRoot(t *testing.T) {
	t.Parallel()

	schema, err := periwinkle.Parse([]byte(compactInspectSchema))
	require.NoError(t, err)
	directory := t.TempDir()
	schemaPath := writeFixture(t, directory, "sensor.pwk", compactInspectSchema)
	plain := buildCompactInspectFrame(t, schema, false)
	sealed := buildCompactInspectFrame(t, schema, true)

	withDescriptors := bytes.Clone(plain)
	binary.LittleEndian.PutUint16(withDescriptors[rawHeaderSectionCountOffset:], 1)
	empty := bytes.Clone(plain[:wire.HeaderSize])
	binary.LittleEndian.PutUint32(empty[rawHeaderTotalLengthOffset:], uint32(len(empty)))
	shortRecord := bytes.Clone(plain[:len(plain)-8])
	binary.LittleEndian.PutUint32(shortRecord[rawHeaderTotalLengthOffset:], uint32(len(shortRecord)))
	unaligned := bytes.Clone(plain[:len(plain)-1])
	binary.LittleEndian.PutUint32(unaligned[rawHeaderTotalLengthOffset:], uint32(len(unaligned)))
	badChecksum := bytes.Clone(sealed)
	badChecksum[len(badChecksum)-1] ^= 1

	for _, testCase := range []struct {
		name    string
		frame   []byte
		phase   string
		message string
		args    []string
	}{
		{"explicit descriptor count", withDescriptors, "header", "compact root frame must have zero section descriptors", nil},
		{"missing root bytes", empty, "directory", "invalid compact root", nil},
		{"short schema stride", shortRecord, "directory", "mid-epoch split record stride", []string{"--schema", schemaPath}},
		{"unaligned record", unaligned, "header", "", nil},
		{"invalid CRC32C", badChecksum, "checksum", "", nil},
	} {
		t.Run(testCase.name, func(t *testing.T) {
			framePath := writeFixture(t, t.TempDir(), "corrupt.pwkbin", string(testCase.frame))
			arguments := append([]string{"inspect"}, testCase.args...)
			code, output, report := runCLI(append(arguments, framePath), "")
			require.Equal(t, exitFailure, code, "stdout: %s", output)
			assert.NotContains(t, output, "structure: OK")
			assert.Contains(t, report, "phase="+testCase.phase)
			if testCase.message != "" {
				assert.Contains(t, report, testCase.message)
			}
		})
	}
}

func TestInspectRequiresRecordTableRoot(t *testing.T) {
	t.Parallel()

	definition, err := periwinkle.Parse([]byte(testSchemaV0))
	require.NoError(t, err)
	frame := buildValidWireForSchema(t, definition, false)
	vectorOffset := wire.HeaderSize + 3*wire.SectionDescriptorSize
	vector, err := wire.ParseSectionDescriptor(frame[vectorOffset:])
	require.NoError(t, err)
	require.Equal(t, wire.SectionKindFixedVector, vector.Kind)
	binary.LittleEndian.PutUint16(frame[rawHeaderRootSectionOffset:], vector.ID)
	_, err = wire.OpenSection(frame, vector.ID, new(wire.DefaultVerifyLimits()))
	require.ErrorIs(t, err, wire.ErrInvalidDirectory)
	file := writeFixture(t, t.TempDir(), "invalid.pwkbin", string(frame))
	for _, arguments := range [][]string{{"inspect", file}, {"inspect", "--strict", file}} {
		code, output, report := runCLI(arguments, "")
		assert.Equal(t, exitFailure, code)
		assert.NotContains(t, output, "structure: OK")
		assert.Contains(t, report, "phase=directory")
	}
}

func TestInspectSubcommandValidAndCorrupted(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	schemaPath := writeFixture(t, directory, "widget.pwk", testSchemaV0)
	v1SchemaPath := writeFixture(t, directory, "widget_v1.pwk", testSchemaV1Compatible)
	otherSchemaPath := writeFixture(t, directory, "other.pwk", "package other_pwk\n\nschema other\n\n@root\ntype Other record {\n\tX uint32\n}\n")

	parsed, err := periwinkle.ParseNamed("widget.pwk", []byte(testSchemaV0))
	require.NoError(t, err)

	validWithCRC := buildValidWireForSchema(t, parsed, true)
	validNoCRC := buildValidWireForSchema(t, parsed, false)
	binaryWithChecksum := filepath.Join(directory, "valid_crc.pwkbin")
	binaryWithoutChecksum := filepath.Join(directory, "valid_nocrc.pwkbin")
	require.NoError(t, os.WriteFile(binaryWithChecksum, validWithCRC, 0o600))
	require.NoError(t, os.WriteFile(binaryWithoutChecksum, validNoCRC, 0o600))

	code, stdout, stderr := runCLI([]string{"inspect", binaryWithChecksum}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	assert.Contains(t, stdout, `magic:             "PWK1"`)
	assert.Contains(t, stdout, "(PASS)")
	assert.Contains(t, stdout, "kind=StringSlab")
	assert.Contains(t, stdout, "kind=BlobSlab")
	assert.Contains(t, stdout, "kind=RecordTable")
	assert.Contains(t, stdout, "kind=FixedVector")
	assert.Contains(t, stdout, "structure: OK")

	code, stdout, stderr = runCLI([]string{"inspect", "--schema", schemaPath, "--strict", binaryWithChecksum}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	assert.Contains(t, stdout, "name=Widget")
	assert.Contains(t, stdout, "structure: OK")

	code, stdout, stderr = runCLI([]string{"inspect", "--schema", schemaPath, "--strict", binaryWithoutChecksum}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	assert.Contains(t, stdout, "(absent)")

	code, _, stderr = runCLI([]string{"inspect", "--schema", v1SchemaPath, binaryWithChecksum}, "")
	assert.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	code, _, stderr = runCLI([]string{"inspect", "--schema", v1SchemaPath, "--strict", binaryWithChecksum}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "phase=header")

	code, _, stderr = runCLI([]string{"inspect", "--schema", otherSchemaPath, binaryWithChecksum}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "phase=header")

	corruptCases := []struct {
		mutate         func([]byte) []byte
		name           string
		wantPhase      string
		extraArguments []string
	}{
		{
			name:      "truncated below header",
			mutate:    func(buffer []byte) []byte { return buffer[:20] },
			wantPhase: "phase=header",
		},
		{
			name: "bad magic",
			mutate: func(buffer []byte) []byte {
				buffer[0] = 'X'
				return buffer
			},
			wantPhase: "phase=header",
		},
		{
			name: "bad CRC32C",
			mutate: func(buffer []byte) []byte {
				buffer[rawHeaderChecksumOffset] ^= 0xFF
				return buffer
			},
			wantPhase: "phase=checksum",
		},
		{
			name: "non-zero inter-section padding",
			mutate: func(buffer []byte) []byte {
				descriptor0 := wire.HeaderSize
				offset := binary.LittleEndian.Uint32(buffer[descriptor0+rawDescriptorByteOffsetOffset : descriptor0+rawDescriptorRecordCountOffset])
				byteLength := binary.LittleEndian.Uint32(buffer[descriptor0+rawDescriptorLengthOrStrideOffset : descriptor0+wire.SectionDescriptorSize])
				buffer[offset+byteLength] = 0xAA
				binary.LittleEndian.PutUint32(buffer[rawHeaderChecksumOffset:rawHeaderReservedOffset], wire.ComputeCRC32C(buffer))
				return buffer
			},
			wantPhase: "phase=directory",
		},
		{
			name: "unsupported slab section flag",
			mutate: func(buffer []byte) []byte {
				buffer[wire.HeaderSize+rawDescriptorFlagsOffset] = 0x02
				binary.LittleEndian.PutUint32(buffer[rawHeaderChecksumOffset:rawHeaderReservedOffset], wire.ComputeCRC32C(buffer))
				return buffer
			},
			wantPhase: "phase=directory",
		},
		{
			name: "offsets16 flag on record table",
			mutate: func(buffer []byte) []byte {
				buffer[wire.HeaderSize+2*wire.SectionDescriptorSize+rawDescriptorFlagsOffset] = wire.SectionFlagOffsets16
				binary.LittleEndian.PutUint32(buffer[rawHeaderChecksumOffset:rawHeaderReservedOffset], wire.ComputeCRC32C(buffer))
				return buffer
			},
			wantPhase: "phase=directory",
		},
		{
			name: "non-zero tail padding",
			mutate: func(buffer []byte) []byte {
				extra := make([]byte, len(buffer)+8)
				copy(extra, buffer)
				extra[len(extra)-1] = 0x01
				binary.LittleEndian.PutUint32(extra[rawHeaderTotalLengthOffset:rawHeaderSectionCountOffset], uint32(len(extra)))
				binary.LittleEndian.PutUint32(extra[rawHeaderChecksumOffset:rawHeaderReservedOffset], wire.ComputeCRC32C(extra))
				return extra
			},
			wantPhase: "phase=directory",
		},
		{
			name: "zero section kind",
			mutate: func(buffer []byte) []byte {
				buffer[wire.HeaderSize+3*wire.SectionDescriptorSize] = 0
				binary.LittleEndian.PutUint32(buffer[rawHeaderChecksumOffset:rawHeaderReservedOffset], wire.ComputeCRC32C(buffer))
				return buffer
			},
			wantPhase: "phase=directory",
		},
		{
			name: "schema kind mismatch",
			mutate: func(buffer []byte) []byte {
				buffer[wire.HeaderSize+3*wire.SectionDescriptorSize] = wire.SectionKindRecordTable
				binary.LittleEndian.PutUint32(buffer[rawHeaderChecksumOffset:rawHeaderReservedOffset], wire.ComputeCRC32C(buffer))
				return buffer
			},
			extraArguments: []string{"--schema", schemaPath},
			wantPhase:      "phase=directory",
		},
		{
			name: "invalid UTF-8 in StringSlab",
			mutate: func(buffer []byte) []byte {
				descriptor0 := wire.HeaderSize
				offset := binary.LittleEndian.Uint32(buffer[descriptor0+rawDescriptorByteOffsetOffset : descriptor0+rawDescriptorRecordCountOffset])
				buffer[offset+4] = 0xFF
				binary.LittleEndian.PutUint32(buffer[rawHeaderChecksumOffset:rawHeaderReservedOffset], wire.ComputeCRC32C(buffer))
				return buffer
			},
			wantPhase: "phase=slabs",
		},
		{
			name: "invalid BlobSlab offset",
			mutate: func(buffer []byte) []byte {
				descriptor1 := wire.HeaderSize + wire.SectionDescriptorSize
				offset := binary.LittleEndian.Uint32(buffer[descriptor1+rawDescriptorByteOffsetOffset : descriptor1+rawDescriptorRecordCountOffset])
				binary.LittleEndian.PutUint16(buffer[offset:offset+2], 1)
				binary.LittleEndian.PutUint32(buffer[rawHeaderChecksumOffset:rawHeaderReservedOffset], wire.ComputeCRC32C(buffer))
				return buffer
			},
			wantPhase: "phase=slabs",
		},
	}

	for _, testCase := range corruptCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			cloned := bytes.Clone(validWithCRC)
			mutated := testCase.mutate(cloned)
			badPath := filepath.Join(t.TempDir(), "corrupt.pwkbin")
			require.NoError(t, os.WriteFile(badPath, mutated, 0o600))
			arguments := append([]string{"inspect"}, testCase.extraArguments...)
			arguments = append(arguments, badPath)
			code, _, stderr := runCLI(arguments, "")
			assert.Equal(t, exitFailure, code)
			assert.Contains(t, stderr, testCase.wantPhase)
		})
	}

	unknownKind := bytes.Clone(validWithCRC)
	descriptor3 := wire.HeaderSize + 3*wire.SectionDescriptorSize
	unknownKind[descriptor3+rawDescriptorKindOffset] = 5
	binary.LittleEndian.PutUint32(unknownKind[descriptor3+rawDescriptorLengthOrStrideOffset:descriptor3+wire.SectionDescriptorSize], 8)
	binary.LittleEndian.PutUint32(unknownKind[rawHeaderChecksumOffset:rawHeaderReservedOffset], wire.ComputeCRC32C(unknownKind))
	unknownKindPath := filepath.Join(t.TempDir(), "unknown-kind.pwkbin")
	require.NoError(t, os.WriteFile(unknownKindPath, unknownKind, 0o600))
	code, _, stderr = runCLI([]string{"inspect", unknownKindPath}, "")
	assert.Equal(t, exitSuccess, code, "compatible mode skips an unknown section kind: %s", stderr)

	code, _, stderr = runCLI([]string{"inspect", "--max-bytes", "16", binaryWithChecksum}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "exceeds maximum byte limit")

	code, _, _ = runCLI([]string{"inspect"}, "")
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"inspect", "--max-bytes", "0", binaryWithChecksum}, "")
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"inspect", "--bad-flag"}, "")
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"inspect", filepath.Join(directory, "missing.pwkbin")}, "")
	assert.Equal(t, exitFailure, code)
}

func TestIsSchemaRootSectionAcceptsEveryRoot(t *testing.T) {
	t.Parallel()

	source := "package two_pwk\n\nschema two\n\ntype Item record {\n\tID uint32\n}\n\n@root\ntype Request record {\n\tItems []Item\n}\n\n@root\ntype Reply record {\n\tOK bool\n}\n"
	parsed, err := periwinkle.Parse([]byte(source))
	require.NoError(t, err)
	var rootIDs, otherIDs []uint16
	for _, section := range parsed.Sections() {
		if section.IsRoot {
			rootIDs = append(rootIDs, section.ID)
		} else {
			otherIDs = append(otherIDs, section.ID)
		}
	}
	require.Len(t, rootIDs, 2)
	schemaMap := buildSchemaSectionMap(parsed)
	for _, id := range rootIDs {
		assert.True(t, isSchemaRootSection(schemaMap, id), "root section %d", id)
	}
	for _, id := range otherIDs {
		assert.False(t, isSchemaRootSection(schemaMap, id), "section %d", id)
	}
}

func TestVerifyWireForInspectUnknownSectionKind(t *testing.T) {
	t.Parallel()

	definition, err := periwinkle.Parse([]byte(testSchemaV0))
	require.NoError(t, err)
	frame := buildValidWireForSchema(t, definition, false)
	descriptor := wire.HeaderSize + 3*wire.SectionDescriptorSize
	frame[descriptor+rawDescriptorKindOffset] = 5
	binary.LittleEndian.PutUint32(frame[descriptor+rawDescriptorLengthOrStrideOffset:descriptor+wire.SectionDescriptorSize], 8)
	header := decodeRawHeader(frame)

	compatible := wire.DefaultVerifyLimits()
	_, err = verifyWireForInspect(t.Context(), frame, header, nil, nil, nil, compatible)
	require.NoError(t, err)

	strict := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	diagnostic, err := verifyWireForInspect(t.Context(), frame, header, nil, nil, nil, strict)
	require.ErrorIs(t, err, wire.ErrInvalidDirectory)
	assert.Equal(t, wire.PhaseDirectory, diagnostic.Phase)

	frame[descriptor+rawDescriptorKindOffset] = 0
	_, err = verifyWireForInspect(t.Context(), frame, header, nil, nil, nil, compatible)
	require.ErrorIs(t, err, wire.ErrInvalidDirectory)
}

func TestInspectSchemaByteLimit(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	schemaPath := writeFixture(t, directory, "widget.pwk", testSchemaV0)
	parsed, err := periwinkle.ParseNamed("widget.pwk", []byte(testSchemaV0))
	require.NoError(t, err)
	binaryPath := filepath.Join(directory, "valid.pwkbin")
	require.NoError(t, os.WriteFile(binaryPath, buildValidWireForSchema(t, parsed, true), 0o600))
	size := strconv.Itoa(len(testSchemaV0))
	below := strconv.Itoa(len(testSchemaV0) - 1)

	for _, limit := range []string{size, strconv.Itoa(len(testSchemaV0) + 1)} {
		code, stdout, stderr := runCLI([]string{"inspect", "--max-schema-bytes", limit, "--schema", schemaPath, binaryPath}, "")
		require.Equal(t, exitSuccess, code, "limit %s: %s", limit, stderr)
		assert.Contains(t, stdout, "structure: OK")
	}

	code, _, stderr := runCLI([]string{"inspect", "--max-schema-bytes", below, "--schema", schemaPath, binaryPath}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, errInputTooLarge.Error())
	assert.Contains(t, stderr, "periwinkle inspect:")

	for _, invalid := range []string{"0", "-1", strconv.FormatInt(math.MaxInt64, 10)} {
		code, _, stderr = runCLI([]string{"inspect", "--max-schema-bytes", invalid, "--schema", schemaPath, binaryPath}, "")
		assert.Equal(t, exitUsage, code, invalid)
		assert.Contains(t, stderr, "--max-schema-bytes", invalid)
	}
}

func TestInspectShortHeader(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	widgetSchemaPath := writeFixture(t, directory, "widget.pwk", testSchemaV0)
	widgetSchema, err := periwinkle.ParseNamed("widget.pwk", []byte(testSchemaV0))
	require.NoError(t, err)

	shortDirFrame := buildWireForSchemaWithOptions(t, widgetSchema, wire.FlagShortHeader, true)
	shortDirPath := writeFixture(t, directory, "short_dir.pwkbin", string(shortDirFrame))

	sensorSchemaPath := writeFixture(t, directory, "sensor.pwk", compactInspectSchema)
	sensorSchema, err := periwinkle.Parse([]byte(compactInspectSchema))
	require.NoError(t, err)

	shortCompactFrame := buildShortCompactInspectFrame(t, sensorSchema)
	require.Len(t, shortCompactFrame, wire.ShortHeaderSize+32)
	shortCompactPath := writeFixture(t, directory, "short_compact.pwkbin", string(shortCompactFrame))

	for _, testCase := range []struct {
		name   string
		args   []string
		checks []string
	}{
		{
			name:   "short directory without schema",
			args:   []string{shortDirPath},
			checks: []string{"Header (24 bytes, short):", "flags:             0x0004", "flags=0x01(offsets16)", "structure: OK"},
		},
		{
			name:   "short directory strict with schema",
			args:   []string{"--strict", "--schema", widgetSchemaPath, shortDirPath},
			checks: []string{"Header (24 bytes, short):", "name=Widget", "structure: OK"},
		},
		{
			name:   "short compact root without schema",
			args:   []string{shortCompactPath},
			checks: []string{"Header (24 bytes, short):", "Directory (0 sections):", "offset=24 len=32 count=1 stride=32", "structure: OK"},
		},
		{
			name:   "short compact root strict with schema",
			args:   []string{"--strict", "--schema", sensorSchemaPath, shortCompactPath},
			checks: []string{"Header (24 bytes, short):", "name=Reading", "offset=24 len=32 count=1 stride=32", "structure: OK"},
		},
	} {
		t.Run(testCase.name, func(t *testing.T) {
			code, output, report := runCLI(append([]string{"inspect"}, testCase.args...), "")
			require.Equal(t, exitSuccess, code, "stderr: %s", report)
			for _, want := range testCase.checks {
				assert.Contains(t, output, want)
			}
			assert.NotContains(t, output, "schemaFingerprint:")
			assert.NotContains(t, output, "payloadCRC32C:")
		})
	}

	shortWithChecksum := bytes.Clone(shortDirFrame)
	binary.LittleEndian.PutUint16(shortWithChecksum[rawHeaderFlagsOffset:], wire.FlagShortHeader|wire.FlagHasChecksum)
	shortBadCompat := bytes.Clone(shortDirFrame)
	binary.LittleEndian.PutUint64(shortBadCompat[rawHeaderCompatibilityIDOffset:], widgetSchema.CompatibilityID()^1)
	shortCompactWithSections := bytes.Clone(shortCompactFrame)
	binary.LittleEndian.PutUint16(shortCompactWithSections[rawHeaderSectionCountOffset:], 1)
	truncatedFull := bytes.Clone(buildValidWireForSchema(t, widgetSchema, false)[:32])

	for _, testCase := range []struct {
		name    string
		message string
		frame   []byte
		args    []string
	}{
		{"short header with checksum flag", "short header cannot carry a checksum", shortWithChecksum, nil},
		{"short header mismatched compatibility ID", "schemaCompatibilityID does not match schema", shortBadCompat, []string{"--strict", "--schema", widgetSchemaPath}},
		{"short compact root with sections", "compact root frame must have zero section descriptors", shortCompactWithSections, nil},
		{"truncated 32-byte full header", "shorter than 48-byte header", truncatedFull, nil},
	} {
		t.Run(testCase.name, func(t *testing.T) {
			badPath := writeFixture(t, t.TempDir(), "bad.pwkbin", string(testCase.frame))
			args := append([]string{"inspect"}, testCase.args...)
			code, output, report := runCLI(append(args, badPath), "")
			assert.Equal(t, exitFailure, code)
			assert.NotContains(t, output, "structure: OK")
			assert.Contains(t, report, "phase=header")
			assert.Contains(t, report, testCase.message)
		})
	}
}

func TestInspectSlabOffsets16And32(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	schemaPath := writeFixture(t, directory, "widget.pwk", testSchemaV0)
	parsed, err := periwinkle.ParseNamed("widget.pwk", []byte(testSchemaV0))
	require.NoError(t, err)

	frame16 := buildWireForSchemaWithOptions(t, parsed, wire.FlagHasChecksum, true)
	frame32 := buildWireForSchemaWithOptions(t, parsed, wire.FlagHasChecksum, false)
	path16 := writeFixture(t, directory, "slab16.pwkbin", string(frame16))
	path32 := writeFixture(t, directory, "slab32.pwkbin", string(frame32))

	code, stdout, stderr := runCLI([]string{"inspect", "--strict", "--schema", schemaPath, path16}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	assert.Contains(t, stdout, "flags=0x01(offsets16)")
	assert.Contains(t, stdout, "structure: OK")

	code, stdout, stderr = runCLI([]string{"inspect", "--schema", schemaPath, path32}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	assert.Contains(t, stdout, "flags=0x00")
	assert.Contains(t, stdout, "structure: OK")

	code, stdout, stderr = runCLI([]string{"inspect", "--strict", "--schema", schemaPath, path32}, "")
	assert.Equal(t, exitFailure, code)
	assert.NotContains(t, stdout, "structure: OK")
	assert.Contains(t, stderr, "phase=directory")
	assert.Contains(t, stderr, "non-canonical slab offset width")

	shortTable := bytes.Clone(frame16)
	binary.LittleEndian.PutUint32(shortTable[wire.HeaderSize+rawDescriptorRecordCountOffset:], 10)
	binary.LittleEndian.PutUint32(shortTable[rawHeaderChecksumOffset:rawHeaderReservedOffset], wire.ComputeCRC32C(shortTable))
	shortTablePath := writeFixture(t, directory, "short_table16.pwkbin", string(shortTable))
	code, _, stderr = runCLI([]string{"inspect", shortTablePath}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "phase=directory")
	assert.Contains(t, stderr, "string slab shorter than offset table")
}

func TestInspect16ByteDescriptorOverflow(t *testing.T) {
	t.Parallel()

	parsed, err := periwinkle.ParseNamed("widget.pwk", []byte(testSchemaV0))
	require.NoError(t, err)
	frame := buildValidWireForSchema(t, parsed, false)

	tableDescriptor := wire.HeaderSize + 2*wire.SectionDescriptorSize
	binary.LittleEndian.PutUint32(frame[tableDescriptor+rawDescriptorRecordCountOffset:], 0x4000_0000)
	binary.LittleEndian.PutUint32(frame[tableDescriptor+rawDescriptorLengthOrStrideOffset:], 8)

	limits := wire.DefaultVerifyLimits()
	diagnostic, verifyErr := verifyWireForInspect(t.Context(), frame, decodeRawHeader(frame), nil, nil, nil, limits)
	require.ErrorIs(t, verifyErr, wire.ErrBoundsViolation)
	assert.Equal(t, wire.PhaseDirectory, diagnostic.Phase)
}

func wireStructureVerdict(buffer []byte, limits wire.VerifyLimits) error {
	header, err := wire.OpenHeader(buffer, &limits)
	if err != nil {
		return err
	}
	if err := wire.VerifyChecksum(buffer, header, &limits); err != nil {
		return err
	}
	if _, err := wire.OpenSection(buffer, header.RootSectionID, &limits); err != nil {
		return err
	}
	for _, slab := range []struct {
		verify func([]byte, uint32, uint8, *wire.VerifyLimits) error
		id     uint16
	}{
		{verify: wire.VerifyStringSlab, id: wire.SectionIDStringSlab},
		{verify: wire.VerifyBlobSlab, id: wire.SectionIDBlobSlab},
	} {
		section, err := wire.OpenSection(buffer, slab.id, &limits)
		if errors.Is(err, wire.ErrInvalidDirectory) {
			continue
		}
		if err != nil {
			return err
		}
		if err := slab.verify(section.Data, section.Descriptor.RecordCount, section.Descriptor.Flags, &limits); err != nil {
			return err
		}
	}
	return nil
}

func FuzzVerifyWireForInspectMatchesWire(f *testing.F) {
	definition, err := periwinkle.Parse([]byte(testSchemaV0))
	require.NoError(f, err)
	compact, err := periwinkle.Parse([]byte(compactInspectSchema))
	require.NoError(f, err)
	for _, frame := range [][]byte{
		buildValidWireForSchema(f, definition, false),
		buildValidWireForSchema(f, definition, true),
		buildWireForSchemaWithOptions(f, definition, wire.FlagHasChecksum, false),
		buildCompactInspectFrame(f, compact, false),
		buildCompactInspectFrame(f, compact, true),
		buildShortCompactInspectFrame(f, compact),
	} {
		f.Add(frame, false)
		f.Add(frame, true)
	}
	f.Fuzz(func(t *testing.T, frame []byte, strict bool) {
		if _, ok := checkInspectHeaderLength(frame); !ok {
			return
		}
		header := decodeRawHeader(frame)
		limits := buildInspectLimits(inspectFlags{strict: strict}, header)
		_, got := verifyWireForInspect(t.Context(), frame, header, nil, nil, nil, limits)
		want := wireStructureVerdict(frame, limits)
		require.Equal(t, want == nil, got == nil, "inspect: %v, wire: %v", got, want)
	})
}

func TestInspectJSONFlag(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	schemaPath := filepath.Join(directory, "sample.pwk")
	require.NoError(t, os.WriteFile(schemaPath, []byte(testSchemaV0), 0o600))

	definition, err := periwinkle.Parse([]byte(testSchemaV0))
	require.NoError(t, err)
	frame := buildValidWireForSchema(t, definition, true)
	framePath := filepath.Join(directory, "sample.pwkbin")
	require.NoError(t, os.WriteFile(framePath, frame, 0o600))

	var stdout, stderr bytes.Buffer
	code := run([]string{"inspect", "--root", directory, "--schema", "sample.pwk", "--json", "sample.pwkbin"}, strings.NewReader(""), &stdout, &stderr)
	require.Equal(t, 0, code, "stderr: %s", stderr.String())
	assert.Contains(t, stdout.String(), `"revision":"V1"`)
	assert.Contains(t, stdout.String(), `"payload":{`)

	stdout.Reset()
	stderr.Reset()
	code = run([]string{"inspect", "--root", directory, "--json", "sample.pwkbin"}, strings.NewReader(""), &stdout, &stderr)
	assert.NotEqual(t, 0, code)
	assert.Contains(t, stderr.String(), "--json requires --schema")

	stdout.Reset()
	stderr.Reset()
	code = run([]string{"inspect", "--root", directory, "--schema", "sample.pwk", "--json", "--max-json-bytes", "8", "sample.pwkbin"}, strings.NewReader(""), &stdout, &stderr)
	assert.NotEqual(t, 0, code)
}

func TestInspectJSONFlagReportsStructureDiagnostic(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	require.NoError(t, os.WriteFile(filepath.Join(directory, "sample.pwk"), []byte(testSchemaV0), 0o600))
	definition, err := periwinkle.Parse([]byte(testSchemaV0))
	require.NoError(t, err)
	frame := buildValidWireForSchema(t, definition, false)
	alpha := bytes.Index(frame, []byte("alpha"))
	require.Positive(t, alpha)
	binary.LittleEndian.PutUint16(frame[alpha-2:], 500)
	require.NoError(t, os.WriteFile(filepath.Join(directory, "broken.pwkbin"), frame, 0o600))

	var stdout, stderr bytes.Buffer
	code := run([]string{"inspect", "--root", directory, "--schema", "sample.pwk", "--json", "broken.pwkbin"}, strings.NewReader(""), &stdout, &stderr)
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr.String(), "verify failed: phase=")
	assert.Empty(t, stdout.String())
}

func TestInspectSaltFlag(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	require.NoError(t, os.WriteFile(filepath.Join(directory, "sample.pwk"), []byte(testSchemaV0), 0o600))
	definition, err := periwinkle.Parse([]byte(testSchemaV0))
	require.NoError(t, err)
	salt := []byte("tenant-a")
	identity, err := definition.Identity(salt)
	require.NoError(t, err)
	salted := buildValidWireForSchema(t, definition, false)
	binary.LittleEndian.PutUint64(salted[16:24], identity.CompatibilityID)
	copy(salted[32:48], identity.Fingerprint[:])
	require.NoError(t, os.WriteFile(filepath.Join(directory, "salted.pwkbin"), salted, 0o600))
	require.NoError(t, os.WriteFile(filepath.Join(directory, "plain.pwkbin"), buildValidWireForSchema(t, definition, false), 0o600))

	saltHex := hex.EncodeToString(salt)
	testCases := []struct {
		name       string
		wantOutput string
		wantError  string
		arguments  []string
		wantCode   int
	}{
		{name: "correct salt as JSON", arguments: []string{"--json", "--salt", saltHex, "salted.pwkbin"}, wantCode: exitSuccess, wantOutput: `"payload":{`},
		{name: "correct salt in strict mode", arguments: []string{"--json", "--strict", "--salt", saltHex, "salted.pwkbin"}, wantCode: exitSuccess, wantOutput: `"payload":{`},
		{name: "correct salt as text", arguments: []string{"--salt", saltHex, "salted.pwkbin"}, wantCode: exitSuccess, wantOutput: "structure: OK"},
		{name: "wrong salt", arguments: []string{"--json", "--salt", hex.EncodeToString([]byte("tenant-b")), "salted.pwkbin"}, wantCode: exitFailure, wantError: "schema mismatch"},
		{name: "missing salt", arguments: []string{"--json", "salted.pwkbin"}, wantCode: exitFailure, wantError: "schema mismatch"},
		{name: "salt on an unsalted frame", arguments: []string{"--json", "--salt", saltHex, "plain.pwkbin"}, wantCode: exitFailure, wantError: "schema mismatch"},
		{name: "invalid hexadecimal", arguments: []string{"--json", "--salt", "zz", "salted.pwkbin"}, wantCode: exitUsage, wantError: "hexadecimal"},
		{
			name:      "oversized salt",
			arguments: []string{"--json", "--salt", strings.Repeat("ab", periwinkle.MaxInspectSaltBytes+1), "salted.pwkbin"},
			wantCode:  exitUsage,
			wantError: "exceeds maximum length",
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			arguments := append([]string{"inspect", "--root", directory, "--schema", "sample.pwk"}, testCase.arguments...)
			code, stdout, stderr := runCLI(arguments, "")
			require.Equal(t, testCase.wantCode, code, "stderr: %s", stderr)
			assert.Contains(t, stdout, testCase.wantOutput)
			assert.Contains(t, strings.ToLower(stderr), testCase.wantError)
		})
	}

	code, _, stderr := runCLI([]string{"inspect", "--root", directory, "--salt", saltHex, "salted.pwkbin"}, "")
	assert.Equal(t, exitUsage, code)
	assert.Contains(t, stderr, "--salt requires --schema")
}

func generateInspectSchema(enabled bool) *periwinkle.Schema {
	if !enabled {
		return nil
	}
	schema, err := periwinkle.Parse([]byte(testSchemaV0))
	if err != nil {
		return nil
	}
	return schema
}

func generateInspectMap(id uint16, set, root bool) map[uint16]periwinkle.SectionInfo {
	if !set {
		return nil
	}
	return map[uint16]periwinkle.SectionInfo{id: {ID: id, IsRoot: root, IsRecursiveRoot: root}}
}

func generateWireLimits(maxBytes uint64) wire.VerifyLimits {
	return wire.DefaultVerifyLimits(wire.WithMaxBytes(maxBytes))
}

func generateWireSection(start, size uint8, empty bool) wire.SectionMeta {
	if empty {
		return wire.SectionMeta{}
	}
	return wire.SectionMeta{Offset: uint32(start % 8), ByteLength: uint32(size % 8), Present: true}
}

//rocq:generator rawHeader generateRawHeader inputs=all
func generateRawHeader(flags, id uint16, count uint8) rawHeader {
	return rawHeader{flags: flags, rootSectionID: id, sectionCount: uint16(count % 4)}
}

//rocq:generator inspectFlags generateInspectionFlags inputs=all
func generateInspectionFlags(strict bool, limit int64) inspectFlags {
	return inspectFlags{strict: strict, maxBytes: limit}
}

//rocq:ensures result claim=P-CLI-INSPECT
func probeInspectionLimits(flags uint16, strict bool, limit int64) bool {
	maximum := wire.DefaultMaxBytes
	if limit > 0 {
		maximum = uint64(limit)
	}
	options := []wire.VerifyOption{wire.WithMaxBytes(maximum), wire.WithVerifyChecksum(true)}
	if strict {
		options = append(options, wire.WithStrictCanonical())
		if flags&wire.FlagCompactRoot != 0 {
			options = append(options, wire.WithStrictCompactRoot())
		}
		if flags&wire.FlagShortHeader != 0 {
			options = append(options, wire.WithStrictShortHeader())
		}
		options = append(options, wire.WithRequireChecksum(flags&wire.FlagHasChecksum != 0))
	}
	expected := wire.DefaultVerifyLimits(options...)
	return buildInspectLimits(generateInspectionFlags(strict, limit), rawHeader{flags: flags}) == expected
}

func inspectionTableFrame(count int, step int) ([]byte, rawHeader) {
	frame := make([]byte, wire.HeaderSize+count*wire.SectionDescriptorSize)
	for index := range count {
		entry := frame[wire.HeaderSize+index*wire.SectionDescriptorSize:]
		if step > 0 && index%step == 0 {
			entry[rawDescriptorKindOffset] = wire.SectionKindRecordTable
			if index%3 == 1 {
				entry[rawDescriptorKindOffset] = wire.SectionKindFixedVector
			}
		}
		binary.LittleEndian.PutUint16(entry[rawDescriptorIDOffset:], uint16(index)+wire.SectionIDFirstSchema)
		binary.LittleEndian.PutUint32(entry[rawDescriptorLengthOrStrideOffset:], uint32(index+1)*8)
	}
	return frame, rawHeader{sectionCount: uint16(count)}
}

//rocq:ensures result claim=P-CLI-INSPECT
func probeInspectionTables(length uint8, mode uint8) bool {
	count, step := int(length), int(mode%4)
	frame, header := inspectionTableFrame(count, step)
	specs := inspectSectionSpecs(frame, header, nil)
	if len(specs) < 2 || specs[0].ID != wire.SectionIDStringSlab || specs[1].ID != wire.SectionIDBlobSlab {
		return false
	}
	if step == 0 {
		return len(specs) == 2
	}
	if len(specs)-2 != (count+step-1)/step {
		return false
	}
	for i, spec := range specs[2:] {
		index := i * step
		expected := uint32(index+1) * 8
		if spec.ID != uint16(index)+wire.SectionIDFirstSchema || spec.Stride != expected || len(spec.Strides) != 1 || cap(spec.Strides) != 1 || spec.Strides[0] != expected {
			return false
		}
		spec.Strides[0] = 0
	}
	return true
}

func TestCLIInspectionControls(t *testing.T) {
	t.Parallel()
	for flags := range uint16(16) {
		for _, strict := range []bool{false, true} {
			for _, limit := range []int64{math.MinInt64, -1, 0, 1, 4096, math.MaxInt64} {
				require.True(t, probeInspectionLimits(flags, strict, limit), "flags=%d strict=%t max=%d", flags, strict, limit)
			}
		}
	}
	for count := range 256 {
		for mode := range uint8(4) {
			require.True(t, probeInspectionTables(uint8(count), mode), "count=%d mode=%d", count, mode)
		}
	}
}

func TestCLIInspectionAllocations(t *testing.T) {
	var slots []wire.SectionSpec
	for _, count := range []int{0, 1, 2, 8, 64, 256} {
		for _, step := range []int{0, 1, 2} {
			frame, header := inspectionTableFrame(count, step)
			got := testing.AllocsPerRun(30, func() { slots = inspectSectionSpecs(frame, header, nil) })
			require.LessOrEqual(t, got, float64(3), "allocations for count=%d step=%d", count, step)
			if len(slots) == 2 {
				require.LessOrEqual(t, got, float64(1), "allocations without tables for count=%d step=%d", count, step)
				require.Equal(t, 2, cap(slots), "capacity without tables for count=%d step=%d", count, step)
			}
		}
	}
	var limits wire.VerifyLimits
	for _, strict := range []bool{false, true} {
		got := testing.AllocsPerRun(30, func() {
			limits = buildInspectLimits(generateInspectionFlags(strict, 4096), rawHeader{flags: wire.FlagCompactRoot | wire.FlagShortHeader})
		})
		require.Zero(t, got, "allocations for strict=%t", strict)
		require.Equal(t, uint64(4096), limits.MaxBytes, "strict=%t", strict)
	}
}

func TestCLIInspectionSchemaSlots(t *testing.T) {
	t.Parallel()
	schema := generateInspectSchema(true)
	require.NotNil(t, schema, "schema fixture")
	index := buildSchemaSectionMap(schema)
	specs := inspectSectionSpecs(nil, rawHeader{}, index)
	require.Len(t, specs, len(index))
	for i, spec := range specs {
		original, ok := index[spec.ID]
		require.True(t, ok, "slot %d has unknown section %d", i, spec.ID)
		if i > 0 {
			require.Less(t, specs[i-1].ID, spec.ID, "slot %d is out of order", i)
		}
		require.Equal(t, original.Kind, spec.Kind, "slot %d", i)
		require.Equal(t, original.Stride, spec.Stride, "slot %d", i)
		require.True(t, slices.Equal(spec.Strides, original.EpochStrides), "slot %d strides=%v original=%v", i, spec.Strides, original.EpochStrides)
	}
}

//rocq:ensures result claim=P-CLI-INSPECT
func probeInspectionTruncation(count, drop uint8, short, spare bool) bool {
	frame, header := inspectionTableFrame(int(count), 1)
	header.rootSectionID = wire.SectionIDFirstSchema
	if count != 0 {
		binary.LittleEndian.PutUint32(frame[wire.HeaderSize+rawDescriptorRecordCountOffset:], 7)
	}
	if short {
		frame = frame[wire.HeaderSize-wire.ShortHeaderSize:]
		header.flags |= wire.FlagShortHeader
	}
	frame = frame[:max(0, len(frame)-int(drop))]
	if !spare {
		frame = slices.Clip(frame)
	}
	slots := inspectSectionSpecs(frame, header, nil)
	records := inspectRootCount(frame, header)
	report, err := verifyInspectRoot(frame, header, false, nil)
	if drop != 0 || count == 0 {
		return len(slots) == 2 && records == 0 && errors.Is(err, wire.ErrInvalidDirectory) && report.SectionID == header.rootSectionID
	}
	return len(slots) == 2+int(count) && records == 7 && err == nil
}

func TestCLIInspectionTruncation(t *testing.T) {
	t.Parallel()
	for _, count := range []uint8{0, 1, 2, 3, 16, 255} {
		for _, drop := range []uint8{0, 1, 7, 15, 16, 17, 23, 24, 48, 128, 255} {
			for _, short := range []bool{false, true} {
				for _, spare := range []bool{true, false} {
					assert.True(t, probeInspectionTruncation(count, drop, short, spare), "count=%d drop=%d short=%t spare=%t", count, drop, short, spare)
				}
			}
		}
	}
}

func generateSectionSlots(length uint8, spare bool) []wire.SectionSpec {
	n := int(length % 8)
	if spare {
		return make([]wire.SectionSpec, n, n+3)
	}
	return make([]wire.SectionSpec, n)
}

func TestCLIInspectionDirectoryLimits(t *testing.T) {
	t.Parallel()
	for _, flags := range []uint16{0, wire.FlagShortHeader} {
		start := int(wire.HeaderByteSize(flags))
		for _, count := range []uint16{0, 1, 255, 256, 257, math.MaxUint16} {
			header := rawHeader{flags: flags, sectionCount: count}
			needed := int(count) * wire.SectionDescriptorSize
			frame := make([]byte, start+needed+1)
			frame[start] = 7
			assert.Nil(t, inspectDirectoryBytes(frame[:start+needed-1], header), "truncated flags=%d count=%d", flags, count)
			got := inspectDirectoryBytes(frame, header)
			require.Equal(t, needed, len(got), "length for flags=%d count=%d", flags, count)
			require.Equal(t, needed, cap(got), "capacity for flags=%d count=%d", flags, count)
			if needed > 0 {
				require.Equal(t, byte(7), got[0], "flags=%d count=%d", flags, count)
				frame[start] = 11
				assert.Equal(t, byte(11), got[0], "copied for flags=%d count=%d", flags, count)
			}
		}
	}
}

func TestCLIInspectionWriteFault(t *testing.T) {
	t.Parallel()
	definition := generateInspectSchema(true)
	require.NotNil(t, definition, "schema fixture")
	buffer := buildValidWireForSchema(t, definition, false)
	limits := wire.DefaultVerifyLimits()
	sink := &outputReceipt{mode: 6}
	code := writeInspectJSON(definition, buffer, &limits, inspectFlags{maxJSONBytes: wire.DefaultMaxJSONBytes}, sink, io.Discard)
	assert.Equal(t, exitInternal, code)
	assert.Equal(t, 1, sink.calls)
}

func TestCLIInspectionRootMultiplicity(t *testing.T) {
	t.Parallel()
	frame, header := inspectionTableFrame(1, 1)
	header.rootSectionID = wire.SectionIDFirstSchema
	for _, count := range []uint32{0, 1, 2, math.MaxUint32} {
		binary.LittleEndian.PutUint32(frame[wire.HeaderSize+rawDescriptorRecordCountOffset:], count)
		for _, recursive := range []bool{false, true} {
			info := map[uint16]periwinkle.SectionInfo{header.rootSectionID: {ID: header.rootSectionID, IsRoot: true, IsRecursiveRoot: recursive}}
			diagnostic, err := verifyInspectRoot(frame, header, true, info)
			var want error
			switch {
			case count == 0:
				want = wire.ErrInvalidDirectory
			case !recursive && count != 1:
				want = wire.ErrNonCanonical
			}
			if want == nil {
				assert.NoError(t, err, "count=%d recursive=%t", count, recursive)
				continue
			}
			assert.ErrorIs(t, err, want, "count=%d recursive=%t", count, recursive)
			assert.Equal(t, header.rootSectionID, diagnostic.SectionID, "count=%d recursive=%t", count, recursive)
			assert.Equal(t, wire.PhaseDirectory, diagnostic.Phase, "count=%d recursive=%t", count, recursive)
		}
	}
}
