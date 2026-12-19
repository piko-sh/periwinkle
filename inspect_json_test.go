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

package periwinkle_test

import (
	"bytes"
	"encoding/binary"
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle"
	"piko.sh/periwinkle/wire"
)

const (
	readingSchemaSource = `package inspect_pwk

schema inspect

@root
type Reading record {
	ID    uint64
	Label string
	Data  []byte
	Score float64
	Ok    bool
}
`
	statusSchemaSource = `package status_pwk

schema status

type Kind enum uint8 {
	First  = 0
	Second = 1
}

@open
type Mode enum uint8 {
	Off = 0
	On  = 1
}

@root
type Status record {
	ID   uint64
	Kind Kind
	Mode Mode
}
`
	readingIDOffset    = 0
	readingLabelOffset = 16
	readingDataOffset  = 20
	readingOkOffset    = 24
)

func TestRuntimeInspectJSON(t *testing.T) {
	t.Parallel()

	parsed, err := periwinkle.Parse([]byte(readingSchemaSource))
	require.NoError(t, err)

	jsonSchema, err := parsed.JSONSchema()
	require.NoError(t, err)
	require.Len(t, jsonSchema.Records, 1)

	frame := buildReadingFrame(t, parsed)

	t.Run("renders the root payload", func(t *testing.T) {
		t.Parallel()
		rendered, err := periwinkle.InspectJSON(parsed, frame, nil, 0)
		require.NoError(t, err)
		assert.Contains(t, string(rendered), `"revision":"V1"`)
		assert.Contains(t, string(rendered), `"ID":42`)
		assert.Contains(t, string(rendered), `"Label":"hello"`)
		assert.Contains(t, string(rendered), `"Ok":true`)

		prefixed, err := periwinkle.AppendInspectJSON([]byte("prefix:"), parsed, frame, nil, 0)
		require.NoError(t, err)
		assert.Equal(t, "prefix:"+string(rendered), string(prefixed))
	})

	t.Run("enforces the output limit", func(t *testing.T) {
		t.Parallel()
		_, err := periwinkle.InspectJSON(parsed, frame, nil, 8)
		require.ErrorIs(t, err, wire.ErrLimitExceeded)
	})

	t.Run("treats a huge limit with a prefix as unlimited", func(t *testing.T) {
		t.Parallel()
		prefix := bytes.Repeat([]byte{'x'}, 64)
		rendered, err := periwinkle.AppendInspectJSON(prefix, parsed, frame, nil, math.MaxInt)
		require.NoError(t, err)
		assert.True(t, bytes.HasPrefix(rendered, prefix))
		assert.Contains(t, string(rendered), `"Label":"hello"`)
	})

	t.Run("reports a nil schema", func(t *testing.T) {
		t.Parallel()
		var nilSchema *periwinkle.Schema
		_, err := nilSchema.JSONSchema()
		require.ErrorIs(t, err, periwinkle.ErrNilSchema)
		_, err = periwinkle.InspectJSON(nilSchema, frame, nil, 0)
		require.ErrorIs(t, err, periwinkle.ErrNilSchema)
	})

	t.Run("rejects a schema identity mismatch", func(t *testing.T) {
		t.Parallel()
		badCompatibility := bytes.Clone(frame)
		badCompatibility[16] ^= 0xff
		_, err := periwinkle.InspectJSON(parsed, badCompatibility, nil, 0)
		require.ErrorIs(t, err, wire.ErrSchemaMismatch)

		badFingerprint := bytes.Clone(frame)
		badFingerprint[32] ^= 0xff
		strictLimits := wire.DefaultVerifyLimits(wire.WithRequireFingerprint())
		_, err = periwinkle.InspectJSON(parsed, badFingerprint, &strictLimits, 0)
		require.ErrorIs(t, err, wire.ErrSchemaMismatch)
	})
}

func TestRuntimeInspectJSONRejectsInvalidValues(t *testing.T) {
	t.Parallel()

	parsed, err := periwinkle.Parse([]byte(readingSchemaSource))
	require.NoError(t, err)
	frame := buildReadingFrame(t, parsed)
	rowOffset := bytes.Index(frame, []byte{42, 0, 0, 0, 0, 0, 0, 0})
	require.Positive(t, rowOffset)

	testCases := []struct {
		change func(row []byte)
		want   error
		name   string
	}{
		{name: "bool byte above one", change: func(row []byte) { row[readingOkOffset] = 2 }, want: wire.ErrInvalidValue},
		{name: "string reference past the slab", change: func(row []byte) { row[readingLabelOffset] = 9 }, want: wire.ErrBoundsViolation},
		{name: "blob reference past the slab", change: func(row []byte) { row[readingDataOffset] = 9 }, want: wire.ErrBoundsViolation},
		{name: "non-zero record padding", change: func(row []byte) { row[readingOkOffset+1] = 7 }, want: wire.ErrNonCanonical},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			changed := bytes.Clone(frame)
			testCase.change(changed[rowOffset:])
			_, err := periwinkle.InspectJSON(parsed, changed, nil, 0)
			require.ErrorIs(t, err, testCase.want)
		})
	}
}

func TestRuntimeInspectJSONEnumValues(t *testing.T) {
	t.Parallel()

	parsed, err := periwinkle.Parse([]byte(statusSchemaSource))
	require.NoError(t, err)
	jsonSchema, err := parsed.JSONSchema()
	require.NoError(t, err)
	offsets := make(map[string]uint32, len(jsonSchema.Records[0].Fields))
	for _, field := range jsonSchema.Records[0].Fields {
		offsets[field.Name] = field.Offset
	}
	strictLimits := wire.DefaultVerifyLimits()
	strictLimits.Mode = wire.VerifyStrictCanonical

	t.Run("accepts declared values", func(t *testing.T) {
		t.Parallel()
		frame := buildStatusFrame(t, parsed, offsets, 1, 1)
		rendered, err := periwinkle.InspectJSON(parsed, frame, &strictLimits, 0)
		require.NoError(t, err)
		assert.Contains(t, string(rendered), `"Kind":"Second"`)
		assert.Contains(t, string(rendered), `"Mode":"On"`)
	})

	t.Run("rejects an unknown closed enum value", func(t *testing.T) {
		t.Parallel()
		frame := buildStatusFrame(t, parsed, offsets, 9, 0)
		_, err := periwinkle.InspectJSON(parsed, frame, nil, 0)
		require.ErrorIs(t, err, wire.ErrInvalidValue)
	})

	t.Run("accepts an unknown open enum value outside strict mode", func(t *testing.T) {
		t.Parallel()
		frame := buildStatusFrame(t, parsed, offsets, 0, 9)
		rendered, err := periwinkle.InspectJSON(parsed, frame, nil, 0)
		require.NoError(t, err)
		assert.Contains(t, string(rendered), `"Mode":"Mode(9)"`)

		_, err = periwinkle.InspectJSON(parsed, frame, &strictLimits, 0)
		require.ErrorIs(t, err, wire.ErrInvalidValue)
	})
}

func buildReadingFrame(tb testing.TB, parsed *periwinkle.Schema) []byte {
	tb.Helper()

	var stringSection, blobSection, rootSection periwinkle.SectionInfo
	for _, section := range parsed.Sections() {
		switch section.Kind {
		case wire.SectionKindStringSlab:
			stringSection = section
		case wire.SectionKindBlobSlab:
			blobSection = section
		case wire.SectionKindRecordTable:
			rootSection = section
		}
	}

	stringData := make([]byte, wire.SlabLength16(1, 5))
	binary.LittleEndian.PutUint16(stringData[0:2], 0)
	binary.LittleEndian.PutUint16(stringData[2:4], 5)
	copy(stringData[4:], "hello")

	blobData := make([]byte, wire.SlabLength16(1, 3))
	binary.LittleEndian.PutUint16(blobData[0:2], 0)
	binary.LittleEndian.PutUint16(blobData[2:4], 3)
	copy(blobData[4:], []byte{1, 2, 3})

	rootData := make([]byte, rootSection.Stride)
	binary.LittleEndian.PutUint64(rootData[readingIDOffset:], 42)
	binary.LittleEndian.PutUint32(rootData[readingLabelOffset:], 1)
	binary.LittleEndian.PutUint32(rootData[readingDataOffset:], 1)
	rootData[readingOkOffset] = 1

	descriptors := []wire.SectionDescriptor{
		{ID: stringSection.ID, Kind: wire.SectionKindStringSlab, Flags: wire.SectionFlagOffsets16, RecordCount: 1, RecordStride: 0, ByteLength: uint32(len(stringData))},
		{ID: blobSection.ID, Kind: wire.SectionKindBlobSlab, Flags: wire.SectionFlagOffsets16, RecordCount: 1, RecordStride: 0, ByteLength: uint32(len(blobData))},
		{ID: rootSection.ID, Kind: wire.SectionKindRecordTable, Flags: 0, RecordCount: 1, RecordStride: rootSection.Stride, ByteLength: rootSection.Stride},
	}
	return writeTestFrame(tb, parsed, descriptors, [][]byte{stringData, blobData, rootData})
}

func buildStatusFrame(tb testing.TB, parsed *periwinkle.Schema, offsets map[string]uint32, kind, mode byte) []byte {
	tb.Helper()

	sections := parsed.Sections()
	require.Len(tb, sections, 1)
	rootSection := sections[0]
	rootData := make([]byte, rootSection.Stride)
	binary.LittleEndian.PutUint64(rootData[offsets["ID"]:], 7)
	rootData[offsets["Kind"]] = kind
	rootData[offsets["Mode"]] = mode
	descriptors := []wire.SectionDescriptor{
		{ID: rootSection.ID, Kind: wire.SectionKindRecordTable, Flags: 0, RecordCount: 1, RecordStride: rootSection.Stride, ByteLength: rootSection.Stride},
	}
	return writeTestFrame(tb, parsed, descriptors, [][]byte{rootData})
}

func writeTestFrame(tb testing.TB, parsed *periwinkle.Schema, descriptors []wire.SectionDescriptor, payloads [][]byte) []byte {
	tb.Helper()

	slots := make([]uint16, len(descriptors))
	for index := range slots {
		slots[index] = uint16(index)
	}
	offsets := make([]uint32, len(descriptors))
	totalLength, err := wire.LayoutFrame(descriptors, slots, offsets, 0)
	require.NoError(tb, err)

	frame := make([]byte, totalLength)
	header := wire.Header{
		FormatVersion:         wire.FormatVersionV1,
		Flags:                 0,
		TotalByteLength:       uint32(totalLength),
		SectionCount:          uint16(len(descriptors)),
		RootSectionID:         parsed.RootSectionID(),
		SchemaCompatibilityID: parsed.CompatibilityID(),
		PayloadCRC32C:         0,
		SchemaFingerprint:     parsed.Fingerprint(),
	}
	require.NoError(tb, wire.WriteFrameDirectory(frame, header, descriptors))
	for index, payload := range payloads {
		copy(frame[descriptors[index].ByteOffset:], payload)
	}
	return frame
}
