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
	"time"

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
	frame, err := readingFrame(parsed)
	require.NoError(tb, err)
	return frame
}

func readingFrame(parsed *periwinkle.Schema) ([]byte, error) {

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
	return assembleInspectFrame(parsed, descriptors, [][]byte{stringData, blobData, rootData})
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
	frame, err := assembleInspectFrame(parsed, descriptors, payloads)
	require.NoError(tb, err)
	return frame
}

func assembleInspectFrame(parsed *periwinkle.Schema, descriptors []wire.SectionDescriptor, payloads [][]byte) ([]byte, error) {
	slots := make([]uint16, len(descriptors))
	for index := range slots {
		slots[index] = uint16(index)
	}
	offsets := make([]uint32, len(descriptors))
	totalLength, err := wire.LayoutFrame(descriptors, slots, offsets, 0)
	if err != nil {
		return nil, err
	}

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
	if err := wire.WriteFrameDirectory(frame, header, descriptors); err != nil {
		return nil, err
	}
	for index, payload := range payloads {
		copy(frame[descriptors[index].ByteOffset:], payload)
	}
	return frame, nil
}

const (
	timeValueSchemaSource = `package timevalue_pwk

schema timevalue

@root
type Event record {
	Data value
}
`
)

func buildTimeValueFrame(tb testing.TB, parsed *periwinkle.Schema, node []byte) []byte {
	tb.Helper()

	var descriptors []wire.SectionDescriptor
	var payloads [][]byte
	for _, section := range parsed.Sections() {
		switch section.Name {
		case "Event":
			root := make([]byte, section.Stride)
			binary.LittleEndian.PutUint32(root, 1)
			descriptors = append(descriptors, wire.SectionDescriptor{ID: section.ID, Kind: wire.SectionKindRecordTable, RecordCount: 1, RecordStride: section.Stride, ByteLength: section.Stride})
			payloads = append(payloads, root)
		case "_Value":
			descriptors = append(descriptors, wire.SectionDescriptor{ID: section.ID, Kind: wire.SectionKindRecordTable, RecordCount: 1, RecordStride: section.Stride, ByteLength: uint32(len(node))})
			payloads = append(payloads, node)
		}
	}
	return writeTestFrame(tb, parsed, descriptors, payloads)
}

func TestRuntimeInspectJSONChecksTimeValues(t *testing.T) {
	t.Parallel()

	parsed, err := periwinkle.Parse([]byte(timeValueSchemaSource))
	require.NoError(t, err)
	when := time.Date(2026, 1, 2, 3, 4, 5, 6, time.FixedZone("", 3600))
	node := make([]byte, wire.ValueNodeStride)
	node[0] = byte(wire.ValueTime)
	binary.LittleEndian.PutUint32(node[4:8], 3600)
	binary.LittleEndian.PutUint64(node[8:16], uint64(when.UnixNano()))

	rendered, err := periwinkle.InspectJSON(parsed, buildTimeValueFrame(t, parsed, node), nil, 0)
	require.NoError(t, err)
	assert.Contains(t, string(rendered), `"Data":"2026-01-02T03:04:05.000000006+01:00"`)

	badOffset := bytes.Clone(node)
	binary.LittleEndian.PutUint32(badOffset[4:8], wire.MaxValueTimeOffset+1)
	_, err = periwinkle.InspectJSON(parsed, buildTimeValueFrame(t, parsed, badOffset), nil, 0)
	require.ErrorIs(t, err, wire.ErrInvalidValue)

	badPadding := bytes.Clone(node)
	badPadding[1] = 1
	_, err = periwinkle.InspectJSON(parsed, buildTimeValueFrame(t, parsed, badPadding), nil, 0)
	require.ErrorIs(t, err, wire.ErrNonCanonical)

	t.Run("malformed _Value section is checked even when all root refs are null", func(t *testing.T) {
		t.Parallel()
		var descriptors []wire.SectionDescriptor
		var payloads [][]byte
		for _, section := range parsed.Sections() {
			switch section.Name {
			case "Event":
				root := make([]byte, section.Stride)
				descriptors = append(descriptors, wire.SectionDescriptor{ID: section.ID, Kind: wire.SectionKindRecordTable, RecordCount: 1, RecordStride: section.Stride, ByteLength: section.Stride})
				payloads = append(payloads, root)
			case "_Value":
				descriptors = append(descriptors, wire.SectionDescriptor{ID: section.ID, Kind: wire.SectionKindRecordTable, RecordCount: 1, RecordStride: section.Stride, ByteLength: uint32(len(badOffset))})
				payloads = append(payloads, badOffset)
			}
		}
		frame := writeTestFrame(t, parsed, descriptors, payloads)
		_, err := periwinkle.InspectJSON(parsed, frame, nil, 0)
		require.ErrorIs(t, err, wire.ErrInvalidValue)
	})

	t.Run("caller MaxDepth limit applies to dynamic values", func(t *testing.T) {
		t.Parallel()
		nodes := make([]byte, 3*wire.ValueNodeStride)
		nodes[0] = byte(wire.ValueList)
		binary.LittleEndian.PutUint32(nodes[8:12], 1)
		binary.LittleEndian.PutUint32(nodes[12:16], 1)
		nodes[16] = byte(wire.ValueList)
		binary.LittleEndian.PutUint32(nodes[24:28], 2)
		binary.LittleEndian.PutUint32(nodes[28:32], 1)
		nodes[32] = byte(wire.ValueInt)
		binary.LittleEndian.PutUint64(nodes[40:48], 7)

		var descriptors []wire.SectionDescriptor
		var payloads [][]byte
		for _, section := range parsed.Sections() {
			switch section.Name {
			case "Event":
				root := make([]byte, section.Stride)
				binary.LittleEndian.PutUint32(root, 1)
				descriptors = append(descriptors, wire.SectionDescriptor{ID: section.ID, Kind: wire.SectionKindRecordTable, RecordCount: 1, RecordStride: section.Stride, ByteLength: section.Stride})
				payloads = append(payloads, root)
			case "_Value":
				descriptors = append(descriptors, wire.SectionDescriptor{ID: section.ID, Kind: wire.SectionKindRecordTable, RecordCount: 3, RecordStride: section.Stride, ByteLength: uint32(len(nodes))})
				payloads = append(payloads, nodes)
			}
		}
		frame := writeTestFrame(t, parsed, descriptors, payloads)
		shallow := wire.DefaultVerifyLimits(wire.WithMaxDepth(2))
		_, err := periwinkle.InspectJSON(parsed, frame, &shallow, 0)
		require.ErrorIs(t, err, wire.ErrLimitExceeded)
		okLimits := wire.DefaultVerifyLimits(wire.WithMaxDepth(3))
		rendered, err := periwinkle.InspectJSON(parsed, frame, &okLimits, 0)
		require.NoError(t, err)
		assert.Contains(t, string(rendered), `"Data":[[7]]`)
	})
}

func saltReadingFrame(tb testing.TB, parsed *periwinkle.Schema, salt []byte) []byte {
	tb.Helper()
	frame := buildReadingFrame(tb, parsed)
	identity, err := parsed.Identity(salt)
	require.NoError(tb, err)
	binary.LittleEndian.PutUint64(frame[16:24], identity.CompatibilityID)
	copy(frame[32:48], identity.Fingerprint[:])
	return frame
}

func TestRuntimeInspectJSONSaltedIdentity(t *testing.T) {
	t.Parallel()

	parsed, err := periwinkle.Parse([]byte(readingSchemaSource))
	require.NoError(t, err)
	salt := []byte("tenant-a")
	salted := saltReadingFrame(t, parsed, salt)
	unsalted := buildReadingFrame(t, parsed)
	strictLimits := wire.DefaultVerifyLimits(wire.WithRequireFingerprint())
	wrongFingerprint := bytes.Clone(salted)
	wrongFingerprint[32] ^= 0xff

	testCases := []struct {
		wantErr error
		limits  *wire.VerifyLimits
		name    string
		frame   []byte
		options []periwinkle.InspectOption
	}{
		{name: "correct salt", frame: salted, options: []periwinkle.InspectOption{periwinkle.WithInspectSalt(salt)}},
		{name: "correct salt with fingerprint", frame: salted, limits: &strictLimits, options: []periwinkle.InspectOption{periwinkle.WithInspectSalt(salt)}},
		{name: "wrong salt", frame: salted, options: []periwinkle.InspectOption{periwinkle.WithInspectSalt([]byte("tenant-b"))}, wantErr: wire.ErrSchemaMismatch},
		{name: "missing salt", frame: salted, wantErr: wire.ErrSchemaMismatch},
		{name: "salt on an unsalted frame", frame: unsalted, options: []periwinkle.InspectOption{periwinkle.WithInspectSalt(salt)}, wantErr: wire.ErrSchemaMismatch},
		{name: "empty salt on an unsalted frame", frame: unsalted, options: []periwinkle.InspectOption{periwinkle.WithInspectSalt(nil), nil}},
		{
			name:    "salted fingerprint mismatch",
			frame:   wrongFingerprint,
			limits:  &strictLimits,
			options: []periwinkle.InspectOption{periwinkle.WithInspectSalt(salt)},
			wantErr: wire.ErrSchemaMismatch,
		},
		{
			name:    "oversized salt",
			frame:   salted,
			options: []periwinkle.InspectOption{periwinkle.WithInspectSalt(make([]byte, periwinkle.MaxInspectSaltBytes+1))},
			wantErr: periwinkle.ErrInspectSaltTooLong,
		},
		{
			name:    "largest salt",
			frame:   saltReadingFrame(t, parsed, bytes.Repeat([]byte{7}, periwinkle.MaxInspectSaltBytes)),
			options: []periwinkle.InspectOption{periwinkle.WithInspectSalt(bytes.Repeat([]byte{7}, periwinkle.MaxInspectSaltBytes))},
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			rendered, err := periwinkle.InspectJSON(parsed, testCase.frame, testCase.limits, 0, testCase.options...)
			if testCase.wantErr != nil {
				require.ErrorIs(t, err, testCase.wantErr)
				assert.Nil(t, rendered)
				return
			}
			require.NoError(t, err)
			assert.Contains(t, string(rendered), `"Label":"hello"`)
		})
	}

	t.Run("identity matches the schema without a salt", func(t *testing.T) {
		t.Parallel()
		identity, err := parsed.Identity(nil)
		require.NoError(t, err)
		assert.Equal(t, periwinkle.SchemaIdentity{CompatibilityID: parsed.CompatibilityID(), Fingerprint: parsed.Fingerprint()}, identity)
		_, err = parsed.Identity(make([]byte, periwinkle.MaxInspectSaltBytes+1))
		require.ErrorIs(t, err, periwinkle.ErrInspectSaltTooLong)
		var nilSchema *periwinkle.Schema
		_, err = nilSchema.Identity(salt)
		require.ErrorIs(t, err, periwinkle.ErrNilSchema)
	})

	t.Run("the option copies the salt", func(t *testing.T) {
		t.Parallel()
		mutable := bytes.Clone(salt)
		option := periwinkle.WithInspectSalt(mutable)
		mutable[0] = 'X'
		_, err := periwinkle.AppendInspectJSON(nil, parsed, salted, nil, 0, option)
		require.NoError(t, err)
	})
}

func FuzzRuntimeInspectJSONSalt(f *testing.F) {
	parsed, err := periwinkle.Parse([]byte(readingSchemaSource))
	require.NoError(f, err)
	encodingSalt := []byte("tenant-a")
	salted := saltReadingFrame(f, parsed, encodingSalt)
	f.Add(encodingSalt)
	f.Add([]byte("tenant-b"))
	f.Add([]byte{})
	f.Add(make([]byte, periwinkle.MaxInspectSaltBytes+1))
	f.Fuzz(func(t *testing.T, salt []byte) {
		rendered, err := periwinkle.InspectJSON(parsed, salted, nil, 0, periwinkle.WithInspectSalt(salt))
		switch {
		case len(salt) > periwinkle.MaxInspectSaltBytes:
			require.ErrorIs(t, err, periwinkle.ErrInspectSaltTooLong)
		case bytes.Equal(salt, encodingSalt):
			require.NoError(t, err)
			require.NotEmpty(t, rendered)
		default:
			require.ErrorIs(t, err, wire.ErrSchemaMismatch)
		}
	})
}
