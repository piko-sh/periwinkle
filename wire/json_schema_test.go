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
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestAppendJSONEnvelopePrefix(t *testing.T) {
	t.Parallel()

	header := Header{
		SchemaCompatibilityID: 0xcb6badf751f886ad,
		SchemaFingerprint:     [16]byte{0x0b, 0x86, 0x59, 0x88, 0xa7, 0x7d, 0xcf, 0x82, 0xde, 0x2d, 0x4c, 0xd4, 0x91, 0x08, 0x64, 0x6a},
	}
	got := string(AppendJSONEnvelopePrefix(nil, "V1", &header))
	want := `{"revision":"V1","schemaCompatibilityID":"0xcb6badf751f886ad","schemaFingerprint":"0b865988a77dcf82de2d4cd49108646a","payload":`
	assert.Equal(t, want, got)
}

func TestAppendJSONFromSchemaComprehensive(t *testing.T) {
	t.Parallel()

	strOffsets, strData := buildTestStringSlabSplit(t, []string{"hello<world>", "k1", "v1"}, true)
	blobOffsets := make([]byte, 4)
	binary.LittleEndian.PutUint16(blobOffsets[2:], 3)
	blobData := []byte{1, 2, 3}

	buf := make([]byte, 80+8+8)
	buf[0] = 1
	neg42 := int8(-42)
	buf[1] = byte(neg42)
	buf[2] = 0x01
	neg1000 := int32(-1000)
	binary.LittleEndian.PutUint32(buf[4:], uint32(neg1000))
	binary.LittleEndian.PutUint32(buf[12:], 1)
	binary.LittleEndian.PutUint32(buf[16:], 1)
	buf[20] = 2
	buf[21] = 99
	binary.LittleEndian.PutUint64(buf[24:], math.Float64bits(math.NaN()))
	binary.LittleEndian.PutUint32(buf[32:], 3)
	binary.LittleEndian.PutUint32(buf[36:], 4)
	binary.LittleEndian.PutUint16(buf[40:], 7)
	binary.LittleEndian.PutUint16(buf[42:], 8)
	buf[48] = 2
	neg7 := int16(-7)
	binary.LittleEndian.PutUint32(buf[52:], uint32(uint16(neg7)))
	binary.LittleEndian.PutUint32(buf[56:], 0)
	binary.LittleEndian.PutUint32(buf[60:], 2)
	binary.LittleEndian.PutUint32(buf[64:], 0)
	binary.LittleEndian.PutUint32(buf[68:], 1)

	binary.LittleEndian.PutUint32(buf[80:], 10)
	binary.LittleEndian.PutUint32(buf[84:], 20)
	binary.LittleEndian.PutUint32(buf[88:], 2)
	binary.LittleEndian.PutUint32(buf[92:], 3)

	schema := JSONSchema{
		Enums: []JSONEnumSpec{
			{
				Name:       "Colour",
				Underlying: JSONKindU8,
				Entries:    []JSONEnumEntry{{Name: "Red", Value: 1}, {Name: "Blue", Value: 2}},
			},
		},
		Structs: []JSONStructSpec{
			{
				Size: 8,
				Fields: []JSONFieldSpec{
					{Name: "x", Offset: 0, Type: JSONTypeSpec{Kind: JSONKindI32}},
					{Name: "y", Offset: 4, Type: JSONTypeSpec{Kind: JSONKindI32}},
				},
			},
		},
		Unions: []JSONUnionSpec{
			{
				Cycle: -1,
				Variants: []JSONUnionVariantSpec{
					{Name: "Empty", Tag: 1, Payload: JSONTypeSpec{Kind: JSONKindUnit}},
					{Name: "Num", Tag: 2, Payload: JSONTypeSpec{Kind: JSONKindI16}},
					{Name: "Text", Tag: 3, Payload: JSONTypeSpec{Kind: JSONKindString}},
				},
			},
		},
		Types: []JSONTypeSpec{
			{Kind: JSONKindU16},
			{Kind: JSONKindU32},
		},
		Records: []JSONRecordSpec{
			{
				Slot:  0,
				Cycle: -1,
				Fields: []JSONFieldSpec{
					{Name: "flag", Offset: 0, Type: JSONTypeSpec{Kind: JSONKindBool}},
					{Name: "signed8", Offset: 1, Type: JSONTypeSpec{Kind: JSONKindI8}},
					{Name: "optInt", Offset: 4, BitmaskOffset: 2, BitmaskSize: 1, BitmaskBit: 0, HasBitmask: true, Type: JSONTypeSpec{Kind: JSONKindI32}},
					{Name: "optStr", Offset: 8, BitmaskOffset: 2, BitmaskSize: 1, BitmaskBit: 1, HasBitmask: true, Type: JSONTypeSpec{Kind: JSONKindString}},
					{Name: "title", Offset: 12, Type: JSONTypeSpec{Kind: JSONKindString}},
					{Name: "payload", Offset: 16, Type: JSONTypeSpec{Kind: JSONKindBytes}},
					{Name: "colour", Offset: 20, Type: JSONTypeSpec{Kind: JSONKindEnum, TargetIndex: 0}},
					{Name: "openColour", Offset: 21, Type: JSONTypeSpec{Kind: JSONKindEnum, TargetIndex: 0}},
					{Name: "score", Offset: 24, Type: JSONTypeSpec{Kind: JSONKindF64}},
					{Name: "pair", Offset: 32, Type: JSONTypeSpec{Kind: JSONKindStruct, TargetIndex: 0}},
					{Name: "nums", Offset: 40, Type: JSONTypeSpec{Kind: JSONKindArray, TargetIndex: 0, ArrayLen: 2, ElemStride: 2}},
					{Name: "tag", Offset: 48, Type: JSONTypeSpec{Kind: JSONKindUnion, TargetIndex: 0}},
					{Name: "tags", Offset: 56, Type: JSONTypeSpec{Kind: JSONKindSlice, TargetIndex: 1, TargetSlot: 1}},
					{Name: "attrs", Offset: 64, Type: JSONTypeSpec{Kind: JSONKindMap, TargetIndex: 1, TargetSlot: 2}},
					{Name: "epoch1Default", Offset: 72, EpochEnd: 88, Type: JSONTypeSpec{Kind: JSONKindI32, DefaultBits: 7}},
				},
			},
			{
				Slot:  2,
				Cycle: -1,
				Fields: []JSONFieldSpec{
					{Name: "key", Offset: 0, Type: JSONTypeSpec{Kind: JSONKindString}},
					{Name: "value", Offset: 4, Type: JSONTypeSpec{Kind: JSONKindString}},
				},
			},
		},
	}

	frame := JSONFrame{
		Buffer: buf,
		Sections: []SectionMeta{
			{Offset: 0, ByteLength: 80, Count: 1, Stride: 80, Present: true},
			{Offset: 80, ByteLength: 8, Count: 2, Stride: 4, Present: true},
			{Offset: 88, ByteLength: 8, Count: 1, Stride: 8, Present: true},
		},
		StringOffsets:   strOffsets,
		StringData:      strData,
		BlobOffsets:     blobOffsets,
		BlobData:        blobData,
		StringCount:     3,
		BlobCount:       1,
		StringOffsets16: true,
		BlobOffsets16:   true,
	}

	out, err := AppendJSONFromSchema(&schema, &frame, 0, nil, DefaultMaxJSONBytes, DefaultMaxDepth)
	require.NoError(t, err)
	want := `{"flag":true,"signed8":-42,"optInt":-1000,"optStr":null,"title":"hello\u003cworld\u003e","payload":"AQID","colour":"Blue","openColour":"Colour(99)","score":"NaN","pair":{"x":3,"y":4},"nums":[7,8],"tag":{"type":"Num","value":-7},"tags":[10,20],"attrs":{"k1":"v1"},"epoch1Default":7}`
	assert.Equal(t, want, string(out))

	_, err = AppendJSONFromSchema(&schema, &frame, 0, nil, 32, DefaultMaxDepth)
	require.ErrorIs(t, err, ErrLimitExceeded)
}

func TestAppendJSONFromSchemaDepthAndSignedExtremes(t *testing.T) {
	t.Parallel()

	buf := make([]byte, 3*16)
	minI64 := int64(math.MinInt64)
	binary.LittleEndian.PutUint64(buf[0*16+0:], uint64(minI64))
	binary.LittleEndian.PutUint32(buf[0*16+8:], 2)
	binary.LittleEndian.PutUint64(buf[1*16+0:], 0)
	binary.LittleEndian.PutUint32(buf[1*16+8:], 3)
	binary.LittleEndian.PutUint64(buf[2*16+0:], uint64(math.MaxInt64))
	binary.LittleEndian.PutUint32(buf[2*16+8:], 0)

	schema := JSONSchema{
		Records: []JSONRecordSpec{
			{
				Slot:        0,
				Cycle:       0,
				IsDepthNode: true,
				Fields: []JSONFieldSpec{
					{Name: "val", Offset: 0, Type: JSONTypeSpec{Kind: JSONKindI64}},
					{Name: "next", Offset: 8, Type: JSONTypeSpec{Kind: JSONKindRecord, TargetIndex: 0, Optional: true}},
				},
			},
		},
	}
	frame := JSONFrame{
		Buffer:   buf,
		Sections: []SectionMeta{{Offset: 0, ByteLength: 48, Count: 3, Stride: 16, Present: true}},
	}

	out, err := AppendJSONFromSchema(&schema, &frame, 0, nil, DefaultMaxJSONBytes, 3)
	require.NoError(t, err)
	assert.Equal(t, `{"val":-9223372036854775808,"next":{"val":0,"next":{"val":9223372036854775807,"next":null}}}`, string(out))

	_, err = AppendJSONFromSchema(&schema, &frame, 0, nil, DefaultMaxJSONBytes, 2)
	require.ErrorIs(t, err, ErrLimitExceeded)
}

func TestAppendJSONEnvelopePrefixEscapesRevisionAndAcceptsNilHeader(t *testing.T) {
	t.Parallel()

	got := string(AppendJSONEnvelopePrefix([]byte("x"), `V"1<`, nil))
	want := `x{"revision":"V\"1\u003c","schemaCompatibilityID":"0x0000000000000000","schemaFingerprint":"00000000000000000000000000000000","payload":`
	assert.Equal(t, want, got)
}

func TestAppendJSONFromSchemaEscapesNames(t *testing.T) {
	t.Parallel()

	buffer := make([]byte, 16)
	buffer[0] = 1
	buffer[1] = 7
	buffer[8] = 1
	schema := JSONSchema{
		Enums: []JSONEnumSpec{{
			Name:       `Colour"<`,
			Underlying: JSONKindU8,
			Entries:    []JSONEnumEntry{{Name: `Red"&`, Value: 1}},
		}},
		Unions: []JSONUnionSpec{{
			Cycle:    -1,
			Variants: []JSONUnionVariantSpec{{Name: `Unit"\`, Tag: 1, Payload: JSONTypeSpec{Kind: JSONKindUnit}}},
		}},
		Records: []JSONRecordSpec{{
			Slot:  0,
			Cycle: -1,
			Fields: []JSONFieldSpec{
				{Name: `known"`, Offset: 0, Type: JSONTypeSpec{Kind: JSONKindEnum}},
				{Name: "unknown\u2028", Offset: 1, Type: JSONTypeSpec{Kind: JSONKindEnum}},
				{Name: "choice", Offset: 8, Type: JSONTypeSpec{Kind: JSONKindUnion}},
			},
		}},
	}
	frame := JSONFrame{
		Buffer:   buffer,
		Sections: []SectionMeta{{Offset: 0, ByteLength: 16, Count: 1, Stride: 16, Present: true}},
	}

	output, err := AppendJSONFromSchema(&schema, &frame, 0, nil, 0, 0)
	require.NoError(t, err)
	want := `{"known\"":"Red\"\u0026","unknown\u2028":"Colour\"\u003c(7)","choice":{"type":"Unit\"\\"}}`
	assert.Equal(t, want, string(output))
}

func TestAppendJSONFromSchemaEpochDefaults(t *testing.T) {
	t.Parallel()

	schema := JSONSchema{
		Enums: []JSONEnumSpec{{
			Name:       "Colour",
			Underlying: JSONKindU8,
			Entries:    []JSONEnumEntry{{Name: "Red", Value: 1}, {Name: "Blue", Value: 2}},
		}},
		Structs: []JSONStructSpec{
			{Size: 8, Fields: []JSONFieldSpec{
				{Name: "x", Offset: 0, Type: JSONTypeSpec{Kind: JSONKindI32}},
				{Name: "label", Offset: 4, Type: JSONTypeSpec{Kind: JSONKindString, DefaultString: "café"}},
			}},
			{Size: 0},
		},
		Types: []JSONTypeSpec{{Kind: JSONKindU16, DefaultBits: 3}},
		Records: []JSONRecordSpec{{
			Slot:  0,
			Cycle: -1,
			Fields: []JSONFieldSpec{
				{Name: "present", Offset: 0, Type: JSONTypeSpec{Kind: JSONKindU32}},
				{Name: "flag", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindBool, DefaultBits: 1}},
				{Name: "colour", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindEnum, DefaultBits: 2}},
				{Name: "openColour", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindEnum, DefaultBits: 9}},
				{Name: "plain", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindString, DefaultString: "plain"}},
				{Name: "escaped", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindString, DefaultString: `a"<`}},
				{Name: "blob", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindBytes}},
				{Name: "record", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindRecord}},
				{Name: "optionalRecord", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindRecord, Optional: true}},
				{Name: "union", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindUnion}},
				{Name: "masked", EpochEnd: 64, HasBitmask: true, Type: JSONTypeSpec{Kind: JSONKindU8}},
				{Name: "slice", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindSlice}},
				{Name: "map", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindMap}},
				{Name: "point", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindStruct}},
				{Name: "empty", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindStruct, TargetIndex: 1}},
				{Name: "array", EpochEnd: 64, Type: JSONTypeSpec{Kind: JSONKindArray, ArrayLen: 2}},
			},
		}},
	}
	frame := JSONFrame{
		Buffer:   []byte{5, 0, 0, 0},
		Sections: []SectionMeta{{Offset: 0, ByteLength: 4, Count: 1, Stride: 4, Present: true}},
	}

	output, err := AppendJSONFromSchema(&schema, &frame, 0, nil, DefaultMaxJSONBytes, DefaultMaxDepth)
	require.NoError(t, err)
	want := `{"present":5,"flag":true,"colour":"Blue","openColour":"Colour(9)","plain":"plain",` +
		`"escaped":"a\"\u003c","blob":null,"record":null,"optionalRecord":null,"union":null,` +
		`"masked":null,"slice":[],"map":{},"point":{"x":0,"label":"café"},"empty":{},"array":[3,3]}`
	assert.Equal(t, want, string(output))

	_, err = AppendJSONFromSchema(&schema, &frame, 0, nil, len(want)-1, DefaultMaxDepth)
	require.ErrorIs(t, err, ErrLimitExceeded)
}

func TestAppendJSONFromSchemaRejectsDescriptorsOutsideSchema(t *testing.T) {
	t.Parallel()

	for name, spec := range map[string]JSONTypeSpec{
		"default enum":   {Kind: JSONKindEnum, TargetIndex: 5},
		"default struct": {Kind: JSONKindStruct, TargetIndex: 5},
		"default array":  {Kind: JSONKindArray, TargetIndex: 5, ArrayLen: 1},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			schema := JSONSchema{Records: []JSONRecordSpec{{
				Slot:   0,
				Cycle:  -1,
				Fields: []JSONFieldSpec{{Name: "late", EpochEnd: 64, Type: spec}},
			}}}
			frame := JSONFrame{
				Buffer:   make([]byte, 4),
				Sections: []SectionMeta{{Offset: 0, ByteLength: 4, Count: 1, Stride: 4, Present: true}},
			}
			var output []byte
			var err error
			require.NotPanics(t, func() {
				output, err = AppendJSONFromSchema(&schema, &frame, 0, nil, 0, 0)
			})
			require.ErrorIs(t, err, ErrInvalidValue)
			assert.Nil(t, output)
			assert.Contains(t, err.Error(), `JSON field "late"`)
		})
	}
}

func TestAppendJSONFromSchemaNamesInnermostFailingField(t *testing.T) {
	t.Parallel()

	schema := JSONSchema{
		Structs: []JSONStructSpec{{Size: 8, Fields: []JSONFieldSpec{
			{Name: "inner", Offset: 4, Type: JSONTypeSpec{Kind: JSONKindString}},
		}}},
		Records: []JSONRecordSpec{{
			Slot:   0,
			Cycle:  -1,
			Fields: []JSONFieldSpec{{Name: "outer", Offset: 0, Type: JSONTypeSpec{Kind: JSONKindStruct}}},
		}},
	}
	frame := JSONFrame{
		Buffer:   make([]byte, 4),
		Sections: []SectionMeta{{Offset: 0, ByteLength: 4, Count: 1, Stride: 4, Present: true}},
	}

	_, err := AppendJSONFromSchema(&schema, &frame, 0, nil, 0, 0)
	require.ErrorIs(t, err, ErrBoundsViolation)
	assert.Equal(t, ErrBoundsViolation.Error()+`: JSON field "outer"`, err.Error())

	schema.Structs[0].Size = 0
	_, err = AppendJSONFromSchema(&schema, &frame, 0, nil, 0, 0)
	require.ErrorIs(t, err, ErrBoundsViolation)
	assert.Equal(t, ErrBoundsViolation.Error()+`: JSON field "inner"`, err.Error())
}

func TestAppendJSONFromSchemaUnionPayloads(t *testing.T) {
	t.Parallel()

	stringOffsets, stringData := buildTestStringSlabSplit(t, []string{"text"}, true)
	blobOffsets := make([]byte, 4)
	binary.LittleEndian.PutUint16(blobOffsets[2:], 2)
	schema := JSONSchema{
		Enums: []JSONEnumSpec{{Name: "Colour", Underlying: JSONKindU8, Entries: []JSONEnumEntry{{Name: "Red", Value: 1}}}},
		Unions: []JSONUnionSpec{{
			Cycle: -1,
			Variants: []JSONUnionVariantSpec{
				{Name: "Flag", Tag: 1, Payload: JSONTypeSpec{Kind: JSONKindBool}},
				{Name: "Small", Tag: 2, Payload: JSONTypeSpec{Kind: JSONKindI8}},
				{Name: "Float", Tag: 3, Payload: JSONTypeSpec{Kind: JSONKindF32}},
				{Name: "Colour", Tag: 4, Payload: JSONTypeSpec{Kind: JSONKindEnum}},
				{Name: "Text", Tag: 5, Payload: JSONTypeSpec{Kind: JSONKindString}},
				{Name: "Blob", Tag: 6, Payload: JSONTypeSpec{Kind: JSONKindBytes}},
				{Name: "Node", Tag: 7, Payload: JSONTypeSpec{Kind: JSONKindRecord, TargetIndex: 1}},
				{Name: "Missing", Tag: 8, Payload: JSONTypeSpec{Kind: JSONKindEnum, TargetIndex: 4}},
				{Name: "Wide", Tag: 9, Payload: JSONTypeSpec{Kind: JSONKindU64}},
			},
		}},
		Records: []JSONRecordSpec{
			{Slot: 0, Cycle: -1, Fields: []JSONFieldSpec{{Name: "value", Offset: 0, Type: JSONTypeSpec{Kind: JSONKindUnion}}}},
			{Slot: 1, Cycle: -1, Fields: []JSONFieldSpec{{Name: "id", Offset: 0, Type: JSONTypeSpec{Kind: JSONKindU8}}}},
		},
	}
	encode := func(tag byte, payload uint32) ([]byte, error) {
		buffer := make([]byte, 9)
		buffer[0] = tag
		binary.LittleEndian.PutUint32(buffer[4:], payload)
		buffer[8] = 42
		frame := JSONFrame{
			Buffer: buffer,
			Sections: []SectionMeta{
				{Offset: 0, ByteLength: 8, Count: 1, Stride: 8, Present: true},
				{Offset: 8, ByteLength: 1, Count: 1, Stride: 1, Present: true},
			},
			StringOffsets:   stringOffsets,
			StringData:      stringData,
			StringCount:     1,
			StringOffsets16: true,
			BlobOffsets:     blobOffsets,
			BlobData:        []byte{0xff, 0xfe},
			BlobCount:       1,
			BlobOffsets16:   true,
		}
		return AppendJSONFromSchema(&schema, &frame, 0, nil, 0, 0)
	}
	for _, test := range []struct {
		want    string
		payload uint32
		tag     byte
	}{
		{tag: 0, want: `{"value":null}`},
		{tag: 1, payload: 1, want: `{"value":{"type":"Flag","value":true}}`},
		{tag: 2, payload: 0xff, want: `{"value":{"type":"Small","value":-1}}`},
		{tag: 3, payload: math.Float32bits(1.5), want: `{"value":{"type":"Float","value":1.5}}`},
		{tag: 4, payload: 1, want: `{"value":{"type":"Colour","value":"Red"}}`},
		{tag: 5, payload: 1, want: `{"value":{"type":"Text","value":"text"}}`},
		{tag: 6, payload: 1, want: `{"value":{"type":"Blob","value":"//4="}}`},
		{tag: 7, payload: 0, want: `{"value":{"type":"Node","value":null}}`},
		{tag: 7, payload: 1, want: `{"value":{"type":"Node","value":{"id":42}}}`},
	} {
		output, err := encode(test.tag, test.payload)
		require.NoError(t, err)
		assert.Equal(t, test.want, string(output))
	}
	for _, tag := range []byte{8, 9} {
		_, err := encode(tag, 1)
		require.ErrorIs(t, err, ErrInvalidValue)
	}
	_, err := encode(7, 2)
	require.ErrorIs(t, err, ErrBoundsViolation)
	_, err = encode(10, 0)
	require.ErrorIs(t, err, ErrInvalidValue, "a tag the schema does not define")
	_, err = encode(5, 2)
	require.ErrorIs(t, err, ErrBoundsViolation, "a string reference past the slab")
	_, err = encode(6, 2)
	require.ErrorIs(t, err, ErrBoundsViolation, "a blob reference past the slab")
}

func TestAppendJSONFromSchemaRejectsSlabReferencesOutOfRange(t *testing.T) {
	t.Parallel()

	stringOffsets, stringData := buildTestStringSlabSplit(t, []string{"text"}, true)
	blobOffsets := make([]byte, 4)
	binary.LittleEndian.PutUint16(blobOffsets[2:], 2)
	schema := JSONSchema{
		Records: []JSONRecordSpec{{Slot: 0, Cycle: -1, Fields: []JSONFieldSpec{
			{Name: "text", Offset: 0, Type: JSONTypeSpec{Kind: JSONKindString}},
			{Name: "blob", Offset: 4, Type: JSONTypeSpec{Kind: JSONKindBytes}},
		}}},
	}
	encode := func(stringRef, blobRef uint32) (string, error) {
		buffer := binary.LittleEndian.AppendUint32(nil, stringRef)
		buffer = binary.LittleEndian.AppendUint32(buffer, blobRef)
		frame := JSONFrame{
			Buffer:          buffer,
			Sections:        []SectionMeta{{Offset: 0, ByteLength: 8, Count: 1, Stride: 8, Present: true}},
			StringOffsets:   stringOffsets,
			StringData:      stringData,
			StringCount:     1,
			StringOffsets16: true,
			BlobOffsets:     blobOffsets,
			BlobData:        []byte{0xff, 0xfe},
			BlobCount:       1,
			BlobOffsets16:   true,
		}
		output, err := AppendJSONFromSchema(&schema, &frame, 0, nil, 0, 0)
		return string(output), err
	}

	output, err := encode(1, 1)
	require.NoError(t, err)
	assert.Equal(t, `{"text":"text","blob":"//4="}`, output)
	output, err = encode(0, 0)
	require.NoError(t, err)
	assert.Equal(t, `{"text":"","blob":null}`, output)

	_, err = encode(2, 1)
	require.ErrorIs(t, err, ErrBoundsViolation)
	_, err = encode(1, 2)
	require.ErrorIs(t, err, ErrBoundsViolation)
}

func TestAppendJSONFromSchemaRecordSlices(t *testing.T) {
	t.Parallel()

	buffer := make([]byte, 32)
	binary.LittleEndian.PutUint32(buffer[0:], 0)
	binary.LittleEndian.PutUint32(buffer[4:], 2)
	binary.LittleEndian.PutUint32(buffer[8:], 0)
	binary.LittleEndian.PutUint32(buffer[12:], 2)
	binary.LittleEndian.PutUint32(buffer[16:], 2)
	binary.LittleEndian.PutUint32(buffer[20:], 1)
	buffer[24] = 10
	buffer[25] = 20
	schema := JSONSchema{
		Types: []JSONTypeSpec{{Kind: JSONKindRecord, TargetIndex: 1}},
		Records: []JSONRecordSpec{
			{Slot: 0, Cycle: -1, Fields: []JSONFieldSpec{
				{Name: "direct", Offset: 0, Type: JSONTypeSpec{Kind: JSONKindSlice, TargetSlot: 2}},
				{Name: "references", Offset: 8, Type: JSONTypeSpec{Kind: JSONKindSlice, TargetSlot: 1, IsRefVector: true}},
			}},
			{Slot: 2, Cycle: -1, Fields: []JSONFieldSpec{{Name: "id", Offset: 0, Type: JSONTypeSpec{Kind: JSONKindU8}}}},
		},
	}
	frame := JSONFrame{
		Buffer: buffer,
		Sections: []SectionMeta{
			{Offset: 0, ByteLength: 16, Count: 1, Stride: 16, Present: true},
			{Offset: 16, ByteLength: 8, Count: 2, Stride: 4, Present: true},
			{Offset: 24, ByteLength: 2, Count: 2, Stride: 1, Present: true},
		},
	}

	output, err := AppendJSONFromSchema(&schema, &frame, 0, nil, 0, 0)
	require.NoError(t, err)
	assert.Equal(t, `{"direct":[{"id":10},{"id":20}],"references":[{"id":20},{"id":10}]}`, string(output))

	schema.Records[0].Fields[0].Type.TargetIndex = 3
	_, err = AppendJSONFromSchema(&schema, &frame, 0, nil, 0, 0)
	require.ErrorIs(t, err, ErrInvalidValue)
	schema.Records[0].Fields[0].Type.TargetIndex = 0
	schema.Types[0].TargetIndex = 7
	_, err = AppendJSONFromSchema(&schema, &frame, 0, nil, 0, 0)
	require.ErrorIs(t, err, ErrInvalidValue)
}

func TestJSONWalkerBitmaskPresent(t *testing.T) {
	t.Parallel()

	buffer := []byte{0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80}
	walker := jsonWalker{frame: &JSONFrame{Buffer: buffer}}
	for _, test := range []struct {
		name   string
		field  JSONFieldSpec
		offset uint64
		want   bool
	}{
		{name: "width 1 set", field: JSONFieldSpec{BitmaskSize: 1, BitmaskBit: 1}, want: true},
		{name: "width 1 clear", field: JSONFieldSpec{BitmaskSize: 1, BitmaskBit: 0}},
		{name: "width 2 set", field: JSONFieldSpec{BitmaskSize: 2, BitmaskBit: 1}, want: true},
		{name: "width 4 clear", field: JSONFieldSpec{BitmaskSize: 4, BitmaskBit: 31}},
		{name: "width 8 high bit", field: JSONFieldSpec{BitmaskSize: 8, BitmaskBit: 63}, want: true},
		{name: "unsupported width", field: JSONFieldSpec{BitmaskSize: 3, BitmaskBit: 1}},
		{name: "width 1 past end", field: JSONFieldSpec{BitmaskSize: 1, BitmaskOffset: 8}},
		{name: "width 2 past end", field: JSONFieldSpec{BitmaskSize: 2, BitmaskOffset: 7}},
		{name: "width 4 past end", field: JSONFieldSpec{BitmaskSize: 4, BitmaskOffset: 5}},
		{name: "width 8 past end", offset: 1, field: JSONFieldSpec{BitmaskSize: 8, BitmaskBit: 1}},
	} {
		assert.Equal(t, test.want, walker.bitmaskPresent(test.offset, &test.field), test.name)
	}
}

func TestNextJSONRecordDepth(t *testing.T) {
	t.Parallel()

	depthNode := JSONRecordSpec{Cycle: 2, IsDepthNode: true}
	plain := JSONRecordSpec{Cycle: 2}
	assert.Equal(t, uint32(6), nextJSONRecordDepth(2, &depthNode, 5))
	assert.Equal(t, uint32(5), nextJSONRecordDepth(2, &plain, 5))
	assert.Equal(t, uint32(1), nextJSONRecordDepth(-1, &depthNode, 5))
	assert.Equal(t, uint32(0), nextJSONRecordDepth(3, &plain, 5))
}

func TestAppendJSONTextLimit(t *testing.T) {
	t.Parallel()

	output, err := appendJSONTextLimit([]byte("ab"), "cd", 6)
	require.NoError(t, err)
	assert.Equal(t, `ab"cd"`, string(output))
	_, err = appendJSONTextLimit([]byte("ab"), "cd", 5)
	require.ErrorIs(t, err, ErrLimitExceeded)
	_, err = appendJSONTextLimit([]byte("abc"), "", 2)
	require.ErrorIs(t, err, ErrLimitExceeded)
	output, err = appendJSONTextLimit(nil, "<", 8)
	require.NoError(t, err)
	assert.Equal(t, `"\u003c"`, string(output))
	_, err = appendJSONTextLimit(nil, "<", 7)
	require.ErrorIs(t, err, ErrLimitExceeded)
}
