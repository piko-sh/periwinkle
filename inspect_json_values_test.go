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

package periwinkle

import (
	"bytes"
	"encoding/binary"
	"errors"
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

const (
	checkerRootStride         = 80
	checkerChildOffset        = 80
	checkerStructVectorOffset = 96
	checkerRefVectorOffset    = 104
	checkerSecondTableOffset  = 112
	checkerFrameLength        = 120
	checkerUnionOffset        = 16
	checkerPresenceOffset     = 68
)

type checkerFixture struct {
	definition *schema.Schema
	jsonSchema *wire.JSONSchema
	frame      *wire.JSONFrame
}

func (f *checkerFixture) checker(strict bool) *inspectValueChecker {
	return &inspectValueChecker{definition: f.definition, jsonSchema: f.jsonSchema, frame: *f.frame, strict: strict}
}

func (f *checkerFixture) check(strict bool) error {
	return f.checker(strict).checkFrame(buildInspectVectorTargets(f.jsonSchema))
}

func TestInspectValueCheckerAcceptsValidFrame(t *testing.T) {
	t.Parallel()

	fixture := newCheckerFixture()
	require.NoError(t, fixture.check(false))
	require.NoError(t, fixture.check(true))
}

func TestInspectValueCheckerRejectsCorruptFrames(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		change func(buffer []byte)
		want   error
		name   string
	}{
		{name: "bool above one", want: wire.ErrInvalidValue, change: func(buffer []byte) { buffer[0] = 2 }},
		{name: "unknown closed enum", want: wire.ErrInvalidValue, change: func(buffer []byte) { buffer[1] = 5 }},
		{name: "record padding", want: wire.ErrNonCanonical, change: func(buffer []byte) { buffer[2] = 1 }},
		{name: "struct bool", want: wire.ErrInvalidValue, change: func(buffer []byte) { buffer[6] = 2 }},
		{name: "struct padding", want: wire.ErrNonCanonical, change: func(buffer []byte) { buffer[7] = 1 }},
		{name: "array element", want: wire.ErrInvalidValue, change: func(buffer []byte) { buffer[13] = 2 }},
		{name: "union padding", want: wire.ErrNonCanonical, change: func(buffer []byte) { buffer[checkerUnionOffset+1] = 1 }},
		{name: "empty union with payload", want: wire.ErrNonCanonical, change: func(buffer []byte) { buffer[checkerUnionOffset] = 0 }},
		{name: "unknown union tag", want: wire.ErrInvalidValue, change: func(buffer []byte) { buffer[checkerUnionOffset] = 99 }},
		{name: "zero required reference", want: wire.ErrBoundsViolation, change: func(buffer []byte) { putUint32(buffer, 24, 0) }},
		{name: "required reference past the table", want: wire.ErrBoundsViolation, change: func(buffer []byte) { putUint32(buffer, 24, 3) }},
		{name: "optional reference past the table", want: wire.ErrBoundsViolation, change: func(buffer []byte) { putUint32(buffer, 28, 3) }},
		{name: "slice range outside its section", want: wire.ErrBoundsViolation, change: func(buffer []byte) { putUint32(buffer, 32, 1) }},
		{name: "map range outside its section", want: wire.ErrBoundsViolation, change: func(buffer []byte) { putUint32(buffer, 60, 3) }},
		{name: "unused presence bit", want: wire.ErrNonCanonical, change: func(buffer []byte) { buffer[checkerPresenceOffset] = 0b11 }},
		{name: "child string reference", want: wire.ErrBoundsViolation, change: func(buffer []byte) { putUint32(buffer, checkerChildOffset, 3) }},
		{name: "child blob reference", want: wire.ErrBoundsViolation, change: func(buffer []byte) { putUint32(buffer, checkerChildOffset+4, 2) }},
		{name: "struct vector element", want: wire.ErrInvalidValue, change: func(buffer []byte) { buffer[checkerStructVectorOffset+2] = 2 }},
		{name: "zero in a reference vector", want: wire.ErrBoundsViolation, change: func(buffer []byte) { putUint32(buffer, checkerRefVectorOffset, 0) }},
		{name: "reference vector past the table", want: wire.ErrBoundsViolation, change: func(buffer []byte) { putUint32(buffer, checkerRefVectorOffset+4, 3) }},
		{name: "second table row", want: wire.ErrBoundsViolation, change: func(buffer []byte) { putUint32(buffer, checkerSecondTableOffset, 5) }},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			fixture := newCheckerFixture()
			testCase.change(fixture.frame.Buffer)
			require.ErrorIs(t, fixture.check(false), testCase.want)
		})
	}
}

func TestInspectValueCheckerUnionPayloads(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		want    error
		name    string
		payload uint32
		tag     byte
	}{
		{name: "unit with payload", tag: 1, payload: 1, want: wire.ErrNonCanonical},
		{name: "unit", tag: 1, payload: 0, want: nil},
		{name: "bool above one", tag: 2, payload: 2, want: wire.ErrInvalidValue},
		{name: "wide 8-bit", tag: 3, payload: 256, want: wire.ErrNonCanonical},
		{name: "8-bit", tag: 3, payload: 255, want: nil},
		{name: "wide 16-bit", tag: 4, payload: 65536, want: wire.ErrNonCanonical},
		{name: "16-bit", tag: 4, payload: 65535, want: nil},
		{name: "unknown enum", tag: 5, payload: 9, want: wire.ErrInvalidValue},
		{name: "enum", tag: 5, payload: 1, want: nil},
		{name: "string past the slab", tag: 6, payload: 3, want: wire.ErrBoundsViolation},
		{name: "string", tag: 6, payload: 2, want: nil},
		{name: "blob past the slab", tag: 7, payload: 2, want: wire.ErrBoundsViolation},
		{name: "blob", tag: 7, payload: 1, want: nil},
		{name: "zero record", tag: 8, payload: 0, want: wire.ErrBoundsViolation},
		{name: "record past the table", tag: 8, payload: 3, want: wire.ErrBoundsViolation},
		{name: "record", tag: 8, payload: 2, want: nil},
		{name: "32-bit", tag: 9, payload: 1 << 31, want: nil},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			fixture := newCheckerFixture()
			fixture.frame.Buffer[checkerUnionOffset] = testCase.tag
			putUint32(fixture.frame.Buffer, checkerUnionOffset+4, testCase.payload)
			err := fixture.check(false)
			if testCase.want == nil {
				require.NoError(t, err)
				return
			}
			require.ErrorIs(t, err, testCase.want)
		})
	}
}

func TestInspectValueCheckerOpenEnum(t *testing.T) {
	t.Parallel()

	fixture := newCheckerFixture()
	fixture.definition.Enums[0].Open = true
	fixture.frame.Buffer[1] = 7
	require.NoError(t, fixture.check(false))
	require.ErrorIs(t, fixture.check(true), wire.ErrInvalidValue)
}

func TestInspectValueCheckerSkipsAbsentValues(t *testing.T) {
	t.Parallel()

	t.Run("cleared presence bit hides the value", func(t *testing.T) {
		t.Parallel()
		fixture := newCheckerFixture()
		fixture.frame.Buffer[checkerPresenceOffset] = 0
		putUint32(fixture.frame.Buffer, 64, 0xFFFFFFFF)
		require.NoError(t, fixture.check(false))
	})

	t.Run("empty ranges and absent sections pass", func(t *testing.T) {
		t.Parallel()
		fixture := newCheckerFixture()
		putUint32(fixture.frame.Buffer, 32, 0)
		putUint32(fixture.frame.Buffer, 36, 0)
		putUint32(fixture.frame.Buffer, 76, 0)
		fixture.frame.Sections[4].Present = false
		require.NoError(t, fixture.check(false))
	})
}

func TestInspectValueCheckerBounds(t *testing.T) {
	t.Parallel()

	t.Run("row past the buffer", func(t *testing.T) {
		t.Parallel()
		fixture := newCheckerFixture()
		fixture.frame.Sections[1].Count = 100
		require.ErrorIs(t, fixture.check(false), wire.ErrBoundsViolation)
	})

	t.Run("short buffer for each value kind", func(t *testing.T) {
		t.Parallel()
		fixture := newCheckerFixture()
		checker := fixture.checker(false)
		end := uint64(len(fixture.frame.Buffer))
		for _, kind := range []wire.JSONKind{wire.JSONKindBool, wire.JSONKindString, wire.JSONKindRecord, wire.JSONKindSlice, wire.JSONKindEnum} {
			spec := wire.JSONTypeSpec{Kind: kind}
			require.ErrorIs(t, checker.checkValue(&spec, end), wire.ErrBoundsViolation, "kind=%d", kind)
		}
		require.ErrorIs(t, checker.checkUnion(0, end), wire.ErrBoundsViolation)
		require.ErrorIs(t, checker.checkStruct(0, end), wire.ErrBoundsViolation)
		require.ErrorIs(t, checker.checkPads(end, []schema.PadSpan{{Offset: 0, Length: 1}}), wire.ErrBoundsViolation)
		assert.False(t, checker.bitSet(end, 1, 0))
	})

	t.Run("descriptor indices outside the schema", func(t *testing.T) {
		t.Parallel()
		fixture := newCheckerFixture()
		checker := fixture.checker(false)
		require.ErrorIs(t, checker.checkUnion(9, 0), wire.ErrInvalidValue)
		require.ErrorIs(t, checker.checkStruct(9, 0), wire.ErrInvalidValue)
		require.ErrorIs(t, checker.checkEnumBits(9, 0), wire.ErrInvalidValue)
		require.ErrorIs(t, checker.checkEnumAt(9, 0), wire.ErrInvalidValue)
		require.ErrorIs(t, checker.checkRecordRef(9, 1, false), wire.ErrInvalidValue)
		require.ErrorIs(t, checker.checkRecordVector(9, 0), wire.ErrInvalidValue)
		require.ErrorIs(t, checker.checkArray(&wire.JSONTypeSpec{Kind: wire.JSONKindArray, TargetIndex: 99}, 0), wire.ErrInvalidValue)
		require.ErrorIs(t, checker.checkVector(&inspectVectorTarget{elementType: 99, slot: 0, isRefVector: false}), wire.ErrInvalidValue)
	})
}

func TestReadUintBitsAndWidths(t *testing.T) {
	t.Parallel()

	buffer := []byte{1, 2, 3, 4, 5, 6, 7, 8}
	testCases := []struct {
		kind  wire.JSONKind
		value uint64
		width uint32
	}{
		{kind: wire.JSONKindU8, width: 1, value: 0x01},
		{kind: wire.JSONKindI16, width: 2, value: 0x0201},
		{kind: wire.JSONKindU32, width: 4, value: 0x04030201},
		{kind: wire.JSONKindI64, width: 8, value: 0x0807060504030201},
	}
	for _, testCase := range testCases {
		assert.Equal(t, testCase.width, jsonKindWidth(testCase.kind))
		value, ok := readUintBits(buffer, 0, testCase.width)
		require.True(t, ok)
		assert.Equal(t, testCase.value, value)
	}
	assert.Zero(t, jsonKindWidth(wire.JSONKindString))
	_, ok := readUintBits(buffer, 0, 3)
	assert.False(t, ok)
	_, ok = readUintBits(buffer, 0, 0)
	assert.False(t, ok)
	_, ok = readUintBits(buffer, 6, 4)
	assert.False(t, ok)
	_, ok = readReference(buffer, 6)
	assert.False(t, ok)
}

func newCheckerFixture() *checkerFixture {
	recordSpec := func(index uint16) wire.JSONTypeSpec {
		return wire.JSONTypeSpec{Kind: wire.JSONKindRecord, TargetIndex: index}
	}
	jsonSchema := &wire.JSONSchema{
		Records: []wire.JSONRecordSpec{
			{Slot: 0, Fields: []wire.JSONFieldSpec{
				{Name: "Flag", Offset: 0, Type: wire.JSONTypeSpec{Kind: wire.JSONKindBool}},
				{Name: "Mood", Offset: 1, Type: wire.JSONTypeSpec{Kind: wire.JSONKindEnum, TargetIndex: 0}},
				{Name: "Inner", Offset: 4, Type: wire.JSONTypeSpec{Kind: wire.JSONKindStruct, TargetIndex: 0}},
				{Name: "Pair", Offset: 12, Type: wire.JSONTypeSpec{Kind: wire.JSONKindArray, TargetIndex: 0, ArrayLen: 2, ElemStride: 1}},
				{Name: "Choice", Offset: checkerUnionOffset, Type: wire.JSONTypeSpec{Kind: wire.JSONKindUnion, TargetIndex: 0}},
				{Name: "Child", Offset: 24, Type: recordSpec(1)},
				{Name: "Maybe", Offset: 28, Type: wire.JSONTypeSpec{Kind: wire.JSONKindRecord, TargetIndex: 1, Optional: true}},
				{Name: "Children", Offset: 32, Type: wire.JSONTypeSpec{Kind: wire.JSONKindSlice, TargetIndex: 1, TargetSlot: 1}},
				{Name: "Inners", Offset: 40, Type: wire.JSONTypeSpec{Kind: wire.JSONKindSlice, TargetIndex: 2, TargetSlot: 2}},
				{Name: "Refs", Offset: 48, Type: wire.JSONTypeSpec{Kind: wire.JSONKindSlice, TargetIndex: 3, TargetSlot: 3, IsRefVector: true}},
				{Name: "Lookup", Offset: 56, Type: wire.JSONTypeSpec{Kind: wire.JSONKindMap, TargetIndex: 1, TargetSlot: 1}},
				{Name: "Extra", Offset: 64, Type: wire.JSONTypeSpec{Kind: wire.JSONKindU32}, HasBitmask: true, BitmaskOffset: checkerPresenceOffset, BitmaskSize: 1, BitmaskBit: 0},
				{Name: "Others", Offset: 72, Type: wire.JSONTypeSpec{Kind: wire.JSONKindSlice, TargetIndex: 1, TargetSlot: 4}},
				{Name: "Later", Offset: 0, EpochEnd: 200, Type: wire.JSONTypeSpec{Kind: wire.JSONKindU64}},
			}},
			{Slot: 1, Fields: []wire.JSONFieldSpec{
				{Name: "Label", Offset: 0, Type: wire.JSONTypeSpec{Kind: wire.JSONKindString}},
				{Name: "Data", Offset: 4, Type: wire.JSONTypeSpec{Kind: wire.JSONKindBytes}},
			}},
		},
		Structs: []wire.JSONStructSpec{{Size: 8, Fields: []wire.JSONFieldSpec{
			{Name: "Count", Offset: 0, Type: wire.JSONTypeSpec{Kind: wire.JSONKindU16}},
			{Name: "On", Offset: 2, Type: wire.JSONTypeSpec{Kind: wire.JSONKindBool}},
		}}},
		Unions: []wire.JSONUnionSpec{{Variants: []wire.JSONUnionVariantSpec{
			{Name: "Nothing", Tag: 1, Payload: wire.JSONTypeSpec{Kind: wire.JSONKindUnit}},
			{Name: "Flag", Tag: 2, Payload: wire.JSONTypeSpec{Kind: wire.JSONKindBool}},
			{Name: "Small", Tag: 3, Payload: wire.JSONTypeSpec{Kind: wire.JSONKindU8}},
			{Name: "Medium", Tag: 4, Payload: wire.JSONTypeSpec{Kind: wire.JSONKindI16}},
			{Name: "Mood", Tag: 5, Payload: wire.JSONTypeSpec{Kind: wire.JSONKindEnum, TargetIndex: 0}},
			{Name: "Text", Tag: 6, Payload: wire.JSONTypeSpec{Kind: wire.JSONKindString}},
			{Name: "Raw", Tag: 7, Payload: wire.JSONTypeSpec{Kind: wire.JSONKindBytes}},
			{Name: "Child", Tag: 8, Payload: recordSpec(1)},
			{Name: "Wide", Tag: 9, Payload: wire.JSONTypeSpec{Kind: wire.JSONKindU32}},
		}}},
		Enums: []wire.JSONEnumSpec{{Name: "Mood", Underlying: wire.JSONKindU8, Entries: []wire.JSONEnumEntry{{Name: "Calm", Value: 0}, {Name: "Happy", Value: 1}}}},
		Types: []wire.JSONTypeSpec{
			{Kind: wire.JSONKindBool},
			recordSpec(1),
			{Kind: wire.JSONKindStruct, TargetIndex: 0},
			recordSpec(1),
		},
	}
	definition := &schema.Schema{
		Records: []schema.RecordDeclaration{
			{Name: "Root", Epochs: []schema.EpochLayout{
				{EndOffset: checkerRootStride, BitmaskOffset: checkerPresenceOffset, BitmaskSize: 1, BitmaskFieldCount: 1,
					Pads: []schema.PadSpan{{Offset: 2, Length: 2}, {Offset: 14, Length: 2}, {Offset: 69, Length: 3}}},
				{EndOffset: 200},
			}},
			{Name: "Child", Epochs: []schema.EpochLayout{{EndOffset: 8}}},
		},
		Structs: []schema.StructDeclaration{{Name: "Inner", Size: 8, Pads: []schema.PadSpan{{Offset: 3, Length: 5}}}},
		Enums:   []schema.EnumDeclaration{{Name: "Mood", Open: false}},
	}

	buffer := make([]byte, checkerFrameLength)
	buffer[0] = 1
	buffer[1] = 1
	binary.LittleEndian.PutUint16(buffer[4:], 7)
	buffer[6] = 1
	buffer[12] = 1
	buffer[checkerUnionOffset] = 2
	putUint32(buffer, checkerUnionOffset+4, 1)
	putUint32(buffer, 24, 1)
	putUint32(buffer, 36, 2)
	putUint32(buffer, 44, 1)
	putUint32(buffer, 52, 2)
	putUint32(buffer, 60, 1)
	putUint32(buffer, 64, 9)
	buffer[checkerPresenceOffset] = 1
	putUint32(buffer, 76, 1)
	putUint32(buffer, checkerChildOffset, 1)
	putUint32(buffer, checkerChildOffset+4, 1)
	putUint32(buffer, checkerChildOffset+8, 2)
	binary.LittleEndian.PutUint16(buffer[checkerStructVectorOffset:], 3)
	putUint32(buffer, checkerRefVectorOffset, 1)
	putUint32(buffer, checkerRefVectorOffset+4, 2)
	putUint32(buffer, checkerSecondTableOffset, 2)

	frame := &wire.JSONFrame{
		Buffer: buffer,
		Sections: []wire.SectionMeta{
			{Present: true, Offset: 0, Count: 1, Stride: checkerRootStride},
			{Present: true, Offset: checkerChildOffset, Count: 2, Stride: 8},
			{Present: true, Offset: checkerStructVectorOffset, Count: 1, Stride: 8},
			{Present: true, Offset: checkerRefVectorOffset, Count: 2, Stride: 4},
			{Present: true, Offset: checkerSecondTableOffset, Count: 1, Stride: 8},
		},
		StringCount: 2,
		BlobCount:   1,
	}
	return &checkerFixture{definition: definition, jsonSchema: jsonSchema, frame: frame}
}

func putUint32(buffer []byte, offset int, value uint32) {
	binary.LittleEndian.PutUint32(buffer[offset:], value)
}

func TestInspectValueCheckerEnforcesMaxSliceLengthAndStrictEmptyStart(t *testing.T) {
	t.Parallel()
	buf := make([]byte, 8)
	binary.LittleEndian.PutUint32(buf[0:4], 0)
	binary.LittleEndian.PutUint32(buf[4:8], 5)
	spec := &wire.JSONTypeSpec{Kind: wire.JSONKindSlice, TargetSlot: 0}
	checker := inspectValueChecker{
		frame: wire.JSONFrame{
			Buffer:   buf,
			Sections: []wire.SectionMeta{{Present: true, Count: 10}},
		},
		maxSliceLength: 3,
		strict:         true,
	}
	require.ErrorIs(t, checker.checkRange(spec, 0), wire.ErrLimitExceeded)

	binary.LittleEndian.PutUint32(buf[0:4], 1)
	binary.LittleEndian.PutUint32(buf[4:8], 0)
	require.ErrorIs(t, checker.checkRange(spec, 0), wire.ErrNonCanonical)
	checker.strict = false
	require.NoError(t, checker.checkRange(spec, 0))
}

//rocq:generator *checkerFixture generateInspectFixture inputs=all
func generateInspectFixture(mode uint8) *checkerFixture {
	f := newCheckerFixture()
	b := f.frame.Buffer
	switch mode % 12 {
	case 1:
		b[0] = 2
	case 2:
		b[1] = 7
	case 3:
		b[7] = 1
	case 4:
		b[13] = 2
	case 5:
		b[checkerUnionOffset] = 0
	case 6:
		putUint32(b, 24, 0)
	case 7:
		putUint32(b, 36, math.MaxUint32)
	case 8:
		b[checkerPresenceOffset] = 3
	case 9:
		putUint32(b, checkerChildOffset, 3)
	case 10:
		b[checkerStructVectorOffset+2] = 2
	case 11:
		putUint32(b, checkerRefVectorOffset+4, 3)
	}
	return f
}

//rocq:generator *inspectValueChecker generateInspectChecker inputs=all
func generateInspectChecker(mode uint8, strict bool) *inspectValueChecker {
	return generateInspectFixture(mode).checker(strict)
}

//rocq:generator *wire.JSONTypeSpec generateInspectValueSpec inputs=all
func generateInspectValueSpec(mode uint8, optional bool) *wire.JSONTypeSpec {
	kinds := [...]wire.JSONKind{wire.JSONKindBool, wire.JSONKindEnum, wire.JSONKindStruct, wire.JSONKindArray, wire.JSONKindUnion, wire.JSONKindString, wire.JSONKindBytes, wire.JSONKindRecord, wire.JSONKindSlice, wire.JSONKindMap, wire.JSONKindValue, wire.JSONKindUnit}
	spec := wire.JSONTypeSpec{Kind: kinds[int(mode)%len(kinds)], ArrayLen: 2, ElemStride: 1, Optional: optional}
	if mode&0x40 != 0 {
		spec.TargetIndex = math.MaxUint16
	}
	if mode&0x80 != 0 {
		spec.TargetSlot = math.MaxUint16
	}
	return &spec
}

//rocq:ensures result.0 claim=P-INSPECT-JSON
//rocq:ensures result.1 claim=P-INSPECT-JSON
//rocq:ensures result.2 claim=P-INSPECT-JSON
func probeInspectFrame(mode uint8, strict bool) (bool, bool, bool) {
	f := generateInspectFixture(mode)
	before := bytes.Clone(f.frame.Buffer)
	err := f.check(strict)
	var want error
	switch mode % 12 {
	case 1, 2, 4, 10:
		want = wire.ErrInvalidValue
	case 3, 5, 8:
		want = wire.ErrNonCanonical
	case 6, 7, 9, 11:
		want = wire.ErrBoundsViolation
	}
	again := f.check(strict)
	return errors.Is(err, want), errors.Is(again, want), bytes.Equal(f.frame.Buffer, before)
}

//rocq:cost iterations(inspectValueChecker.checkArray) <= 1 claim=P-INSPECT-JSON
//rocq:ensures result claim=P-INSPECT-JSON
func probeInspectEmptyArray(n uint16, malformed bool) bool {
	checker := generateInspectChecker(0, false)
	spec := wire.JSONTypeSpec{Kind: wire.JSONKindArray, ArrayLen: uint32(n)}
	if malformed {
		checker.frame.Buffer[0] = 2
	}
	err := checker.checkArray(&spec, 0)
	if malformed && n > 0 {
		return errors.Is(err, wire.ErrInvalidValue)
	}
	return err == nil
}

func TestInspectGeneratedFrames(t *testing.T) {
	t.Parallel()
	for mode := range 256 {
		for _, strict := range []bool{false, true} {
			correct, again, borrowed := probeInspectFrame(uint8(mode), strict)
			assert.True(t, correct && again && borrowed, "mode=%d strict=%t first=%t second=%t borrowed=%t", mode, strict, correct, again, borrowed)
			checker := generateInspectChecker(uint8(mode), strict)
			spec := generateInspectValueSpec(uint8(mode), strict)
			for _, offset := range []uint64{0, 1, 4, 12, 16, 24, 32, 119, 120, math.MaxUint64} {
				err := checker.checkValue(spec, offset)
				if err != nil && !errors.Is(err, wire.ErrInvalidValue) && !errors.Is(err, wire.ErrNonCanonical) && !errors.Is(err, wire.ErrBoundsViolation) {
					assert.Failf(t, "unexpected error", "mode=%d offset=%d error=%v", mode, offset, err)
				}
			}
		}
	}
}

func TestInspectArrayChecks(t *testing.T) {
	t.Parallel()
	for _, n := range []uint32{0, 1, 2, 16, 65535, 65536, 1 << 31, math.MaxUint32} {
		for _, stride := range []uint32{0, 1, 4, 8, math.MaxUint32} {
			want := n
			if stride == 0 && n > 0 {
				want = 1
			}
			require.Equal(t, want, inspectArrayChecks(n, stride))
		}
		for _, bad := range []bool{false, true} {
			require.True(t, probeInspectEmptyArray(uint16(n), bad))
		}
	}
}
