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
	"errors"
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

//rocq:ensures result.0 claim=P-INSPECT-JSON
//rocq:ensures result.1 claim=P-INSPECT-JSON
//rocq:ensures result.2 claim=P-INSPECT-JSON
func probeInspectRead(data []byte, offset uint64, width uint32) (bool, bool, bool) {
	got, ok := readUintBits(data, offset, width)
	ref, refOK := readReference(data, offset)
	var expected, firstFour uint64
	var count uint32
	for i, v := range data {
		if uint64(i) < offset {
			continue
		}
		if count == 8 {
			break
		}
		part := uint64(v) << (8 * count)
		if count < width {
			expected |= part
		}
		if count < 4 {
			firstFour |= part
		}
		count++
	}
	want := (width == 1 || width == 2 || width == 4 || width == 8) && width <= count
	if !want {
		expected = 0
	}
	if count < 4 {
		firstFour = 0
	}
	return ok == want, got == expected, refOK == (count >= 4) && uint64(ref) == firstFour
}

//rocq:ensures result.0 claim=P-INSPECT-JSON
//rocq:ensures result.1 claim=P-INSPECT-JSON
//rocq:ensures result.2 claim=P-INSPECT-JSON
func probeInspectSection(data []byte, offset, length, count uint32, present, inside bool) (bool, bool, bool) {
	sections := []wire.SectionMeta{{Offset: offset, ByteLength: length, Count: count, Present: present}}
	if !inside {
		sections = nil
	}
	raw, n, err := inspectSectionSlice(data, sections, 0)
	if !inside || !present || (length == 0 && count == 0) {
		return err == nil, raw == nil, n == 0
	}
	if length == 0 || uint64(offset) > uint64(len(data)) || uint64(length) > uint64(len(data))-uint64(offset) {
		return errors.Is(err, wire.ErrBoundsViolation), raw == nil, n == 0
	}
	return err == nil, n == count, len(raw) == int(length) && &raw[0] == &data[offset] && bytes.Equal(raw, data[offset:uint64(offset)+uint64(length)])
}

func TestInspectReads(t *testing.T) {
	t.Parallel()
	for _, length := range []int{0, 1, 2, 3, 4, 7, 8, 9, 16, 32} {
		raw := make([]byte, length)
		for i := range raw {
			raw[i] = byte(0x9b + i)
		}
		for _, offset := range []uint64{0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 31, 32, math.MaxUint32, math.MaxInt64, 1 << 63, math.MaxUint64 - 8, math.MaxUint64 - 7, math.MaxUint64 - 3, math.MaxUint64 - 1, math.MaxUint64} {
			for _, width := range []uint32{0, 1, 2, 3, 4, 5, 7, 8, 9, 16, math.MaxUint32} {
				a, b, c := probeInspectRead(raw, offset, width)
				if !a || !b || !c {
					require.Failf(t, "read differs from the byte model", "len %d offset %d width %d present %t exact %t reference %t", length, offset, width, a, b, c)
				}
			}
		}
	}
}

func TestInspectSections(t *testing.T) {
	t.Parallel()
	raw := []byte{9, 8, 7, 6, 5, 4, 3, 2}
	for _, offset := range []uint32{0, 1, 4, 7, 8, 9, math.MaxUint32} {
		for _, length := range []uint32{0, 1, 2, 3, 4, 7, 8, math.MaxUint32} {
			for _, count := range []uint32{0, 1, 2, 8, math.MaxUint32} {
				for mode := range 4 {
					a, b, c := probeInspectSection(raw, offset, length, count, mode&1 != 0, mode&2 != 0)
					assert.True(t, a && b && c, "offset %d length %d count %d mode %d error %t exact %t borrow %t", offset, length, count, mode, a, b, c)
				}
			}
		}
	}
}

func TestInspectOverflow(t *testing.T) {
	t.Parallel()
	const hi = math.MaxUint64
	cases := map[string]func(*inspectValueChecker) error{
		"record index below zero": func(c *inspectValueChecker) error { return c.checkRecordVector(-1, 1) },
		"table index below zero":  func(c *inspectValueChecker) error { return c.checkRecordTable(-1, 1) },
		"table identity missing":  func(c *inspectValueChecker) error { c.definition.Records = nil; return c.checkRecordTable(0, 0) },
		"array": func(c *inspectValueChecker) error {
			return c.checkArray(&wire.JSONTypeSpec{TargetIndex: 0, ArrayLen: 2, ElemStride: 1}, hi)
		},
		"union": func(c *inspectValueChecker) error { return c.checkUnion(0, hi) },
		"reference": func(c *inspectValueChecker) error {
			return c.checkValue(&wire.JSONTypeSpec{Kind: wire.JSONKindRecord}, hi)
		},
		"slab": func(c *inspectValueChecker) error { return c.checkSlabRef(hi, 2, "string") },
		"slab window": func(c *inspectValueChecker) error {
			sections := []wire.SectionMeta{{Present: true, Offset: math.MaxUint32, ByteLength: 32, Count: 1}}
			_, err := verifyInspectSlab(0, c.frame.Buffer, sections, &wire.VerifyLimits{}, true)
			return err
		},
		"struct":      func(c *inspectValueChecker) error { return c.checkStruct(0, hi-1) },
		"range":       func(c *inspectValueChecker) error { return c.checkRange(&wire.JSONTypeSpec{}, hi-3) },
		"padding":     func(c *inspectValueChecker) error { return c.checkPads(hi, []schema.PadSpan{{Offset: 3, Length: 1}}) },
		"padding end": func(c *inspectValueChecker) error { return c.checkPads(hi-1, []schema.PadSpan{{Length: 2}}) },
		"presence": func(c *inspectValueChecker) error {
			return c.checkPresenceMask(hi, &schema.EpochLayout{BitmaskSize: 1, BitmaskOffset: 1, BitmaskFieldCount: 1})
		},
		"unsupported mask": func(c *inspectValueChecker) error {
			return c.checkPresenceMask(0, &schema.EpochLayout{BitmaskSize: 1 << 31, BitmaskFieldCount: 1})
		},
		"table span": func(c *inspectValueChecker) error { c.frame.Sections[0].Stride = 0; return c.checkRecordTable(0, 0) },
		"vector span": func(c *inspectValueChecker) error {
			c.frame.Sections[0].Stride = math.MaxUint32
			return c.checkVector(&inspectVectorTarget{slot: 0, elementType: 0})
		},
	}
	for name, run := range cases {
		t.Run(name, func(t *testing.T) {
			c := newCheckerFixture().checker(false)
			var err error
			require.NotPanics(t, func() { err = run(c) })
			assert.True(t, errors.Is(err, wire.ErrBoundsViolation) || errors.Is(err, wire.ErrInvalidValue), "unexpected error %v", err)
		})
	}
}

//rocq:ensures result.0 claim=P-INSPECT-JSON
//rocq:ensures result.1 claim=P-INSPECT-JSON
func probeInspectVectors(data []byte, base uint16) (bool, bool) {
	if len(data) > 128 {
		data = data[:128]
	}
	records := make([]wire.JSONRecordSpec, 3)
	seen := map[uint16]bool{}
	var want []inspectVectorTarget
	for i, v := range data {
		slot := base + uint16(v&63)
		kind := wire.JSONKindSlice
		if v&64 != 0 {
			kind = wire.JSONKindU8
		}
		field := wire.JSONFieldSpec{Type: wire.JSONTypeSpec{Kind: kind, TargetSlot: slot, TargetIndex: uint16(i), IsRefVector: v&128 != 0}}
		rec := i * len(records) / len(data)
		records[rec].Fields = append(records[rec].Fields, field)
		if kind == wire.JSONKindSlice && !seen[slot] {
			seen[slot] = true
			want = append(want, inspectVectorTarget{elementType: uint16(i), slot: slot, isRefVector: v&128 != 0})
		}
	}
	got := buildInspectVectorTargets(&wire.JSONSchema{Records: records})
	exact := len(got) == len(want)
	if exact {
		for i := range got {
			if got[i] != want[i] {
				exact = false
				break
			}
		}
	}
	return exact, (got == nil) == (len(want) == 0)
}

//rocq:ensures result claim=P-INSPECT-JSON
func probeInspectBit(data []byte, offset uint64, size uint32, bit uint8) bool {
	checker := inspectValueChecker{frame: wire.JSONFrame{Buffer: data}}
	mask, read := readUintBits(data, offset, size)
	return checker.bitSet(offset, size, bit) == (read && (mask>>bit)&1 != 0)
}

func TestInspectMaskBits(t *testing.T) {
	t.Parallel()
	data := []byte{0x80, 0x33, 0x55, 0xfc, 0, 1, 0x7f, 0x81, 0xa7}
	for _, offset := range []uint64{0, 1, 2, 7, 8, 9, 10, math.MaxUint32, math.MaxUint64 - 2, math.MaxUint64} {
		for _, size := range []uint32{0, 1, 2, 3, 4, 5, 7, 8, 9, math.MaxUint32} {
			for bit := range 256 {
				if !probeInspectBit(data, offset, size, uint8(bit)) {
					require.Failf(t, "presence bit differs", "offset %d size %d bit %d", offset, size, bit)
				}
			}
		}
	}
}

func TestInspectVectorSelection(t *testing.T) {
	t.Parallel()
	for _, base := range []uint16{0, 1, 62, 63, 64, 126, 192, 254, 255, 256, 257, 60000, 65472, 65534, 65535} {
		for _, n := range []int{0, 1, 2, 3, 8, 16, 63, 64, 65, 127, 128} {
			data := make([]byte, n)
			for i := range data {
				data[i] = byte((i * 37) % 57)
				if i%4 == 0 {
					data[i] |= 64
				}
				if i%5 == 1 {
					data[i] |= 128
				}
			}
			exact, empty := probeInspectVectors(data, base)
			require.True(t, exact, "targets differ for n %d base %d", n, base)
			require.True(t, empty, "nil result differs for n %d base %d", n, base)
		}
	}
}

func TestInspectVectorStorage(t *testing.T) {
	for _, n := range []int{0, 1, 2, 8, 16, 64, 256, 1024} {
		fields := make([]wire.JSONFieldSpec, n)
		js := wire.JSONSchema{Records: []wire.JSONRecordSpec{{Fields: fields}}}
		for mode := range 4 {
			expected := n
			switch mode {
			case 2:
				expected = min(n, 2)
			case 3:
				expected = 0
			}
			for i := range fields {
				typ := &fields[i].Type
				typ.Kind, typ.TargetSlot, typ.TargetIndex = wire.JSONKindSlice, uint16(i), uint16(i)
				switch mode {
				case 1:
					typ.TargetSlot = uint16(4 * i)
				case 2:
					typ.TargetSlot = uint16(65535 - i%2)
				case 3:
					typ.Kind = wire.JSONKindU8
				}
			}
			var got []inspectVectorTarget
			allocs := testing.AllocsPerRun(64, func() { got = buildInspectVectorTargets(&js) })
			require.Len(t, got, expected)
			require.Equal(t, expected, cap(got))
			if expected == 0 {
				require.Nil(t, got)
				require.Zero(t, allocs)
			} else {
				require.LessOrEqual(t, allocs, float64(1))
			}
			for i, v := range got {
				require.Equal(t, uint16(i), v.elementType)
				require.Equal(t, fields[i].Type.TargetSlot, v.slot)
			}
		}
	}
}

func TestInspectSlabFailure(t *testing.T) {
	t.Parallel()
	state := &schemaInspectState{stringSlot: 0, blobSlot: 1}
	sections := []wire.SectionMeta{{Present: true, ByteLength: 4}, {Present: true, Offset: 4, ByteLength: 4}}
	limits := wire.DefaultVerifyLimits()
	dst := wire.JSONFrame{StringCount: 13, BlobCount: 9, StringData: []byte("retained"), BlobData: []byte("same"), StringOffsets16: true, BlobOffsets16: true}
	before := dst
	err := populateInspectJSONSlabs(state, make([]byte, 4), sections, &limits, &dst)
	require.ErrorIs(t, err, wire.ErrBoundsViolation)
	require.Equal(t, before, dst)
	require.NoError(t, populateInspectJSONSlabs(state, make([]byte, 8), sections, &limits, &dst))
	require.Len(t, dst.StringOffsets, 4)
	require.Len(t, dst.BlobOffsets, 4)
	require.Zero(t, dst.StringCount)
	require.Zero(t, dst.BlobCount)
}

//rocq:generator []InspectOption generateInspectOptions inputs=all
func generateInspectOptions(mode uint8, data []byte) []InspectOption {
	data = data[:min(32, len(data))]
	switch mode % 6 {
	case 0:
		return nil
	case 1:
		return []InspectOption{nil}
	case 2:
		return []InspectOption{WithInspectSalt(data)}
	case 3:
		return []InspectOption{nil, WithInspectSalt(data), nil}
	case 4:
		return []InspectOption{WithInspectSalt(data), WithInspectSalt(make([]byte, MaxInspectSaltBytes+1))}
	default:
		return []InspectOption{WithInspectSalt(make([]byte, MaxInspectSaltBytes+1)), WithInspectSalt(data)}
	}
}

//rocq:generator []wire.SectionMeta generateInspectSections inputs=all
func generateInspectSections(offset, length, count uint32, mode uint8) []wire.SectionMeta {
	if mode%4 == 0 {
		return nil
	}
	sections := make([]wire.SectionMeta, 1+int(mode%8))
	sections[0] = wire.SectionMeta{Offset: offset, ByteLength: length, Count: count, Present: mode&2 != 0}
	if len(sections) > 1 {
		sections[1] = wire.SectionMeta{Offset: offset & 7, ByteLength: length & 15, Count: count, Present: true}
	}
	return sections
}

//rocq:generator *Schema generateInspectSchema inputs=all
func generateInspectSchema(mode uint8) *Schema {
	switch mode % 3 {
	case 0:
		return nil
	case 1:
		return &Schema{}
	default:
		parsed, err := Parse([]byte("package meter_pwk\n\nschema meter\n\n@root\ntype Sample record {\n ID uint64\n}\n"))
		if err != nil {
			panic(err)
		}
		return parsed
	}
}

//rocq:ensures result.0 claim=P-INSPECT-JSON
//rocq:ensures result.1 claim=P-INSPECT-JSON
func probeInspectSalt(mode uint8, data []byte) (bool, bool) {
	data = data[:min(32, len(data))]
	source := bytes.Clone(data)
	options := generateInspectOptions(mode, source)
	for i := range source {
		source[i] ^= 0xff
	}
	got, err := resolveInspectSalt(options)
	if mode%6 == 4 {
		return errors.Is(err, ErrInspectSaltTooLong), got == nil
	}
	if mode%6 <= 1 {
		return err == nil, got == nil
	}
	return err == nil, bytes.Equal(got, data)
}

func TestInspectGenerators(t *testing.T) {
	t.Parallel()
	for mode := range uint8(24) {
		for _, size := range []int{0, 1, 16, 32, MaxInspectSaltBytes, MaxInspectSaltBytes + 1} {
			a, b := probeInspectSalt(mode, bytes.Repeat([]byte{7}, size))
			require.True(t, a, "salt admission differs for mode %d size %d", mode, size)
			require.True(t, b, "salt copy differs for mode %d size %d", mode, size)
		}
		parsed := generateInspectSchema(mode)
		id, err := parsed.Identity(nil)
		if mode%3 == 2 {
			require.NoError(t, err)
			require.Equal(t, parsed.Fingerprint(), id.Fingerprint)
			require.Equal(t, parsed.CompatibilityID(), id.CompatibilityID)
		} else {
			require.ErrorIs(t, err, ErrNilSchema)
			require.Zero(t, id)
		}
		raw := make([]byte, 16)
		sections := generateInspectSections(1, 8, 2, mode)
		section, count, err := inspectSectionSlice(raw, sections, 0)
		require.NoError(t, err)
		if mode&2 != 0 {
			require.Len(t, section, 8)
			require.Equal(t, uint32(2), count)
		} else {
			require.Nil(t, section)
			require.Zero(t, count)
		}
	}
}
