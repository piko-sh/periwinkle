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

package wire_test

import (
	"math"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/wire"
)

func TestCheckSectionDescriptor(t *testing.T) {
	t.Parallel()
	compatible := wire.DefaultVerifyLimits()
	strict := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	table := wire.SectionDescriptor{ID: wire.SectionIDFirstSchema, Kind: wire.SectionKindRecordTable, ByteOffset: 64, RecordCount: 2, RecordStride: 8, ByteLength: 16}
	slab := wire.SectionDescriptor{ID: wire.SectionIDStringSlab, Kind: wire.SectionKindStringSlab, ByteOffset: 64, RecordCount: 1, ByteLength: 12}
	with := func(base wire.SectionDescriptor, change func(*wire.SectionDescriptor)) wire.SectionDescriptor {
		change(&base)
		return base
	}
	for _, test := range []struct {
		limits     *wire.VerifyLimits
		want       error
		name       string
		cursor     uint64
		descriptor wire.SectionDescriptor
		minimumID  uint32
	}{
		{&compatible, nil, "table", 60, table, 0},
		{&compatible, nil, "slab", 64, slab, 0},
		{&compatible, wire.ErrUnsupportedFlags, "bad flags", 64, with(table, func(d *wire.SectionDescriptor) { d.Flags = wire.SectionFlagOffsets16 }), 0},
		{&compatible, wire.ErrInvalidDirectory, "descending ID", 64, table, uint32(wire.SectionIDFirstSchema) + 1},
		{&compatible, wire.ErrInvalidDirectory, "reserved ID", 64, with(table, func(d *wire.SectionDescriptor) { d.ID = wire.SectionIDReservedMax }), 0},
		{&compatible, wire.ErrInvalidDirectory, "gap", 48, table, 0},
		{&compatible, wire.ErrBoundsViolation, "past the end", 64, with(table, func(d *wire.SectionDescriptor) { d.RecordCount = 64 }), 0},
		{&compatible, wire.ErrBoundsViolation, "wrapped length", 64, with(table, func(d *wire.SectionDescriptor) {
			d.RecordCount, d.RecordStride, d.ByteLength = math.MaxUint32/4, 8, 0
		}), 0},
		{&compatible, wire.ErrInvalidDirectory, "unaligned stride", 64, with(table, func(d *wire.SectionDescriptor) { d.RecordStride, d.ByteLength = 4, 8 }), 0},
		{&strict, wire.ErrNonCanonical, "empty in strict mode", 64, with(table, func(d *wire.SectionDescriptor) { d.RecordCount, d.ByteLength = 0, 0 }), 0},
		{&compatible, wire.ErrInvalidDirectory, "slab under the wrong ID", 64, with(slab, func(d *wire.SectionDescriptor) { d.ID = wire.SectionIDBlobSlab }), 0},
		{&compatible, wire.ErrBoundsViolation, "short slab", 64, with(slab, func(d *wire.SectionDescriptor) { d.ByteLength = 4 }), 0},
		{&strict, wire.ErrInvalidDirectory, "unknown kind in strict mode", 64, with(table, func(d *wire.SectionDescriptor) { d.Kind = 9 }), 0},
		{&compatible, nil, "unknown kind", 64, with(table, func(d *wire.SectionDescriptor) { d.Kind = 9 }), 0},
	} {
		t.Run(test.name, func(t *testing.T) {
			t.Parallel()
			var totalRecords uint64
			err := wire.CheckSectionDescriptor(test.descriptor, test.cursor, test.minimumID, 128, test.limits, &totalRecords)
			if test.want == nil {
				require.NoError(t, err)
				return
			}
			require.ErrorIs(t, err, test.want)
		})
	}
}

func TestCheckSectionDescriptorChargesRecords(t *testing.T) {
	t.Parallel()
	limits := wire.DefaultVerifyLimits(wire.WithMaxRecordsTotal(3))
	vector := wire.SectionDescriptor{ID: wire.SectionIDFirstSchema, Kind: wire.SectionKindFixedVector, ByteOffset: 64, RecordCount: 2, RecordStride: 4, ByteLength: 8}
	var totalRecords uint64
	require.NoError(t, wire.CheckSectionDescriptor(vector, 64, 0, 128, &limits, &totalRecords))
	require.Equal(t, uint64(2), totalRecords)
	vector.ID++
	vector.ByteOffset = 72
	require.ErrorIs(t, wire.CheckSectionDescriptor(vector, 72, uint32(vector.ID), 128, &limits, &totalRecords), wire.ErrLimitExceeded)
}

func TestCheckSectionDescriptorRejectsNilArguments(t *testing.T) {
	t.Parallel()
	limits := wire.DefaultVerifyLimits()
	var total uint64
	descriptor := wire.SectionDescriptor{Kind: wire.SectionKindStringSlab, ID: wire.SectionIDStringSlab, ByteOffset: 48, ByteLength: 4}
	require.ErrorIs(t, wire.CheckSectionDescriptor(descriptor, 48, 0, 64, nil, &total), wire.ErrInvalidValue)
	require.ErrorIs(t, wire.CheckSectionDescriptor(descriptor, 48, 0, 64, &limits, nil), wire.ErrInvalidValue)
}

func TestCheckSectionDescriptorRejectsSlabStride(t *testing.T) {
	t.Parallel()
	limits := wire.DefaultVerifyLimits()
	var total uint64
	descriptor := wire.SectionDescriptor{Kind: wire.SectionKindStringSlab, ID: wire.SectionIDStringSlab, ByteOffset: 48, ByteLength: 4, RecordStride: 8}
	require.ErrorIs(t, wire.CheckSectionDescriptor(descriptor, 48, 0, 64, &limits, &total), wire.ErrInvalidDirectory)
}
