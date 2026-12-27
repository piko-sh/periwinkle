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

package zstd

import (
	"bytes"
	"encoding/binary"
	"math/rand/v2"
	"runtime"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/wire"
)

func linearRampColumn() []byte {
	ramp := make([]byte, 256)
	for index := range ramp {
		ramp[index] = byte(index * 3)
	}
	return ramp
}

func uniformRandomColumn(random *rand.ChaCha8, length int) []byte {
	uniform := make([]byte, length)
	_, _ = random.Read(uniform)
	return uniform
}

func TestShouldDeltaColumnSelectsOnlySmoothlyChangingColumns(t *testing.T) {
	t.Parallel()
	random := rand.NewChaCha8([32]byte{11})
	noisyTimestamp := make([]byte, 256)
	var value byte = 10
	for index := range noisyTimestamp {
		value += byte(5 + (index % 3))
		noisyTimestamp[index] = value
	}
	testCases := []struct {
		name   string
		column []byte
		want   bool
	}{
		{name: "nil column", column: nil, want: false},
		{name: "one-byte column", column: []byte{42}, want: false},
		{name: "constant column of 2 bytes", column: bytes.Repeat([]byte{0x7a}, 2), want: false},
		{name: "constant column of 16 bytes", column: bytes.Repeat([]byte{0x7a}, 16), want: false},
		{name: "constant column of 256 bytes", column: bytes.Repeat([]byte{0x7a}, 256), want: false},
		{name: "constant column of 70000 bytes", column: bytes.Repeat([]byte{0x7a}, 70000), want: false},
		{name: "uniform random column of 32 bytes", column: uniformRandomColumn(random, 32), want: false},
		{name: "uniform random column of 256 bytes", column: uniformRandomColumn(random, 256), want: false},
		{name: "uniform random column of 1024 bytes", column: uniformRandomColumn(random, 1024), want: false},
		{name: "linear ramp", column: linearRampColumn(), want: true},
		{name: "noisy monotonic timestamps", column: noisyTimestamp, want: true},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			require.Equal(t, testCase.want, shouldDeltaColumn(testCase.column))
		})
	}
}

func TestShouldDeltaColumnDoesNotAllocate(t *testing.T) {
	ramp := linearRampColumn()
	allocs := testing.AllocsPerRun(50, func() {
		_ = shouldDeltaColumn(ramp)
	})
	assert.Zero(t, allocs, "shouldDeltaColumn allocated")
}

func TestShuffledRestoreRejectsTruncatedHugeFrameWithoutPreallocating(t *testing.T) {
	const declaredSectionBytes = 32 << 20
	const stride = 16
	const recordCount = declaredSectionBytes / stride
	const headerSize = wire.HeaderSize
	const directoryEnd = headerSize + wire.SectionDescriptorSize
	const totalLength = directoryEnd + declaredSectionBytes

	raw := make([]byte, directoryEnd+8)
	copy(raw[:4], shuffledMagic)
	binary.LittleEndian.PutUint16(raw[4:], 1)
	binary.LittleEndian.PutUint16(raw[6:], 0)
	binary.LittleEndian.PutUint32(raw[8:], totalLength)
	binary.LittleEndian.PutUint16(raw[12:], 1)
	binary.LittleEndian.PutUint16(raw[14:], 2)

	descriptor := raw[headerSize:directoryEnd]
	descriptor[0] = wire.SectionKindRecordTable
	descriptor[1] = 0
	binary.LittleEndian.PutUint16(descriptor[2:], 2)
	binary.LittleEndian.PutUint32(descriptor[4:], directoryEnd)
	binary.LittleEndian.PutUint32(descriptor[8:], recordCount)
	binary.LittleEndian.PutUint32(descriptor[12:], stride)

	limits := wire.DefaultVerifyLimits(wire.WithMaxBytes(64 << 20))
	codec, err := NewShuffled(&limits)
	require.NoError(t, err)
	defer func() { require.NoError(t, codec.Close()) }()

	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	out, err := codec.restore(nil, raw)
	runtime.ReadMemStats(&after)

	require.ErrorIs(t, err, wire.ErrTruncated)
	require.Nil(t, out)
	require.Less(t, after.TotalAlloc-before.TotalAlloc, uint64(1<<20), "the declared frame must not be allocated")
}
