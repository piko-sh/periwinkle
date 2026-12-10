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

package codegen

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestGeneratedScalarVectors(t *testing.T) {
	t.Parallel()
	runGeneratedVectorProbe(t, scalarVectorsSchema, scalarVectorsProbe)
}

func runGeneratedVectorProbe(t *testing.T, source, probe string) {
	t.Helper()
	definition := parseAndVetInline(t, source)
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, definition.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "probe_test.go"), []byte(probe), 0o600))
	runGoCommand(t, directory, "test", "-count=1", "./...")
	runGoTest(t, directory, "-tags", "safe", "-count=1", "./...")
}

const (
	scalarVectorsSchema = `package scalarvectors

schema scalarvectors

type Sample record {
	ByteValues []uint8
	Small      []int8
	Signals    []uint16
	Negative   []int16
	Gauges     []uint32
	Deltas     []int32
	Counters   []uint64
	Wide       []int64
}

@root
type Packet record {
	Samples  []Sample
	Normal32 []float32
	Normal64 []float64
	Raw32    []float32 @raw_ieee754
	Raw64    []float64 @raw_ieee754
	Trailing []uint64  @since(1)
}
`
	scalarVectorsProbe = `package scalarvectors

import (
	"bytes"
	"encoding/binary"
	"errors"
	"math"
	"reflect"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestVectorRoundTrip(t *testing.T) {
	raw32 := []float32{math.Float32frombits(0x80000000), math.Float32frombits(0xffa12345), 13.5}
	raw64 := []float64{math.Float64frombits(0x8000000000000000), math.Float64frombits(0xfff123456789abcd), 21.25}
	want := Packet{
		Samples: []Sample{
			{ByteValues: []uint8{0xfe}, Small: []int8{-128}},
			{},
			{
				ByteValues: []uint8{0x83, 0, 0xff},
				Small: []int8{-1, 0, 85},
				Signals: []uint16{0x1234, 0xba98},
				Negative: []int16{-32768, 0x1234},
				Gauges: []uint32{0x12345678, 0xfedcba98},
				Deltas: []int32{-2147483648, 0x12345678},
				Counters: []uint64{0x123456789abcdef0, 0xabcdef9876543210},
				Wide: []int64{-9223372036854775808, 0x123456789abcdef0},
			},
		},
		Normal32: raw32,
		Normal64: raw64,
		Raw32: raw32,
		Raw64: raw64,
		Trailing: []uint64{0x123456789abcdef, 19},
	}
	storage := make([]byte, 8192)
	copy(storage, "pwk")
	encoded, err := EncodePacket(storage[:3], &want)
	if err != nil {
		t.Fatal(err)
	}
	if &encoded[0] != &storage[0] || string(encoded[:3]) != "pwk" {
		t.Fatal("encoding did not preserve the supplied buffer and prefix")
	}
	frame := encoded[3:]
	strictLimits := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	view, err := OpenPacket(frame, &strictLimits)
	if err != nil {
		t.Fatal(err)
	}
	if view.SamplesAt(2).SmallAt(0) != want.Samples[2].Small[0] ||
		view.SamplesAt(2).CountersAt(1) != want.Samples[2].Counters[1] ||
		view.TrailingAt(0) != want.Trailing[0] {
		t.Fatal("indexed reads did not find packed scalar values")
	}
	first := view.Decode()
	detached := view.SamplesAt(2).Decode()
	var reused Packet
	var decoder PacketDecoder
	view.DecodeInto(&reused, &decoder)
	for _, actual := range []Packet{first, reused} {
		if !reflect.DeepEqual(actual.Samples, want.Samples) || !reflect.DeepEqual(actual.Trailing, want.Trailing) {
			t.Fatalf("integer vectors = %+v, want %+v", actual.Samples, want.Samples)
		}
		for index, value := range raw32 {
			if math.Float32bits(actual.Raw32[index]) != math.Float32bits(value) ||
				math.Float32bits(actual.Normal32[index]) != wire.CanonicalF32Bits(value) {
				t.Fatalf("float32 vector element %d has the wrong bits", index)
			}
		}
		for index, value := range raw64 {
			if math.Float64bits(actual.Raw64[index]) != math.Float64bits(value) ||
				math.Float64bits(actual.Normal64[index]) != wire.CanonicalF64Bits(value) {
				t.Fatalf("float64 vector element %d has the wrong bits", index)
			}
		}
	}
	if !reflect.DeepEqual(detached, want.Samples[2]) {
		t.Fatalf("detached sample = %+v, want %+v", detached, want.Samples[2])
	}
	for _, sample := range []Sample{first.Samples[0], reused.Samples[0], detached} {
		if cap(sample.ByteValues) != len(sample.ByteValues) || cap(sample.Small) != len(sample.Small) {
			t.Fatal("decoded scalar slice has spare capacity")
		}
	}
	before := bytes.Clone(frame)
	first.Samples[0].ByteValues = append(first.Samples[0].ByteValues, 42)
	first.Samples[2].Counters[0] = 42
	if !bytes.Equal(frame, before) || first.Samples[2].ByteValues[0] != want.Samples[2].ByteValues[0] ||
		reused.Samples[2].Counters[0] != want.Samples[2].Counters[0] {
		t.Fatal("changing one decoded slice changed unrelated data")
	}
	clear(frame)
	if !reflect.DeepEqual(detached, want.Samples[2]) || !reflect.DeepEqual(reused.Samples, want.Samples) ||
		math.Float64bits(first.Raw64[1]) != math.Float64bits(raw64[1]) {
		t.Fatal("decoded scalar vectors did not survive reuse of the frame buffer")
	}
	want.Samples = []Sample{{ByteValues: []uint8{7}, Counters: []uint64{123}}, {}}
	want.Trailing = nil
	shorter, err := EncodePacket(nil, &want)
	if err != nil {
		t.Fatal(err)
	}
	shorterView, err := OpenPacket(shorter, &strictLimits)
	if err != nil {
		t.Fatal(err)
	}
	shorterView.DecodeInto(&reused, &decoder)
	if !reflect.DeepEqual(reused.Samples, want.Samples) || reused.Trailing != nil {
		t.Fatalf("reusing the decoder for shorter scalar vectors left stale data: %+v", reused)
	}
}

func TestCanonicalVectorStillVerified(t *testing.T) {
	want := Packet{Normal32: []float32{17.5, 0, 81.25}}
	frame, err := EncodePacket(nil, &want)
	if err != nil {
		t.Fatal(err)
	}
	var pattern []byte
	for _, value := range want.Normal32 {
		pattern = binary.LittleEndian.AppendUint32(pattern, math.Float32bits(value))
	}
	if bytes.Count(frame, pattern) != 1 {
		t.Fatal("could not identify the normal float vector")
	}
	offset := bytes.Index(frame, pattern)
	binary.LittleEndian.PutUint32(frame[offset+4:], 0x80000000)
	for _, limits := range []wire.VerifyLimits{wire.DefaultVerifyLimits(), wire.DefaultVerifyLimits(wire.WithStrictCanonical())} {
		if _, err := OpenPacket(frame, &limits); !errors.Is(err, wire.ErrNonCanonical) {
			t.Fatalf("negative zero in canonical vector gave %v", err)
		}
	}
}

func TestCompatibleVectorWithUnclaimedTail(t *testing.T) {
	input := Packet{Samples: []Sample{{ByteValues: []uint8{5, 7}}, {ByteValues: []uint8{9, 13, 27}}}}
	frame, err := EncodePacket(nil, &input)
	if err != nil {
		t.Fatal(err)
	}
	strictLimits := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	view, err := OpenPacket(frame, &strictLimits)
	if err != nil {
		t.Fatal(err)
	}
	last := view.SamplesAt(1)
	// ByteValues is the first field. Its count follows the four-byte start index.
	binary.LittleEndian.PutUint32(last.raw[4:8], 2)
	if _, err := OpenPacket(frame, &strictLimits); !errors.Is(err, wire.ErrNonCanonical) {
		t.Fatalf("strict open of a vector with an unclaimed entry gave %v", err)
	}
	compatible, err := OpenPacket(frame, nil)
	if err != nil {
		t.Fatal(err)
	}
	want := input.Samples[1].ByteValues[:2]
	root := compatible.Decode()
	if !bytes.Equal(root.Samples[1].ByteValues, want) || cap(root.Samples[1].ByteValues) != len(want) {
		t.Fatal("root decode exposed an unclaimed vector entry")
	}
	detached := compatible.SamplesAt(1).Decode()
	if !bytes.Equal(detached.ByteValues, want) || cap(detached.ByteValues) != len(want) {
		t.Fatal("detached decode exposed an unclaimed vector entry")
	}
}
`
)
