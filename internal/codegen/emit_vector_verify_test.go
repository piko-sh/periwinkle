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
	"testing"
)

func TestGeneratedVectorVerification(t *testing.T) {
	t.Parallel()
	runGeneratedVectorProbe(t, `package vectorchecks

schema vectorchecks

@root
type Packet record {
	Flags []bool
	Names []string
}
`, `package vectorchecks

import (
	"bytes"
	"encoding/binary"
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestBooleanVectorFirstFault(t *testing.T) {
	values := make([]bool, 1029)
	for index := range values {
		values[index] = index % 2 == 1
	}
	withPrefix, err := EncodePacket(make([]byte, 3, 8192), &Packet{Flags: values})
	if err != nil {
		t.Fatal(err)
	}
	frame := withPrefix[3:]
	strict := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	view, err := OpenPacket(frame, &strict)
	if err != nil {
		t.Fatal(err)
	}
	const sectionID = pwkSectionID__Vector_Packet_Flags
	start := view.sections[pwkSlot__Vector_Packet_Flags].Offset
	for _, index := range []uint32{0, 7, 8, 15, 24, 31, 32, 63, 64, 1023, 1024, 1028} {
		buffer := bytes.Clone(withPrefix)[3:]
		buffer[start+index] = 2
		buffer[start+uint32(len(values)-1)] = 0xff
		for _, limits := range []wire.VerifyLimits{strict, wire.DefaultVerifyLimits()} {
			diagnostic, err := VerifyPacketDetailed(buffer, &limits)
			if !errors.Is(err, wire.ErrInvalidValue) || diagnostic.Phase != wire.PhaseRecords ||
				diagnostic.SectionID != sectionID || diagnostic.ByteOffset != uint64(start+index) ||
				diagnostic.RecordIndex != index {
				t.Fatalf("Boolean failure at %d: %v, %+v", index, err, diagnostic)
			}
		}
	}
}

func TestStringVectorFirstFaultAndOrphans(t *testing.T) {
	values := make([]string, 1029)
	repeated := []string{"", "alpha", "bravo", "charlie"}
	for index := range values {
		values[index] = repeated[index%len(repeated)]
	}
	values[len(values)-1] = "ending"
	withPrefix, err := EncodePacket(make([]byte, 3, 8192), &Packet{Names: values})
	if err != nil {
		t.Fatal(err)
	}
	frame := withPrefix[3:]
	strict := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	compatible := wire.DefaultVerifyLimits()
	view, err := OpenPacket(frame, &strict)
	if err != nil {
		t.Fatal(err)
	}
	const sectionID = pwkSectionID__Vector_Packet_Names
	start := view.sections[pwkSlot__Vector_Packet_Names].Offset
	limit := view.sections[pwkSlot_StringSlab].Count
	for _, index := range []uint32{0, 23, 24, 191, 192, 1007, 1008, 1028} {
		buffer := bytes.Clone(withPrefix)[3:]
		offset := start + 4*index
		binary.LittleEndian.PutUint32(buffer[offset:], limit+1)
		binary.LittleEndian.PutUint32(buffer[start+4*uint32(len(values)-1):], ^uint32(0))
		for _, limits := range []wire.VerifyLimits{strict, compatible} {
			diagnostic, err := VerifyPacketDetailed(buffer, &limits)
			if !errors.Is(err, wire.ErrBoundsViolation) || diagnostic.Phase != wire.PhaseRecords ||
				diagnostic.SectionID != sectionID || diagnostic.ByteOffset != uint64(offset) ||
				diagnostic.RecordIndex != index {
				t.Fatalf("string reference failure at %d: %v, %+v", index, err, diagnostic)
			}
		}
	}
	buffer := bytes.Clone(withPrefix)[3:]
	binary.LittleEndian.PutUint32(buffer[start+4*uint32(len(values)-1):], 0)
	if err := VerifyPacket(buffer, &compatible); err != nil {
		t.Fatalf("compatible verification rejected an unused string: %v", err)
	}
	diagnostic, err := VerifyPacketDetailed(buffer, &strict)
	if !errors.Is(err, wire.ErrNonCanonical) || diagnostic.Phase != wire.PhaseOrphanStrings {
		t.Fatalf("strict verification did not detect an unused string: %v, %+v", err, diagnostic)
	}
}
`)
}
