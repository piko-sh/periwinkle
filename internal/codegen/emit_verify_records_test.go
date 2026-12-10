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
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
	"piko.sh/periwinkle/internal/compatibility"
)

const (
	multiEpochHarnessSource = `package compatibilitycheck

import (
	"bytes"
	"encoding/binary"
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"

	"pwktestconsumer/v0pkg"
	"pwktestconsumer/v1pkg"
)

func TestBidirectionalEvolutionAndStrideValidation(t *testing.T) {
	firstMessage, err := v0pkg.EncodeEnvelope(nil, &v0pkg.Envelope{
		Version: 1,
		Items: []v0pkg.Item{
			{ID: 10, Name: "first", Kind: v0pkg.KindAlpha},
			{ID: 20, Name: "second", Kind: v0pkg.KindBeta},
			{ID: 30, Name: "final", Kind: v0pkg.KindBeta},
		},
	})
	if err != nil {
		t.Fatalf("Encode v0 failed: %v", err)
	}

	compatibleLimits := wire.DefaultVerifyLimits()
	v1FromV0, err := v1pkg.OpenEnvelope(firstMessage, &compatibleLimits)
	if err != nil {
		t.Fatalf("v1 failed to open v0 buffer: %v", err)
	}
	if v1FromV0.Version() != 1 || v1FromV0.Flags() != 99 || v1FromV0.Tag() != "" {
		t.Fatalf("v1 root defaults mismatch: ver=%d flags=%d tag=%q", v1FromV0.Version(), v1FromV0.Flags(), v1FromV0.Tag())
	}
	checkTrustedEnvelope(t, firstMessage, v1FromV0, 0, false)
	// The last item has no following record to mask an out-of-bounds read.
	finalItem := v1FromV0.ItemsAt(2)
	if finalItem.ID() != 30 || finalItem.Name() != "final" || finalItem.Kind() != v1pkg.KindBeta {
		t.Fatalf("v1 epoch-0 read on final record mismatch")
	}
	if finalItem.Score() != -7 {
		t.Fatalf("expected declared default -7 on epoch-1 Score, got %d", finalItem.Score())
	}
	if _, ok := finalItem.Ratio(); ok {
		t.Fatalf("expected absent ?f64 Ratio on v0 wire record")
	}
	if finalItem.Label() != "" {
		t.Fatalf("expected empty string on absent epoch-1 Label")
	}
	if _, ok := finalItem.Note(); ok {
		t.Fatalf("expected absent ?ExtraNote on v0 wire record")
	}

	secondMessage, err := v1pkg.EncodeEnvelope(nil, &v1pkg.Envelope{
		Version:  2,
		Tag:      "v1-tag",
		Flags:    123,
		Priority: new(uint16(0)),
		Extras:   []uint64{11, 12},
		Items: []v1pkg.Item{
			{ID: 100, Name: "one", Kind: v1pkg.KindGamma, Score: 55, Ratio: new(3.5), Label: "lbl", Note: &v1pkg.ExtraNote{Text: "hello"}},
		},
	})
	if err != nil {
		t.Fatalf("Encode v1 failed: %v", err)
	}
	verifiedV1, err := v1pkg.OpenEnvelope(secondMessage, &compatibleLimits)
	if err != nil {
		t.Fatalf("v1 failed to open v1 buffer: %v", err)
	}
	checkTrustedEnvelope(t, secondMessage, verifiedV1, 2, true)

	v0FromV1, err := v0pkg.OpenEnvelope(secondMessage, &compatibleLimits)
	if err != nil {
		t.Fatalf("v0 failed to open v1 buffer: %v", err)
	}
	if v0FromV1.Version() != 2 || v0FromV1.ItemsLen() != 1 {
		t.Fatalf("v0 header/items mismatch")
	}
	item0 := v0FromV1.ItemsAt(0)
	if item0.ID() != 100 || item0.Name() != "one" || item0.Kind() != v0pkg.Kind(2) {
		t.Fatalf("v0 read of v1 item mismatch: id=%d name=%q kind=%d", item0.ID(), item0.Name(), item0.Kind())
	}

	// A stride of 24 ends partway through the newer layout.
	splitBuffer := craftSplitStrideBuffer(t, firstMessage, v1pkg.RootEnvelopeSectionID, 24)
	if err := v1pkg.VerifyEnvelope(splitBuffer, &compatibleLimits); !errors.Is(err, wire.ErrInvalidDirectory) {
		t.Fatalf("expected ErrInvalidDirectory for mid-epoch split stride, got %v", err)
	}
}

func checkTrustedEnvelope(t *testing.T, frame []byte, verified v1pkg.EnvelopeView, extras int, present bool) {
	t.Helper()
	snapshot := bytes.Clone(frame)
	trusted, err := v1pkg.OpenEnvelopeTrusted(frame)
	if err != nil {
		t.Fatalf("opening verified bytes as trusted failed: %v", err)
	}
	if trusted.Version() != verified.Version() || trusted.Flags() != verified.Flags() ||
		trusted.ItemsLen() != verified.ItemsLen() || trusted.ExtrasLen() != extras ||
		trusted.TagReference() != verified.TagReference() {
		t.Fatalf("trusted fields differ from verified fields for version %d", verified.Version())
	}
	if priority, ok := trusted.Priority(); priority != 0 || ok != present || trusted.HasPriority() != present {
		t.Fatalf("trusted priority = %d, %t for version %d", priority, ok, verified.Version())
	}
	if !bytes.Equal(frame, snapshot) {
		t.Fatal("reading the trusted view changed the frame")
	}
}

func TestOldGroupedVerifierUsesWiderStride(t *testing.T) {
	const entrySectionID = 42
	const lateRecord = 48
	entries := make([]v1pkg.Entry, lateRecord+1)
	for index := range entries {
		entries[index] = v1pkg.Entry{ID: uint64(index + 1), Name: "entry", Stamp: ^uint64(0)}
	}
	frame, err := v1pkg.EncodeEnvelope(nil, &v1pkg.Envelope{Items: []v1pkg.Item{{Entries: entries}}})
	if err != nil {
		t.Fatal(err)
	}
	compatible := wire.DefaultVerifyLimits()
	view, err := v0pkg.OpenEnvelope(frame, &compatible)
	if err != nil {
		t.Fatalf("old reader rejects the wider stride: %v", err)
	}
	item := view.ItemsAt(0)
	if got := item.EntriesLen(); got != len(entries) {
		t.Fatalf("old reader reports %d entries, want %d", got, len(entries))
	}
	last := item.EntriesAt(lateRecord)
	if last.ID() != entries[lateRecord].ID || last.Name() != entries[lateRecord].Name {
		t.Fatalf("old reader returned entry %d named %q", last.ID(), last.Name())
	}
	strict := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	if err := v0pkg.VerifyEnvelope(frame, &strict); !errors.Is(err, wire.ErrSchemaMismatch) {
		t.Fatalf("old strict verifier returned %v, want schema mismatch", err)
	}

	section, err := wire.OpenSection(frame, entrySectionID, &compatible)
	if err != nil {
		t.Fatal(err)
	}
	if section.Descriptor.RecordStride != 24 {
		t.Fatalf("new entry stride is %d, want 24", section.Descriptor.RecordStride)
	}
	const nameOffset = 8
	relativeOffset := lateRecord*section.Descriptor.RecordStride + nameOffset
	binary.LittleEndian.PutUint32(section.Data[relativeOffset:], ^uint32(0))
	wantOffset := uint64(section.Descriptor.ByteOffset) + uint64(relativeOffset)
	diagnostic, err := v0pkg.VerifyEnvelopeDetailed(frame, &compatible)
	if !errors.Is(err, wire.ErrBoundsViolation) || diagnostic.Phase != wire.PhaseRecords ||
		diagnostic.SectionID != entrySectionID || diagnostic.RecordIndex != lateRecord ||
		diagnostic.ByteOffset != wantOffset {
		t.Fatalf("old verifier returned %+v, %v, want a reference error at byte %d", diagnostic, err, wantOffset)
	}
}

func craftSplitStrideBuffer(t *testing.T, message []byte, targetSectionID uint16, stride uint32) []byte {
	t.Helper()
	header, err := wire.ParseHeader(message)
	if err != nil {
		t.Fatalf("read header: %v", err)
	}
	directoryEnd := wire.HeaderSize + int(header.SectionCount)*wire.SectionDescriptorSize
	output := append([]byte(nil), message[:wire.Align8(uint64(directoryEnd))]...)
	descriptors := make([]wire.SectionDescriptor, 0, int(header.SectionCount))
	for index := range int(header.SectionCount) {
		position := wire.HeaderSize + index*wire.SectionDescriptorSize
		descriptor, err := wire.ParseSectionDescriptor(message[position:])
		if err != nil {
			t.Fatalf("read descriptor %d: %v", index, err)
		}
		originalOffset := descriptor.ByteOffset
		descriptor.ByteOffset = uint32(len(output))
		if descriptor.ID == targetSectionID {
			descriptor.RecordStride = stride
			descriptor.ByteLength = descriptor.RecordCount * stride
			output = append(output, make([]byte, descriptor.ByteLength)...)
		} else {
			output = append(output, message[originalOffset:originalOffset+descriptor.ByteLength]...)
		}
		output = append(output, make([]byte, wire.Align8(uint64(len(output)))-uint64(len(output)))...)
		descriptors = append(descriptors, descriptor)
	}
	header.TotalByteLength = uint32(len(output))
	if err := wire.WriteFrameDirectory(output, header, descriptors); err != nil {
		t.Fatalf("write directory: %v", err)
	}
	return output
}
`
)

func TestMultiEpochCompatibilityAndStrideValidation(t *testing.T) {
	v0Schema := parseAndVetInline(t, `
package evolve_v0

schema evolve

@open
type Kind enum uint8 {
	Alpha = 0
	Beta  = 1
}

@id(42)
type Entry record {
	ID   uint64
	Name string
}

type Item record {
	ID      uint64
	Name    string
	Kind    Kind
	Entries []Entry
}

@root
type Envelope record {
	Version uint32
	Items   []Item
}
`)
	v1Schema := parseAndVetInline(t, `
package evolve_v1

schema evolve

@open
type Kind enum uint8 {
	Alpha = 0
	Beta  = 1
	Gamma = 2
}

type ExtraNote record {
	Text string
}

@id(42)
type Entry record {
	ID    uint64
	Name  string
	Stamp uint64 @since(1)
}

type Item record {
	ID      uint64
	Name    string
	Kind    Kind
	Entries []Entry
	Score   int64      = -7 @since(1)
	Ratio   ?float64   @since(1)
	Label   string     @since(1)
	Note    ?ExtraNote @since(1)
}

@root
type Envelope record {
	Version  uint32
	Items    []Item
	Tag      string   @since(1)
	Flags    uint64 = 99 @since(1)
	Priority ?uint16  @since(1)
	Extras   []uint64 @since(1)
}
`)

	v1SamePackage := parseAndVetInline(t, `
package evolve_v0

schema evolve

@open
type Kind enum uint8 {
	Alpha = 0
	Beta  = 1
	Gamma = 2
}

type ExtraNote record {
	Text string
}

@id(42)
type Entry record {
	ID    uint64
	Name  string
	Stamp uint64 @since(1)
}

type Item record {
	ID      uint64
	Name    string
	Kind    Kind
	Entries []Entry
	Score   int64      = -7 @since(1)
	Ratio   ?float64   @since(1)
	Label   string     @since(1)
	Note    ?ExtraNote @since(1)
}

@root
type Envelope record {
	Version  uint32
	Items    []Item
	Tag      string   @since(1)
	Flags    uint64 = 99 @since(1)
	Priority ?uint16  @since(1)
	Extras   []uint64 @since(1)
}
`)
	require.Empty(t, compatibility.Check(v0Schema, v1SamePackage))
	require.Equal(t, v0Schema.CompatibilityID, v1SamePackage.CompatibilityID)
	require.NotEqual(t, v0Schema.Fingerprint, v1SamePackage.Fingerprint)
	_ = v1Schema

	entry, ok := v0Schema.RecordByName("Entry")
	require.True(t, ok)
	require.EqualValues(t, 16, entry.Epoch0Stride)
	require.True(t, (&emitter{}).canGroupStringChecks(entry))

	moduleDirectory := createTempConsumerModule(t)
	v0Files, err := generate(v0Schema, Options{PackageOverride: "v0pkg", FilePrefix: "v0"})
	require.NoError(t, err)
	v1Files, err := generate(v1SamePackage, Options{PackageOverride: "v1pkg", FilePrefix: "v1"})
	require.NoError(t, err)
	writeGeneratedPackage(t, moduleDirectory, "v0pkg", v0Files)
	writeGeneratedPackage(t, moduleDirectory, "v1pkg", v1Files)

	compatibilityDirectory := filepath.Join(moduleDirectory, "compatibilitycheck")
	require.NoError(t, os.MkdirAll(compatibilityDirectory, 0o750))
	require.NoError(t, os.WriteFile(filepath.Join(compatibilityDirectory, "compatibility_test.go"), []byte(multiEpochHarnessSource), 0o600))

	runGoTest(t, moduleDirectory, "-v", "-count=1", "./compatibilitycheck")
	runGoTest(t, moduleDirectory, "-v", "-tags", "safe", "-count=1", "./compatibilitycheck")
}

func TestTrustedRootFollowsViewOptions(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, `package trusted
schema trusted

@root
type Envelope record {
	Tag ?string @nullable
	Items []uint64
}
`)
	testCases := []struct {
		name      string
		options   Options
		trusted   bool
		reference bool
	}{
		{name: "default", trusted: true, reference: true},
		{name: "omit partial views", options: Options{OmitPartialViews: true}},
		{name: "omit all views", options: Options{OmitViews: true}},
		{name: "omit reference accessors", options: Options{OmitDecode: true, OmitAccessors: AccessorReference}, trusted: true},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			files, err := generate(definition, testCase.options)
			require.NoError(t, err)
			source := string(files[0].Content)
			if !testCase.trusted {
				require.NotContains(t, source, "EnvelopeTrustedView")
				require.NotContains(t, source, "func OpenEnvelopeTrusted(")
				return
			}
			require.Contains(t, source, "func OpenEnvelopeTrusted(")
			require.Contains(t, source, "func (v EnvelopeTrustedView) HasTag(")
			require.Contains(t, source, "func (v EnvelopeTrustedView) ItemsLen(")
			require.NotContains(t, source, "func (v EnvelopeTrustedView) Tag(")
			if testCase.reference {
				require.Contains(t, source, "func (v EnvelopeTrustedView) TagReference(")
			} else {
				require.NotContains(t, source, "func (v EnvelopeTrustedView) TagReference(")
			}
		})
	}
}

const (
	shortStrideSchema = `
package shortstride_pwk

schema shortstride

type Item record {
	Name   string
	Values []uint32
}

@root
type Doc record {
	Items []Item
	Note  string
}
`
	shortStrideTests = `package shortstride_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestRecordVerifiersRejectAShortStride(t *testing.T) {
	buffer := make([]byte, 64)
	for _, test := range []struct {
		verify func(*[pwkSlotCount]pwkSectionMeta, *wire.VerifyDiagnostic) error
		name   string
		slot   uint16
	}{
		{name: "record table", slot: pwkSlot_Item, verify: func(sections *[pwkSlotCount]pwkSectionMeta, diagnostic *wire.VerifyDiagnostic) error {
			var cursor [pwkSlotCount]uint64
			return pwkVerifyRecord_Item(buffer, true, 1<<20, sections, &cursor, nil, diagnostic)
		}},
		{name: "direct root", slot: pwkSlot_Doc, verify: func(sections *[pwkSlotCount]pwkSectionMeta, diagnostic *wire.VerifyDiagnostic) error {
			var cursor [pwkSlotCount]uint64
			return pwkVerifyRecord_Doc(buffer, true, 1<<20, sections, &cursor, nil, diagnostic)
		}},
	} {
		var sections [pwkSlotCount]pwkSectionMeta
		sections[test.slot] = pwkSectionMeta{Offset: 8, ByteLength: 8, Count: 1, Stride: 8, Present: true}
		var diagnostic wire.VerifyDiagnostic
		err := test.verify(&sections, &diagnostic)
		if !errors.Is(err, wire.ErrInvalidDirectory) {
			t.Fatalf("%s: err = %v, want wire.ErrInvalidDirectory", test.name, err)
		}
		if diagnostic.Phase != wire.PhaseDirectory || diagnostic.ByteOffset != 8 {
			t.Fatalf("%s: diagnostic = %+v", test.name, diagnostic)
		}
	}
}
`
)

func TestGeneratedRecordVerifiersRejectAShortStride(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, shortStrideSchema)
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	require.Equal(t, 2, strings.Count(string(files[0].Content), `"record stride is shorter than the first epoch", wire.ErrInvalidDirectory)`))
	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, definition.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "short_stride_test.go"), []byte(shortStrideTests), 0o600))
	runGoTest(t, directory, "-count=1", "./...")
}
