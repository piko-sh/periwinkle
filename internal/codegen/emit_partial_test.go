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
)

const (
	directorySchema = `
package directory_pwk

schema directory

type Tag record {
	Name string
}

type Item record {
	ID     uint64
	Label  string
	Data   []byte
	Tags   []Tag
	Scores []uint32
}

@root
type Catalogue record {
	Title string
	Items []Item
	Codes []uint16
}
`
	directoryHarness = `package directory_pwk

import (
	"errors"
	"reflect"
	"slices"
	"sync"
	"testing"

	"piko.sh/periwinkle/wire"
)

func directoryFrame(t *testing.T, checksum bool) []byte {
	t.Helper()
	catalogue := &Catalogue{Title: "catalogue", Codes: []uint16{7, 8, 9}}
	for index := range 6 {
		catalogue.Items = append(catalogue.Items, Item{
			ID:     uint64(index),
			Label:  "item",
			Data:   []byte{byte(index), 1, 2},
			Tags:   []Tag{{Name: "a"}, {Name: "b"}},
			Scores: []uint32{uint32(index), 3},
		})
	}
	frame, err := EncodeCatalogue(nil, catalogue, wire.WithChecksum(checksum))
	if err != nil {
		t.Fatalf("EncodeCatalogue: %v", err)
	}
	return frame
}

func directoryLimits() []wire.VerifyLimits {
	return []wire.VerifyLimits{
		wire.DefaultVerifyLimits(),
		wire.DefaultVerifyLimits(wire.WithVerifyChecksum(false)),
		wire.DefaultVerifyLimits(wire.WithStrictCanonical()),
		wire.DefaultVerifyLimits(wire.WithMaxRecordsTotal(4)),
	}
}

func TestDirectoryMatchesOpenSection(t *testing.T) {
	for _, checksum := range []bool{false, true} {
		frame := directoryFrame(t, checksum)
		for _, limits := range directoryLimits() {
			directory, directoryErr := OpenCatalogueDirectory(frame, &limits)
			_, sectionErr := OpenCatalogueSection(frame, RootCatalogueSectionID, &limits)
			if directoryErr != sectionErr {
				t.Fatalf("OpenCatalogueDirectory = %v, OpenCatalogueSection = %v", directoryErr, sectionErr)
			}
			if directoryErr != nil {
				continue
			}
			for sectionID := range uint16(pwkSlotCount + 4) {
				expected, expectedErr := OpenCatalogueSection(frame, sectionID, &limits)
				actual, actualErr := directory.Section(sectionID)
				if expectedErr != actualErr || !reflect.DeepEqual(expected, actual) {
					t.Fatalf("section %d: Section = %v, OpenCatalogueSection = %v", sectionID, actualErr, expectedErr)
				}
			}
		}
	}
}

func TestDirectoryRejectsHostileFrames(t *testing.T) {
	frame := directoryFrame(t, false)
	header, err := wire.ParseHeader(frame)
	if err != nil {
		t.Fatalf("ParseHeader: %v", err)
	}
	directoryEnd := wire.HeaderSize + int(header.SectionCount)*wire.SectionDescriptorSize
	for position := range len(frame) {
		for _, flip := range []byte{0x01, 0x80, 0xFF} {
			hostile := slices.Clone(frame)
			hostile[position] ^= flip
			for _, limits := range directoryLimits() {
				directory, directoryErr := OpenCatalogueDirectory(hostile, &limits)
				_, sectionErr := OpenCatalogueSection(hostile, RootCatalogueSectionID, &limits)
				if directoryErr != sectionErr {
					t.Fatalf("byte %d ^ %#x: OpenCatalogueDirectory = %v, OpenCatalogueSection = %v", position, flip, directoryErr, sectionErr)
				}
				if directoryErr != nil || position >= directoryEnd {
					continue
				}
				for sectionID := range uint16(pwkSlotCount + 1) {
					expected, expectedErr := OpenCatalogueSection(hostile, sectionID, &limits)
					actual, actualErr := directory.Section(sectionID)
					if expectedErr != actualErr || !reflect.DeepEqual(expected, actual) {
						t.Fatalf("byte %d ^ %#x section %d: Section = %v, OpenCatalogueSection = %v", position, flip, sectionID, actualErr, expectedErr)
					}
				}
			}
		}
	}
}

func TestDirectoryChecksumAndSchema(t *testing.T) {
	frame := directoryFrame(t, true)
	root, err := OpenCatalogueSection(frame, RootCatalogueSectionID, nil)
	if err != nil {
		t.Fatalf("OpenCatalogueSection: %v", err)
	}
	tampered := slices.Clone(frame)
	tampered[root.sections[pwkSlot_Catalogue].Offset] ^= 1
	if _, err := OpenCatalogueDirectory(tampered, nil); !errors.Is(err, wire.ErrChecksumMismatch) {
		t.Fatalf("tampered frame: %v", err)
	}
	noChecksum := wire.DefaultVerifyLimits(wire.WithVerifyChecksum(false))
	if _, err := OpenCatalogueDirectory(tampered, &noChecksum); err != nil {
		t.Fatalf("tampered frame without checksum check: %v", err)
	}
	unchecked := directoryFrame(t, false)
	requireChecksum := wire.DefaultVerifyLimits(wire.WithRequireChecksum(true))
	if _, err := OpenCatalogueDirectory(unchecked, &requireChecksum); !errors.Is(err, wire.ErrNonCanonical) {
		t.Fatalf("missing required checksum: %v", err)
	}
	foreign := slices.Clone(unchecked)
	foreign[16] ^= 1
	if _, err := OpenCatalogueDirectory(foreign, nil); !errors.Is(err, wire.ErrSchemaMismatch) {
		t.Fatalf("foreign schema: %v", err)
	}
	var zero CatalogueDirectory
	if _, err := zero.Section(RootCatalogueSectionID); !errors.Is(err, wire.ErrInvalidDirectory) {
		t.Fatalf("zero directory: %v", err)
	}
}

func TestDirectoryDoesNotAllocate(t *testing.T) {
	frame := directoryFrame(t, true)
	limits := wire.DefaultVerifyLimits()
	var (
		directory CatalogueDirectory
		err       error
	)
	if allocations := testing.AllocsPerRun(50, func() { directory, err = OpenCatalogueDirectory(frame, &limits) }); allocations != 0 || err != nil {
		t.Fatalf("OpenCatalogueDirectory: %v allocations, %v", allocations, err)
	}
	if allocations := testing.AllocsPerRun(50, func() { _, err = directory.Section(RootCatalogueSectionID) }); allocations != 0 || err != nil {
		t.Fatalf("Section: %v allocations, %v", allocations, err)
	}
}

func TestDirectorySharedBetweenGoroutines(t *testing.T) {
	frame := directoryFrame(t, true)
	directory, err := OpenCatalogueDirectory(frame, nil)
	if err != nil {
		t.Fatalf("OpenCatalogueDirectory: %v", err)
	}
	var group sync.WaitGroup
	failures := make(chan uint16, 4*pwkSlotCount)
	for range 4 {
		group.Go(func() {
			for sectionID := range uint16(pwkSlotCount) {
				section, sectionErr := directory.Section(sectionID)
				if sectionErr == nil && section.SectionID() != sectionID {
					failures <- sectionID
				}
			}
		})
	}
	group.Wait()
	close(failures)
	for sectionID := range failures {
		t.Fatalf("section %d returned the wrong view", sectionID)
	}
}

func TestPartialViewsOpenSaltedFrames(t *testing.T) {
	salt := []byte("partial-views")
	identity := NewCatalogueIdentity(salt)
	unsalted := NewCatalogueIdentity(nil)
	catalogue := &Catalogue{Title: "salted", Items: []Item{{ID: 1, Label: "one", Tags: []Tag{{Name: "a"}}}}}
	for _, checksum := range []bool{false, true} {
		frame, err := EncodeCatalogue(nil, catalogue, wire.WithChecksum(checksum), wire.WithFingerprintSalt(salt))
		if err != nil {
			t.Fatalf("EncodeCatalogue: %v", err)
		}
		for _, limits := range directoryLimits() {
			if err := VerifyCatalogueWithIdentity(frame, &limits, identity); err != nil {
				continue
			}
			if _, err := OpenCatalogueSection(frame, RootCatalogueSectionID, &limits); !errors.Is(err, wire.ErrSchemaMismatch) {
				t.Fatalf("OpenCatalogueSection on a salted frame: %v", err)
			}
			if _, err := OpenCatalogueDirectory(frame, &limits); !errors.Is(err, wire.ErrSchemaMismatch) {
				t.Fatalf("OpenCatalogueDirectory on a salted frame: %v", err)
			}
			if _, err := OpenCatalogueDirectoryWithIdentity(frame, &limits, unsalted); !errors.Is(err, wire.ErrSchemaMismatch) {
				t.Fatalf("OpenCatalogueDirectoryWithIdentity with the unsalted identity: %v", err)
			}
			directory, err := OpenCatalogueDirectoryWithIdentity(frame, &limits, identity)
			if err != nil {
				t.Fatalf("OpenCatalogueDirectoryWithIdentity: %v", err)
			}
			for sectionID := range uint16(pwkSlotCount + 4) {
				expected, expectedErr := OpenCatalogueSectionWithIdentity(frame, sectionID, &limits, identity)
				actual, actualErr := directory.Section(sectionID)
				if expectedErr != actualErr || !reflect.DeepEqual(expected, actual) {
					t.Fatalf("section %d: Section = %v, OpenCatalogueSectionWithIdentity = %v", sectionID, actualErr, expectedErr)
				}
			}
			root, err := directory.Section(RootCatalogueSectionID)
			if err != nil {
				t.Fatalf("root section: %v", err)
			}
			record, ok := root.CatalogueAt(0)
			if !ok {
				t.Fatal("salted root record is missing")
			}
			title, ok := record.Title()
			if !ok || title != "salted" {
				t.Fatalf("salted root title = %q, %v", title, ok)
			}
		}
	}
}

func TestPartialViewsRequireFingerprint(t *testing.T) {
	frame := directoryFrame(t, false)
	foreign := slices.Clone(frame)
	foreign[32] ^= 1
	exact := wire.DefaultVerifyLimits(wire.WithRequireFingerprint())
	if _, err := OpenCatalogueSection(foreign, RootCatalogueSectionID, nil); err != nil {
		t.Fatalf("compatible OpenCatalogueSection rejected a fingerprint mismatch: %v", err)
	}
	if _, err := OpenCatalogueSection(foreign, RootCatalogueSectionID, &exact); !errors.Is(err, wire.ErrSchemaMismatch) {
		t.Fatalf("OpenCatalogueSection with RequireFingerprint: %v", err)
	}
	if _, err := OpenCatalogueDirectory(foreign, &exact); !errors.Is(err, wire.ErrSchemaMismatch) {
		t.Fatalf("OpenCatalogueDirectory with RequireFingerprint: %v", err)
	}
}

func TestPartialGettersMatchFullView(t *testing.T) {
	frame := directoryFrame(t, true)
	limits := wire.DefaultVerifyLimits()
	view, err := OpenCatalogue(frame, &limits)
	if err != nil {
		t.Fatalf("OpenCatalogue: %v", err)
	}
	directory, err := OpenCatalogueDirectory(frame, &limits)
	if err != nil {
		t.Fatalf("OpenCatalogueDirectory: %v", err)
	}
	items, err := directory.Section(pwkSectionID_Item)
	if err != nil {
		t.Fatalf("item section: %v", err)
	}
	if items.Count() != uint32(view.ItemsLen()) {
		t.Fatalf("item section holds %d records, the full view %d", items.Count(), view.ItemsLen())
	}
	for index := range view.ItemsLen() {
		full := view.ItemsAt(index)
		partial, ok := items.ItemAt(uint32(index))
		if !ok {
			t.Fatalf("partial item %d is missing", index)
		}
		label, ok := partial.Label()
		if !ok || label != full.Label() || partial.ID() != full.ID() {
			t.Fatalf("item %d: partial (%d, %q, %v), full (%d, %q)", index, partial.ID(), label, ok, full.ID(), full.Label())
		}
		data, ok := partial.Data()
		if !ok || !slices.Equal(data, full.Data()) {
			t.Fatalf("item %d: partial data %v, full data %v", index, data, full.Data())
		}
	}
}
`
)

func TestGeneratedDirectoryMatchesOpenSection(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, directorySchema)
	files, err := generate(definition, Options{EmitTests: false})
	require.NoError(t, err)
	code := string(files[0].Content)
	require.Contains(t, code, "func pwkOpenCatalogueDirectory(buffer []byte, limits *wire.VerifyLimits, compatibilityID uint64, fingerprint [16]byte) (output CatalogueDirectory, err error) {")
	require.Contains(t, code, "func OpenCatalogueDirectoryWithIdentity(buffer []byte, limits *wire.VerifyLimits, identity CatalogueIdentity) (CatalogueDirectory, error) {")
	require.Contains(t, code, "func OpenCatalogueSectionWithIdentity(buffer []byte, sectionID uint16, limits *wire.VerifyLimits, identity CatalogueIdentity) (CatalogueSectionView, error) {")
	require.Contains(t, code, "func (s *CatalogueDirectory) Section(sectionID uint16) (output CatalogueSectionView, err error) {")
	if testing.Short() {
		return
	}
	moduleDirectory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, moduleDirectory, definition.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "directory_test.go"), []byte(directoryHarness), 0o600))
	runGoTest(t, moduleDirectory, "-count=1", "./...")
	runGoTest(t, moduleDirectory, "-tags", "safe", "-count=1", "./...")
}

func TestGeneratedDirectoryOmittedWithoutPartialViews(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, directorySchema)
	files, err := generate(definition, Options{OmitPartialViews: true})
	require.NoError(t, err)
	for _, file := range files {
		require.False(t, strings.Contains(string(file.Content), "CatalogueDirectory"), file.Name)
	}
}
