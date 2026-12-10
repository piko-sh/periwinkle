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

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	pwkparser "piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

const (
	cyclicRootFixture      = "outline.pwk"
	cyclicRootTestsFixture = "outline_test.go.txt"
	cyclicRootBenchFixture = "outline_bench_test.go.txt"
	dagIndexSchema         = `
package dagindex_pwk

schema dagindex

@dag
type Node record {
	Value uint32
	Left  ?Node
	Right ?Node
}

type Tail record {
	Marker uint64
}

@root
type Doc record {
	Top   ?Node
	Tails []Tail
}
`
	dagIndexTests = `package dagindex_pwk

import (
	"testing"
)

func nodeAtPanics(view *DocView, index int) (recovered any) {
	defer func() { recovered = recover() }()
	_ = view.NodeAt(index)
	return nil
}

func TestNodeAtChecksIndexInEveryBuild(t *testing.T) {
	shared := &Node{Value: 7}
	frame, err := EncodeDoc(nil, &Doc{
		Top:   &Node{Value: 1, Left: shared, Right: shared},
		Tails: []Tail{{Marker: 0xAAAAAAAAAAAAAAAA}, {Marker: 0xBBBBBBBBBBBBBBBB}},
	})
	if err != nil {
		t.Fatalf("EncodeDoc: %v", err)
	}
	view, err := OpenDoc(frame, nil)
	if err != nil {
		t.Fatalf("OpenDoc: %v", err)
	}
	if count := view.NodeCount(); count != 2 {
		t.Fatalf("NodeCount = %d, want 2", count)
	}
	for index := range view.NodeCount() {
		if recovered := nodeAtPanics(&view, index); recovered != nil {
			t.Fatalf("NodeAt(%d) panicked: %v", index, recovered)
		}
	}
	for _, index := range []int{-1, view.NodeCount(), view.NodeCount() + 1} {
		if recovered := nodeAtPanics(&view, index); recovered != "wire: index out of range" {
			t.Fatalf("NodeAt(%d) recovered %v, want the index check panic", index, recovered)
		}
	}
}
`
)

func cyclicRootDirectory(t testing.TB) string {
	t.Helper()
	return filepath.Join(repositoryRoot(t), "internal", "codegen", "testdata", "cyclicroot")
}

func loadCyclicRootFixture(t testing.TB) *schema.Schema {
	t.Helper()
	source, err := os.ReadFile(filepath.Join(cyclicRootDirectory(t), cyclicRootFixture))
	require.NoError(t, err)
	definition, diagnostics := pwkparser.Parse(cyclicRootFixture, source)
	require.Empty(t, diagnostics, "parse failed for %s: %v", cyclicRootFixture, diagnostics)
	require.Empty(t, compatibility.Vet(definition), "vet failed for %s", cyclicRootFixture)
	return definition
}

func cyclicRootSource(t testing.TB, name string) []byte {
	t.Helper()
	source, err := os.ReadFile(filepath.Join(cyclicRootDirectory(t), name))
	require.NoError(t, err)
	return source
}

func TestCyclicRootFixtureShape(t *testing.T) {
	t.Parallel()
	definition := loadCyclicRootFixture(t)
	roots := definition.RootRecords()
	require.Len(t, roots, 1)
	assert.True(t, roots[0].InCyclicSCC, "the fixture root must be part of a cycle")
}

func TestGeneratedCyclicRootRecordWalks(t *testing.T) {
	t.Parallel()
	files, err := generate(loadCyclicRootFixture(t), Options{EmitJSONInspect: true})
	require.NoError(t, err)
	require.Len(t, files, 2)
	source := string(files[0].Content)
	jsonSource := string(files[1].Content)
	for _, fragment := range []string{
		"func (v *NodeView) pwkSeek_Node(index uint32) {",
		"func (v *NodeView) pwkFill(output *Node, decodeContext *pwkDecodeContext) {",
		"\t\tcursor.pwkSeek_Node(uint32(index))\n\t\tcursor.pwkFill(&table[index], decodeContext)\n",
		"\t\t\t\tchild.pwkSeek_Node(start + uint32(index))\n\t\t\t\tdecodeContext.fill_Node(&child, &slice[index])\n",
	} {
		assert.True(t, strings.Contains(source, fragment), "generated views lack %q", fragment)
	}
	assert.False(t, strings.Contains(source, "pwkGet_Node(uint32(index)).pwkFill"), "DecodeInto must not copy a root view per record")
	for _, fragment := range []string{
		"wire.AppendJSONRecordFromSchema(&pwkJSONSchema, &frame,",
		"v.index",
	} {
		assert.True(t, strings.Contains(jsonSource, fragment), "generated JSON lacks %q", fragment)
	}
}

func TestGeneratedJSONDepthCap(t *testing.T) {
	t.Parallel()
	files, err := generate(loadCyclicRootFixture(t), Options{EmitJSONInspect: true})
	require.NoError(t, err)
	require.Len(t, files, 2)
	jsonSource := string(files[1].Content)
	assert.True(t, strings.Contains(jsonSource, "wire.AppendJSONRecordFromSchema("), "AppendJSONLimits must delegate to wire JSON schema walker")
	assert.True(t, strings.Contains(jsonSource, "wire.AppendJSONFromSchema("), "inspection must delegate to wire JSON schema walker")
	assert.True(t, strings.Contains(jsonSource, "IsDepthNode: true"), "cyclic root must mark IsDepthNode")
}

func TestGeneratedCyclicRoot(t *testing.T) {
	t.Parallel()
	definition := loadCyclicRootFixture(t)
	files, err := generate(definition, Options{EmitJSONInspect: true, EmitTests: true})
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, definition.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "outline_behaviour_test.go"), cyclicRootSource(t, cyclicRootTestsFixture), 0o600))
	output := runGoTest(t, directory, "-count=1", "-v", "-run", "^TestOutline", "./...")
	assert.True(t, strings.Contains(output, "PASS"), "generated cyclic root tests did not pass:\n%s", output)
}

func TestGeneratedViewsCompileForSlablessUnionsAndLowercaseTypes(t *testing.T) {
	if testing.Short() {
		t.Skip("compiles generated code")
	}
	moduleDirectory := createTempConsumerModule(t)
	for name, body := range map[string]string{
		"unused_string_union": "type Unused union {\n\tText string = 1\n}\n\n@root\ntype Root record {\n\tX uint32\n}\n",
		"unused_bytes_union":  "type Unused union {\n\tData []byte = 1\n}\n\n@root\ntype Root record {\n\tX uint32\n}\n",
		"lowercase_types": "type v enum uint8 {\n\tA = 0\n}\n\ntype output struct {\n\tN uint16\n}\n\n" +
			"type index record {\n\tX v\n\tO output\n}\n\n@root\ntype Root record {\n\tB []v\n\tC v\n\tI index\n\tJ []index\n\tM map[string]v\n}\n",
	} {
		definition := parseAndVetInline(t, "package "+name+"\n\nschema "+name+"\n\n"+body)
		files, err := generate(definition, Options{EmitTests: true, EmitJSONInspect: true})
		require.NoError(t, err, name)
		writeGeneratedPackage(t, moduleDirectory, name, files)
	}
	runGoCommand(t, moduleDirectory, "vet", "./...")
}

func TestGeneratedDAGRecordAtChecksIndexInEveryBuild(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, dagIndexSchema)
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	assert.Contains(t, string(files[0].Content),
		"func (v *DocView) NodeAt(index int) NodeView {\n\tif uint(index) >= uint(v.sections[pwkSlot_Node].Count) {\n\t\tpanic(\"wire: index out of range\")\n\t}\n")
	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, definition.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "dag_index_test.go"), []byte(dagIndexTests), 0o600))
	runGoTest(t, directory, "-count=1", "./...")
	runGoTest(t, directory, "-tags", "safe", "-count=1", "./...")
}

const (
	slabOffsetsSchema = `
package slaboffsets_pwk

schema slaboffsets

@root
type Archive record {
	Title  string
	Notes  []string
	Main   []byte
	Chunks [][]byte
}
`
	slabOffsetsTests = `package slaboffsets_pwk

import (
	"bytes"
	"fmt"
	"reflect"
	"strings"
	"testing"

	"piko.sh/periwinkle/wire"
)

func slabDescriptorFlags(t *testing.T, frame []byte, sectionID uint16) uint8 {
	t.Helper()
	header, err := wire.ParseHeader(frame)
	if err != nil {
		t.Fatalf("ParseHeader: %v", err)
	}
	for index := range int(header.SectionCount) {
		descriptor, err := wire.ParseSectionDescriptor(frame[wire.HeaderSize+index*wire.SectionDescriptorSize:])
		if err != nil {
			t.Fatalf("ParseSectionDescriptor: %v", err)
		}
		if descriptor.ID == sectionID {
			return descriptor.Flags
		}
	}
	t.Fatalf("section %d missing", sectionID)
	return 0
}

func TestSlabOffsets16And32RoundTrip(t *testing.T) {
	small := Archive{
		Title:  "small-archive",
		Notes:  []string{"alpha", "beta", "gamma"},
		Main:   []byte("main-payload"),
		Chunks: [][]byte{{1, 2, 3}, {4, 5}},
	}
	largeNotes := make([]string, 300)
	for index := range largeNotes {
		largeNotes[index] = fmt.Sprintf("note-%04d-%s", index, strings.Repeat("x", 240))
	}
	large := Archive{
		Title:  "large-archive",
		Notes:  largeNotes,
		Main:   bytes.Repeat([]byte{0x5a}, 70<<10),
		Chunks: [][]byte{bytes.Repeat([]byte{0x11}, 64), bytes.Repeat([]byte{0x22}, 128)},
	}

	var encoder ArchiveEncoder
	var decoder ArchiveDecoder
	var destination Archive
	strict := wire.DefaultVerifyLimits(wire.WithStrictCanonical())

	for _, testCase := range []struct {
		name      string
		value     Archive
		wantFlags uint8
	}{
		{name: "offsets16", value: small, wantFlags: wire.SectionFlagOffsets16},
		{name: "offsets32", value: large, wantFlags: 0},
		{name: "offsets16_reused", value: small, wantFlags: wire.SectionFlagOffsets16},
	} {
		t.Run(testCase.name, func(t *testing.T) {
			frame, err := encoder.Encode(nil, &testCase.value)
			if err != nil {
				t.Fatalf("Encode: %v", err)
			}
			if got := slabDescriptorFlags(t, frame, wire.SectionIDStringSlab); got != testCase.wantFlags {
				t.Fatalf("StringSlab flags = %#x, want %#x", got, testCase.wantFlags)
			}
			if got := slabDescriptorFlags(t, frame, wire.SectionIDBlobSlab); got != testCase.wantFlags {
				t.Fatalf("BlobSlab flags = %#x, want %#x", got, testCase.wantFlags)
			}
			view, err := OpenArchive(frame, &strict)
			if err != nil {
				t.Fatalf("OpenArchive: %v", err)
			}
			if view.Title() != testCase.value.Title || !bytes.Equal(view.TitleBytes(), []byte(testCase.value.Title)) {
				t.Fatalf("Title mismatch")
			}
			if !bytes.Equal(view.Main(), testCase.value.Main) || !bytes.Equal(view.BlobBytes(view.MainReference()), testCase.value.Main) {
				t.Fatalf("Main blob mismatch")
			}
			if !bytes.Equal(view.StringBytes(view.TitleReference()), []byte(testCase.value.Title)) {
				t.Fatalf("StringBytes mismatch")
			}
			if !reflect.DeepEqual(view.Decode(), testCase.value) {
				t.Fatalf("Decode mismatch")
			}

			for _, mode := range []wire.StringMode{wire.CopyStrings, wire.PinStrings} {
				decoder.SetStrings(mode)
				view.DecodeInto(&destination, &decoder)
				if !reflect.DeepEqual(destination, testCase.value) {
					t.Fatalf("DecodeInto mode %v mismatch", mode)
				}
			}

			section, err := OpenArchiveSection(frame, RootArchiveSectionID, &strict)
			if err != nil {
				t.Fatalf("OpenArchiveSection: %v", err)
			}
			partial, ok := section.ArchiveAt(0)
			if !ok {
				t.Fatal("ArchiveAt(0) failed")
			}
			if title, ok := partial.Title(); !ok || title != testCase.value.Title {
				t.Fatalf("partial Title = (%q, %t)", title, ok)
			}
			if mainBlob, ok := partial.Main(); !ok || !bytes.Equal(mainBlob, testCase.value.Main) {
				t.Fatalf("partial Main mismatch, ok=%t", ok)
			}
			if rawString, ok := section.StringBytesAt(view.TitleReference()); !ok || string(rawString) != testCase.value.Title {
				t.Fatalf("partial StringBytesAt mismatch, ok=%t", ok)
			}
			if rawBlob, ok := section.BlobBytesAt(view.MainReference()); !ok || !bytes.Equal(rawBlob, testCase.value.Main) {
				t.Fatalf("partial BlobBytesAt mismatch, ok=%t", ok)
			}

			titleRef := view.TitleReference()
			detached := view.CloneStringSlab()
			clear(frame)
			if detached.String(titleRef) != testCase.value.Title {
				t.Fatalf("CloneStringSlab returned %q after clearing frame", detached.String(titleRef))
			}
		})
	}
}
`
)

func TestGeneratedSlabOffsets16And32(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, slabOffsetsSchema)
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, definition.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "slab_offsets_test.go"), []byte(slabOffsetsTests), 0o600))
	runGoTest(t, directory, "-count=1", "./...")
	runGoTest(t, directory, "-tags", "safe", "-count=1", "./...")
}
