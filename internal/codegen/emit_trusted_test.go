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

const (
	trustedFullSchema = `package library_pwk

schema library

@sorted_by(DocID)
type Posting struct {
	DocID uint32
	Freq  uint16
	Flags uint16
}

type Marker union {
	Number uint32 = 1
	Label  string = 2
}

type Chapter record {
	Title string
	Pages []uint32
	Notes []byte
}

@tree
type Section record {
	Heading  string
	Marker   Marker
	Children []Section
}

@root
type Book record {
	Title    string
	Postings []Posting
	Chapters []Chapter
	Cover    []byte
	Meta     value
	Tags     map[string]uint32
	Outline  ?Section
}
`
	trustedFullRuntimeTest = `package library_pwk

import (
	"bytes"
	"testing"

	"piko.sh/periwinkle/wire"
)

func sampleBook() Book {
	return Book{
		Title:    "Periwinkle",
		Postings: []Posting{{DocID: 3, Freq: 1}, {DocID: 1, Freq: 2}},
		Chapters: []Chapter{
			{Title: "One", Pages: []uint32{1, 2, 3}, Notes: []byte{9, 8}},
			{Title: "Two", Pages: []uint32{4}, Notes: nil},
		},
		Cover: []byte{0xca, 0xfe},
		Meta: wire.MapValue(map[string]wire.Value{
			"list": wire.ListValue(wire.IntValue(1), wire.StringValue("two")),
			"flag": wire.BoolValue(true),
		}),
		Tags: map[string]uint32{"a": 1, "b": 2},
		Outline: &Section{
			Heading: "Top",
			Marker:  MarkerLabel{Value: "i"},
			Children: []Section{
				{Heading: "Left", Marker: MarkerNumber{Value: 1}},
				{Heading: "Right", Marker: MarkerNumber{Value: 2}, Children: []Section{{Heading: "Leaf", Marker: MarkerNumber{Value: 3}}}},
			},
		},
	}
}

func TestTrustedFullMatchesVerifiedView(t *testing.T) {
	input := sampleBook()
	frame, err := EncodeBook(nil, &input)
	if err != nil {
		t.Fatalf("EncodeBook: %v", err)
	}
	verified, err := OpenBook(frame, nil)
	if err != nil {
		t.Fatalf("OpenBook: %v", err)
	}
	trusted, err := OpenBookTrustedFull(frame, nil)
	if err != nil {
		t.Fatalf("OpenBookTrustedFull: %v", err)
	}
	if trusted.Title() != verified.Title() || !bytes.Equal(trusted.Cover(), verified.Cover()) || trusted.ChaptersLen() != 2 {
		t.Fatalf("trusted view differs: %q %x %d", trusted.Title(), trusted.Cover(), trusted.ChaptersLen())
	}
	verifiedJSON, err := verified.MarshalJSON()
	if err != nil {
		t.Fatalf("verified MarshalJSON: %v", err)
	}
	trustedJSON, err := trusted.MarshalJSON()
	if err != nil {
		t.Fatalf("trusted MarshalJSON: %v", err)
	}
	if !bytes.Equal(verifiedJSON, trustedJSON) {
		t.Fatalf("JSON differs:\nverified: %s\ntrusted:  %s", verifiedJSON, trustedJSON)
	}
}

func TestTrustedFullRejectsDamagedFrames(t *testing.T) {
	input := sampleBook()
	frame, err := EncodeBook(nil, &input)
	if err != nil {
		t.Fatalf("EncodeBook: %v", err)
	}
	for position := range frame {
		for _, mask := range []byte{0x01, 0x80, 0xff} {
			damaged := bytes.Clone(frame)
			damaged[position] ^= mask
			if message := readTrustedBook(damaged); message != "" {
				t.Fatalf("byte %d xor %#x: %s", position, mask, message)
			}
		}
	}
	for length := range len(frame) {
		if message := readTrustedBook(frame[:length]); message != "" {
			t.Fatalf("truncated to %d bytes: %s", length, message)
		}
	}
}

func readTrustedBook(frame []byte) (message string) {
	defer func() {
		if recovered := recover(); recovered != nil {
			message = "panic: " + stringOf(recovered)
		}
	}()
	view, err := OpenBookTrustedFull(frame, nil)
	if err != nil {
		return ""
	}
	_ = view.Decode()
	_, _ = view.MarshalJSON()
	return ""
}

func stringOf(value any) string {
	if err, ok := value.(error); ok {
		return err.Error()
	}
	if text, ok := value.(string); ok {
		return text
	}
	return "unknown panic"
}
`
	trustedFullAllocationTest = `package posting_pwk

import "testing"

func TestTrustedFullDoesNotAllocate(t *testing.T) {
	input := samplePostingIndex()
	frame, err := EncodeIndex(nil, &input)
	if err != nil {
		t.Fatalf("EncodeIndex: %v", err)
	}
	allocations := testing.AllocsPerRun(100, func() {
		view, openErr := OpenIndexTrustedFull(frame, nil)
		if openErr != nil || view.PostingsLen() != 3 {
			t.Fatal(openErr)
		}
	})
	if allocations != 0 {
		t.Fatalf("OpenIndexTrustedFull allocations = %v, want 0", allocations)
	}
}
`
)

func TestGeneratedTrustedFullOpen(t *testing.T) {
	t.Parallel()
	directory := createTempConsumerModule(t)

	libraryFiles, err := generate(parseAndVetInline(t, trustedFullSchema), Options{EmitJSONInspect: true})
	require.NoError(t, err)
	libraryDirectory := writeGeneratedPackage(t, directory, "library", libraryFiles)
	require.NoError(t, os.WriteFile(filepath.Join(libraryDirectory, "trusted_runtime_test.go"), []byte(trustedFullRuntimeTest), 0o600))

	postingFiles, err := generate(parseAndVetInline(t, sortedPostingSchema), Options{})
	require.NoError(t, err)
	postingDirectory := writeGeneratedPackage(t, directory, "posting", postingFiles)
	require.NoError(t, os.WriteFile(filepath.Join(postingDirectory, "posting_runtime_test.go"), []byte(sortedPostingRuntimeTest), 0o600))
	require.NoError(t, os.WriteFile(filepath.Join(postingDirectory, "trusted_runtime_test.go"), []byte(trustedFullAllocationTest), 0o600))

	runGoTest(t, directory, "./...")
}
