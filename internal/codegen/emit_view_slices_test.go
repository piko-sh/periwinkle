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
	indexCheckSchema = `
package indexcheck_pwk

schema indexcheck

type Item record {
	Value uint32
}

@root
type Doc record {
	Numbers []uint32
	Names   []string
	Chunks  [][]byte
	Items   []Item
	Labels  map[string]string
	Counts  map[string]uint32
	Blobs   map[string][]byte
	ByName  map[string]Item
	Lists   map[string][]uint32
}
`
	indexCheckTests = `package indexcheck_pwk

import (
	"testing"
)

func requireIndexPanic(t *testing.T, name string, call func()) {
	t.Helper()
	defer func() {
		if recovered := recover(); recovered != "wire: index out of range" {
			t.Fatalf("%s: recovered %v, want the index check panic", name, recovered)
		}
	}()
	call()
}

func TestIndexedAccessorsCheckIndexInEveryBuild(t *testing.T) {
	frame, err := EncodeDoc(nil, &Doc{
		Numbers: []uint32{1, 2},
		Names:   []string{"a", "b"},
		Chunks:  [][]byte{{1}, {2}},
		Items:   []Item{{Value: 1}, {Value: 2}},
		Labels:  map[string]string{"a": "x", "b": "y"},
		Counts:  map[string]uint32{"a": 1, "b": 2},
		Blobs:   map[string][]byte{"a": {1}, "b": {2}},
		ByName:  map[string]Item{"a": {Value: 1}, "b": {Value: 2}},
		Lists:   map[string][]uint32{"a": {7, 8}, "b": {9}},
	})
	if err != nil {
		t.Fatalf("EncodeDoc: %v", err)
	}
	view, err := OpenDoc(frame, nil)
	if err != nil {
		t.Fatalf("OpenDoc: %v", err)
	}
	if view.NumbersAt(1) != 2 || view.NamesAt(1) != "b" || view.LabelsKeyAt(1) != "b" || view.ListsValueAt(1).ValueAt(0) != 9 {
		t.Fatalf("in-range accessors returned the wrong entries")
	}
	first := view.ListsValueAt(0)
	requireIndexPanic(t, "nested ValueAt past the first list", func() { _ = first.ValueAt(2) })
	for _, index := range []int{-1, 2} {
		requireIndexPanic(t, "NumbersAt", func() { _ = view.NumbersAt(index) })
		requireIndexPanic(t, "NamesAt", func() { _ = view.NamesAt(index) })
		requireIndexPanic(t, "ChunksAt", func() { _ = view.ChunksAt(index) })
		requireIndexPanic(t, "ItemsAt", func() { _ = view.ItemsAt(index) })
		requireIndexPanic(t, "LabelsKeyAt", func() { _ = view.LabelsKeyAt(index) })
		requireIndexPanic(t, "LabelsValueAt", func() { _ = view.LabelsValueAt(index) })
		requireIndexPanic(t, "CountsValueAt", func() { _ = view.CountsValueAt(index) })
		requireIndexPanic(t, "BlobsValueAt", func() { _ = view.BlobsValueAt(index) })
		requireIndexPanic(t, "ByNameValueAt", func() { _ = view.ByNameValueAt(index) })
		requireIndexPanic(t, "ListsValueAt", func() { _ = view.ListsValueAt(index) })
	}
}
`
)

func TestGeneratedIndexedAccessorsCheckIndexInEveryBuild(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, indexCheckSchema)
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	code := string(files[0].Content)
	require.NotContains(t, code, "wire.CheckIndex")
	require.Contains(t, code, "if uint(index) >= uint(binary.LittleEndian.Uint32(v.raw[4:])) {\n\t\tpanic(\"wire: index out of range\")\n\t}")
	require.Equal(t, 16, strings.Count(code, "panic(\"wire: index out of range\")"),
		"one check per slice reader and per map key and value reader, plus the blob map's reference reader and the nested list reader")

	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, definition.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "index_check_test.go"), []byte(indexCheckTests), 0o600))
	for _, tags := range []string{"", "safe"} {
		output := runGoTest(t, directory, "-tags", tags, "-count=1", "-v", "-run", "IndexedAccessorsCheckIndex", "./...")
		require.Contains(t, output, "--- PASS: TestIndexedAccessorsCheckIndexInEveryBuild", "tags %q", tags)
	}
}
