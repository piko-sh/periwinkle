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
	"bytes"
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestGeneratedBlobFrameGrowth(t *testing.T) {
	t.Parallel()
	runEncodeProbeFixture(t, "blob_frame")
}

func TestBlobFramePrefillEligibility(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name, fields string
		want         bool
	}{
		{"one blob", "ID uint64\n\tLabel string\n\tBlob []byte", true},
		{"no blob", "ID uint64\n\tLabel string", false},
		{"two blobs", "Blob []byte\n\tExtra []byte", false},
		{"nested", "Blob []byte\n\tItems []Item", false},
		{"optional", "Blob []byte\n\tLabel ?string @nullable", false},
		{"wide", "Blob []byte\n\tA uint64\n\tB uint64\n\tC uint64\n\tD uint64\n\tE uint64\n\tF uint64\n\tG uint64\n\tH uint64", false},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			definition := parseAndVetInline(t, fmt.Sprintf(`package blobframe_pwk
schema blobframe

type Item record {
	ID uint64
}

@root
type Root record {
	%s
}
`, testCase.fields))
			files, err := generate(definition, Options{})
			require.NoError(t, err)
			require.Equal(t, testCase.want, bytes.Contains(files[0].Content, []byte("wire.GrowFrameWithBlob(")))
		})
	}
}

func TestGeneratedFixedFrame(t *testing.T) {
	t.Parallel()
	runEncodeProbeFixture(t, "fixed_frame")
}

func TestGeneratedCompactRoot(t *testing.T) {
	t.Parallel()
	directory := createTempConsumerModule(t)
	compactRootSchema := string(testdataSource(t, "encode", "compact_root.pwk"))
	fixtures := []struct {
		packageName string
		definition  string
		test        string
	}{
		{"compactprobe", compactRootSchema, "compact_root_test.go.txt"},
		{
			"compactnext",
			strings.Replace(compactRootSchema, "\tActive bool\n", "\tActive bool\n\tScale uint64 = 17 @since(1)\n", 1),
			"compact_root_lineage_test.go.txt",
		},
	}
	for _, fixture := range fixtures {
		definition := parseAndVetInline(t, fixture.definition)
		files, err := generate(definition, Options{PackageOverride: fixture.packageName})
		require.NoError(t, err)
		generated := writeGeneratedPackage(t, directory, fixture.packageName, files)
		copyTestdataFile(t, filepath.Join(generated, "compact_root_test.go"), "encode", fixture.test)
	}
	runGoCommand(t, directory, "test", "-count=1", "./...")
	runGoTest(t, directory, "-tags", "safe", "-count=1", "./...")
}
