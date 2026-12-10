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
	"strconv"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	pwkparser "piko.sh/periwinkle/internal/parser"
)

func TestCompatibleVerificationReadsEveryRevisionCheckAccepts(t *testing.T) {
	if testing.Short() {
		t.Skip("compiles generated code")
	}
	oldDefinition, err := pwkparser.Parse("old.pwk", testdataSource(t, "verify", "compatible_reference_v1.pwk"))
	require.NoError(t, err)
	newDefinition, err := pwkparser.Parse("new.pwk", testdataSource(t, "verify", "compatible_reference_v2.pwk"))
	require.NoError(t, err)
	require.Empty(t, compatibility.Vet(oldDefinition))
	require.Empty(t, compatibility.Vet(newDefinition))
	require.Empty(t, compatibility.Check(oldDefinition, newDefinition))

	moduleDirectory := createTempConsumerModule(t)
	oldFiles, err := generate(oldDefinition, Options{PackageOverride: "oldrev"})
	require.NoError(t, err)
	newFiles, err := generate(newDefinition, Options{PackageOverride: "newrev"})
	require.NoError(t, err)
	writeGeneratedPackage(t, moduleDirectory, "oldrev", oldFiles)
	writeGeneratedPackage(t, moduleDirectory, "newrev", newFiles)
	writeConsumerTest(t, moduleDirectory, "compatible_reference_test.go.txt")
	runGoCommand(t, moduleDirectory, "test", "-mod=mod", "-count=1", "./consumer/")
}

func TestRecordVerificationSkipsOnlyUncheckedLayouts(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		field string
		check bool
	}{
		{"X uint64", false},
		{"X [2]uint32", false},
		{"X float64 @raw_ieee754", false},
		{"X uint32", true},
		{"X bool", true},
		{"X float64", true},
		{"X uint64 @deprecated", true},
		{"X ?uint64", true},
		{"X uint64\nY float64 @since(1)", true},
		{"X string", true},
	}
	for _, testCase := range testCases {
		t.Run(testCase.field, func(t *testing.T) {
			definition := parseAndVetInline(t, `package sample
schema sample
type Item record {
	`+testCase.field+`
}
@root
type Root record {
	Items []Item
}
`)
			files, err := generate(definition, Options{})
			require.NoError(t, err)
			source := string(files[0].Content)
			require.Equal(t, testCase.check, strings.Contains(source, "func pwkVerifyRecord_Item("))
			require.Contains(t, source, "func pwkVerifyRecord_Root(")
		})
	}
}

func TestGroupedRecordChecksRequireOnlyStringBoundsAndPadding(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		fields string
		group  bool
	}{
		{"Name string", true},
		{"Name string\nDuration uint64\nCount uint32", true},
		{"Name string\nValue float64 @raw_ieee754", true},
		{"Name string\nFlag bool", false},
		{"Name string\nValue float64", false},
		{"Name string\nBytes []byte", false},
		{"Name string\nNext string @since(1)", false},
		{"Name ?string", true},
		{"Name ?string @nullable", false},
		{"Name string\nLegacy string @deprecated", false},
		{"Name string\nOther string\nA string\nB string\nC string", false},
	}
	for _, testCase := range testCases {
		t.Run(testCase.fields, func(t *testing.T) {
			definition := parseAndVetInline(t, `package sample
schema sample
type Item record {
	`+testCase.fields+`
}
@root
type Root record {
	Items []Item
}
`)
			files, err := generate(definition, Options{})
			require.NoError(t, err)
			require.Equal(t, testCase.group, strings.Contains(string(files[0].Content), "wire.VerifyStringRecords"))
		})
	}
}

func TestGroupedRecordVectorLayouts(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name   string
		fields string
		stride string
		masks  string
	}{
		{"whole-word padding", "ID uint64\nName string\nLabel string\nCode uint32", "24", "3195660, 8521760"},
		{"partial-word padding", "Name string\nData [5]uint8", "16", ""},
		{"stride that does not divide a block", "Name string\nData [32]uint8", "40", ""},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			definition := parseAndVetInline(t, `package sample
schema sample
type Item record {
	`+testCase.fields+`
}
@root
type Root record {
	Items []Item
}
`)
			files, err := generate(definition, Options{})
			require.NoError(t, err)
			source := string(files[0].Content)
			require.Contains(t, source, "wire.VerifyStringRecords")
			require.Contains(t, source, "Stride: "+testCase.stride)
			if testCase.masks == "" {
				require.NotContains(t, source, "BoundedMask:")
			} else {
				require.Contains(t, source, "BoundedMask: 3195660")
				require.Contains(t, source, "PaddingMask: 8521760")
			}
		})
	}
}

func TestCompatibleVerificationKeepsOwnershipBounds(t *testing.T) {
	if testing.Short() {
		t.Skip("compiles generated code")
	}
	definition := parseAndVetInline(t, `package own

schema own

type Kid record {
	X uint64
}

@root
type Root record {
	First  []Kid
	Second []Kid
}
`)
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	moduleDirectory := createTempConsumerModule(t)
	writeGeneratedPackage(t, moduleDirectory, "own", files)
	writeConsumerTest(t, moduleDirectory, "ownership_bounds_test.go.txt")
	runGoCommand(t, moduleDirectory, "test", "-mod=mod", "-count=1", "./consumer/")
}

func writeConsumerTest(t *testing.T, moduleDirectory, fixture string) {
	t.Helper()
	consumerDirectory := filepath.Join(moduleDirectory, "consumer")
	require.NoError(t, os.MkdirAll(consumerDirectory, 0o750))
	copyTestdataFile(t, filepath.Join(consumerDirectory, "consumer_test.go"), "verify", fixture)
}

func TestCompatibleVerificationReadsTreeRevisions(t *testing.T) {
	if testing.Short() {
		t.Skip("compiles generated code")
	}
	oldDefinition := parseAndVetInline(t, string(testdataSource(t, "verify", "tree_revision_v1.pwk")))
	newDefinition := parseAndVetInline(t, string(testdataSource(t, "verify", "tree_revision_v2.pwk")))
	require.Empty(t, compatibility.Check(oldDefinition, newDefinition))

	moduleDirectory := createTempConsumerModule(t)
	oldFiles, err := generate(oldDefinition, Options{PackageOverride: "oldrev"})
	require.NoError(t, err)
	newFiles, err := generate(newDefinition, Options{PackageOverride: "newrev"})
	require.NoError(t, err)
	writeGeneratedPackage(t, moduleDirectory, "oldrev", oldFiles)
	writeGeneratedPackage(t, moduleDirectory, "newrev", newFiles)
	writeConsumerTest(t, moduleDirectory, "tree_revision_test.go.txt")
	runGoCommand(t, moduleDirectory, "test", "-mod=mod", "-count=1", "./consumer/")
}

func TestMalformedFramesAndResourceLimits(t *testing.T) {
	moduleDirectory := createTempConsumerModule(t)

	for _, name := range []string{"bytecode.pwk", "collection.pwk", "template_ast.pwk", "search_index.pwk", "telemetry.pwk"} {
		definition := loadAndVetFixture(t, name)
		files, err := generate(definition, Options{EmitTests: false})
		require.NoError(t, err)
		writeGeneratedPackage(t, moduleDirectory, definition.Package, files)
	}

	sectionSchema := parseAndVetInline(t, string(testdataSource(t, "verify", "security_sections.pwk")))
	sectionFiles, err := generate(sectionSchema, Options{EmitTests: false})
	require.NoError(t, err)
	writeGeneratedPackage(t, moduleDirectory, sectionSchema.Package, sectionFiles)

	securityDirectory := filepath.Join(moduleDirectory, "sectests")
	require.NoError(t, os.MkdirAll(securityDirectory, 0o750))
	legacyOffset := -1
	bitmaskOffset := -1
	if rootRecord, found := sectionSchema.RootRecord(); found {
		if len(rootRecord.Epochs) > 0 && rootRecord.Epochs[0].BitmaskSize > 0 {
			bitmaskOffset = int(rootRecord.Epochs[0].BitmaskOffset)
		}
		for index := range rootRecord.Fields {
			if rootRecord.Fields[index].Name == "Legacy" {
				legacyOffset = int(rootRecord.Fields[index].Layout.Offset)
			}
		}
	}
	require.GreaterOrEqual(t, legacyOffset, 0, "SecRoot.Legacy has no layout")
	require.GreaterOrEqual(t, bitmaskOffset, 0, "SecRoot epoch 0 has no bitmask")
	matrixSource := strings.Replace(string(testdataSource(t, "verify", "security_matrix_test.go.txt")), "const secRootLegacyOffset = 0", "const secRootLegacyOffset = "+strconv.Itoa(legacyOffset), 1)
	matrixSource = strings.Replace(matrixSource, "const secRootBitmaskOffset = 0", "const secRootBitmaskOffset = "+strconv.Itoa(bitmaskOffset), 1)
	require.NoError(t, os.WriteFile(filepath.Join(securityDirectory, "security_matrix_test.go"), []byte(matrixSource), 0o600))

	runGoTest(t, moduleDirectory, "-v", "-count=1", "./sectests")
	runGoTest(t, moduleDirectory, "-v", "-tags", "safe", "-count=1", "./sectests")
}

func TestGeneratedStrictSIMDBitsetBoundaries(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, string(testdataSource(t, "verify", "strict_simd.pwk")))
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	source := string(files[0].Content)
	require.Contains(t, source, "wire.VerifyStringRecords")
	require.Contains(t, source, "BoundedMask:")

	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, definition.Package, files)
	copyTestdataFile(t, filepath.Join(generated, "strict_simd_test.go"), "verify", "strict_simd_test.go.txt")
	runGoTest(t, directory, "-count=1", "./...")
	runGoTest(t, directory, "-tags", "safe", "-count=1", "./...")
}
