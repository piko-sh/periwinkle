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

package periwinkleinstrument_test

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"

	"rocqhopper.sh/rocqhopper/kit/instrument"
	"rocqhopper.sh/rocqhopper/kit/instrument/instrumenttest"

	"piko.sh/periwinkle/cmd/periwinkle-rh/periwinkleinstrument"
)

func TestWireLayoutConformance(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)
	baselines, err := periwinkleinstrument.RecordBaselines(t.Context(), root, "deadbeef", "test")
	require.NoError(t, err)
	require.Equal(t, 24, baselines.WireLayout.ShortHeaderSize)
	require.Equal(t, 16, baselines.WireLayout.SectionDescSize)
	require.Equal(t, uint16(0x0002), baselines.WireLayout.FlagCompactRoot)
	require.Equal(t, uint16(0x0004), baselines.WireLayout.FlagShortHeader)
	require.Equal(t, uint8(0x01), baselines.WireLayout.SectionFlagOffsets16)
	factBytes, err := periwinkleinstrument.EncodeWireLayoutFact(baselines.WireLayout)
	require.NoError(t, err)

	instrumenttest.Run(t, periwinkleinstrument.WireLayout{}, instrumenttest.Fixture{
		Tree: instrument.Tree{Root: root},
		Facts: map[string][]byte{
			periwinkleinstrument.WireLayoutFactKey: factBytes,
		},
	})
}

func TestWireLayoutDetectsViolations(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)

	writeFixtureFile(t, root, "wire/bad_unsafe.go", `package wire

import (
	"unsafe"
	"example.com/thirdparty/bad"
)

var _ = unsafe.Sizeof(0)
var _ = bad.Value
`)
	writeFixtureFile(t, root, "internal/extra/extra.go", "package extra\n")
	writeFixtureFile(t, root, "wire/header.go", `package wire

const (
	FormatVersionV1 uint16 = 2
	HeaderSize = 64
	ShortHeaderSize = 24
	SectionDescriptorSize = 16
	FlagHasChecksum uint16 = 0x0001
	FlagCompactRoot uint16 = 0x0004
	FlagShortHeader uint16 = 0x0004
	SectionFlagOffsets16 uint8 = 0x01
	SectionKindRecordTable uint8 = 1
	SectionKindStringSlab uint8 = 2
	SectionKindBlobSlab uint8 = 3
	SectionKindFixedVector uint8 = 4
	SectionIDStringSlab uint16 = 0
	SectionIDBlobSlab uint16 = 1
	SectionIDFirstSchema uint16 = 2
	SectionIDReservedMax uint16 = 0xFFFF
	alignMask uint64 = 7
	wordSize = 8
)

const magic = "PWK1"
`)

	subject := periwinkleinstrument.WireLayout{}
	result, err := subject.Run(t.Context(), &instrument.Inputs{
		Tree:  instrument.Tree{Root: root},
		Shape: "periwinkle-source",
	})
	require.NoError(t, err)
	require.Equal(t, instrument.StatusRefuted, result.Status)

	codes := make(map[string]int)
	for index := range result.Findings {
		codes[result.Findings[index].Code]++
	}
	require.Equal(t, 1, codes["forbidden-unsafe-import"])
	require.Equal(t, 1, codes["leaf-non-stdlib-import"])
	require.Equal(t, 3, codes["wire-constant-drift"])
	require.Equal(t, 1, codes["missing-goleak-test"])

	var textOutput bytes.Buffer
	require.NoError(t, subject.RenderText(&textOutput, result, instrument.RenderOptions{Verbose: true}))
	require.Contains(t, textOutput.String(), "periwinkle.wire-layout:")
	require.Contains(t, textOutput.String(), "forbidden-unsafe-import")
	require.Contains(t, textOutput.String(), "constant FlagCompactRoot is 0x0004, want 0x0002")
}

func TestWireLayoutSupportsRejectsNonPeriwinkleTree(t *testing.T) {
	t.Parallel()
	support := (periwinkleinstrument.WireLayout{}).Supports(t.Context(), instrument.Tree{Root: t.TempDir()})
	require.False(t, support.OK)
	require.NotEmpty(t, support.Reason)
}

func TestWireLayoutEvaluatesIotaAndConstantExpressions(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)

	writeFixtureFile(t, root, "wire/header.go", `package wire

const (
	FormatVersionV1 uint16 = 1
	wordSize = 1 << 3
	alignMask uint64 = wordSize - 1
	ShortHeaderSize = wordSize * 3
	HeaderSize = ShortHeaderSize * 2
	SectionDescriptorSize = HeaderSize - ShortHeaderSize - wordSize
)

const (
	FlagHasChecksum uint16 = 1 << iota
	FlagCompactRoot
	FlagShortHeader
)

const (
	SectionFlagOffsets16 uint8 = 1 << iota
)

const (
	SectionKindRecordTable uint8 = iota + 1
	SectionKindStringSlab
	SectionKindBlobSlab
	SectionKindFixedVector
)

const (
	SectionIDStringSlab uint16 = iota
	SectionIDBlobSlab
	SectionIDFirstSchema
	SectionIDReservedMax uint16 = (1 << 16) - 1
)

const magic = "PWK1"
`)

	result, err := (periwinkleinstrument.WireLayout{}).Run(t.Context(), &instrument.Inputs{
		Tree:  instrument.Tree{Root: root},
		Shape: "periwinkle-source",
	})
	require.NoError(t, err)
	require.Equal(t, instrument.StatusMeasured, result.Status, "unexpected findings: %+v", result.Findings)
	require.Empty(t, result.Findings)
}

func TestWireLayoutRejectsMissingConstantAndStubGoleak(t *testing.T) {
	t.Parallel()
	t.Run("missing constant", func(t *testing.T) {
		t.Parallel()
		root := fixtureTree(t)
		writeFixtureFile(t, root, "wire/limits.go", "package wire\n")
		_, err := (periwinkleinstrument.WireLayout{}).Run(t.Context(), &instrument.Inputs{
			Tree:  instrument.Tree{Root: root},
			Shape: "periwinkle-source",
		})
		require.ErrorContains(t, err, "missing wire constant MaxWireBytesV1")
	})

	t.Run("stub goleak_test.go", func(t *testing.T) {
		t.Parallel()
		root := fixtureTree(t)
		writeFixtureFile(t, root, "wire/goleak_test.go", `package wire_test

import "testing"

func TestMain(m *testing.M) {
	_ = m.Run()
}
`)
		result, err := (periwinkleinstrument.WireLayout{}).Run(t.Context(), &instrument.Inputs{
			Tree:  instrument.Tree{Root: root},
			Shape: "periwinkle-source",
		})
		require.NoError(t, err)
		require.Equal(t, instrument.StatusRefuted, result.Status)
		require.Len(t, result.Findings, 1)
		require.Equal(t, "missing-goleak-test", result.Findings[0].Code)
		require.Equal(t, "wire", result.Findings[0].Subject)
	})
}

func writeFixtureFile(t *testing.T, root, relativePath, content string) {
	t.Helper()
	fullPath := filepath.Join(root, filepath.FromSlash(relativePath))
	require.NoError(t, os.MkdirAll(filepath.Dir(fullPath), 0o755))
	require.NoError(t, os.WriteFile(fullPath, []byte(content), 0o600))
}

func fixtureTree(t *testing.T) string {
	t.Helper()
	root := t.TempDir()

	const validGoleakTest = "package %s\n\nimport (\n\t\"testing\"\n\n\t\"go.uber.org/goleak\"\n)\n\nfunc TestMain(m *testing.M) {\n\tgoleak.VerifyTestMain(m)\n}\n"

	writeFixtureFile(t, root, "go.mod", "module piko.sh/periwinkle\n\ngo 1.27.0\n")
	writeFixtureFile(t, root, "doc.go", "//rocq:ensures result >= 0\npackage periwinkle\n\nfunc SampleExport() int { return 1 }\n")
	writeFixtureFile(t, root, "goleak_test.go", fmt.Sprintf(validGoleakTest, "periwinkle_test"))

	writeFixtureFile(t, root, "wire/header.go", `package wire

const (
	FormatVersionV1 uint16 = 1
	HeaderSize = 48
	ShortHeaderSize = 24
	SectionDescriptorSize = 16
	FlagHasChecksum uint16 = 0x0001
	FlagCompactRoot uint16 = 0x0002
	FlagShortHeader uint16 = 0x0004
	SectionFlagOffsets16 uint8 = 0x01
	SectionKindRecordTable uint8 = 1
	SectionKindStringSlab uint8 = 2
	SectionKindBlobSlab uint8 = 3
	SectionKindFixedVector uint8 = 4
	SectionIDStringSlab uint16 = 0
	SectionIDBlobSlab uint16 = 1
	SectionIDFirstSchema uint16 = 2
	SectionIDReservedMax uint16 = 0xFFFF
	alignMask uint64 = 7
	wordSize = 8
)

const magic = "PWK1"
`)
	writeFixtureFile(t, root, "wire/limits.go", `package wire

const (
	MaxWireBytesV1 uint64 = 0x7FFFFFF8
)
`)
	writeFixtureFile(t, root, "wire/string_unsafe.go", `//go:build !safe

package wire

import "unsafe"

func BytesToStringPinned(data []byte) string {
	return unsafe.String(unsafe.SliceData(data), len(data))
}
`)
	writeFixtureFile(t, root, "wire/goleak_test.go", fmt.Sprintf(validGoleakTest, "wire_test"))

	writeFixtureFile(t, root, "internal/schema/schema.go", `package schema

import "fmt"

type Schema struct{}

func (s *Schema) Label() string { return fmt.Sprint(s) }
`)
	writeFixtureFile(t, root, "internal/schema/goleak_test.go", fmt.Sprintf(validGoleakTest, "schema_test"))

	writeFixtureFile(t, root, "internal/parser/testdata/schemas/sample.pwk", `package sample_pwk

schema sample

@root
type Item record {
	ID   uint64
	Name string
}
`)

	return root
}
