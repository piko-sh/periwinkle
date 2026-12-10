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
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"

	"rocqhopper.sh/rocqhopper/kit/instrument"
	"rocqhopper.sh/rocqhopper/kit/instrument/instrumenttest"

	"piko.sh/periwinkle/cmd/periwinkle-rh/periwinkleinstrument"
)

func TestDependencyClosureConformance(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)

	instrumenttest.Run(t, periwinkleinstrument.DependencyClosure{}, instrumenttest.Fixture{
		Tree: instrument.Tree{Root: root},
	})
}

func TestDependencyClosureDetectsViolations(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)

	writeFixtureFile(t, root, "wire/bad_dep.go", `package wire

import (
	"unsafe"
	"example.com/thirdparty/evil"
	"piko.sh/periwinkle/internal/schema"
)

var _ = unsafe.Sizeof(0)
var _ = evil.Value
var _ = schema.Schema{}
`)
	writeFixtureFile(t, root, "wire/string_unsafe.go", `//go:build !safe && !(js && wasm)

package wire

import "unsafe"

func BytesToStringPinned(data []byte) string {
	return unsafe.String(unsafe.SliceData(data), len(data))
}
`)
	writeFixtureFile(t, root, "cmd/periwinkle/go.mod", "module piko.sh/periwinkle/cmd/periwinkle\n\ngo 1.27.0\n")
	writeFixtureFile(t, root, "cmd/periwinkle/main.go", `package main

import "example.com/forbidden/cli"

var _ = cli.Run
`)
	writeFixtureFile(t, root, "facade_test.golden.yaml", "periwinkle:\n    types: []\n")

	subject := periwinkleinstrument.DependencyClosure{}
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
	require.Equal(t, 1, codes["external-dependency-root"])
	require.Equal(t, 1, codes["external-dependency-cli"])
	require.Equal(t, 1, codes["dag-violation"])
	require.Equal(t, 2, codes["unsafe-build-tag-drift"])
	require.Equal(t, 1, codes["facade-drift"])

	var textOutput bytes.Buffer
	require.NoError(t, subject.RenderText(&textOutput, result, instrument.RenderOptions{Verbose: true}))
	require.Contains(t, textOutput.String(), "periwinkle.dependency-closure:")
	require.Contains(t, textOutput.String(), "dag-violation")
}

func TestDependencyClosureRequiresActiveUnsafeConstraint(t *testing.T) {
	t.Parallel()
	for name, prefix := range map[string]string{
		"block comment":      "/*\n//go:build !safe\n*/",
		"two constraints":    "//go:build linux\n//go:build !safe",
		"missing constraint": "//go:build linux",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			root := fixtureTree(t)
			writeFixtureFile(t, root, "wire/string_unsafe.go", prefix+"\n\npackage wire\n\nimport \"unsafe\"\n\nvar _ = unsafe.Sizeof(0)\n")
			result, err := (periwinkleinstrument.DependencyClosure{}).Run(t.Context(), &instrument.Inputs{
				Tree: instrument.Tree{Root: root},
			})
			require.NoError(t, err)
			require.Equal(t, instrument.StatusRefuted, result.Status)
			require.Len(t, result.Findings, 1)
			require.Equal(t, "unsafe-build-tag-drift", result.Findings[0].Code)
		})
	}
}

func TestDependencyClosureOptionalInputs(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)
	result, err := (periwinkleinstrument.DependencyClosure{}).Run(t.Context(), &instrument.Inputs{
		Tree: instrument.Tree{Root: root},
	})
	require.NoError(t, err)
	require.Equal(t, result.Units-2, result.Covered)
	require.NoError(t, os.Mkdir(filepath.Join(root, "facade_test.golden.yaml"), 0o700))
	_, err = (periwinkleinstrument.DependencyClosure{}).Run(t.Context(), &instrument.Inputs{
		Tree: instrument.Tree{Root: root},
	})
	require.ErrorContains(t, err, "expected regular file")
}

func TestDependencyClosureInternalSelector(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)
	writeFixtureFile(t, root, "exposed.go", `package periwinkle

import model "piko.sh/periwinkle/internal/schema"

type Published struct { *model.Schema }
`)
	result, err := (periwinkleinstrument.DependencyClosure{}).Run(t.Context(), &instrument.Inputs{
		Tree: instrument.Tree{Root: root},
	})
	require.NoError(t, err)
	require.Equal(t, instrument.StatusRefuted, result.Status)
	require.Len(t, result.Findings, 1)
	finding := result.Findings[0]
	require.Equal(t, "facade-drift", finding.Code)
	require.Equal(t, "exposed.go", finding.File)
	require.Equal(t, 5, finding.Line)
	require.Contains(t, finding.Message, "model.Schema")
}

func TestDependencyClosureChecksWireDigestFacade(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)
	writeFixtureFile(t, root, "wire/digest/digest.go", `package digest

type Digest [32]byte

func Zero() Digest { return Digest{} }
`)
	writeFixtureFile(t, root, "wire/digest/goleak_test.go", "package digest_test\n")
	writeFixtureFile(t, root, "facade_test.golden.yaml", `periwinkle:
    types: []
    functions:
        - func SampleExport() int
    methods: []
    vars: []
    consts: []
wire:
    types: []
    functions:
        - func BytesToStringPinned(data []byte) string
    methods: []
    vars: []
    consts:
        - FlagCompactRoot uint16
        - FlagHasChecksum uint16
        - FlagShortHeader uint16
        - FormatVersionV1 uint16
        - HeaderSize
        - MaxWireBytesV1 uint64
        - SectionDescriptorSize
        - SectionFlagOffsets16 uint8
        - SectionIDBlobSlab uint16
        - SectionIDFirstSchema uint16
        - SectionIDReservedMax uint16
        - SectionIDStringSlab uint16
        - SectionKindBlobSlab uint8
        - SectionKindFixedVector uint8
        - SectionKindRecordTable uint8
        - SectionKindStringSlab uint8
        - ShortHeaderSize
wire/digest:
    types:
        - Digest [32]byte
    functions:
        - func Zero() Digest
    methods: []
    vars: []
    consts: []
`)
	result, err := (periwinkleinstrument.DependencyClosure{}).Run(t.Context(), &instrument.Inputs{
		Tree:  instrument.Tree{Root: root},
		Shape: "periwinkle-source",
	})
	require.NoError(t, err)
	require.Equal(t, instrument.StatusMeasured, result.Status, "unexpected findings: %+v", result.Findings)
	require.Empty(t, result.Findings)

	writeFixtureFile(t, root, "wire/digest/digest.go", `package digest

type Digest [32]byte

func Zero() Digest { return Digest{} }
func Extra() int   { return 1 }
`)
	drifted, err := (periwinkleinstrument.DependencyClosure{}).Run(t.Context(), &instrument.Inputs{
		Tree:  instrument.Tree{Root: root},
		Shape: "periwinkle-source",
	})
	require.NoError(t, err)
	require.Equal(t, instrument.StatusRefuted, drifted.Status)
	require.Len(t, drifted.Findings, 1)
	require.Equal(t, "facade-drift", drifted.Findings[0].Code)
}

func TestDependencyClosureAuditsAssemblyAndCompoundUnsafeBuildTags(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)

	writeFixtureFile(t, root, "wire/safe_build_unsafe.go", "//go:build !safe\n\npackage wire\n\nconst SafeBuild = false\n")
	writeFixtureFile(t, root, "wire/scalar_vector_unsafe.go", "//go:build !safe && !purego && amd64\n\npackage wire\n")
	writeFixtureFile(t, root, "wire/asm_utf8_amd64.s", "//go:build !safe && !purego && amd64\n\nTEXT ·stub(SB),0,$0\n\tRET\n")
	writeFixtureFile(t, root, "zstd/go.mod", "module piko.sh/periwinkle/zstd\n\ngo 1.27.0\n")
	writeFixtureFile(t, root, "zstd/delta_amd64.go", "//go:build !safe && !purego && amd64\n\npackage zstd\n")
	writeFixtureFile(t, root, "zstd/asm_delta_amd64.s", "//go:build !safe && !purego && amd64\n\nTEXT ·stub(SB),0,$0\n\tRET\n")

	clean, err := (periwinkleinstrument.DependencyClosure{}).Run(t.Context(), &instrument.Inputs{
		Tree:  instrument.Tree{Root: root},
		Shape: "periwinkle-source",
	})
	require.NoError(t, err)
	require.Equal(t, instrument.StatusMeasured, clean.Status, "unexpected findings: %+v", clean.Findings)

	writeFixtureFile(t, root, "wire/scalar_vector_unsafe.go", "//go:build !purego && amd64\n\npackage wire\n")
	writeFixtureFile(t, root, "wire/asm_utf8_amd64.s", "//go:build !safe && amd64\n\nTEXT ·stub(SB),0,$0\n\tRET\n")
	writeFixtureFile(t, root, "zstd/delta_amd64.go", "//go:build !safe && amd64\n\npackage zstd\n")
	writeFixtureFile(t, root, "zstd/asm_delta_amd64.s", "//go:build amd64\n\nTEXT ·stub(SB),0,$0\n\tRET\n")

	drifted, err := (periwinkleinstrument.DependencyClosure{}).Run(t.Context(), &instrument.Inputs{
		Tree:  instrument.Tree{Root: root},
		Shape: "periwinkle-source",
	})
	require.NoError(t, err)
	require.Equal(t, instrument.StatusRefuted, drifted.Status)
	require.Len(t, drifted.Findings, 4)
	for _, finding := range drifted.Findings {
		require.Equal(t, "unsafe-build-tag-drift", finding.Code)
	}
}
