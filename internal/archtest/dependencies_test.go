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

package archtest_test

import (
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/archtest"
)

func TestPackageNames(t *testing.T) {
	t.Parallel()
	names := archtest.PackageNames()
	require.IsIncreasing(t, names)
	require.Contains(t, names, archtest.WirePath)
	names[0] = "changed"
	require.NotContains(t, archtest.PackageNames(), "changed")
}

func TestAllowsImport(t *testing.T) {
	t.Parallel()
	const (
		schema  = archtest.ModulePath + "/internal/schema"
		parser  = archtest.ModulePath + "/internal/parser"
		codegen = archtest.ModulePath + "/internal/codegen"
	)
	testCases := []struct {
		name       string
		importer   string
		dependency string
		allowed    bool
	}{
		{"facade imports the parser", archtest.ModulePath, parser, true},
		{"facade does not import wire", archtest.ModulePath, archtest.WirePath, false},
		{"schema imports allowed standard packages", schema, "encoding/binary", true},
		{"schema does not import the facade", schema, archtest.ModulePath, false},
		{"parser imports schema", parser, schema, true},
		{"parser does not import codegen", parser, codegen, false},
		{"codegen imports wire", codegen, archtest.WirePath, true},
		{"codegen does not import itself", codegen, codegen, false},
		{"wire does not import external modules", archtest.WirePath, "example.org/dependency", false},
		{"wire does not import cgo", archtest.WirePath, "C", false},
		{"wire does not import an empty path", archtest.WirePath, "", false},
		{"unknown importer is refused", "unknown", "fmt", false},
		{"CLI imports the facade", archtest.CLIPath, archtest.ModulePath, true},
		{"CLI imports wire", archtest.CLIPath, archtest.WirePath, true},
		{"CLI does not import internal packages", archtest.CLIPath, parser, false},
		{"CLI imports safedisk", archtest.CLIPath, "piko.sh/safedisk", true},
		{"CLI does not import safedisk subpackages", archtest.CLIPath, "piko.sh/safedisk/other", false},
		{"CLI does not import unsafe", archtest.CLIPath, "unsafe", false},
		{"CLI imports flag", archtest.CLIPath, "flag", true},
		{"CLI does not import plugin", archtest.CLIPath, "plugin", false},
		{"CLI does not import net/http", archtest.CLIPath, "net/http", false},
		{"wire does not import unsafe", archtest.WirePath, "unsafe", false},
		{"wire imports encoding/binary", archtest.WirePath, "encoding/binary", true},
		{"wire does not import net", archtest.WirePath, "net", false},
		{"wire does not import os/exec", archtest.WirePath, "os/exec", false},
		{"wire does not import encoding/json", archtest.WirePath, "encoding/json", false},
		{"digest does not import reflect", archtest.DigestPath, "reflect", false},
		{"digest imports sync", archtest.DigestPath, "sync", true},
		{"schema does not import net/http", schema, "net/http", false},
		{"zstd imports wire", archtest.ZstdPath, archtest.WirePath, true},
		{"zstd imports the klauspost codec", archtest.ZstdPath, "github.com/klauspost/compress/zstd", true},
		{"zstd does not import klauspost internals", archtest.ZstdPath, "github.com/klauspost/compress/zstd/internal/xxhash", false},
		{"zstd does not import schema", archtest.ZstdPath, schema, false},
		{"zstd does not import the facade", archtest.ZstdPath, archtest.ModulePath, false},
		{"zstd does not import unsafe", archtest.ZstdPath, "unsafe", false},
		{"zstd does not import reflect", archtest.ZstdPath, "reflect", false},
		{"wire does not import zstd", archtest.WirePath, archtest.ZstdPath, false},
		{"prover imports os/exec", archtest.ProverPath, "os/exec", true},
		{"prover does not import unsafe", archtest.ProverPath, "unsafe", false},
		{"prover instrument imports schema", archtest.ProverPath + "/periwinkleinstrument", schema, true},
		{"prover instrument does not import the prover command", archtest.ProverPath + "/periwinkleinstrument", archtest.ProverPath, false},
		{"assembler imports asmgen", archtest.AssemblerPath, "piko.sh/asmgen", true},
		{"assembler does not import wire", archtest.AssemblerPath, archtest.WirePath, false},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			require.Equal(t, testCase.allowed, archtest.AllowsImport(testCase.importer, testCase.dependency))
		})
	}
}

func TestAllowsTestImport(t *testing.T) {
	t.Parallel()
	const (
		schema = archtest.ModulePath + "/internal/schema"
		parser = archtest.ModulePath + "/internal/parser"
	)
	testCases := []struct {
		name       string
		importer   string
		dependency string
		allowed    bool
	}{
		{"schema tests import the parser", schema, parser, true},
		{"schema tests import schema", schema, schema, true},
		{"schema tests import os/exec", schema, "os/exec", true},
		{"schema tests do not import unsafe", schema, "unsafe", false},
		{"schema tests do not import plugin", schema, "plugin", false},
		{"schema tests import testify", schema, "github.com/stretchr/testify/require", true},
		{"schema tests do not import external modules", schema, "example.org/dependency", false},
		{"schema tests do not import zstd", schema, archtest.ZstdPath, false},
		{"zstd tests import wire", archtest.ZstdPath, archtest.WirePath, true},
		{"zstd tests import the klauspost codec", archtest.ZstdPath, "github.com/klauspost/compress/zstd", true},
		{"zstd tests import goleak", archtest.ZstdPath, "go.uber.org/goleak", true},
		{"zstd tests do not import the prover", archtest.ZstdPath, archtest.ProverPath, false},
		{"prover tests import instrumenttest", archtest.ProverPath, "rocqhopper.sh/rocqhopper/kit/instrument/instrumenttest", true},
		{"CLI tests do not import instrument", archtest.CLIPath, "rocqhopper.sh/rocqhopper/kit/instrument", false},
		{"unknown importer tests are refused", "unknown", "testing", false},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			require.Equal(t, testCase.allowed, archtest.AllowsTestImport(testCase.importer, testCase.dependency))
		})
	}
}

func TestAllowsUnsafe(t *testing.T) {
	t.Parallel()
	require.True(t, archtest.AllowsUnsafe("wire/string_unsafe.go"))
	for _, file := range []string{"wire/check_unsafe.go", "zstd/codec.go", "string_unsafe.go", ""} {
		require.False(t, archtest.AllowsUnsafe(file), file)
	}
}

func TestNestedModules(t *testing.T) {
	t.Parallel()
	modules := archtest.NestedModules()
	require.IsIncreasing(t, modules)
	require.Equal(t, []string{archtest.AssemblerPath, archtest.CLIPath, archtest.ProverPath, archtest.ZstdPath}, modules)
	modules[0] = "changed"
	require.NotContains(t, archtest.NestedModules(), "changed")

	require.Equal(t, []string{archtest.ZstdPath}, archtest.ModulePackageNames(archtest.ZstdPath))
	require.Equal(t, []string{archtest.CLIPath}, archtest.ModulePackageNames(archtest.CLIPath))
	require.Equal(t, []string{archtest.ProverPath, archtest.ProverPath + "/periwinkleinstrument"}, archtest.ModulePackageNames(archtest.ProverPath))
	require.Len(t, archtest.ModulePackageNames(archtest.AssemblerPath), 4)
	for _, module := range modules[1:] {
		for _, name := range archtest.ModulePackageNames(module) {
			require.NotContains(t, archtest.PackageNames(), name)
		}
	}
}

func TestIsStandardImport(t *testing.T) {
	t.Parallel()
	for _, dependency := range []string{"fmt", "net/http", "unsafe"} {
		require.True(t, archtest.IsStandardImport(dependency), dependency)
	}
	for _, dependency := range []string{"", "C", "example.org/dependency", archtest.WirePath, "/absolute"} {
		require.False(t, archtest.IsStandardImport(dependency), dependency)
	}
}

func TestAllowsGeneratedImport(t *testing.T) {
	t.Parallel()
	require.True(t, archtest.AllowsGeneratedImport("unicode/utf8"))
	require.True(t, archtest.AllowsGeneratedImport(archtest.WirePath))
	for _, dependency := range []string{archtest.ModulePath, "reflect", "unsafe", "encoding/json", "example.org/dependency"} {
		require.False(t, archtest.AllowsGeneratedImport(dependency), dependency)
	}
}

func TestStandardLibraryDirectories(t *testing.T) {
	t.Parallel()
	directories := archtest.StandardLibraryDirectories()
	require.IsIncreasing(t, directories)
	for _, directory := range directories {
		name := archtest.ModulePath + "/" + directory
		for _, dependency := range archtest.PackageNames() {
			require.False(t, archtest.AllowsImport(name, dependency), name)
		}
	}
}
