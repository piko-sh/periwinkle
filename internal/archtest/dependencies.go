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

package archtest

import (
	"maps"
	"slices"
	"strings"
)

const (
	// ModulePath names the Periwinkle library.
	ModulePath = "piko.sh/periwinkle"

	// WirePath names the runtime used by generated packages.
	WirePath = ModulePath + "/wire"

	// DigestPath names the optional runtime for generated logical digests.
	DigestPath = WirePath + "/digest"

	// ZstdPath names the optional Zstandard codec module.
	ZstdPath = ModulePath + "/zstd"

	// CLIPath names the Periwinkle command.
	CLIPath = ModulePath + "/cmd/periwinkle"

	// ProverPath names the RocqHopper command module.
	ProverPath = ModulePath + "/cmd/periwinkle-rh"

	// AssemblerPath names the assembly generator module.
	AssemblerPath = ModulePath + "/cmd/asmgen"

	// SafeDiskPath names the external dependency permitted in the command.
	SafeDiskPath = "piko.sh/safedisk"

	// schemaPath names the schema types shared by the compiler packages.
	schemaPath = ModulePath + "/internal/schema"

	// klauspostZstdPath names the Zstandard implementation the codec wraps.
	klauspostZstdPath = "github.com/klauspost/compress/zstd"

	// instrumentPath names the RocqHopper instrument kit.
	instrumentPath = "rocqhopper.sh/rocqhopper/kit/instrument"

	// asmgenPath names the external assembly generator library.
	asmgenPath = "piko.sh/asmgen"

	// unsafeImport names the package that bypasses Go's type and memory safety.
	unsafeImport = "unsafe"
)

// packageRule restricts the imports of one package.
type packageRule struct {
	// imports lists the permitted direct dependencies within the repository.
	imports []string

	// external lists the permitted third-party packages.
	external []string

	// standard lists the permitted standard packages, or is nil to permit every standard
	// package that is not forbidden.
	standard []string

	// layer decreases along every permitted edge, ruling out cycles.
	layer int

	// tooling marks a development tool, which may run commands and use the network.
	tooling bool
}

var (
	// nestedModules lists the nested modules covered by package dependency checks.
	nestedModules = []string{ZstdPath, CLIPath, ProverPath, AssemblerPath}

	// forbiddenStandard lists packages banned by default, with exceptions for unsafe in
	// unsafeFiles.
	forbiddenStandard = []string{unsafeImport, "plugin"}

	// forbiddenRuntimeStandard lists standard packages the library and codec packages may
	// not import, in addition to forbiddenStandard.
	forbiddenRuntimeStandard = []string{"net", "os/exec", "syscall/js"}

	// unsafeFiles lists the only source files, relative to the repository root, that may
	// import unsafe.
	unsafeFiles = []string{"wire/string_unsafe.go"}

	// testDependencies lists the third-party packages test files may import.
	testDependencies = []string{
		"github.com/stretchr/testify/assert",
		"github.com/stretchr/testify/require",
		"go.uber.org/goleak",
		"go.yaml.in/yaml/v3",
	}

	// wireStandard lists the standard packages the wire runtime may import.
	wireStandard = []string{
		"bytes", "crypto/sha256", "encoding", "encoding/base64", "encoding/binary", "encoding/hex", "errors", "fmt",
		"hash/crc32", "hash/maphash", "iter", "math", "math/bits", "os", "reflect", "runtime", "slices",
		"strconv", "strings", "sync/atomic", "time", "unicode/utf8",
	}

	// digestStandard lists the standard packages the digest runtime may import.
	digestStandard = []string{
		"cmp", "crypto/sha256", "encoding/binary", "errors", "fmt", "hash", "math", "slices", "sync",
		"unicode/utf8",
	}

	// zstdStandard lists the standard packages the Zstandard codec may import.
	zstdStandard = []string{"bytes", "encoding/binary", "errors", "fmt", "math", "os", "runtime", "slices", "strings"}

	// asmgenKernels lists the assembly generator packages the kernel builders use.
	asmgenKernels = []string{
		asmgenPath, asmgenPath + "/asmamd64", asmgenPath + "/asmarm64", asmgenPath + "/asmgen_arch_amd64",
		asmgenPath + "/asmgen_arch_arm64",
	}

	// packages lists the permitted imports of every package in the repository.
	packages = map[string]packageRule{
		ModulePath + "/internal/archtest": {imports: nil, external: nil, standard: nil, layer: 0, tooling: false},
		WirePath:                          {imports: nil, external: nil, standard: wireStandard, layer: 0, tooling: false},
		DigestPath:                        {imports: []string{WirePath}, external: nil, standard: digestStandard, layer: 1, tooling: false},
		schemaPath:                        {imports: nil, external: nil, standard: nil, layer: 0, tooling: false},
		ModulePath + "/internal/parser": {
			imports: []string{schemaPath}, external: nil, standard: nil, layer: 1, tooling: false,
		},
		ModulePath + "/internal/compatibility": {
			imports: []string{schemaPath}, external: nil, standard: nil, layer: 1, tooling: false,
		},
		ModulePath + "/internal/codegen": {
			imports: []string{schemaPath, WirePath}, external: nil, standard: nil, layer: 1, tooling: false,
		},
		ModulePath: {
			imports: []string{
				ModulePath + "/internal/codegen",
				ModulePath + "/internal/compatibility",
				ModulePath + "/internal/parser",
				schemaPath,
				WirePath,
			},
			external: nil, standard: nil, layer: 2, tooling: false,
		},
		ZstdPath: {
			imports: []string{WirePath}, external: []string{klauspostZstdPath}, standard: zstdStandard,
			layer: 1, tooling: false,
		},
		CLIPath: {
			imports: []string{ModulePath, WirePath}, external: []string{SafeDiskPath}, standard: nil,
			layer: 3, tooling: false,
		},
		ProverPath + "/periwinkleinstrument": {
			imports: []string{ModulePath, ModulePath + "/internal/archtest", ModulePath + "/internal/parser", schemaPath},
			external: []string{
				SafeDiskPath, "golang.org/x/mod/modfile", "go.yaml.in/yaml/v3", "rocqhopper.sh/rocqhopper/kit/fact", instrumentPath,
				instrumentPath + "/instrumenttest",
			},
			standard: nil, layer: 3, tooling: true,
		},
		ProverPath: {
			imports: []string{ProverPath + "/periwinkleinstrument"},
			external: []string{
				SafeDiskPath, "rocqhopper.sh/rocqhopper", "rocqhopper.sh/rocqhopper/cmd/cli",
				"rocqhopper.sh/rocqhopper/kit/fact",
			},
			standard: nil, layer: 4, tooling: true,
		},
		AssemblerPath + "/internal/asmarch": {
			imports: nil, external: asmgenKernels, standard: nil, layer: 0, tooling: true,
		},
		AssemblerPath + "/internal/wireasm": {
			imports: []string{AssemblerPath + "/internal/asmarch"}, external: asmgenKernels, standard: nil,
			layer: 1, tooling: true,
		},
		AssemblerPath + "/internal/zstdasm": {
			imports: []string{AssemblerPath + "/internal/asmarch"}, external: asmgenKernels, standard: nil,
			layer: 1, tooling: true,
		},
		AssemblerPath: {
			imports:  []string{AssemblerPath + "/internal/wireasm", AssemblerPath + "/internal/zstdasm"},
			external: []string{asmgenPath}, standard: nil, layer: 2, tooling: true,
		},
	}
)

// allowsStandard checks a standard package against the rule's allow and deny lists.
//
// Takes dependency (string) which names a standard package.
//
// Returns bool which reports whether the package may be imported.
func (r *packageRule) allowsStandard(dependency string) bool {
	if slices.Contains(forbiddenStandard, dependency) {
		return false
	}
	if !r.tooling && slices.ContainsFunc(forbiddenRuntimeStandard, func(prefix string) bool {
		return dependency == prefix || strings.HasPrefix(dependency, prefix+"/")
	}) {
		return false
	}
	return r.standard == nil || slices.Contains(r.standard, dependency)
}

// PackageNames lists the packages in the library module.
//
// Returns []string which contains a sorted copy of the import paths.
func PackageNames() []string {
	return ModulePackageNames(ModulePath)
}

// NestedModules lists the nested modules covered by package dependency checks.
//
// Returns []string which contains a sorted copy of the module paths.
func NestedModules() []string {
	return slices.Sorted(slices.Values(nestedModules))
}

// ModulePackageNames lists the packages that belong to one module.
//
// Takes module (string) which is ModulePath or a path from NestedModules.
//
// Returns []string which contains the sorted import paths.
func ModulePackageNames(module string) []string {
	var names []string
	for name := range maps.Keys(packages) {
		if moduleOf(name) == module {
			names = append(names, name)
		}
	}
	slices.Sort(names)
	return names
}

// AllowsImport checks a direct dependency in a non-test source file.
//
// The unsafe package is never allowed here. Use AllowsUnsafe to check the files that may
// import it.
//
// Takes importer (string) which names the package containing the import.
// Takes dependency (string) which names the imported package.
//
// Returns bool which reports whether the import respects the package boundaries.
func AllowsImport(importer, dependency string) bool {
	source, known := packages[importer]
	if !known {
		return false
	}
	if IsStandardImport(dependency) {
		return source.allowsStandard(dependency)
	}
	if slices.Contains(source.external, dependency) {
		return true
	}
	target, known := packages[dependency]
	return known && target.layer < source.layer && slices.Contains(source.imports, dependency)
}

// AllowsTestImport checks a direct dependency of a test file.
//
// Tests may import packages in their own module or the library, the shared test libraries
// and third-party packages allowed anywhere in their module. Standard packages are
// allowed except for unsafe and plugin.
//
// Takes importer (string) which names the package whose directory holds the test.
// Takes dependency (string) which names the imported package.
//
// Returns bool which reports whether the test import is permitted.
func AllowsTestImport(importer, dependency string) bool {
	if _, known := packages[importer]; !known {
		return false
	}
	if IsStandardImport(dependency) {
		return !slices.Contains(forbiddenStandard, dependency)
	}
	if dependency == importer || slices.Contains(testDependencies, dependency) {
		return true
	}
	module := moduleOf(importer)
	if _, known := packages[dependency]; known {
		owner := moduleOf(dependency)
		return owner == module || owner == ModulePath
	}
	for name, rule := range packages {
		if moduleOf(name) == module && slices.Contains(rule.external, dependency) {
			return true
		}
	}
	return false
}

// AllowsUnsafe reports whether a source file may import unsafe.
//
// Takes file (string) which is the slash-separated path relative to the repository root.
//
// Returns bool which is true only for the reviewed unsafe helpers.
func AllowsUnsafe(file string) bool {
	return slices.Contains(unsafeFiles, file)
}

// AllowsGeneratedImport checks a dependency of a generated Go file.
//
// Takes dependency (string) which names the imported package.
//
// Returns bool which reports whether generated code may import the package.
func AllowsGeneratedImport(dependency string) bool {
	switch dependency {
	case "encoding/json", "reflect", unsafeImport:
		return false
	default:
		return dependency == WirePath || dependency == DigestPath || IsStandardImport(dependency)
	}
}

// IsStandardImport recognises paths reserved for the standard library.
//
// A replace directive can redirect such a path, so the path alone cannot establish that a
// package belongs to the toolchain.
//
// Takes dependency (string) which names the imported package.
//
// Returns bool which is true for a nonempty first component without a dot, except for the
// cgo import "C".
func IsStandardImport(dependency string) bool {
	first, _, _ := strings.Cut(dependency, "/")
	return first != "" && first != "C" && !strings.Contains(first, ".")
}

// StandardLibraryDirectories lists library packages restricted to the standard library.
//
// Returns []string which contains the sorted module-relative directory names.
func StandardLibraryDirectories() []string {
	var directories []string
	for name, rule := range packages {
		if rule.layer == 0 && moduleOf(name) == ModulePath && len(rule.external) == 0 {
			directories = append(directories, strings.TrimPrefix(name, ModulePath+"/"))
		}
	}
	slices.Sort(directories)
	return directories
}

// moduleOf finds the module that contains a package.
//
// Takes name (string) which is the package import path.
//
// Returns string which is the nested module path, or ModulePath.
func moduleOf(name string) string {
	for _, module := range nestedModules {
		if name == module || strings.HasPrefix(name, module+"/") {
			return module
		}
	}
	return ModulePath
}
