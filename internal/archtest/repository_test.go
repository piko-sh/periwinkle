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
	"errors"
	"go/parser"
	"go/token"
	"io/fs"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/archtest"
)

func TestPackageDAGNoBackEdges(t *testing.T) {
	t.Parallel()
	standard := standardPackages(t)
	packages := checkModuleImports(t, repositoryRoot, archtest.ModulePath, standard)
	require.Equal(t, archtest.PackageNames(), packages)
	for _, module := range archtest.NestedModules() {
		directory := filepath.Join(repositoryRoot, filepath.FromSlash(strings.TrimPrefix(module, archtest.ModulePath+"/")))
		require.Equal(t, archtest.ModulePackageNames(module), checkModuleImports(t, directory, module, standard), module)
	}
}

func standardPackages(t *testing.T) map[string]struct{} {
	t.Helper()
	if runtime.GOOS == "wasip1" || runtime.GOOS == "js" {
		return nil
	}
	command := exec.CommandContext(t.Context(), "go", "list", "std")
	output, err := command.Output()
	require.NoError(t, err, "go list std failed")
	standard := make(map[string]struct{})
	for name := range strings.FieldsSeq(string(output)) {
		standard[name] = struct{}{}
	}
	return standard
}

func checkModuleImports(t *testing.T, root, module string, standard map[string]struct{}) []string {
	t.Helper()
	packages := make(map[string]struct{})
	fileSet := token.NewFileSet()
	err := filepath.WalkDir(root, func(filename string, entry fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if entry.IsDir() {
			if filename == root {
				return nil
			}
			name := entry.Name()
			if name == "vendor" || name == "testdata" || strings.HasPrefix(name, ".") {
				return filepath.SkipDir
			}
			_, err := os.Stat(filepath.Join(filename, "go.mod"))
			if err == nil {
				return filepath.SkipDir
			}
			if !errors.Is(err, fs.ErrNotExist) {
				return err
			}
			return nil
		}
		if !strings.HasSuffix(filename, ".go") {
			return nil
		}
		isTest := strings.HasSuffix(filename, "_test.go")
		directory, err := filepath.Rel(root, filepath.Dir(filename))
		require.NoError(t, err)
		importer := filepath.ToSlash(filepath.Join(module, directory))
		if !isTest {
			packages[importer] = struct{}{}
		}
		source, err := filepath.Rel(repositoryRoot, filename)
		require.NoError(t, err)
		file, err := parser.ParseFile(fileSet, filename, nil, parser.ImportsOnly|parser.SkipObjectResolution)
		require.NoError(t, err)
		for _, specification := range file.Imports {
			dependency, err := strconv.Unquote(specification.Path.Value)
			require.NoError(t, err)
			position := fileSet.Position(specification.Pos())
			if standard != nil && archtest.IsStandardImport(dependency) {
				assert.Containsf(t, standard, dependency, "%s: %s is not a standard package", position, dependency)
			}
			switch {
			case dependency == "unsafe":
				assert.Truef(t, archtest.AllowsUnsafe(filepath.ToSlash(source)), "%s: only reviewed files may import unsafe", position)
			case isTest:
				assert.Truef(t, archtest.AllowsTestImport(importer, dependency), "%s: tests of %s cannot import %s", position, importer, dependency)
			default:
				assert.Truef(t, archtest.AllowsImport(importer, dependency), "%s: %s cannot import %s", position, importer, dependency)
			}
		}
		return nil
	})
	require.NoError(t, err)
	return slices.Sorted(maps.Keys(packages))
}

func TestRuntimeDependencies(t *testing.T) {
	t.Parallel()
	if runtime.GOOS == "wasip1" || runtime.GOOS == "js" {
		t.Skip("go list requires a host toolchain")
	}

	library := slices.DeleteFunc(archtest.PackageNames(), func(name string) bool {
		return name == archtest.ModulePath+"/internal/archtest"
	})
	assert.Subset(t, library, runtimeDependencies(t, repositoryRoot, ".", "./wire"))
	assert.NotContains(t, runtimeDependencies(t, repositoryRoot, "./wire"), archtest.DigestPath, "importing wire must not link the digest runtime")
	assert.Subset(t, append(library, archtest.CLIPath, archtest.SafeDiskPath),
		runtimeDependencies(t, filepath.Join(repositoryRoot, "cmd", "periwinkle"), "."))
}

func runtimeDependencies(t *testing.T, directory string, patterns ...string) []string {
	t.Helper()
	arguments := append([]string{"list", "-buildvcs=false", "-deps", "-f", "{{if not .Standard}}{{.ImportPath}}{{end}}"}, patterns...)
	command := exec.CommandContext(t.Context(), "go", arguments...)
	command.Dir = directory
	output, err := command.CombinedOutput()
	require.NoError(t, err, "go list in %s failed:\n%s", directory, output)
	dependencies := strings.Fields(string(output))
	require.NotEmpty(t, dependencies)
	return dependencies
}
