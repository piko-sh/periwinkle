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
	benchEmitDigestVariable = "PWK_BENCH_EMIT_DIGEST"
)

var (
	benchGenerateSink []GeneratedFile
	benchSchemaFiles  = []string{
		"bytecode.pwk",
		"search_index.pwk",
		"telemetry.pwk",
		"template_ast.pwk",
		"workflow_replay.pwk",
		"artefact_meta.pwk",
		"type_data.pwk",
		"i18n.pwk",
	}
)

func BenchmarkCodegenGenerate(b *testing.B) {
	for _, filename := range benchSchemaFiles {
		parsed := loadAndVetFixture(b, filename)
		b.Run(filename, func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				files, err := generate(parsed, Options{EmitTests: false})
				require.NoError(b, err)
				benchGenerateSink = files
			}
		})
	}
}

func writeGeneratedBenchModule(t *testing.T, moduleDirectory string) {
	t.Helper()
	writeConsumerModule(t, moduleDirectory, "pwkbenchconsumer")

	for _, filename := range benchSchemaFiles {
		parsed := loadAndVetFixture(t, filename)
		files, err := generate(parsed, Options{EmitTests: false, EmitDigest: benchEmitDigest()})
		require.NoError(t, err, "Generate failed for %s", filename)
		writeGeneratedPackage(t, moduleDirectory, parsed.Package, files)
	}
	cyclicRoot := loadCyclicRootFixture(t)
	cyclicFiles, err := generate(cyclicRoot, Options{EmitJSONInspect: true, EmitDigest: benchEmitDigest()})
	require.NoError(t, err)
	writeGeneratedPackage(t, moduleDirectory, cyclicRoot.Package, cyclicFiles)

	suiteDirectory := filepath.Join(moduleDirectory, "benchsuite")
	require.NoError(t, os.MkdirAll(suiteDirectory, 0o750))
	require.NoError(t, os.WriteFile(filepath.Join(suiteDirectory, "cyclicroot_test.go"), cyclicRootSource(t, cyclicRootBenchFixture), 0o600))
	suiteFiles := []string{"fixtures_test.go", "bench_test.go", "gc_test.go", "directory_test.go"}
	if benchEmitDigest() {
		suiteFiles = append(suiteFiles, "digest_test.go")
	}
	for _, name := range suiteFiles {
		copyTestdataFile(t, filepath.Join(suiteDirectory, name), "bench", name+".txt")
	}
	for _, packageName := range []string{"bytecode", "telemetry"} {
		copyTestdataFile(t,
			filepath.Join(moduleDirectory, packageName+"_pwk", "breakdown_bench_test.go"),
			"bench", packageName+"_breakdown_bench_test.go.txt")
	}
}

func benchEmitDigest() bool {
	return os.Getenv(benchEmitDigestVariable) == "1"
}

func TestGeneratedBenchHarness(t *testing.T) {
	if exportDirectory := os.Getenv("PWK_BENCH_EXPORT_DIR"); exportDirectory != "" {
		writeGeneratedBenchModule(t, exportDirectory)
		return
	}

	moduleDirectory := t.TempDir()
	writeGeneratedBenchModule(t, moduleDirectory)

	runGoCommand(t, moduleDirectory, "vet", "./...")
	if testing.Short() {
		runGoCommand(t, moduleDirectory, "test", "-c", "-o", filepath.Join(moduleDirectory, "benchsuite.test"), "./benchsuite")
		return
	}

	runGoCommand(t, moduleDirectory, "test", "-run=^$", "-bench=.", "-benchtime=1x", "./benchsuite", "./bytecode_pwk", "./telemetry_pwk")
}
