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
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"rocqhopper.sh/rocqhopper/kit/instrument"

	"piko.sh/periwinkle/cmd/periwinkle-rh/periwinkleinstrument"
)

func findCachedRocqBin(t *testing.T) (string, string, bool) {
	t.Helper()
	home, err := os.UserHomeDir()
	if err != nil {
		return "", "", false
	}
	activeBytes, err := os.ReadFile(filepath.Join(home, ".cache", "rocqhopper", "toolchain", "active"))
	if err != nil {
		return "", "", false
	}
	generation := strings.TrimSpace(string(activeBytes))
	if generation == "" {
		return "", "", false
	}
	binDir := filepath.Join(home, ".cache", "rocqhopper", "toolchain", "generations", generation, "prefix", "bin")
	rocqBin := filepath.Join(binDir, "rocq")
	rocqchkBin := filepath.Join(binDir, "rocqchk")
	if _, err := os.Stat(rocqBin); err != nil {
		return "", "", false
	}
	if _, err := os.Stat(rocqchkBin); err != nil {
		return "", "", false
	}
	return rocqBin, rocqchkBin, true
}

func compileTVModule(t *testing.T, rocqBin, specDir string, module instrument.RocqModule) (time.Duration, string, error) {
	t.Helper()
	workDir := t.TempDir()
	sourcePath := filepath.Join(workDir, module.Name+".v")
	require.NoError(t, os.WriteFile(sourcePath, module.Source, 0o600))

	ctx, cancel := context.WithTimeout(t.Context(), 60*time.Second)
	defer cancel()
	start := time.Now()
	cmd := exec.CommandContext(
		ctx,
		rocqBin, "compile",
		"-Q", specDir, "Proofs.spec",
		"-Q", workDir, "RH.Generated.PeriwinkleGeneratedCode",
		sourcePath,
	)
	output, err := cmd.CombinedOutput()
	return time.Since(start), string(output), err
}

func TestBuildGeneratedTVModuleCoversAllCorpusSchemas(t *testing.T) {
	t.Parallel()
	repositoryRoot, err := filepath.Abs(filepath.Join("..", "..", ".."))
	require.NoError(t, err)

	staged, err := periwinkleinstrument.StageGeneratedCorpus(t.Context(), repositoryRoot, t.TempDir(), false)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, staged.Close()) })

	specDir := filepath.Join(repositoryRoot, "rocq", "proofs", "spec")
	_, specVOErr := os.Stat(filepath.Join(specDir, "DescriptorTables.vo"))
	rocqBin, _, hasRocq := findCachedRocqBin(t)

	checkedCount := 0
	for index := range staged.Packages {
		pkg := &staged.Packages[index]
		if !strings.HasSuffix(pkg.SourceFixture, ".pwk") {
			continue
		}
		pwkPath := filepath.Join(repositoryRoot, filepath.FromSlash(pkg.SourceFixture))
		module, buildErr := periwinkleinstrument.BuildGeneratedTVModule(t.Context(), pwkPath, staged.Dir, pkg.Name)
		require.NoError(t, buildErr, "package %s", pkg.Name)
		source := string(module.Source)
		assert.True(t, strings.HasSuffix(module.Name, "TV"), "module %s", module.Name)
		assert.Contains(t, source, "From Proofs.spec Require Import PwkSchema WireFrame DescriptorTables.")
		assert.Contains(t, source, "Theorem schema_wf :")
		assert.Contains(t, source, "Theorem tables_wf :")
		assert.Contains(t, source, "Theorem tables_match_schema :")
		assert.Contains(t, source, "Theorem cross_surface_agreement :")
		checkedCount++

		if hasRocq && specVOErr == nil {
			elapsed, out, compileErr := compileTVModule(t, rocqBin, specDir, module)
			require.NoError(t, compileErr, "TV module %s failed to compile:\n%s", module.Name, out)
			t.Logf("certified %s in %s (%d bytes)", module.Name, elapsed.Round(time.Millisecond), len(module.Source))
		}
	}
	require.GreaterOrEqual(t, checkedCount, 13, "expected all corpus, multiroot and digest .pwk schemas")
}

func TestGeneratedTVSingleBitMutationsFailLoudly(t *testing.T) {
	t.Parallel()
	repositoryRoot, err := filepath.Abs(filepath.Join("..", "..", ".."))
	require.NoError(t, err)

	specDir := filepath.Join(repositoryRoot, "rocq", "proofs", "spec")
	if _, err := os.Stat(filepath.Join(specDir, "DescriptorTables.vo")); err != nil {
		t.Skip("Proofs.spec .vo files not compiled; run prove-theories first")
	}
	rocqBin, _, hasRocq := findCachedRocqBin(t)
	if !hasRocq {
		t.Skip("cached Rocq toolchain unavailable")
	}

	staged, err := periwinkleinstrument.StageGeneratedCorpus(t.Context(), repositoryRoot, t.TempDir(), false)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, staged.Close()) })

	pwkPath := filepath.Join(repositoryRoot, "internal", "codegen", "testdata", "digest", "kitchen.pwk")
	baseDir := filepath.Join(staged.Dir, "kitchen")

	baseline, err := periwinkleinstrument.BuildGeneratedTVModule(t.Context(), pwkPath, staged.Dir, "kitchen")
	require.NoError(t, err)
	_, baseOut, baseErr := compileTVModule(t, rocqBin, specDir, baseline)
	require.NoError(t, baseErr, "unmutated kitchen TV failed:\n%s", baseOut)

	mutations := []struct {
		name        string
		file        string
		oldText     string
		newText     string
		wantTheorem string
	}{
		{
			name:        "descriptor-stride-mutation",
			file:        "kitchen_pwk.go",
			oldText:     "{ID: pwkSectionID_Leaf, Kind: wire.SectionKindRecordTable, Stride: 8, Strides: []uint32{8}}",
			newText:     "{ID: pwkSectionID_Leaf, Kind: wire.SectionKindRecordTable, Stride: 16, Strides: []uint32{16}}",
			wantTheorem: "tables_match_schema",
		},
		{
			name:        "string-record-bounded-mask-single-bit",
			file:        "kitchen_pwk.go",
			oldText:     "BoundedMask: 5592405",
			newText:     "BoundedMask: 5592404",
			wantTheorem: "tables_wf",
		},
		{
			name:        "json-field-offset-single-byte",
			file:        "kitchen_json_pwk.go",
			oldText:     `{Name: "Data", Type: wire.JSONTypeSpec{Kind: wire.JSONKindBytes}, Offset: 4}`,
			newText:     `{Name: "Data", Type: wire.JSONTypeSpec{Kind: wire.JSONKindBytes}, Offset: 5}`,
			wantTheorem: "tables_match_schema",
		},
		{
			name:        "view-field-offset-mutation",
			file:        "kitchen_pwk.go",
			oldText:     "return v.raw[451] != 0",
			newText:     "return v.raw[450] != 0",
			wantTheorem: "cross_surface_agreement",
		},
		{
			name:        "cross-surface-bitmask-bit-mutation",
			file:        "kitchen_pwk.go",
			oldText:     "if (uint64(v.raw[450]) & (uint64(1) << 1)) == 0 {",
			newText:     "if (uint64(v.raw[450]) & (uint64(1) << 2)) == 0 {",
			wantTheorem: "cross_surface_agreement",
		},
	}

	for _, tc := range mutations {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			mutatedStage := copyStagedPackage(t, baseDir, "kitchen")
			targetFile := filepath.Join(mutatedStage, "kitchen", tc.file)
			originalBytes, readErr := os.ReadFile(targetFile)
			require.NoError(t, readErr)
			original := string(originalBytes)
			require.Contains(t, original, tc.oldText, "mutation anchor missing in %s", tc.file)

			mutated := strings.Replace(original, tc.oldText, tc.newText, 1)
			require.NotEqual(t, original, mutated)
			require.NoError(t, os.WriteFile(targetFile, []byte(mutated), 0o600))

			module, buildErr := periwinkleinstrument.BuildGeneratedTVModule(t.Context(), pwkPath, mutatedStage, "kitchen")
			require.NoError(t, buildErr)

			_, compileOut, compileErr := compileTVModule(t, rocqBin, specDir, module)
			require.Error(t, compileErr, "mutation %s unexpectedly passed Rocq TV!", tc.name)
			assert.Contains(t, compileOut, "Unable to unify", "expected reflexivity failure on %s:\n%s", tc.wantTheorem, compileOut)
		})
	}
}

func copyStagedPackage(t *testing.T, sourcePkgDir, pkgName string) string {
	t.Helper()
	stageRoot := t.TempDir()
	destPkgDir := filepath.Join(stageRoot, pkgName)
	require.NoError(t, os.MkdirAll(destPkgDir, 0o755))
	entries, err := os.ReadDir(sourcePkgDir)
	require.NoError(t, err)
	for _, entry := range entries {
		if entry.IsDir() {
			continue
		}
		data, readErr := os.ReadFile(filepath.Join(sourcePkgDir, entry.Name()))
		require.NoError(t, readErr)
		require.NoError(t, os.WriteFile(filepath.Join(destPkgDir, entry.Name()), data, 0o600))
	}
	return stageRoot
}
