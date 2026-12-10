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

//go:build unix

package main

import (
	"os"
	"path/filepath"
	"syscall"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"piko.sh/safedisk"

	"piko.sh/periwinkle"
)

func TestOutputNamedPipeRejectedBeforeOpen(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	require.NoError(t, syscall.Mkfifo(filepath.Join(directory, "output.go"), 0o600))
	sandbox, err := openDirectorySandbox(directory, ".", safedisk.ModeReadWrite, false)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, sandbox.Close()) })
	err = writeFilesInSandbox(t.Context(), sandbox, []periwinkle.GeneratedFile{{Name: "output.go"}})
	require.ErrorIs(t, err, errNotRegularFile)
}

func TestSymbolicLinkPolicyDoesNotDependOnPathSpelling(t *testing.T) {
	workspace := t.TempDir()
	realDirectory := filepath.Join(workspace, "real")
	require.NoError(t, os.MkdirAll(filepath.Join(realDirectory, "lineage"), 0o750))
	writeFixture(t, realDirectory, "widget.pwk", testSchemaV0)
	writeFixture(t, filepath.Join(realDirectory, "lineage"), "v1.pwk", testLineageV1)
	require.NoError(t, os.Symlink("real", filepath.Join(workspace, "linked")))
	t.Chdir(workspace)

	for _, prefix := range []string{"linked", filepath.Join(workspace, "linked")} {
		for _, testCase := range []struct {
			arguments []string
			want      int
		}{
			{arguments: []string{"vet", filepath.Join(prefix, "widget.pwk")}, want: exitFailure},
			{arguments: []string{"vet", "--root", workspace, filepath.Join(prefix, "widget.pwk")}, want: exitFailure},
			{arguments: []string{"vet", "--lineage", filepath.Join(prefix, "lineage")}, want: exitFailure},
			{arguments: []string{"fmt", "-w", filepath.Join(prefix, "widget.pwk")}, want: exitFailure},
			{arguments: []string{"generate", "--out", filepath.Join(prefix, "gen"), filepath.Join("real", "widget.pwk")}, want: exitFailure},
			{arguments: []string{"generate", "--check", "--out", prefix, filepath.Join("real", "widget.pwk")}, want: exitFailure},
		} {
			code, _, stderr := runCLI(testCase.arguments, "")
			assert.Equal(t, testCase.want, code, "%v", testCase.arguments)
			assert.Contains(t, stderr, safedisk.ErrSymlinkNotAllowed.Error(), "%v", testCase.arguments)
		}
	}
	assert.NoDirExists(t, filepath.Join(realDirectory, "gen"))

	for _, prefix := range []string{"real", filepath.Join(workspace, "real")} {
		code, _, stderr := runCLI([]string{"vet", filepath.Join(prefix, "widget.pwk")}, "")
		assert.Equal(t, exitSuccess, code, stderr)
		code, _, stderr = runCLI([]string{"vet", "--lineage", filepath.Join(prefix, "lineage")}, "")
		assert.Equal(t, exitSuccess, code, stderr)
	}

	outside := t.TempDir()
	require.NoError(t, os.Symlink(realDirectory, filepath.Join(outside, "linked")))
	require.NoError(t, os.Symlink(filepath.Join(realDirectory, "widget.pwk"), filepath.Join(outside, "widget.pwk")))
	relativeOutside, err := filepath.Rel(workspace, outside)
	require.NoError(t, err)
	for _, prefix := range []string{outside, relativeOutside} {
		code, _, stderr := runCLI([]string{"vet", filepath.Join(prefix, "linked", "widget.pwk")}, "")
		assert.Equal(t, exitSuccess, code, "the directory holding a file outside the working directory is trusted: %s", stderr)
		code, _, stderr = runCLI([]string{"vet", filepath.Join(prefix, "widget.pwk")}, "")
		assert.Equal(t, exitFailure, code)
		assert.Contains(t, stderr, safedisk.ErrSymlinkNotAllowed.Error())
	}
}

func TestRegeneratePreservesExistingFileMode(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	schemaPath := writeFixture(t, directory, "widget.pwk", testSchemaV0)
	outputDirectory := filepath.Join(directory, "gen")
	code, _, stderr := runCLI([]string{"generate", "--out", outputDirectory, schemaPath}, "")
	require.Equal(t, exitSuccess, code, stderr)
	generated := filepath.Join(outputDirectory, "widget_pwk.go")
	info, err := os.Stat(generated)
	require.NoError(t, err)
	assert.Equal(t, generatedFileMode, info.Mode().Perm(), "a new file gets the private mode")

	require.NoError(t, os.Chmod(generated, 0o644))
	require.NoError(t, os.WriteFile(generated, []byte("stale\n"), 0o644))
	code, _, stderr = runCLI([]string{"generate", "--out", outputDirectory, schemaPath}, "")
	require.Equal(t, exitSuccess, code, stderr)
	info, err = os.Stat(generated)
	require.NoError(t, err)
	assert.Equal(t, os.FileMode(0o644), info.Mode().Perm(), "a replaced file keeps its mode")
	code, _, stderr = runCLI([]string{"generate", "--check", "--out", outputDirectory, schemaPath}, "")
	assert.Equal(t, exitSuccess, code, stderr)
}
