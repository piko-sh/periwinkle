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

package main

import (
	"context"
	"errors"
	"io"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type interruptedInput struct {
	cancel context.CancelCauseFunc
	reads  int
}

func (i *interruptedInput) Read(buffer []byte) (int, error) {
	i.reads++
	if i.reads == 1 {
		i.cancel(io.ErrClosedPipe)
		buffer[0] = 'x'
		return 1, nil
	}
	return 0, io.EOF
}

func TestReadBoundedRequiresProgress(t *testing.T) {
	t.Parallel()
	reads := 0
	input := inputReader(func([]byte) (int, error) {
		reads++
		if reads > maxEmptyReads {
			return 0, io.EOF
		}
		return 0, nil
	})
	data, err := readBounded(t.Context(), input, defaultSchemaMaxBytes)
	require.ErrorIs(t, err, io.ErrNoProgress)
	require.Nil(t, data)
	require.Equal(t, maxEmptyReads, reads)
}

func TestReadBoundedStopsBetweenReads(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancelCause(t.Context())
	defer cancel(nil)
	input := &interruptedInput{cancel: cancel}
	data, err := readBounded(ctx, input, defaultSchemaMaxBytes)
	require.ErrorIs(t, err, io.ErrClosedPipe)
	require.Nil(t, data)
	require.Equal(t, 1, input.reads)
}

func TestFormatSubcommand(t *testing.T) {
	t.Parallel()

	unformatted := "package demo_pwk\nschema demo\n@root type R record {\nID uint32\n}\n"
	directory := t.TempDir()
	filePath := writeFixture(t, directory, "messy.pwk", unformatted)

	code, stdout, stderr := runCLI([]string{"fmt"}, unformatted)
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	assert.Contains(t, stdout, "\tID uint32\n")

	code, _, _ = runCLI([]string{"fmt", "--check"}, unformatted)
	assert.Equal(t, exitFailure, code)

	code, _, _ = runCLI([]string{"fmt", "--check"}, stdout)
	assert.Equal(t, exitSuccess, code)

	code, _, stderr = runCLI([]string{"fmt", "--max-bytes", "5"}, unformatted)
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "exceeds maximum byte limit")

	code, _, _ = runCLI([]string{"fmt"}, "schema ???")
	assert.Equal(t, exitFailure, code)

	code, fileStdout, stderr := runCLI([]string{"fmt", filePath}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	assert.Equal(t, stdout, fileStdout)

	code, checkOutput, _ := runCLI([]string{"fmt", "--check", filePath}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, checkOutput, filePath)

	code, _, stderr = runCLI([]string{"fmt", "-w", filePath}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	code, _, _ = runCLI([]string{"fmt", "--check", filePath}, "")
	assert.Equal(t, exitSuccess, code)
	code, _, _ = runCLI([]string{"fmt", "-w", filePath}, "")
	assert.Equal(t, exitSuccess, code)

	code, _, _ = runCLI([]string{"fmt", "-w"}, unformatted)
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"fmt", "-w", "--check", filePath}, "")
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"fmt", "--max-bytes", "0"}, unformatted)
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"fmt", "--unknown"}, "")
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"fmt", filepath.Join(directory, "missing.pwk")}, "")
	assert.Equal(t, exitFailure, code)
}

func TestFormatCheckListsStandardInputOnStandardOutput(t *testing.T) {
	t.Parallel()

	unformatted := "package demo_pwk\nschema demo\n@root type R record {\nID uint32\n}\n"
	filePath := writeFixture(t, t.TempDir(), "messy.pwk", unformatted)

	code, stdout, stderr := runCLI([]string{"fmt", "--check"}, unformatted)
	assert.Equal(t, exitFailure, code)
	assert.Equal(t, standardInputName+"\n", stdout)
	assert.Empty(t, stderr)

	code, stdout, stderr = runCLI([]string{"fmt", "--check", filePath}, "")
	assert.Equal(t, exitFailure, code)
	assert.Equal(t, filePath+"\n", stdout)
	assert.Empty(t, stderr)
}

func TestFormatReportsEveryUnparsableFile(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	unformatted := "package demo_pwk\nschema demo\n@root type R record {\nID uint32\n}\n"
	firstBroken := writeFixture(t, directory, "first.pwk", "package broken_pwk\nschema broken\n@root type")
	good := writeFixture(t, directory, "good.pwk", unformatted)
	secondBroken := writeFixture(t, directory, "second.pwk", "not a schema")
	missing := filepath.Join(directory, "missing.pwk")

	code, _, stderr := runCLI([]string{"fmt", "-w", firstBroken, good, missing, secondBroken}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, firstBroken)
	assert.Contains(t, stderr, secondBroken)
	assert.Contains(t, stderr, missing)
	rewritten, err := os.ReadFile(good)
	require.NoError(t, err)
	assert.NotEqual(t, unformatted, string(rewritten))

	require.NoError(t, os.WriteFile(good, []byte(unformatted), 0o600))
	code, stdout, stderr := runCLI([]string{"fmt", "--check", firstBroken, good, secondBroken}, "")
	assert.Equal(t, exitFailure, code)
	assert.Equal(t, good+"\n", stdout)
	assert.Contains(t, stderr, firstBroken)
	assert.Contains(t, stderr, secondBroken)

	code, stdout, _ = runCLI([]string{"fmt", firstBroken, good}, "")
	assert.Equal(t, exitFailure, code)
	assert.NotEmpty(t, stdout)
}

func TestFormatStopsOnOperationalFailure(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	first := writeFixture(t, directory, "first.pwk", "not a schema")
	second := writeFixture(t, directory, "second.pwk", "package demo_pwk\nschema demo\n@root type R record {\nID uint32\n}\n")
	ctx, cancel := context.WithCancelCause(t.Context())
	cancel(errors.New("stop formatting"))

	code := runContext(ctx, []string{"fmt", first, second}, nil, io.Discard, io.Discard)
	assert.Equal(t, exitInternal, code)
}

func TestFormatWriteDoesNotCreateMissingPaths(t *testing.T) {
	t.Run("absolute file below missing directories", func(t *testing.T) {
		t.Parallel()
		base := t.TempDir()
		target := filepath.Join(base, "created", "nested", "missing.pwk")
		code, _, stderr := runCLI([]string{"fmt", "-w", target}, "")
		assert.Equal(t, exitFailure, code, stderr)
		assert.NoDirExists(t, filepath.Join(base, "created"))
	})

	t.Run("missing root", func(t *testing.T) {
		t.Parallel()
		root := filepath.Join(t.TempDir(), "no-such-root")
		code, _, stderr := runCLI([]string{"fmt", "-w", "--root", root, "missing.pwk"}, "")
		assert.Equal(t, exitFailure, code, stderr)
		assert.NoDirExists(t, root)
	})

	t.Run("relative files inside and outside the working directory", func(t *testing.T) {
		workspace := t.TempDir()
		working := filepath.Join(workspace, "working")
		require.NoError(t, os.Mkdir(working, 0o750))
		t.Chdir(working)
		for _, target := range []string{
			filepath.Join("..", "outside", "missing.pwk"),
			filepath.Join("inside", "nested", "missing.pwk"),
		} {
			code, _, stderr := runCLI([]string{"fmt", "-w", target}, "")
			assert.Equal(t, exitFailure, code, stderr)
		}
		assert.NoDirExists(t, filepath.Join(workspace, "outside"))
		assert.NoDirExists(t, filepath.Join(working, "inside"))
	})
}

func TestFormatWriteLeavesOtherFilesUnchanged(t *testing.T) {
	workspace := t.TempDir()
	nested := filepath.Join(workspace, "schemas")
	require.NoError(t, os.MkdirAll(nested, 0o750))
	unformatted := "package demo_pwk\nschema demo\n@root type R record {\nID uint32\n}\n"
	target := writeFixture(t, nested, "demo.pwk", unformatted)
	neighbour := writeFixture(t, workspace, "neighbour.pwk", unformatted)

	code, _, stderr := runCLI([]string{"fmt", "-w", "--root", workspace, filepath.Join("schemas", "demo.pwk")}, "")
	require.Equal(t, exitSuccess, code, stderr)
	formatted, err := os.ReadFile(target)
	require.NoError(t, err)
	assert.NotEqual(t, unformatted, string(formatted))
	untouched, err := os.ReadFile(neighbour)
	require.NoError(t, err)
	assert.Equal(t, unformatted, string(untouched))
}
