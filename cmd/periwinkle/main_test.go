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
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"piko.sh/safedisk"

	"piko.sh/periwinkle"
)

const (
	testSchemaV0 = `package widget_pwk

schema widget

@open
type Kind enum uint8 {
	Default = 0
	Special = 1
}

@root
type Widget record {
	ID      uint64
	Name    string
	Payload []byte
	Scores  []uint32
	Kind    Kind
}
`
	testSchemaV1Compatible = `package widget_pwk

schema widget

@open
type Kind enum uint8 {
	Default = 0
	Special = 1
	Ultra   = 2
}

@root
type Widget record {
	ID      uint64
	Name    string
	Payload []byte
	Scores  []uint32
	Kind    Kind
	Rating  ?float64 @since(1)
}
`
	testSchemaV1Break = `package widget_pwk

schema widget

@open
type Kind enum uint8 {
	Default = 0
	Special = 1
}

@root
type Widget record {
	ID      uint32
	Name    string
	Payload []byte
	Scores  []uint32
	Kind    Kind
}
`
	testSchemaInvalidVet = `package bad_pwk

schema bad

type NotRoot record {
	ID uint32
}
`
)

func writeFixture(t *testing.T, directory, name, content string) string {
	t.Helper()
	path := filepath.Join(directory, name)
	require.NoError(t, os.WriteFile(path, []byte(content), 0o600))
	return path
}

func runCLI(arguments []string, stdin string) (int, string, string) {
	var stdout, stderr bytes.Buffer
	code := run(arguments, strings.NewReader(stdin), &stdout, &stderr)
	return code, stdout.String(), stderr.String()
}

func TestTopLevelDispatchAndVersion(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name                string
		expectedOutput      string
		expectedErrorOutput string
		arguments           []string
		expectedExitCode    int
	}{
		{
			name:                "usage with no arguments",
			arguments:           nil,
			expectedExitCode:    exitUsage,
			expectedErrorOutput: "Usage: periwinkle",
		},
		{
			name:             "help flag",
			arguments:        []string{"--help"},
			expectedExitCode: exitSuccess,
			expectedOutput:   "Usage: periwinkle",
		},
		{
			name:                "unknown subcommand",
			arguments:           []string{"bogus"},
			expectedExitCode:    exitUsage,
			expectedErrorOutput: "unknown subcommand",
		},
		{
			name:             "version ok",
			arguments:        []string{"version"},
			expectedExitCode: exitSuccess,
			expectedOutput:   "periwinkle " + periwinkle.Version + " (wire " + periwinkle.WireFormatVersion,
		},
		{
			name:                "version with an extra argument",
			arguments:           []string{"version", "extra"},
			expectedExitCode:    exitUsage,
			expectedErrorOutput: "unexpected arguments",
		},
	}

	for _, testCase := range cases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			code, stdout, stderr := runCLI(testCase.arguments, "")
			assert.Equal(t, testCase.expectedExitCode, code)
			if testCase.expectedOutput != "" {
				assert.Contains(t, stdout, testCase.expectedOutput)
			}
			if testCase.expectedErrorOutput != "" {
				assert.Contains(t, stderr, testCase.expectedErrorOutput)
			}
		})
	}
}

func TestVetSubcommand(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	validPath := writeFixture(t, directory, "valid.pwk", testSchemaV0)
	invalidPath := writeFixture(t, directory, "invalid.pwk", testSchemaInvalidVet)
	syntaxPath := writeFixture(t, directory, "syntax.pwk", "schema ???")

	code, _, stderr := runCLI([]string{"vet", validPath}, "")
	assert.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	code, _, stderr = runCLI([]string{"vet", invalidPath}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "[P001]")

	paddedPath := writeFixture(t, directory, "padded.pwk", `package padded_pwk

schema padded

type Padded struct {
	First  bool
	Middle int64
	Last   bool
}

@root
type Doc record {
	Item Padded
}
`)
	code, _, stderr = runCLI([]string{"vet", paddedPath}, "")
	assert.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	assert.Contains(t, stderr, "[P050]")

	code, _, stderr = runCLI([]string{"vet", syntaxPath}, "")
	assert.Equal(t, exitFailure, code)
	assert.NotEmpty(t, stderr)

	code, _, stderr = runCLI([]string{"vet", "--max-bytes", "8", validPath}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "exceeds maximum byte limit")

	code, _, _ = runCLI([]string{"vet"}, "")
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"vet", "--max-bytes", "0", validPath}, "")
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"vet", "--unknown-flag"}, "")
	assert.Equal(t, exitUsage, code)

	code, _, _ = runCLI([]string{"vet", filepath.Join(directory, "missing.pwk")}, "")
	assert.Equal(t, exitFailure, code)
}

func TestCompatibilitySubcommand(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	originalPath := writeFixture(t, directory, "originalPath.pwk", testSchemaV0)
	compatiblePath := writeFixture(t, directory, "v1_ok.pwk", testSchemaV1Compatible)
	incompatiblePath := writeFixture(t, directory, "v1_bad.pwk", testSchemaV1Break)
	invalid := writeFixture(t, directory, "invalid.pwk", testSchemaInvalidVet)

	code, _, stderr := runCLI([]string{"compatibility", originalPath, compatiblePath}, "")
	assert.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	code, _, stderr = runCLI([]string{"compatibility", originalPath, incompatiblePath}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "[P08")

	code, _, _ = runCLI([]string{"compatibility", invalid, compatiblePath}, "")
	assert.Equal(t, exitFailure, code)
	code, _, _ = runCLI([]string{"compatibility", originalPath, invalid}, "")
	assert.Equal(t, exitFailure, code)

	code, _, _ = runCLI([]string{"compatibility", originalPath}, "")
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"compatibility", "--max-bytes", "-1", originalPath, compatiblePath}, "")
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"compatibility", "--bad-flag"}, "")
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"compatibility", filepath.Join(directory, "none.pwk"), compatiblePath}, "")
	assert.Equal(t, exitFailure, code)
}

type shortWriter struct{}

func (shortWriter) Write(data []byte) (int, error) { return len(data) / 2, nil }

func TestCommandCancellationAndOutputFailure(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancelCause(t.Context())
	cancel(io.ErrClosedPipe)
	var report bytes.Buffer
	require.Equal(t, exitInternal, runContext(ctx, []string{"version"}, nil, nil, &report))
	require.Contains(t, report.String(), io.ErrClosedPipe.Error())
	report.Reset()
	require.Equal(t, exitInternal, runContext(t.Context(), []string{"version"}, nil, shortWriter{}, &report))
	require.Contains(t, report.String(), io.ErrShortWrite.Error())
	require.Equal(t, exitInternal, runContext(t.Context(), []string{"missing"}, nil, nil, shortWriter{}))
}

func TestCommandReportsWriteFailureOnce(t *testing.T) {
	t.Parallel()

	schemaPath := writeFixture(t, t.TempDir(), "test.pwk", testSchemaV0)
	for _, arguments := range [][]string{
		{"fmt"},
		{"fmt", schemaPath},
		{"generate", "--out", t.TempDir(), "--diff", schemaPath},
	} {
		var report bytes.Buffer
		code := runContext(t.Context(), arguments, strings.NewReader(testSchemaV0), shortWriter{}, &report)
		assert.Equal(t, exitInternal, code)
		assert.Equal(t, 1, strings.Count(report.String(), io.ErrShortWrite.Error()), report.String())
	}
}

func TestClassifyReadError(t *testing.T) {
	t.Parallel()

	for _, err := range []error{
		errInputTooLarge,
		fs.ErrNotExist,
		fs.ErrPermission,
		errNotRegularFile,
		errNotDirectory,
		periwinkle.ErrInvalidPath,
		safedisk.ErrSymlinkNotAllowed,
		safedisk.ErrPathNotAllowed,
		safedisk.ErrMultipleLinks,
		syscall.ENOTDIR,
		syscall.EISDIR,
		syscall.ELOOP,
	} {
		assert.Equal(t, exitFailure, classifyReadError(fmt.Errorf("read: %w", err)), err.Error())
	}
	for _, err := range []error{
		context.Canceled,
		context.DeadlineExceeded,
		errors.Join(fs.ErrNotExist, context.Canceled),
		io.ErrUnexpectedEOF,
		syscall.EIO,
	} {
		assert.Equal(t, exitInternal, classifyReadError(err), err.Error())
	}
}

func TestMissingInputIsBadInput(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	missing := filepath.Join(directory, "missing.pwk")
	valid := writeFixture(t, directory, "valid.pwk", testSchemaV0)
	for _, arguments := range [][]string{
		{"vet", missing},
		{"fmt", missing},
		{"fmt", "-w", missing},
		{"generate", "--out", filepath.Join(directory, "gen"), missing},
		{"compatibility", missing, valid},
		{"inspect", missing},
		{"inspect", "--schema", missing, valid},
		{"vet", "--lineage", filepath.Join(directory, "missing")},
	} {
		code, _, stderr := runCLI(arguments, "")
		assert.Equal(t, exitFailure, code, "%v: %s", arguments, stderr)
		assert.Contains(t, stderr, "periwinkle "+arguments[0]+":", "%v", arguments)
	}
}

func TestCancelledCommandReportsCauseWithPrefix(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithCancelCause(t.Context())
	cancel(errors.New("stopped early"))
	var stderr strings.Builder

	code := runContext(ctx, []string{"version"}, nil, io.Discard, &stderr)
	assert.Equal(t, exitInternal, code)
	assert.Equal(t, "periwinkle: stopped early\n", stderr.String())
}
