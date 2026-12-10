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
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"sync/atomic"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"piko.sh/periwinkle/cmd/periwinkle-rh/periwinkleinstrument"
	"piko.sh/safedisk"
	"rocqhopper.sh/rocqhopper/cmd/cli"
)

type failedWriter struct{}

func (failedWriter) Write([]byte) (int, error) { return 0, io.ErrClosedPipe }

type lateCancelContext struct {
	context.Context
	calls atomic.Int32
}

func (c *lateCancelContext) Err() error {
	if c.calls.Add(1) > 1 {
		return context.Canceled
	}
	return nil
}

func commandTree(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	for _, path := range []string{"go.mod", "wire/header.go", "wire/limits.go", "internal/parser/testdata/schemas/i18n.pwk"} {
		data, err := os.ReadFile(filepath.Join("..", "..", path))
		require.NoError(t, err)
		destination := filepath.Join(root, path)
		require.NoError(t, os.MkdirAll(filepath.Dir(destination), 0o700))
		require.NoError(t, os.WriteFile(destination, data, 0o600))
	}
	return root
}

func TestMainCommands(t *testing.T) {
	t.Parallel()
	require.Equal(t, cli.ExitClean, runMain([]string{"version"}, exec.CommandContext))
	require.Equal(t, cli.ExitUsage, runMain([]string{generatedCommand, "positional"}, exec.CommandContext))
}

func TestCommandUsage(t *testing.T) {
	standardError := new(bytes.Buffer)
	environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: standardError}
	for _, command := range []cli.CommandFunc{runInventory, runRecordFacts} {
		for _, argument := range []string{"positional", "--bogus"} {
			standardError.Reset()
			require.Equal(t, cli.ExitUsage, command(t.Context(), environment, []string{argument}))
			require.NotEmpty(t, standardError.String())
		}
	}
	require.Equal(t, cli.ExitUsage, runInventory(t.Context(), environment, []string{"--root", t.TempDir()}))
	require.Equal(t, cli.ExitUsage, runRecordFacts(t.Context(), environment, []string{"--root", t.TempDir()}))
	environment.Stderr = failedWriter{}
	require.Equal(t, cli.ExitInternal, runInventory(t.Context(), environment, []string{"extra"}))
}

func TestHelpRequestSucceeds(t *testing.T) {
	for _, command := range []cli.CommandFunc{runInventory, runRecordFacts, checkGeneratedCommand(exec.CommandContext)} {
		for _, argument := range []string{"-h", "--help"} {
			standardError := new(bytes.Buffer)
			environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: standardError}
			require.Equal(t, cli.ExitClean, command(t.Context(), environment, []string{argument}))
			require.Contains(t, standardError.String(), "-root")
		}
	}
}

func TestParseFlags(t *testing.T) {
	flags := flag.NewFlagSet("test", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	flags.Bool("check", false, "")

	code, proceed := parseFlags(flags, []string{"--check"})
	require.True(t, proceed)
	require.Equal(t, cli.ExitClean, code)

	code, proceed = parseFlags(flags, []string{"-h"})
	require.False(t, proceed)
	require.Equal(t, cli.ExitClean, code)

	code, proceed = parseFlags(flags, []string{"--missing"})
	require.False(t, proceed)
	require.Equal(t, cli.ExitUsage, code)
}

func TestArgumentExitCode(t *testing.T) {
	for _, usage := range []error{
		periwinkleinstrument.ErrNotPeriwinkleTree,
		periwinkleinstrument.ErrInvalidRevision,
		periwinkleinstrument.ErrRevisionUnavailable,
		periwinkleinstrument.ErrRefusedLink,
	} {
		require.Equal(t, cli.ExitUsage, argumentExitCode(fmt.Errorf("wrapped: %w", usage)))
	}
	require.Equal(t, cli.ExitInternal, argumentExitCode(context.Canceled))
	require.Equal(t, cli.ExitInternal, argumentExitCode(io.ErrUnexpectedEOF))
}

func TestRecordFactsWithoutRevisionNeedsReviewed(t *testing.T) {
	root, directory := commandTree(t), t.TempDir()
	standardError := new(bytes.Buffer)
	environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: standardError}

	code := runRecordFacts(t.Context(), environment, []string{"--root", root, "--out", directory})

	assert.Equal(t, cli.ExitUsage, code)
	assert.Contains(t, standardError.String(), periwinkleinstrument.ErrRevisionUnavailable.Error())
	assert.Contains(t, standardError.String(), "reviewed")
	entries, err := os.ReadDir(directory)
	require.NoError(t, err)
	assert.Empty(t, entries)
}

func TestRecordFactsInGitWorktree(t *testing.T) {
	root, directory := commandTree(t), t.TempDir()
	const commit = "0123456789abcdef0123456789abcdef01234567"
	common := filepath.Join(t.TempDir(), "main.git")
	worktreeGit := filepath.Join(common, "worktrees", "feature")
	require.NoError(t, os.MkdirAll(filepath.Join(common, "refs", "heads"), 0o700))
	require.NoError(t, os.MkdirAll(worktreeGit, 0o700))
	require.NoError(t, os.WriteFile(filepath.Join(common, "refs", "heads", "feature"), []byte(commit+"\n"), 0o600))
	require.NoError(t, os.WriteFile(filepath.Join(worktreeGit, "HEAD"), []byte("ref: refs/heads/feature\n"), 0o600))
	require.NoError(t, os.WriteFile(filepath.Join(worktreeGit, "commondir"), []byte("../..\n"), 0o600))
	require.NoError(t, os.WriteFile(filepath.Join(root, ".git"), []byte("gitdir: "+worktreeGit+"\n"), 0o600))
	standardError := new(bytes.Buffer)
	environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: standardError}

	require.Equal(t, cli.ExitClean, runRecordFacts(t.Context(), environment, []string{"--root", root, "--out", directory}), standardError.String())

	data, err := os.ReadFile(filepath.Join(directory, periwinkleinstrument.WireLayoutID, periwinkleinstrument.WireLayoutFactKey+".json"))
	require.NoError(t, err)
	assert.Contains(t, string(data), commit)
	assert.NotContains(t, string(data), "unreviewed")
}

func TestNotifyInterruptStopsAfterStop(t *testing.T) {
	ctx, stop := notifyInterrupt(t.Context())
	require.NoError(t, ctx.Err())
	stop()
	stop()
	require.ErrorIs(t, ctx.Err(), context.Canceled)
}

func TestRecordFactsCancellationIsInternalFailure(t *testing.T) {
	root, directory := commandTree(t), t.TempDir()
	standardError := new(bytes.Buffer)
	environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: standardError}
	ctx := &lateCancelContext{Context: context.Background()}

	code, err := writeOrCheckFacts(ctx, environment, factOptions{source: root, directory: directory, reviewed: "review"})

	assert.ErrorIs(t, err, context.Canceled)
	assert.Equal(t, cli.ExitInternal, code)
	entries, readErr := os.ReadDir(directory)
	require.NoError(t, readErr)
	assert.Empty(t, entries)
}

func TestInventoryCancellationIsInternalFailure(t *testing.T) {
	root := commandTree(t)
	standardError := new(bytes.Buffer)
	environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: standardError}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()

	code := runInventory(ctx, environment, []string{"--root", root, "--facts", ""})

	assert.Contains(t, standardError.String(), context.Canceled.Error())
	assert.Equal(t, cli.ExitInternal, code)
}

func TestRecordFactsInvalidRevisionIsUsageError(t *testing.T) {
	root, directory := commandTree(t), t.TempDir()
	environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: io.Discard}

	assert.Equal(t, cli.ExitUsage, runRecordFacts(t.Context(), environment, []string{"--root", root, "--out", directory, "--reviewed", "  "}))
	assert.Equal(t, cli.ExitUsage, runRecordFacts(t.Context(), environment, []string{"--root", root, "--out", directory, "--reviewed", "\xff"}))
}

func TestRecordFactsAndInventory(t *testing.T) {
	root, directory := commandTree(t), t.TempDir()
	t.Setenv(rootEnvironment, root)
	t.Setenv(factsDirectoryEnvironment, directory)
	var standardOutput, standardError bytes.Buffer
	environment := cli.Env{Name: binaryName, Stdout: &standardOutput, Stderr: &standardError}
	require.Equal(t, cli.ExitClean, runRecordFacts(t.Context(), environment, []string{"--reviewed", "review"}), standardError.String())
	require.Equal(t, cli.ExitClean, runRecordFacts(t.Context(), environment, []string{"--reviewed", "review", "--check"}), standardError.String())
	standardOutput.Reset()
	require.Equal(t, cli.ExitClean, runInventory(t.Context(), environment, []string{"--json"}), standardError.String())
	require.Contains(t, standardOutput.String(), periwinkleinstrument.InventoryReportSchema)
	standardOutput.Reset()
	require.Equal(t, cli.ExitClean, runInventory(t.Context(), environment, nil), standardError.String())
	require.Contains(t, standardOutput.String(), "Instruments")
	environment.Stdout = failedWriter{}
	require.Equal(t, cli.ExitInternal, runInventory(t.Context(), environment, nil))
}

func TestCheckFactsAfterCommit(t *testing.T) {
	root, directory := commandTree(t), t.TempDir()
	t.Setenv(rootEnvironment, root)
	t.Setenv(factsDirectoryEnvironment, directory)
	const first = "0123456789abcdef0123456789abcdef01234567"
	const second = "89abcdef0123456789abcdef0123456789abcdef"
	head := filepath.Join(root, ".git", "HEAD")
	require.NoError(t, os.Mkdir(filepath.Dir(head), 0o700))
	require.NoError(t, os.WriteFile(head, []byte(first), 0o600))
	var standardError bytes.Buffer
	environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: &standardError}
	require.Equal(t, cli.ExitClean, runRecordFacts(t.Context(), environment, nil), standardError.String())
	require.NoError(t, os.WriteFile(head, []byte(second), 0o600))
	require.Equal(t, cli.ExitClean, runRecordFacts(t.Context(), environment, []string{"--check"}), standardError.String())
	require.Equal(t, cli.ExitClean, runRecordFacts(t.Context(), environment, []string{"--check", "--reviewed", first}), standardError.String())
	require.Equal(t, cli.ExitFindings, runRecordFacts(t.Context(), environment, []string{"--check", "--reviewed", second}))
	require.Contains(t, standardError.String(), "stale")

	path := filepath.Join(directory, periwinkleinstrument.GeneratedCodeID, periwinkleinstrument.GeneratedBudgetsFactKey+".json")
	original, err := os.ReadFile(path)
	require.NoError(t, err)
	const digest = `"generated_sha256": "`
	offset := bytes.Index(original, []byte(digest))
	require.GreaterOrEqual(t, offset, 0)
	changedDigest := bytes.Clone(original)
	offset += len(digest)
	require.Less(t, offset, len(changedDigest))
	if changedDigest[offset] == '0' {
		changedDigest[offset] = '1'
	} else {
		changedDigest[offset] = '0'
	}
	for _, changed := range [][]byte{
		bytes.Replace(original, []byte(first), []byte(second), 1),
		changedDigest,
	} {
		require.NotEqual(t, original, changed)
		require.NoError(t, os.WriteFile(path, changed, 0o600))
		standardError.Reset()
		require.Equal(t, cli.ExitFindings, runRecordFacts(t.Context(), environment, []string{"--check"}))
		require.Contains(t, standardError.String(), periwinkleinstrument.GeneratedBudgetsFactKey)
		current, err := os.ReadFile(path)
		require.NoError(t, err)
		require.Equal(t, changed, current)
	}
}

func TestCheckRecordedRevision(t *testing.T) {
	directory := t.TempDir()
	t.Setenv(rootEnvironment, commandTree(t))
	t.Setenv(factsDirectoryEnvironment, directory)
	var standardError bytes.Buffer
	environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: &standardError}
	const label = "refs/heads/review"
	require.Equal(t, cli.ExitClean, runRecordFacts(t.Context(), environment, []string{"--reviewed", label}), standardError.String())
	require.Equal(t, cli.ExitClean, runRecordFacts(t.Context(), environment, []string{"--check"}), standardError.String())

	path := filepath.Join(directory, periwinkleinstrument.WireLayoutID, periwinkleinstrument.WireLayoutFactKey+".json")
	original, err := os.ReadFile(path)
	require.NoError(t, err)
	for _, replacement := range []string{"", "  ", "another label"} {
		changed := bytes.Replace(original, []byte(label), []byte(replacement), 1)
		require.NotEqual(t, original, changed)
		require.NoError(t, os.WriteFile(path, changed, 0o600))
		standardError.Reset()
		require.Equal(t, cli.ExitFindings, runRecordFacts(t.Context(), environment, []string{"--check"}))
		require.NotEmpty(t, standardError.String())
	}
}

func TestFactPathsAndDrift(t *testing.T) {
	environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: io.Discard}
	directory := t.TempDir()
	targets := []factTarget{{path: "test/first.json", data: []byte("first")}, {path: "test/second.json", data: []byte("second")}}
	code, err := writeOrCheckFacts(t.Context(), environment, factOptions{directory: filepath.Join(directory, "missing"), check: true})
	require.Equal(t, cli.ExitFindings, code)
	require.ErrorIs(t, err, os.ErrNotExist)
	root, err := periwinkleinstrument.OpenDirectory(directory, safedisk.ModeReadWrite)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })
	code, err = processFacts(t.Context(), environment, root, targets, false)
	require.NoError(t, err)
	require.Equal(t, cli.ExitClean, code)
	targets[0].data = []byte("stale")
	targets[1].data = []byte("short")
	code, err = processFacts(t.Context(), environment, root, targets, true)
	require.Equal(t, cli.ExitFindings, code)
	require.ErrorContains(t, err, "test/first.json is stale")
	require.ErrorContains(t, err, "test/second.json is stale")
	require.NotErrorIs(t, err, safedisk.ErrFileExceedsLimit)
	ctx, cancel := context.WithCancelCause(t.Context())
	cancel(io.ErrClosedPipe)
	code, err = processFacts(ctx, environment, root, targets, false)
	require.Equal(t, cli.ExitInternal, code)
	require.ErrorIs(t, err, io.ErrClosedPipe)
	require.NoError(t, os.Symlink(directory, filepath.Join(directory, "alias")))
	targets[0].path = "alias/escaped.json"
	code, err = processFacts(t.Context(), environment, root, targets, false)
	require.Equal(t, cli.ExitInternal, code)
	require.Error(t, err)
	require.NoFileExists(t, filepath.Join(directory, "escaped.json"))
}

func TestFactOutputFailure(t *testing.T) {
	environment := cli.Env{Name: binaryName, Stdout: failedWriter{}, Stderr: io.Discard}
	directory := t.TempDir()
	targets := []factTarget{{path: "test/first.json", data: []byte("first")}}
	root, err := periwinkleinstrument.OpenDirectory(directory, safedisk.ModeReadWrite)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })
	code, err := processFacts(t.Context(), environment, root, targets, false)
	require.Equal(t, cli.ExitInternal, code)
	require.ErrorIs(t, err, io.ErrClosedPipe)
	targets[0].path = "test"
	code, err = processFacts(t.Context(), environment, root, targets, false)
	require.Equal(t, cli.ExitInternal, code)
	require.ErrorContains(t, err, "regular output file")
}
