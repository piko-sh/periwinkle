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
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"rocqhopper.sh/rocqhopper/cmd/cli"
)

const (
	validReport = `{"meta":{"Toolchain":"Rocq"},"claims":[
 {"Subject":{"Entity":{"Path":"piko.sh/periwinkle/generatedcorpus/i18n.Test","Config":1}},"Evidence":{"Level":"PROVED","Certified":true}},
 {"Subject":{"Entity":{"Path":"piko.sh/periwinkle/generatedcorpus/i18n.Test","Config":2}},"Evidence":{"Level":"INFERRED"}}
]}`
)

func TestValidateGeneratedReport(t *testing.T) {
	t.Parallel()
	certified, err := validateGeneratedReport([]byte(validReport), "i18n")
	require.NoError(t, err)
	require.Equal(t, 1, certified)
	for _, invalid := range []string{
		"{", "{}", strings.ReplaceAll(validReport, "Rocq", "none"),
		strings.ReplaceAll(validReport, "i18n", "i18n_extra"),
		strings.ReplaceAll(validReport, "INFERRED", "NOT-ANALYSED"),
		strings.ReplaceAll(validReport, "INFERRED", "UNKNOWN"),
		strings.ReplaceAll(validReport, "INFERRED", "UNRECOGNISED"),
		strings.ReplaceAll(validReport, `"Config":2`, `"Config":1`),
	} {
		_, err = validateGeneratedReport([]byte(invalid), "i18n")
		require.Error(t, err)
	}
}

func TestCheckGeneratedReports(t *testing.T) {
	t.Parallel()
	root, stage, reports := commandTree(t), t.TempDir(), t.TempDir()
	marker := filepath.Join(stage, "keep")
	require.NoError(t, os.WriteFile(marker, []byte("keep"), 0o600))
	var standardOutput, standardError bytes.Buffer
	environment := cli.Env{Name: binaryName, Stdout: &standardOutput, Stderr: &standardError}
	arguments := []string{"--root", root, "--stage-dir", stage, "--pkg", "i18n"}
	fast := func(ctx context.Context, _ string, arguments ...string) *exec.Cmd {
		assert.Contains(t, arguments, "none")
		assert.NotContains(t, arguments, "--certify")
		return exec.CommandContext(ctx, "echo", "fast")
	}
	require.Equal(t, cli.ExitClean, runCheckGenerated(t.Context(), environment, arguments, fast), standardError.String())
	require.Contains(t, standardOutput.String(), "fast")
	certified := append(arguments, "--certify", "--reports-dir", reports)
	certify := func(ctx context.Context, _ string, arguments ...string) *exec.Cmd {
		assert.Contains(t, arguments, "--certify")
		assert.Contains(t, arguments, "--prove=auto")
		assert.Contains(t, arguments, "./i18n")
		assert.NotContains(t, arguments, "none")
		return exec.CommandContext(ctx, "echo", validReport)
	}
	require.Equal(t, cli.ExitClean, runCheckGenerated(t.Context(), environment, certified, certify), standardError.String())
	path := filepath.Join(reports, "generated_i18n.json")
	data, err := os.ReadFile(path)
	require.NoError(t, err)
	require.JSONEq(t, validReport, string(data))
	empty := func(ctx context.Context, _ string, _ ...string) *exec.Cmd {
		return exec.CommandContext(ctx, "echo", "{}")
	}
	require.Equal(t, cli.ExitFindings, runCheckGenerated(t.Context(), environment, certified, empty))
	data, err = os.ReadFile(path)
	require.NoError(t, err)
	require.JSONEq(t, validReport, string(data))
	entries, err := os.ReadDir(stage)
	require.NoError(t, err)
	require.Len(t, entries, 1)
	require.FileExists(t, marker)
}

func TestCheckGeneratedBatchReport(t *testing.T) {
	if testing.Short() {
		t.Skip("publishes a report larger than 64 MiB")
	}
	const ordinaryMiB = 64
	root, reports := commandTree(t), t.TempDir()
	_, claims, ok := strings.Cut(validReport, "[")
	require.True(t, ok)
	report := strings.TrimSuffix(validReport, "]}") + "," + strings.ReplaceAll(claims, "i18n", "lineage_fixture")
	produce := func(ctx context.Context, _ string, arguments ...string) *exec.Cmd {
		assert.Contains(t, arguments, "--certify")
		space := strings.Repeat(" ", 1<<20)
		pieces := make([]io.Reader, 0, ordinaryMiB+1)
		for range ordinaryMiB {
			pieces = append(pieces, strings.NewReader(space))
		}
		command := exec.CommandContext(ctx, "cat")
		command.Stdin = io.MultiReader(append(pieces, strings.NewReader(report))...)
		return command
	}
	var diagnostic bytes.Buffer
	environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: &diagnostic}
	args := []string{"--root", root, "--stage-dir", t.TempDir(), "--batch", "--certify", "--reports-dir", reports}
	require.Equal(t, cli.ExitClean, runCheckGenerated(t.Context(), environment, args, produce), diagnostic.String())
	info, err := os.Stat(filepath.Join(reports, batchReportName))
	require.NoError(t, err)
	require.Equal(t, int64((ordinaryMiB<<20)+len(report)), info.Size())
}

func TestCheckGeneratedFailures(t *testing.T) {
	t.Parallel()
	root, stage := commandTree(t), t.TempDir()
	standardError := new(bytes.Buffer)
	environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: standardError}
	arguments := []string{"--root", root, "--stage-dir", stage}
	failing := func(ctx context.Context, _ string, _ ...string) *exec.Cmd { return exec.CommandContext(ctx, "false") }
	require.Equal(t, cli.ExitUsage, runCheckGenerated(t.Context(), environment, append(arguments, "--pkg", "missing"), failing))
	require.Equal(t, cli.ExitFindings, runCheckGenerated(t.Context(), environment, arguments, failing), "a failed check is a finding")
	require.Contains(t, standardError.String(), "lineage_fixture")
	require.Equal(t, cli.ExitFindings, runCheckGenerated(t.Context(), environment, append(arguments, "--batch"), failing))

	waiting := func(ctx context.Context, _ string, _ ...string) *exec.Cmd {
		return exec.CommandContext(ctx, "sleep", "60")
	}
	require.Equal(t, cli.ExitInternal, runCheckGenerated(t.Context(), environment, append(arguments, "--timeout=1ns"), waiting), "a timeout is operational")
	require.Contains(t, standardError.String(), errPackageTimeout.Error())

	unavailable := func(context.Context, string, ...string) *exec.Cmd { return nil }
	require.Equal(t, cli.ExitInternal, runCheckGenerated(t.Context(), environment, arguments, unavailable), "a missing checker is operational")
	require.Equal(t, cli.ExitInternal, runCheckGenerated(t.Context(), environment, append(arguments, "--batch"), unavailable))

	passing := func(ctx context.Context, _ string, _ ...string) *exec.Cmd {
		return exec.CommandContext(ctx, "echo", "ok")
	}
	environment.Stdout = failedWriter{}
	require.Equal(t, cli.ExitInternal, runCheckGenerated(t.Context(), environment, arguments, passing), "an output failure is operational")
}

func TestCheckGeneratedResolvesFalsifyCache(t *testing.T) {
	root, stage := commandTree(t), t.TempDir()
	working := t.TempDir()
	t.Chdir(working)
	want := filepath.Join(working, "cache", "falsify")
	var seen []string
	capture := func(ctx context.Context, _ string, arguments ...string) *exec.Cmd {
		seen = arguments
		return exec.CommandContext(ctx, "true")
	}
	environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: io.Discard}
	arguments := []string{"--root", root, "--stage-dir", stage, "--pkg", "i18n", "--falsify-cache", filepath.Join("cache", "falsify")}
	require.Equal(t, cli.ExitClean, runCheckGenerated(t.Context(), environment, arguments, capture))
	index := slices.Index(seen, "--falsify-cache")
	require.GreaterOrEqual(t, index, 0)
	require.Equal(t, want, seen[index+1], "the child runs in the staged module, so the cache path must be absolute")
}

func TestCheckExitCode(t *testing.T) {
	t.Parallel()
	finding := &checkFinding{err: errZeroCertified}
	require.Equal(t, cli.ExitFindings, checkExitCode(finding))
	require.Equal(t, cli.ExitFindings, checkExitCode(errors.Join(fmt.Errorf("a: %w", finding), fmt.Errorf("b: %w", finding))))
	require.Equal(t, cli.ExitInternal, checkExitCode(fmt.Errorf("a: %w", errors.Join(finding, errOutput))))
	require.Equal(t, cli.ExitInternal, checkExitCode(errPackageTimeout))
	require.Equal(t, cli.ExitInternal, checkExitCode(context.Canceled))
	require.Equal(t, cli.ExitInternal, checkExitCode(nil))
	require.ErrorIs(t, finding, errZeroCertified)
	require.Equal(t, errZeroCertified.Error(), finding.Error())
}

func TestCheckGeneratedUsage(t *testing.T) {
	standardError := new(bytes.Buffer)
	environment := cli.Env{Name: binaryName, Stdout: io.Discard, Stderr: standardError}
	for _, argument := range []string{"positional", "--bogus"} {
		standardError.Reset()
		require.Equal(t, cli.ExitUsage, runCheckGenerated(t.Context(), environment, []string{argument}, exec.CommandContext))
		require.NotEmpty(t, standardError.String())
	}
	for _, testCase := range []struct {
		want      error
		arguments []string
	}{
		{want: errInvalidTimeout, arguments: []string{"--timeout=0s"}},
		{want: errInvalidTimeout, arguments: []string{"--timeout=-1s"}},
		{want: errReportsNeedCertify, arguments: []string{"--reports-dir", t.TempDir()}},
	} {
		standardError.Reset()
		require.Equal(t, cli.ExitUsage, runCheckGenerated(t.Context(), environment, testCase.arguments, exec.CommandContext))
		require.Contains(t, standardError.String(), testCase.want.Error())
	}
	require.Equal(t, cli.ExitInternal, runCheckGenerated(t.Context(), environment, []string{"--root", t.TempDir()}, exec.CommandContext))
}

func TestValidateGeneratedReportNeedsToolchain(t *testing.T) {
	t.Parallel()
	for _, toolchain := range []string{"", "none"} {
		report := strings.ReplaceAll(validReport, `"Toolchain":"Rocq"`, `"Toolchain":"`+toolchain+`"`)
		_, err := validateGeneratedReport([]byte(report), "i18n")
		require.ErrorIs(t, err, errMissingToolchain)
	}
}
