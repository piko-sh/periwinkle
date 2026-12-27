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

//rocq:generator []string generateCommandArgs inputs=all
//rocq:generator *flag.FlagSet generateCommandFlags inputs=all
package main

import (
	"bytes"
	"context"
	"errors"
	"flag"
	"io"
	"math"
	"strconv"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestSubcommandHelpExitsSuccessfully(t *testing.T) {
	t.Parallel()

	for _, command := range []string{"generate", "vet", "compatibility", "fmt", "inspect", "version"} {
		for _, flagName := range []string{"-h", "--help"} {
			code, stdout, stderr := runCLI([]string{command, flagName}, "")
			assert.Equal(t, exitSuccess, code, "%s %s: %s", command, flagName, stderr)
			assert.Empty(t, stdout)
			assert.Contains(t, stderr, "Usage of "+command, command)
		}
		code, _, _ := runCLI([]string{command, "--no-such-flag"}, "")
		assert.Equal(t, exitUsage, code, command)
	}
}

func TestCommandByteBudgets(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	first := writeFixture(t, directory, "first.pwk", testSchemaV0)
	second := writeFixture(t, directory, "second.pwk", testSchemaV1Compatible)
	total := strconv.Itoa(len(testSchemaV0) + len(testSchemaV1Compatible) - 1)
	for _, command := range []string{"generate", "vet", "compatibility", "fmt"} {
		code, _, stderr := runCLI([]string{command, "--max-total-bytes", total, first, second}, "")
		require.Equal(t, exitFailure, code, "%s %s", command, stderr)
		require.Contains(t, stderr, "maximum byte limit")
		code, _, stderr = runCLI([]string{command, "--max-bytes", strconv.FormatInt(math.MaxInt64, 10), first}, "")
		require.Equal(t, exitUsage, code)
		require.Contains(t, stderr, strconv.Itoa(math.MaxInt-1), command)
		code, _, stderr = runCLI([]string{command, "--max-total-bytes", "0", first}, "")
		require.Equal(t, exitUsage, code)
		require.Contains(t, stderr, "--max-total-bytes must be positive", command)
	}
	for _, flagName := range []string{"--max-generated-file-bytes", "--max-generated-total-bytes"} {
		code, _, stderr := runCLI([]string{"generate", flagName, "1", "--check", first}, "")
		require.Equal(t, exitFailure, code, stderr)
		require.Contains(t, stderr, "generated output exceeds limit")
		code, _, _ = runCLI([]string{"generate", flagName, "0", first}, "")
		require.Equal(t, exitUsage, code)
	}
}

func TestSchemaInputFlagLimits(t *testing.T) {
	t.Parallel()

	parse := func(arguments ...string) (*schemaInputFlags, *flag.FlagSet) {
		t.Helper()
		var inputs schemaInputFlags
		flagSet := flag.NewFlagSet("vet", flag.ContinueOnError)
		flagSet.SetOutput(io.Discard)
		inputs.registerInputs(flagSet)
		code, proceed := parseCommandFlags(flagSet, arguments)
		require.True(t, proceed)
		require.Equal(t, exitSuccess, code)
		return &inputs, flagSet
	}

	inputs, flagSet := parse()
	require.True(t, inputs.validateFileLimit(flagSet))
	require.True(t, inputs.validateTotalLimit(flagSet))
	assert.Equal(t, defaultSchemaMaxBytes, inputs.maxTotalBytes)

	inputs, flagSet = parse("--max-bytes", strconv.FormatInt(2*defaultSchemaMaxBytes, 10))
	require.True(t, inputs.validateTotalLimit(flagSet))
	assert.Equal(t, 2*defaultSchemaMaxBytes, inputs.maxTotalBytes, "the batch default grows with --max-bytes")

	inputs, flagSet = parse("--max-total-bytes", "0")
	assert.False(t, inputs.validateTotalLimit(flagSet), "an explicit zero is rejected")

	inputs, flagSet = parse("--max-bytes", strconv.FormatInt(math.MaxInt64, 10))
	assert.False(t, inputs.validateFileLimit(flagSet))

	flagSet = flag.NewFlagSet("vet", flag.ContinueOnError)
	flagSet.SetOutput(io.Discard)
	code, proceed := parseCommandFlags(flagSet, []string{"-h"})
	assert.Equal(t, exitSuccess, code)
	assert.False(t, proceed)
	code, proceed = parseCommandFlags(flagSet, []string{"--unknown"})
	assert.Equal(t, exitUsage, code)
	assert.False(t, proceed)
}

func generateCommandArgs(mode uint8) []string {
	switch mode % 9 {
	case 0:
		return nil
	case 1:
		return []string{"-h"}
	case 2:
		return []string{"--help"}
	case 3:
		return []string{"--unknown"}
	case 4:
		return []string{"--max-bytes=0"}
	case 5:
		return []string{"--max-total-bytes=0"}
	case 6:
		return []string{"--max-bytes=1", "--max-total-bytes=1"}
	case 7:
		return []string{"--lineage", "--help"}
	default:
		return []string{"-w", "--check"}
	}
}

func generateCommandFlags(discard bool) *flag.FlagSet {
	set := flag.NewFlagSet("command", flag.ContinueOnError)
	set.SetOutput(generateLineageWriter(discard))
	return set
}

//rocq:generator *schemaInputFlags generateInputFlags inputs=all
func generateInputFlags(file, total int64) *schemaInputFlags {
	return &schemaInputFlags{maxBytes: file, maxTotalBytes: total}
}

//rocq:ensures result claim=P-CLI-EXIT
func probeInputLimits(file, total int64, explicit bool) bool {
	flags := generateCommandFlags(true)
	var config schemaInputFlags
	config.registerInputs(flags)
	args := []string{"--max-bytes=" + strconv.FormatInt(file, 10)}
	if explicit {
		args = append(args, "--max-total-bytes="+strconv.FormatInt(total, 10))
	}
	if code, ok := parseCommandFlags(flags, args); !ok || code != exitSuccess {
		return false
	}
	if config.validateFileLimit(flags) != (file > 0 && file < math.MaxInt) {
		return false
	}
	valid := config.validateTotalLimit(flags)
	if explicit {
		return valid == (total > 0) && config.maxTotalBytes == total
	}
	return valid && config.maxTotalBytes == max(file, defaultSchemaMaxBytes)
}

//rocq:ensures result claim=P-CLI-EXIT
func probeCommandExit(mode uint8, cancelled bool) bool {
	calls := [...][]string{nil, {"help"}, {"version"}, {"unknown"}, {"version", "extra"}, {"fmt", "--bad-flag"}, {"inspect", "-h"}, {"generate", "--help"}, {"compatibility", "--max-bytes=0"}, {"vet", "-h"}}
	exits := [...]int{exitUsage, exitSuccess, exitSuccess, exitUsage, exitUsage, exitUsage, exitSuccess, exitSuccess, exitUsage, exitSuccess}
	index := int(mode) % len(calls)
	ctx, cancel := context.WithCancelCause(context.Background())
	defer cancel(nil)
	if cancelled {
		cancel(io.ErrClosedPipe)
	}
	var out, report bytes.Buffer
	actual := runContext(ctx, calls[index], nil, &out, &report)
	if cancelled {
		return actual == exitInternal && errors.Is(context.Cause(ctx), io.ErrClosedPipe)
	}
	return actual == exits[index] && (out.Len() != 0 || report.Len() != 0)
}

func TestCLIFlagReceipts(t *testing.T) {
	t.Parallel()
	for _, file := range []int64{math.MinInt64, -1, 0, 1, defaultSchemaMaxBytes, math.MaxInt - 1, math.MaxInt, math.MaxInt64} {
		for _, total := range []int64{-1, 0, 1, 2, defaultSchemaMaxBytes, math.MaxInt64} {
			for _, explicit := range []bool{false, true} {
				require.True(t, probeInputLimits(file, total, explicit), "file=%d total=%d explicit=%t", file, total, explicit)
			}
		}
	}
	for i := range uint8(10) {
		require.True(t, probeCommandExit(i, false), "command=%d", i)
		require.True(t, probeCommandExit(i, true), "cancelled command=%d", i)
	}
}

func generateParsedOperands(mode uint8) []string {
	switch mode % 5 {
	case 0:
		return []string{"input.pwk"}
	case 1:
		return []string{"--", "-"}
	case 2:
		return []string{"--max-bytes=1", "input.pwk"}
	default:
		return generateCommandArgs(mode / 5)
	}
}

func TestCLIParsedOperands(t *testing.T) {
	t.Parallel()
	for _, name := range []string{"input.pwk", "-"} {
		var args []string
		if name == "-" {
			args = generateParsedOperands(1)
		} else {
			args = generateParsedOperands(0)
		}
		_, paths, code, ok := parseGenerateFlags(args, io.Discard)
		assert.True(t, ok, "generate %q", name)
		assert.Equal(t, exitSuccess, code, "generate %q", name)
		assert.Equal(t, []string{name}, paths)
		_, path, code, ok := parseInspectFlags(args, io.Discard)
		assert.True(t, ok, "inspect %q", name)
		assert.Equal(t, exitSuccess, code, "inspect %q", name)
		assert.Equal(t, name, path)
	}
}
