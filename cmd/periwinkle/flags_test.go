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
