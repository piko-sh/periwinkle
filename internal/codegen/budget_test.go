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
	"bytes"
	"context"
	"errors"
	"math"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func TestFitsOutput(t *testing.T) {
	t.Parallel()
	require.True(t, fitsOutput(0, 0, 0))
	require.True(t, fitsOutput(math.MaxInt-1, 1, math.MaxInt))
	require.True(t, fitsOutput(math.MaxInt, 0, math.MaxInt))
	require.False(t, fitsOutput(math.MaxInt, 1, math.MaxInt))
	require.False(t, fitsOutput(math.MaxInt, math.MaxInt, math.MaxInt))
	require.False(t, fitsOutput(1, 0, 0))
	require.False(t, fitsOutput(math.MinInt, 0, math.MaxInt))
	require.False(t, fitsOutput(1, math.MinInt, math.MaxInt))
	require.False(t, fitsOutput(1, 0, math.MinInt))
}

func TestOutputLimit(t *testing.T) {
	t.Parallel()
	require.Equal(t, 8, outputLimit(math.MinInt, 8))
	require.Equal(t, 8, outputLimit(0, 8))
	require.Equal(t, 1, outputLimit(1, 8))
	require.Equal(t, math.MaxInt, outputLimit(math.MaxInt, 8))
}

func TestCheckSchemaBudget(t *testing.T) {
	t.Parallel()
	budget := outputFor(t.Context(), Options{MaxTotalBytes: 10, MaxFileBytes: 6})
	budget.remaining -= 5
	parsed := schema.Schema{CanonicalASTBytes: []byte("abc"), LineageASTBytes: []byte("de")}
	require.NoError(t, budget.checkSchema(&parsed))
	parsed.LineageASTBytes = []byte("def")
	err := budget.checkSchema(&parsed)
	require.ErrorIs(t, err, ErrOutputLimit)
	require.ErrorContains(t, err, "the embedded schema needs 3 and 3 bytes, 5 are left")
	budget = outputFor(t.Context(), Options{MaxTotalBytes: 7, MaxFileBytes: 6})
	require.NoError(t, budget.checkSchema(&parsed))
	parsed.CanonicalASTBytes = []byte("abcd")
	require.ErrorIs(t, budget.checkSchema(&parsed), ErrOutputLimit)
}

func TestSourceBufferRejectsWholeWrite(t *testing.T) {
	t.Parallel()
	tree := newSyntax(outputFor(t.Context(), Options{MaxTotalBytes: 4}), false)
	output := sourceBuffer{tree: tree, content: bytes.Buffer{}}
	output.text("ab")
	written, err := output.Write([]byte("cde"))
	require.ErrorIs(t, err, ErrOutputLimit)
	require.ErrorContains(t, err, "the file needs at least 5 bytes but only 4 bytes are left for it")
	require.Zero(t, written)
	require.Equal(t, "ab", output.content.String())
	output.text("cd")
	require.Equal(t, "ab", output.content.String())
	require.Equal(t, 4, tree.output.remaining)
}

func TestGenerationCancellationCause(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancelCause(t.Context())
	cause := errors.New("cancelled by caller")
	cancel(cause)

	files, err := GenerateContext(ctx, nil, Options{})
	require.ErrorIs(t, err, cause)
	require.Nil(t, files)
	files, err = GenerateLineageContext(ctx, nil, Options{})
	require.ErrorIs(t, err, cause)
	require.Nil(t, files)
	files, err = checkGeneration(ctx, []GeneratedFile{{Name: "sample.go"}}, ErrOutputLimit)
	require.ErrorIs(t, err, cause)
	require.Nil(t, files)
}

func TestGenerationFileAndAggregateLimits(t *testing.T) {
	t.Parallel()
	parsed := parseAndVetInline(t, seedSchema)
	checkOutputLimits(t, func(options Options) ([]GeneratedFile, error) {
		return GenerateContext(t.Context(), parsed, options)
	})
}

func TestLineageFileAndAggregateLimits(t *testing.T) {
	t.Parallel()
	revisions := loadChargeOrderLineage(t)
	checkOutputLimits(t, func(options Options) ([]GeneratedFile, error) {
		return GenerateLineageContext(t.Context(), revisions, options)
	})
}

func checkOutputLimits(t *testing.T, generate func(Options) ([]GeneratedFile, error)) {
	t.Helper()
	options := Options{EmitTests: true, EmitRocqDirectives: true, EmitJSONInspect: true}
	expected, err := generate(options)
	require.NoError(t, err)
	require.GreaterOrEqual(t, len(expected), 3)
	for _, file := range expected {
		options.MaxFileBytes = max(options.MaxFileBytes, len(file.Content))
		options.MaxTotalBytes += len(file.Content)
	}
	actual, err := generate(options)
	require.NoError(t, err)
	require.Equal(t, expected, actual)

	options.MaxFileBytes--
	actual, err = generate(options)
	require.ErrorIs(t, err, ErrOutputLimit)
	require.Nil(t, actual)

	options.MaxFileBytes++
	options.MaxTotalBytes--
	actual, err = generate(options)
	require.ErrorIs(t, err, ErrOutputLimit)
	require.Nil(t, actual)
}

func TestNeededBytesStopsAtTheLargestInt(t *testing.T) {
	t.Parallel()
	require.Equal(t, 7, neededBytes(3, 4))
	require.Equal(t, math.MaxInt, neededBytes(math.MaxInt-1, 2))
	require.Equal(t, 3, neededBytes(3, 0))
}
