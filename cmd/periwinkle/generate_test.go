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
	"flag"
	"io"
	"io/fs"
	"math/bits"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"piko.sh/safedisk"

	"piko.sh/periwinkle"
)

func TestGenerateSubcommand(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	schemaPath := writeFixture(t, directory, "widget.pwk", testSchemaV0)
	invalidPath := writeFixture(t, directory, "invalid.pwk", testSchemaInvalidVet)
	outputDirectory := filepath.Join(directory, "gen")

	code, _, stderr := runCLI([]string{"generate", "--out", outputDirectory, "--check", schemaPath}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "missing: widget_pwk.go")
	_, statErr := os.Stat(outputDirectory)
	assert.ErrorIs(t, statErr, os.ErrNotExist)

	code, diffOutput, _ := runCLI([]string{"generate", "--out", outputDirectory, "--diff", schemaPath}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, diffOutput, "--- /dev/null")
	assert.Contains(t, diffOutput, "+++ b/widget_pwk.go")

	code, _, stderr = runCLI([]string{
		"generate",
		"--out", outputDirectory,
		"--emit-tests",
		"--pkg", "custom_widget",
		"--prefix", "custom",
		schemaPath,
	}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	generatedMain, err := os.ReadFile(filepath.Join(outputDirectory, "custom_pwk.go"))
	require.NoError(t, err)
	assert.Contains(t, string(generatedMain), "package custom_widget")
	_, err = os.Stat(filepath.Join(outputDirectory, "custom_pwk_test.go"))
	require.NoError(t, err)

	code, _, stderr = runCLI([]string{
		"generate",
		"--out", outputDirectory,
		"--check",
		"--emit-tests",
		"--pkg", "custom_widget",
		"--prefix", "custom",
		schemaPath,
	}, "")
	assert.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	require.NoError(t, os.WriteFile(filepath.Join(outputDirectory, "custom_pwk.go"), []byte("// stale\n"), 0o600))
	code, _, stderr = runCLI([]string{
		"generate",
		"--out", outputDirectory,
		"--check",
		"--emit-tests",
		"--pkg", "custom_widget",
		"--prefix", "custom",
		schemaPath,
	}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "stale: custom_pwk.go")

	code, diffOutput, _ = runCLI([]string{
		"generate",
		"--out", outputDirectory,
		"--diff",
		"--emit-tests",
		"--pkg", "custom_widget",
		"--prefix", "custom",
		schemaPath,
	}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, diffOutput, "-// stale")

	code, _, stderr = runCLI([]string{"generate", "--out", outputDirectory, schemaPath, schemaPath}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "duplicate output file")

	code, _, _ = runCLI([]string{"generate", "--out", outputDirectory, invalidPath}, "")
	assert.Equal(t, exitFailure, code)
	code, _, _ = runCLI([]string{"generate"}, "")
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"generate", "--max-bytes", "0", schemaPath}, "")
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"generate", "--bad-flag"}, "")
	assert.Equal(t, exitUsage, code)
	code, _, _ = runCLI([]string{"generate", filepath.Join(directory, "nope.pwk")}, "")
	assert.Equal(t, exitFailure, code)
}

func TestGenerateSurfaceFlags(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	schemaPath := writeFixture(t, directory, "widget.pwk", testSchemaV0)
	outputDirectory := filepath.Join(directory, "gen")

	code, _, stderr := runCLI([]string{
		"generate", "--out", outputDirectory, "--emit-encoder=false", "--emit-partial-views=false", "--accessors=pinned,iter", schemaPath,
	}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	generated, err := os.ReadFile(filepath.Join(outputDirectory, "widget_pwk.go"))
	require.NoError(t, err)
	assert.NotContains(t, string(generated), "Encoder struct {")
	assert.NotContains(t, string(generated), "SectionView struct {")
	assert.Contains(t, string(generated), "View struct {")

	code, _, stderr = runCLI([]string{"generate", "--out", outputDirectory, "--emit-tests", "--emit-encoder=false", schemaPath}, "")
	assert.Equal(t, exitUsage, code)
	assert.Contains(t, stderr, "incompatible generation options")

	code, _, stderr = runCLI([]string{"generate", "--out", outputDirectory, "--accessors=pinned,bogus", schemaPath}, "")
	assert.Equal(t, exitUsage, code)
	assert.Contains(t, stderr, `unknown accessor family "bogus"`)

	code, _, stderr = runCLI([]string{"generate", "--out", outputDirectory, "--accessors=pinned,,iter", schemaPath}, "")
	assert.Equal(t, exitUsage, code)
	assert.Contains(t, stderr, `empty item in --accessors: item 2 of "pinned,,iter"`)
	assert.NotContains(t, stderr, "unknown accessor family")
}

func TestGenerateEmitDigestFlag(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	schemaPath := writeFixture(t, directory, "widget.pwk", testSchemaV0)
	plainDirectory := filepath.Join(directory, "plain")
	digestDirectory := filepath.Join(directory, "digest")

	code, _, stderr := runCLI([]string{"generate", "--out", plainDirectory, schemaPath}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	code, _, stderr = runCLI([]string{"generate", "--out", digestDirectory, "--emit-digest", schemaPath}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	plain, err := os.ReadFile(filepath.Join(plainDirectory, "widget_pwk.go"))
	require.NoError(t, err)
	withDigest, err := os.ReadFile(filepath.Join(digestDirectory, "widget_pwk.go"))
	require.NoError(t, err)
	assert.Equal(t, string(plain), string(withDigest), "--emit-digest must not change the main file")
	digestSource, err := os.ReadFile(filepath.Join(digestDirectory, "widget_digest_pwk.go"))
	require.NoError(t, err)
	assert.Contains(t, string(digestSource), `"piko.sh/periwinkle/wire/digest"`)
	_, err = os.Stat(filepath.Join(plainDirectory, "widget_digest_pwk.go"))
	assert.True(t, os.IsNotExist(err))

	code, _, stderr = runCLI([]string{"generate", "--out", digestDirectory, "--emit-digest", "--accessors=none", schemaPath}, "")
	assert.Equal(t, exitUsage, code)
	assert.Contains(t, stderr, "incompatible generation options")
}

func TestParseAccessors(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		value string
		want  periwinkle.AccessorSet
	}{
		{"all", periwinkle.AccessorsAll},
		{"none", 0},
		{"", 0},
		{"pinned", periwinkle.AccessorPinned},
		{"bytes, reference", periwinkle.AccessorBytes | periwinkle.AccessorReference},
		{"counts", periwinkle.AccessorCounts},
		{"pinned,bytes,reference,iter", periwinkle.AccessorsAll &^ periwinkle.AccessorCounts},
		{"pinned,bytes,reference,iter,counts", periwinkle.AccessorsAll},
	}
	for _, testCase := range testCases {
		got, err := parseAccessors(testCase.value)
		require.NoError(t, err, testCase.value)
		assert.Equal(t, testCase.want, got, testCase.value)
	}
	_, err := parseAccessors("pinned,ref")
	require.ErrorIs(t, err, errUnknownAccessorFamily, "the old name ref is no longer accepted")

	_, err = parseAccessors("pinned,bogus")
	require.ErrorIs(t, err, errUnknownAccessorFamily)
	assert.EqualError(t, err, `unknown accessor family "bogus" in --accessors`)
}

func TestParseAccessorsRejectsEmptyItems(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		value   string
		message string
	}{
		{"pinned,,iter", `empty item in --accessors: item 2 of "pinned,,iter"; remove the extra comma`},
		{"pinned,", `empty item in --accessors: item 2 of "pinned,"; remove the extra comma`},
		{",pinned", `empty item in --accessors: item 1 of ",pinned"; remove the extra comma`},
		{"pinned, ,iter", `empty item in --accessors: item 2 of "pinned, ,iter"; remove the extra comma`},
	}
	for _, testCase := range testCases {
		got, err := parseAccessors(testCase.value)
		require.ErrorIs(t, err, errEmptyAccessorItem, testCase.value)
		assert.NotErrorIs(t, err, errUnknownAccessorFamily, testCase.value)
		assert.EqualError(t, err, testCase.message)
		assert.Zero(t, got, testCase.value)
	}
}

func TestGenerateInvalidPackageOverrideIsUsageError(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	schemaPath := writeFixture(t, directory, "widget.pwk", testSchemaV0)
	output := filepath.Join(directory, "out")

	for _, packageName := range []string{"not a package", "_", "func", "1widget"} {
		code, _, stderr := runCLI([]string{"generate", "--pkg", packageName, "--out", output, schemaPath}, "")
		assert.Equal(t, exitUsage, code, packageName)
		assert.Contains(t, stderr, "invalid package name", packageName)
	}
	assert.NoDirExists(t, output)
}

func TestGenerateInvalidPrefixExitStatus(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	schemaPath := writeFixture(t, directory, "widget.pwk", testSchemaV0)
	output := filepath.Join(directory, "out")

	code, _, stderr := runCLI([]string{"generate", "--prefix", "_widget", "--out", output, schemaPath}, "")
	assert.Equal(t, exitUsage, code, stderr)
	assert.Contains(t, stderr, "invalid filename prefix")

	underscoreSchema := writeFixture(t, directory, "underscore.pwk",
		"package widget_pwk\n\nschema _widget\n\n@root\ntype Widget record {\n\tID uint64\n}\n")
	code, _, stderr = runCLI([]string{"generate", "--out", output, underscoreSchema}, "")
	assert.Equal(t, exitFailure, code, stderr)
	assert.Contains(t, stderr, "invalid filename prefix")
	assert.NoDirExists(t, output)
}

func TestGenerateEmitBlockAndFlagOverrides(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	emitSchema := `package widget_pwk

schema widget

emit {
	encoder          true
	builder          false
	views            true
	decode           none
	partial          false
	trusted          true
	accessors        pinned, bytes
	identity         false
	verify_on_encode false
}

type Child record {
	Name string
}

@root
type Widget record {
	ID       uint64
	Title    string
	Children []Child
}
`
	schemaPath := writeFixture(t, directory, "widget.pwk", emitSchema)

	fromSchemaDir := filepath.Join(directory, "from_schema")
	code, _, stderr := runCLI([]string{"generate", "--out", fromSchemaDir, schemaPath}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	fromSchemaBytes, err := os.ReadFile(filepath.Join(fromSchemaDir, "widget_pwk.go"))
	require.NoError(t, err)
	fromSchema := string(fromSchemaBytes)
	assert.Contains(t, fromSchema, "WidgetEncoder struct")
	assert.NotContains(t, fromSchema, "WidgetBuilder struct")
	assert.Contains(t, fromSchema, "WidgetTrustedView struct")
	assert.NotContains(t, fromSchema, "WidgetSectionView struct")
	assert.NotContains(t, fromSchema, "DecodeInto(")
	assert.NotContains(t, fromSchema, "WidgetIdentity")
	assert.NotContains(t, fromSchema, "pwkCheckEncoded")

	overrideDir := filepath.Join(directory, "override")
	code, _, stderr = runCLI([]string{
		"generate", "--out", overrideDir,
		"--emit-builder=true",
		"--emit-trusted-view=false",
		"--emit-salted-identity=true",
		"--emit-verify-on-encode=true",
		"--emit-decode-mode=root",
		schemaPath,
	}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	overrideBytes, err := os.ReadFile(filepath.Join(overrideDir, "widget_pwk.go"))
	require.NoError(t, err)
	overrideSrc := string(overrideBytes)
	assert.Contains(t, overrideSrc, "WidgetBuilder struct")
	assert.NotContains(t, overrideSrc, "WidgetTrustedView struct")
	assert.Contains(t, overrideSrc, "WidgetIdentity struct")
	assert.Contains(t, overrideSrc, "pwkCheckEncodedWidget")
	assert.Contains(t, overrideSrc, "func (v *WidgetView) DecodeInto(")
	assert.NotContains(t, overrideSrc, "func (v ChildView) Decode()")

	writeOnlyDir := filepath.Join(directory, "writeonly")
	code, _, stderr = runCLI([]string{
		"generate", "--out", writeOnlyDir,
		"--emit-views=false",
		"--emit-verify-on-encode=false",
		"--emit-builder=false",
		"--emit-salted-identity=false",
		schemaPath,
	}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	writeOnlyBytes, err := os.ReadFile(filepath.Join(writeOnlyDir, "widget_pwk.go"))
	require.NoError(t, err)
	writeOnlySrc := string(writeOnlyBytes)
	assert.Contains(t, writeOnlySrc, "func EncodeWidget(")
	assert.NotContains(t, writeOnlySrc, "func VerifyWidget(")
	assert.NotContains(t, writeOnlySrc, "WidgetView")

	code, _, stderr = runCLI([]string{"generate", "--out", overrideDir, "--emit-decode-mode=bogus", schemaPath}, "")
	assert.Equal(t, exitUsage, code)
	assert.Contains(t, stderr, `unknown decode mode "bogus"`)

	code, _, stderr = runCLI([]string{"generate", "--out", overrideDir, "--emit-decode=false", "--emit-decode-mode=root", schemaPath}, "")
	assert.Equal(t, exitUsage, code)
	assert.Contains(t, stderr, "conflicting --emit-decode and --emit-decode-mode flags")

	code, _, stderr = runCLI([]string{"generate", "--out", overrideDir, "--emit-decode=true", "--emit-decode-mode=none", schemaPath}, "")
	assert.Equal(t, exitUsage, code)
	assert.Contains(t, stderr, "conflicting --emit-decode and --emit-decode-mode flags")
}

func TestReadExistingForCheck(t *testing.T) {
	t.Parallel()

	sandbox := safedisk.NewMockSandbox("/workspace", safedisk.ModeReadWrite)
	t.Cleanup(func() { require.NoError(t, sandbox.Close()) })
	require.NoError(t, sandbox.WriteFile("same.go", []byte("12345"), 0o640))
	require.NoError(t, sandbox.WriteFile("long.go", []byte("1234567890"), 0o640))
	file := func(name string) periwinkle.GeneratedFile {
		return periwinkle.GeneratedFile{Name: name, Content: []byte("12345")}
	}

	remaining := int64(100)
	data, state, err := readExistingForCheck(sandbox, file("same.go"), false, &remaining, 100)
	require.NoError(t, err)
	assert.Equal(t, existingCurrent, state)
	assert.Equal(t, []byte("12345"), data)

	_, state, err = readExistingForCheck(sandbox, file("long.go"), false, &remaining, 100)
	require.NoError(t, err)
	assert.Equal(t, existingOversized, state, "a longer file is stale without reading it")

	data, state, err = readExistingForCheck(sandbox, file("long.go"), true, &remaining, 100)
	require.NoError(t, err)
	assert.Equal(t, existingStale, state)
	assert.Equal(t, []byte("1234567890"), data, "a diff reads within the per-file limit")

	_, state, err = readExistingForCheck(sandbox, file("long.go"), true, &remaining, 8)
	require.NoError(t, err)
	assert.Equal(t, existingOversized, state)

	_, state, err = readExistingForCheck(sandbox, file("missing.go"), true, &remaining, 100)
	require.NoError(t, err)
	assert.Equal(t, existingMissing, state)

	_, state, err = readExistingForCheck(nil, file("same.go"), false, &remaining, 100)
	require.NoError(t, err)
	assert.Equal(t, existingMissing, state)
}

func TestGenerateCheckReportsEveryStaleFile(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	schemaPath := writeFixture(t, directory, "widget.pwk", testSchemaV0)
	outputDirectory := filepath.Join(directory, "gen")
	arguments := []string{"generate", "--out", outputDirectory, "--emit-tests", schemaPath}
	code, _, stderr := runCLI(arguments, "")
	require.Equal(t, exitSuccess, code, stderr)

	mainPath := filepath.Join(outputDirectory, "widget_pwk.go")
	generated, err := os.ReadFile(mainPath)
	require.NoError(t, err)
	require.NoError(t, os.WriteFile(mainPath, bytes.Repeat(generated, 3), 0o600))
	require.NoError(t, os.Remove(filepath.Join(outputDirectory, "widget_pwk_test.go")))

	limit := strconv.Itoa(2 * len(generated))
	for _, mode := range []string{"--check", "--diff"} {
		code, stdout, stderr := runCLI([]string{"generate", "--out", outputDirectory, "--emit-tests", "--max-generated-file-bytes", limit, mode, schemaPath}, "")
		assert.Equal(t, exitFailure, code, mode)
		assert.Contains(t, stderr, "stale (existing file exceeds the read limit): widget_pwk.go", mode)
		if mode == "--check" {
			assert.Contains(t, stderr, "missing: widget_pwk_test.go")
		} else {
			assert.Contains(t, stdout, "--- /dev/null\n+++ b/widget_pwk_test.go")
		}
	}
}

func TestGenerateOutputErrorsAreInputErrors(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	root := filepath.Join(directory, "root")
	require.NoError(t, os.Mkdir(root, 0o750))
	schemaPath := writeFixture(t, root, "widget.pwk", testSchemaV0)
	notDirectory := writeFixture(t, root, "file", "x")
	for _, mode := range [][]string{nil, {"--check"}, {"--diff"}} {
		for _, out := range []string{filepath.Join(directory, "outside"), notDirectory} {
			arguments := append([]string{"generate", "--root", root, "--out", out}, mode...)
			code, _, stderr := runCLI(append(arguments, schemaPath), "")
			assert.Equal(t, exitFailure, code, "%v: %s", arguments, stderr)
		}
	}
	assert.NoDirExists(t, filepath.Join(directory, "outside"))
}

//rocq:generator *generateFlags generateSurfaceSettings inputs=all
func generateSurfaceSettings(mask uint16, decode bool) *generateFlags {
	return &generateFlags{explicitSurface: generateSurfaceMask(mask) & (explicitSurfaceLimit - 1), emitDecode: decode}
}

//rocq:ensures result claim=P-CLI-EXIT
func probeCLISurface(mask uint16) bool {
	names := [...]string{"emit-partial-views", "emit-trusted-view", "emit-encoder", "emit-builder", "emit-views", "emit-decode", "emit-decode-mode", "emit-salted-identity", "emit-verify-on-encode", "accessors"}
	flags := flag.NewFlagSet("generation", flag.ContinueOnError)
	expected := 0
	for index, name := range names {
		flags.String(name, "", "")
		if mask&(1<<index) != 0 {
			if flags.Set(name, "set") != nil {
				return false
			}
			if name != "emit-decode-mode" || flags.Lookup("emit-decode").Value.String() == "" {
				expected++
			}
		}
	}
	configuration := generateFlags{explicitSurface: collectExplicitSurfaceFlags(flags)}
	if uint16(configuration.explicitSurface) != mask&1023 {
		return false
	}
	configuration.explicitSurface = generateSurfaceMask(mask)
	options := configuration.generateOptions(1)
	if len(options) != 7+expected || cap(options) != len(options) {
		return false
	}
	for _, option := range options {
		if option == nil {
			return false
		}
	}
	return true
}

func TestCLISurface(t *testing.T) {
	t.Parallel()
	for mask := range uint16(1024) {
		require.True(t, probeCLISurface(mask), "surface selection %#x", mask)
		require.True(t, probeCLISurface(mask|0xfc00), "surface selection %#x with unknown bits", mask)
	}
}

func TestSurfaceFlagsReachGeneration(t *testing.T) {
	t.Parallel()

	alwaysForwarded := []string{"emit-tests", "emit-json-inspect", "emit-digest"}
	_, _, usage := runCLI([]string{"generate", "-h"}, "")
	matches := regexp.MustCompile(`(?m)^  -(emit-[a-z-]+|accessors)\b`).FindAllStringSubmatch(usage, -1)
	var seen generateSurfaceMask
	for _, match := range matches {
		if slices.Contains(alwaysForwarded, match[1]) {
			continue
		}
		flags := flag.NewFlagSet("generate", flag.ContinueOnError)
		flags.String(match[1], "", "")
		require.NoError(t, flags.Set(match[1], "set"))
		bit := collectExplicitSurfaceFlags(flags)
		assert.Equal(t, 1, bits.OnesCount16(uint16(bit)), "--%s must select one surface bit", match[1])
		assert.Zero(t, seen&bit, "--%s shares a surface bit", match[1])
		seen |= bit
		configuration := generateFlags{explicitSurface: bit}
		assert.Len(t, configuration.generateOptions(1), generatedBaseOptions+1, "--%s must add one option", match[1])
	}
	assert.Equal(t, explicitSurfaceLimit-1, seen, "every surface bit needs a flag")
}

func TestCLIGenerationAllocations(t *testing.T) {
	var out []periwinkle.GenerateOption
	for _, mask := range []uint16{0, 1, 7, 31, 63, 255, 511, 1023} {
		flags := generateSurfaceSettings(mask, true)
		allocations := testing.AllocsPerRun(30, func() { out = flags.generateOptions(8192) })
		require.LessOrEqual(t, allocations, float64(len(out)+1), "allocations for mask=%d", mask)
	}
}

func TestCLIStaleCancellation(t *testing.T) {
	t.Parallel()
	for _, state := range []existingState{existingStale, existingMissing, existingOversized} {
		ctx, cancel := context.WithCancel(t.Context())
		writer := &cancelOnLineageWrite{cancel: cancel}
		err := reportStaleFile(ctx, generateFlags{}, periwinkle.GeneratedFile{Name: "out"}, nil, state, io.Discard, writer)
		cancel()
		assert.ErrorIs(t, err, context.Canceled, "state=%d", state)
		assert.Equal(t, 1, writer.writes, "state=%d", state)
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	assert.Equal(t, exitInternal, verifyGeneratedFiles(ctx, generateFlags{outputDirectory: t.TempDir()}, nil, io.Discard, io.Discard), "empty cancelled check")
}

//rocq:ensures result claim=P-CLI-EXIT
func probeCLICancelledClassification(mode uint8, reversed, deadline bool) bool {
	input := [...]error{errLineageParse, errTooManyDirectoryEntries, errNotDirectory, periwinkle.ErrDuplicateRevisionVersion, periwinkle.ErrIncompatibleGenerateOptions, periwinkle.ErrVetFailed, periwinkle.ErrGeneratedOutputLimit, periwinkle.ErrInvalidPath}
	err := input[int(mode)%len(input)]
	cancelled := context.Canceled
	if deadline {
		cancelled = context.DeadlineExceeded
	}
	combined := errors.Join(err, cancelled)
	if reversed {
		combined = errors.Join(cancelled, err)
	}
	configuration := generateFlags{prefix: "example"}
	return classifyLineageError(combined) == exitInternal && configuration.classifyGenerationError(combined) == exitInternal && classifyReadError(combined) == exitInternal
}

func TestCLIClassificationCancellation(t *testing.T) {
	t.Parallel()
	for mode := range uint8(8) {
		for _, reversed := range []bool{false, true} {
			for _, deadline := range []bool{false, true} {
				assert.True(t, probeCLICancelledClassification(mode, reversed, deadline), "mode=%d reversed=%t deadline=%t", mode, reversed, deadline)
			}
		}
	}
	ctx, cancel := context.WithCancel(t.Context())
	writer := &cancelOnLineageWrite{cancel: cancel}
	diagnostics := []periwinkle.Diagnostic{{Severity: periwinkle.SeverityWarning}}
	assert.True(t, printDiagnostics(ctx, diagnostics, writer), "cancelled on the last warning")
	cancel()
	assert.True(t, printDiagnostics(ctx, nil, writer), "empty cancelled diagnostics")
	files, code := buildGeneratedFiles(ctx, generateFlags{}, nil, io.Discard)
	assert.Nil(t, files)
	assert.Equal(t, exitInternal, code, "empty cancelled generation")
}

func TestCLIGenerationWriteFaults(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	sink := &outputReceipt{mode: 6}
	file := periwinkle.GeneratedFile{Name: "../bad.go", Content: []byte("data")}
	err := reportStaleFile(ctx, generateFlags{}, file, nil, existingStale, io.Discard, sink)
	assert.ErrorIs(t, err, context.Canceled)
	assert.Zero(t, sink.calls, "writes of a cancelled report")
	err = reportStaleFile(t.Context(), generateFlags{}, file, nil, existingStale, io.Discard, sink)
	assert.ErrorIs(t, err, io.ErrClosedPipe)
	assert.Equal(t, 1, sink.calls, "writes of a failed report")
	root := t.TempDir()
	files := []periwinkle.GeneratedFile{file}
	assert.Equal(t, exitInternal, writeGeneratedFiles(ctx, root, "out", files, io.Discard), "cancelled write")
	_, err = os.Lstat(filepath.Join(root, "out"))
	assert.ErrorIs(t, err, fs.ErrNotExist, "cancelled generation created the output directory")
	assert.Equal(t, exitFailure, writeGeneratedFiles(t.Context(), root, "out", files, io.Discard), "malformed name")
}

func TestCLICancelledGenerationReport(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	for _, failure := range []error{&periwinkle.VetError{}, periwinkle.ErrInvalidPath} {
		settings := generateFlags{}
		assert.Equal(t, exitInternal, settings.reportGenerationError(ctx, "input", failure, io.Discard), "failure=%v", failure)
	}
	for _, budget := range []int64{-1, 0} {
		got, code := loadSchema(ctx, "generate", "", "absent", 1, &budget, io.Discard)
		assert.Nil(t, got, "cancelled budget=%d", budget)
		assert.Equal(t, exitInternal, code, "cancelled budget=%d", budget)
		got, code = loadSchema(t.Context(), "generate", "", "absent", 1, &budget, io.Discard)
		assert.Nil(t, got, "budget=%d", budget)
		assert.Equal(t, exitFailure, code, "budget=%d", budget)
	}
}

func generateSurfacePair(mask uint8, extra string) (string, string) {
	switch mask % 7 {
	case 0:
		return "all", "full"
	case 1:
		return "pinned,counts", "root"
	case 2:
		return "none", "none"
	case 3:
		return "iter,reference", "full"
	case 4:
		return "all", extra
	case 5:
		return extra, "full"
	default:
		return "pinned,", ""
	}
}
