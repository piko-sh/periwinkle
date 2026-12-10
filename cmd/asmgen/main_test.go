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
	"go/build"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"piko.sh/asmgen"

	"piko.sh/periwinkle/cmd/asmgen/internal/asmarch"
	"piko.sh/periwinkle/cmd/asmgen/internal/wireasm"
	"piko.sh/periwinkle/cmd/asmgen/internal/zstdasm"
)

const (
	testGoMod            = "module " + hostModulePath + "\n\ngo 1.27.0\n"
	amd64BuildConstraint = "//go:build !safe && !purego && !race && !asan && !msan && amd64"
	arm64BuildConstraint = "//go:build !safe && !purego && !race && !asan && !msan && arm64"
)

func renderAll(ctx context.Context) ([]asmgen.RenderedFile, error) {
	options := assemblyOptions()
	wireFiles, err := asmgen.RenderFiles(ctx, wireasm.Architectures(), wireasm.FileGroups(), nil, nil, options...)
	if err != nil {
		return nil, err
	}
	zstdFiles, err := asmgen.RenderFiles(ctx, zstdasm.Architectures(), zstdasm.FileGroups(), nil, nil, options...)
	if err != nil {
		return nil, err
	}
	return append(wireFiles, zstdFiles...), nil
}

func renderAllByPath(t *testing.T) map[string]string {
	t.Helper()
	rendered, err := renderAll(t.Context())
	require.NoError(t, err)
	byPath := make(map[string]string, len(rendered))
	for _, file := range rendered {
		byPath[filepath.ToSlash(file.Path)] = string(file.Data)
	}
	return byPath
}

func writeModule(t *testing.T, directory string, content string) {
	t.Helper()
	require.NoError(t, os.WriteFile(filepath.Join(directory, goModFile), []byte(content), 0o600))
}

func TestAssemblyBuildTags(t *testing.T) {
	t.Parallel()

	for _, arch := range []string{"amd64", "arm64", "arm", "386"} {
		for _, tag := range []string{"", "safe", "purego", "race", "asan", "msan"} {
			t.Run(strings.TrimSpace(arch+" "+tag), func(t *testing.T) {
				t.Parallel()

				buildContext := build.Default
				buildContext.GOOS, buildContext.GOARCH = "linux", arch
				if tag != "" {
					buildContext.BuildTags = []string{tag}
				}
				accelerated := tag == "" && (arch == "amd64" || arch == "arm64")

				wirePackage, err := buildContext.ImportDir("../../wire", 0)
				require.NoError(t, err)
				var expectedWire []string
				if accelerated {
					expectedWire = []string{"asm_blob_offsets_" + arch + ".s"}
					if arch == "amd64" {
						expectedWire = append(expectedWire, "asm_features_amd64.s")
					}
					expectedWire = append(expectedWire, "asm_utf8_"+arch+".s", "asm_word_masks_"+arch+".s")
				}
				assert.Equal(t, expectedWire, wirePackage.SFiles, "wire assembly")
				for _, file := range []struct {
					name     string
					selected bool
				}{
					{name: "word_masks_safe.go", selected: !accelerated},
					{name: "scalar_vector_safe.go", selected: !accelerated},
					{name: "scalar_vector_unsafe.go", selected: accelerated},
					{name: "blob_offsets_safe.go", selected: !accelerated},
					{name: "blob_offsets_unsafe.go", selected: accelerated},
					{name: "blob_offsets_unsafe_" + arch + ".go", selected: accelerated},
					{name: "features_" + arch + ".go", selected: accelerated},
					{name: "utf8_safe.go", selected: !accelerated},
					{name: "utf8_unsafe_" + arch + ".go", selected: accelerated},
				} {
					assert.Equal(t, file.selected, slices.Contains(wirePackage.GoFiles, file.name), "wire selects %s", file.name)
				}

				zstdPackage, err := buildContext.ImportDir("../../zstd", 0)
				require.NoError(t, err)
				var expectedZstd []string
				if accelerated {
					expectedZstd = []string{"asm_delta_" + arch + ".s"}
					if arch == "amd64" {
						expectedZstd = append(expectedZstd, "asm_features_amd64.s")
					}
					expectedZstd = append(expectedZstd, "asm_transpose_"+arch+".s")
				}
				assert.Equal(t, expectedZstd, zstdPackage.SFiles, "zstd assembly")
				for _, file := range []struct {
					name     string
					selected bool
				}{
					{name: "delta_safe.go", selected: !accelerated},
					{name: "delta_" + arch + ".go", selected: accelerated},
					{name: "features_" + arch + ".go", selected: accelerated},
					{name: "transpose_safe.go", selected: !accelerated},
					{name: "transpose_" + arch + ".go", selected: accelerated},
				} {
					assert.Equal(t, file.selected, slices.Contains(zstdPackage.GoFiles, file.name), "zstd selects %s", file.name)
				}
			})
		}
	}
}

func TestGeneratedAssemblyDeclaresEveryKernel(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		path     string
		contains []string
		excludes []string
	}{
		{
			path: "wire/asm_features_amd64.s",
			contains: []string{
				amd64BuildConstraint,
				"//rocq:writes none",
				"TEXT ·wordCPUFeatures(SB), NOSPLIT, $0-8",
			},
		},
		{
			path: "wire/asm_word_masks_amd64.s",
			contains: []string{
				amd64BuildConstraint,
				"TEXT ·wordMasksAVX2(SB), NOSPLIT, $0-40",
				"TEXT ·wordMasksAVX512(SB), NOSPLIT, $0-40",
			},
		},
		{
			path:     "wire/asm_word_masks_arm64.s",
			contains: []string{arm64BuildConstraint, "TEXT ·wordMasksNEON(SB), NOSPLIT, $0-40"},
		},
		{
			path: "wire/asm_blob_offsets_amd64.s",
			contains: []string{
				amd64BuildConstraint,
				"TEXT ·blobOffsetsAVX2(SB), NOSPLIT, $0-33",
				"TEXT ·blobOffsetsAVX512(SB), NOSPLIT, $0-33",
				"TEXT ·blobOffsets16AVX2(SB), NOSPLIT, $0-33",
				"TEXT ·blobOffsets16AVX512(SB), NOSPLIT, $0-33",
			},
		},
		{
			path: "wire/asm_blob_offsets_arm64.s",
			contains: []string{
				arm64BuildConstraint,
				"TEXT ·blobOffsetsNEON(SB), NOSPLIT, $0-33",
				"TEXT ·blobOffsets16NEON(SB), NOSPLIT, $0-33",
			},
		},
		{
			path: "wire/asm_utf8_amd64.s",
			contains: []string{
				amd64BuildConstraint,
				"TEXT ·utf8ValidateAVX2(SB), NOSPLIT, $32-26",
				"TEXT ·utf8ValidateAVX512(SB), NOSPLIT, $64-26",
				"VZEROUPPER",
			},
		},
		{
			path:     "wire/asm_utf8_arm64.s",
			contains: []string{arm64BuildConstraint, "TEXT ·utf8ValidateNEON(SB), NOSPLIT, $16-26"},
			excludes: []string{"VZEROUPPER"},
		},
		{
			path: "zstd/asm_features_amd64.s",
			contains: []string{
				amd64BuildConstraint,
				"//rocq:writes none",
				"//rocq:terminates",
				"TEXT ·transposeCPUFeatures(SB), NOSPLIT, $0-8",
			},
		},
		{
			path: "zstd/asm_delta_amd64.s",
			contains: []string{
				amd64BuildConstraint,
				"//rocq:preserves BP",
				"//rocq:writes range(data_base, data_len)",
				"//rocq:terminates",
				"//rocq:alias inplace(data_base, data_len)",
				"TEXT ·deltaEncodeAVX2(SB), NOSPLIT, $0-24",
				"TEXT ·deltaDecodeAVX2(SB), NOSPLIT, $0-24",
				"TEXT ·deltaEncodeAVX512(SB), NOSPLIT, $0-24",
				"TEXT ·deltaDecodeAVX512(SB), NOSPLIT, $0-24",
			},
		},
		{
			path: "zstd/asm_delta_arm64.s",
			contains: []string{
				arm64BuildConstraint,
				"//rocq:preserves R28 R29",
				"//rocq:writes range(data_base, data_len)",
				"//rocq:terminates",
				"//rocq:alias inplace(data_base, data_len)",
				"TEXT ·deltaEncodeNEON(SB), NOSPLIT, $0-24",
				"TEXT ·deltaDecodeNEON(SB), NOSPLIT, $0-24",
			},
		},
		{
			path: "zstd/asm_transpose_amd64.s",
			contains: []string{
				amd64BuildConstraint,
				"//rocq:premise rows_min rows >= 8",
				"//rocq:premise rows_min rows >= 16",
				"//rocq:premise rows_bound rows <= 0x10000",
				"//rocq:premise cols_min columns >= 8",
				"//rocq:premise cols_bound columns <= 0x10000",
				"//rocq:premise output_fits output_len >= rows * columns",
				"//rocq:premise output_no_wrap output_base + output_len >= output_base",
				"//rocq:writes range(output_base, output_len)",
				"//rocq:alias disjoint(output_base, output_len, input_base, input_len)",
				"TEXT ·transpose16x16AVX2(SB), NOSPLIT, $0-64",
				"TEXT ·transpose16x8AVX2(SB), NOSPLIT, $0-64",
				"TEXT ·transpose8x16AVX2(SB), NOSPLIT, $0-64",
				"TEXT ·transpose32x16AVX512(SB), NOSPLIT, $0-64",
				"TEXT ·transpose16x32AVX512(SB), NOSPLIT, $0-64",
				"VZEROUPPER",
			},
		},
		{
			path: "zstd/asm_transpose_arm64.s",
			contains: []string{
				arm64BuildConstraint,
				"//rocq:preserves R28 R29",
				"//rocq:premise rows_bound rows <= 0x10000",
				"//rocq:premise cols_bound columns <= 0x10000",
				"//rocq:premise output_fits output_len >= rows * columns",
				"//rocq:premise output_no_wrap output_base + output_len >= output_base",
				"//rocq:writes range(output_base, output_len)",
				"//rocq:terminates",
				"//rocq:alias disjoint(output_base, output_len, input_base, input_len)",
				"TEXT ·transpose16x16NEON(SB), NOSPLIT, $0-64",
			},
			excludes: []string{"VZEROUPPER"},
		},
	}

	rendered := renderAllByPath(t)
	require.Len(t, rendered, len(testCases))
	for _, testCase := range testCases {
		t.Run(testCase.path, func(t *testing.T) {
			t.Parallel()
			text, ok := rendered[testCase.path]
			require.True(t, ok, "missing rendered file")
			assert.True(t, strings.HasPrefix(text, "// Code generated by cmd/asmgen; DO NOT EDIT.\n\n// Copyright 2026 PolitePixels Limited\n"),
				"missing generated marker and copyright header")
			assert.Contains(t, text, "This project stands against fascism, authoritarianism, and all forms of")
			assert.Contains(t, text, "//rocq:abi go")
			assert.Contains(t, text, asmarch.NoSplit)
			for _, line := range testCase.contains {
				assert.Contains(t, text, line)
			}
			for _, line := range testCase.excludes {
				assert.NotContains(t, text, line)
			}
		})
	}
}

func TestRenderIsDeterministic(t *testing.T) {
	t.Parallel()

	assert.Equal(t, renderAllByPath(t), renderAllByPath(t))
}

func TestRenderHonoursCancellation(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	files, err := renderAll(ctx)
	require.Error(t, err)
	assert.Nil(t, files)
}

func TestRunValidatesTheCommittedFiles(t *testing.T) {
	t.Parallel()

	var stdout, stderr bytes.Buffer
	assert.Equal(t, exitSuccess, run(t.Context(), []string{"-root", "../..", "-validate"}, &stdout, &stderr), stderr.String())
	assert.Contains(t, stdout.String(), "all generated assembly files match files on disk")
}

func TestRunGeneratesAndValidatesAnotherRoot(t *testing.T) {
	t.Parallel()

	root := t.TempDir()
	require.NoError(t, os.MkdirAll(filepath.Join(root, "wire"), 0o750))
	require.NoError(t, os.MkdirAll(filepath.Join(root, "zstd"), 0o750))

	var stdout, stderr bytes.Buffer
	require.Equal(t, exitSuccess, run(t.Context(), []string{"-root", root}, &stdout, &stderr), stderr.String())

	stdout.Reset()
	stderr.Reset()
	require.Equal(t, exitSuccess, run(t.Context(), []string{"-root", root, "-validate"}, &stdout, &stderr), stderr.String())

	require.NoError(t, os.WriteFile(filepath.Join(root, "zstd", "asm_delta_amd64.s"), []byte("// stale\n"), 0o600))
	stdout.Reset()
	stderr.Reset()
	assert.Equal(t, exitFailure, run(t.Context(), []string{"-root", root, "-validate"}, &stdout, &stderr))
	assert.Contains(t, stderr.String(), "mismatch in "+filepath.Join("zstd", "asm_delta_amd64.s"))
	assert.Contains(t, stderr.String(), errValidationMismatch.Error())
}

func TestRunReportsFailures(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name      string
		arguments []string
		message   string
		expected  int
	}{
		{name: "short help", arguments: []string{"-h"}, expected: exitSuccess},
		{name: "long help", arguments: []string{"--help"}, expected: exitSuccess},
		{name: "unknown flag", arguments: []string{"-unknown"}, expected: exitUsage},
		{name: "positional argument", arguments: []string{"-validate", "extra"}, message: errPositional.Error(), expected: exitUsage},
		{name: "missing root", arguments: []string{"-root", "missing", "-validate"}, message: "cmd/asmgen: ", expected: exitFailure},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			var stdout, stderr bytes.Buffer
			assert.Equal(t, testCase.expected, run(t.Context(), testCase.arguments, &stdout, &stderr), stderr.String())
			assert.Contains(t, stderr.String(), testCase.message)
		})
	}

	t.Run("cancelled context", func(t *testing.T) {
		t.Parallel()
		ctx, cancel := context.WithCancel(t.Context())
		cancel()
		var stdout, stderr bytes.Buffer
		assert.Equal(t, exitFailure, run(ctx, []string{"-root", "../..", "-validate"}, &stdout, &stderr))
		assert.Contains(t, stderr.String(), context.Canceled.Error())
	})
}

func TestFindModuleRoot(t *testing.T) {
	t.Parallel()

	t.Run("walks up to the module root", func(t *testing.T) {
		t.Parallel()
		root := t.TempDir()
		writeModule(t, root, testGoMod)
		nested := filepath.Join(root, "a", "b")
		require.NoError(t, os.MkdirAll(nested, 0o750))
		found, err := findModuleRoot(nested)
		require.NoError(t, err)
		assert.Equal(t, root, found)
	})

	t.Run("skips a go.mod for another module", func(t *testing.T) {
		t.Parallel()
		root := t.TempDir()
		writeModule(t, root, testGoMod)
		inner := filepath.Join(root, "inner")
		require.NoError(t, os.MkdirAll(inner, 0o750))
		writeModule(t, inner, "module example.com/other\n")
		found, err := findModuleRoot(inner)
		require.NoError(t, err)
		assert.Equal(t, root, found)
	})

	t.Run("finds this repository", func(t *testing.T) {
		t.Parallel()
		expected, err := filepath.Abs(filepath.Join("..", ".."))
		require.NoError(t, err)
		found, err := findModuleRoot(".")
		require.NoError(t, err)
		assert.Equal(t, expected, found)
	})

	t.Run("reports a missing root", func(t *testing.T) {
		t.Parallel()
		_, err := findModuleRoot(t.TempDir())
		require.ErrorIs(t, err, errModuleRootNotFound)
	})

	t.Run("reports an unreadable go.mod", func(t *testing.T) {
		t.Parallel()
		root := t.TempDir()
		require.NoError(t, os.Mkdir(filepath.Join(root, goModFile), 0o750))
		_, err := findModuleRoot(root)
		require.Error(t, err)
		assert.NotErrorIs(t, err, errModuleRootNotFound)
	})

	t.Run("reports a missing directory", func(t *testing.T) {
		t.Parallel()
		_, err := findModuleRoot(filepath.Join(t.TempDir(), "absent"))
		require.Error(t, err)
		assert.NotErrorIs(t, err, errModuleRootNotFound)
	})
}

func TestModulePath(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name     string
		content  string
		expected string
		found    bool
	}{
		{name: "plain directive", content: "module piko.sh/periwinkle\n", expected: "piko.sh/periwinkle", found: true},
		{name: "comments, tab and quoted path", content: "\n// comment\n\tmodule\t\"piko.sh/periwinkle\" // trailing\r\n", expected: "piko.sh/periwinkle", found: true},
		{name: "no trailing newline", content: "module piko.sh/periwinkle", expected: "piko.sh/periwinkle", found: true},
		{name: "other directive first", content: "go 1.27\nmodule piko.sh/periwinkle\n", expected: "", found: false},
		{name: "module prefix of a longer word", content: "modulex piko.sh/periwinkle\n", expected: "", found: false},
		{name: "directive without path", content: "module\n", expected: "", found: false},
		{name: "comment instead of path", content: "module //\n", expected: "", found: false},
		{name: "empty file", content: "", expected: "", found: false},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			path, found := modulePath([]byte(testCase.content))
			assert.Equal(t, testCase.found, found)
			assert.Equal(t, testCase.expected, path)
		})
	}
}
