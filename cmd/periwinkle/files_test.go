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

//rocq:generator safedisk.Sandbox generateReadSandbox inputs=all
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
	"strconv"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"piko.sh/safedisk"

	"piko.sh/periwinkle"
)

func TestReadFileInSandboxMock(t *testing.T) {
	t.Parallel()

	sandbox := safedisk.NewMockSandbox("/workspace", safedisk.ModeReadWrite)
	t.Cleanup(func() {
		require.NoError(t, sandbox.Close())
	})
	require.NoError(t, sandbox.WriteFile("widget.pwk", []byte(testSchemaV0), 0o640))
	require.NoError(t, sandbox.MkdirAll("subdir", 0o750))

	data, err := readFileInSandbox(sandbox, "widget.pwk", defaultSchemaMaxBytes)
	require.NoError(t, err)
	assert.Equal(t, []byte(testSchemaV0), data)

	_, err = readFileInSandbox(sandbox, "widget.pwk", 4)
	require.ErrorIs(t, err, errInputTooLarge)

	_, err = readFileInSandbox(sandbox, "widget.pwk", 0)
	require.ErrorIs(t, err, errInputTooLarge)

	_, err = readFileInSandbox(sandbox, "subdir", defaultSchemaMaxBytes)
	require.ErrorIs(t, err, errNotRegularFile)

	_, exists, err := readExistingSandboxFile(nil, "missing.go", defaultSchemaMaxBytes)
	require.NoError(t, err)
	assert.False(t, exists)

	_, exists, err = readExistingSandboxFile(sandbox, "missing.go", defaultSchemaMaxBytes)
	require.NoError(t, err)
	assert.False(t, exists)

	got, exists, err := readExistingSandboxFile(sandbox, "widget.pwk", defaultSchemaMaxBytes)
	require.NoError(t, err)
	assert.True(t, exists)
	assert.Equal(t, []byte(testSchemaV0), got)
}

func TestWriteFilesInSandboxMock(t *testing.T) {
	t.Parallel()

	require.ErrorIs(t, writeFilesInSandbox(t.Context(), nil, nil), periwinkle.ErrNilRoot)

	sandbox := safedisk.NewMockSandbox("/out", safedisk.ModeReadWrite)
	t.Cleanup(func() {
		require.NoError(t, sandbox.Close())
	})

	err := writeFilesInSandbox(t.Context(), sandbox, []periwinkle.GeneratedFile{
		{Name: "nested/widget_pwk.go", Content: []byte("package widget\n")},
	})
	require.NoError(t, err)

	written, err := sandbox.ReadFile("nested/widget_pwk.go")
	require.NoError(t, err)
	assert.Equal(t, []byte("package widget\n"), written)

	invalidPaths := []string{"", "/abs.go", "../escape.go", "a\\b.go", "bad\x00.go", ".", "line\nbreak.go", "carriage\rreturn.go", "a//b.go", "a/./b.go"}
	for _, bad := range invalidPaths {
		err := writeFilesInSandbox(t.Context(), sandbox, []periwinkle.GeneratedFile{{Name: bad, Content: []byte("x")}})
		require.ErrorIsf(t, err, periwinkle.ErrInvalidPath, "expected ErrInvalidPath for %q", bad)
		require.Equal(t, periwinkle.ValidOutputPath(bad), err == nil, "%q", bad)
	}

	require.NoError(t, sandbox.WriteFile("parent.go", []byte("file"), 0o640))
	parentErr := writeFilesInSandbox(t.Context(), sandbox, []periwinkle.GeneratedFile{
		{Name: "first.go", Content: []byte("1")},
		{Name: "parent.go/child.go", Content: []byte("2")},
	})
	require.ErrorIs(t, parentErr, periwinkle.ErrInvalidPath)
	_, statErr := sandbox.Stat("first.go")
	require.ErrorIs(t, statErr, fs.ErrNotExist, "validation must finish before any file is written")

	duplicateErr := writeFilesInSandbox(t.Context(), sandbox, []periwinkle.GeneratedFile{
		{Name: "a.go", Content: []byte("1")},
		{Name: "./a.go", Content: []byte("2")},
	})
	require.ErrorIs(t, duplicateErr, periwinkle.ErrInvalidPath)

	require.NoError(t, sandbox.WriteFile("fmt.pwk", []byte("old"), 0o640))
	require.NoError(t, rewriteFilePreservingMode(sandbox, "fmt.pwk", []byte("new")))
	updated, err := sandbox.ReadFile("fmt.pwk")
	require.NoError(t, err)
	assert.Equal(t, []byte("new"), updated)
}

func TestCLIRootConfinementAndHardening(t *testing.T) {
	t.Parallel()

	workspace := t.TempDir()
	outside := t.TempDir()

	schemaDirectory := filepath.Join(workspace, "schemas")
	require.NoError(t, os.MkdirAll(schemaDirectory, 0o750))
	insideSchema := writeFixture(t, schemaDirectory, "widget.pwk", testSchemaV0)
	require.NoError(t, os.Chmod(insideSchema, 0o640))
	outsideSchema := writeFixture(t, outside, "outside.pwk", testSchemaV0)

	code, _, stderr := runCLI([]string{
		"generate", "-root", workspace, "-out", "gen/sub", "schemas/widget.pwk",
	}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	code, _, stderr = runCLI([]string{
		"generate", "-root", workspace, "-out", "gen/sub", "-check", "schemas/widget.pwk",
	}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	code, _, stderr = runCLI([]string{"vet", "-root", workspace, outsideSchema}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, safedisk.ErrPathNotAllowed.Error())

	code, _, stderr = runCLI([]string{"vet", "-root", workspace, "../outside.pwk"}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, safedisk.ErrPathNotAllowed.Error())

	code, _, stderr = runCLI([]string{
		"generate", "-root", workspace, "-out", outside, "schemas/widget.pwk",
	}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, safedisk.ErrPathNotAllowed.Error())

	linkPath := filepath.Join(schemaDirectory, "link.pwk")
	require.NoError(t, os.Symlink(filepath.Base(insideSchema), linkPath))
	code, _, _ = runCLI([]string{"vet", "-root", workspace, "schemas/link.pwk"}, "")
	assert.Equal(t, exitFailure, code)

	hardlinkPath := filepath.Join(schemaDirectory, "hardlink.pwk")
	require.NoError(t, os.Link(insideSchema, hardlinkPath))
	code, _, _ = runCLI([]string{"vet", hardlinkPath}, "")
	assert.Equal(t, exitFailure, code)
	require.NoError(t, os.Remove(hardlinkPath))

	messy := writeFixture(t, schemaDirectory, "messy.pwk", "package widget_pwk\nschema widget\n@root\ntype Widget record {\nID uint64\n}\n")
	require.NoError(t, os.Chmod(messy, 0o640))
	before, err := os.Stat(messy)
	require.NoError(t, err)
	code, _, stderr = runCLI([]string{"fmt", "-root", workspace, "-w", "schemas/messy.pwk"}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)
	after, err := os.Stat(messy)
	require.NoError(t, err)
	assert.Equal(t, before.Mode().Perm(), after.Mode().Perm())
}

func TestOpenDirectorySandboxDoesNotCreateMissingRoot(t *testing.T) {
	t.Parallel()

	root := filepath.Join(t.TempDir(), "no-such-root")

	for _, createIfMissing := range []bool{false, true} {
		sandbox, err := openDirectorySandbox(root, "gen", safedisk.ModeReadWrite, createIfMissing)
		if sandbox != nil {
			require.NoError(t, sandbox.Close())
			require.Fail(t, "missing root returned a directory sandbox")
		}
		require.ErrorIs(t, err, fs.ErrNotExist)
	}
	sandbox, _, err := openFileSandbox(root, "widget.pwk", safedisk.ModeReadWrite)
	if sandbox != nil {
		require.NoError(t, sandbox.Close())
		require.Fail(t, "missing root returned a file sandbox")
	}
	require.ErrorIs(t, err, fs.ErrNotExist)
	assert.NoDirExists(t, root)
}

func TestNewStrictRootFactoryEmptyRoot(t *testing.T) {
	t.Parallel()

	factory, absoluteRoot, err := newStrictRootFactory("")
	require.Error(t, err)
	assert.Nil(t, factory)
	assert.Empty(t, absoluteRoot)

	workspace := t.TempDir()
	factory, absoluteRoot, err = newStrictRootFactory(workspace)
	require.NoError(t, err)
	require.NotNil(t, factory)
	assert.NotEmpty(t, absoluteRoot)
}

func TestOutputLinksRejectedBeforePublication(t *testing.T) {
	t.Parallel()
	for _, testCase := range []struct {
		expected error
		link     func(string, string) error
		name     string
	}{
		{name: "symbolic", expected: safedisk.ErrSymlinkNotAllowed, link: func(source, target string) error {
			return os.Symlink(filepath.Base(source), target)
		}},
		{name: "hard", link: os.Link, expected: safedisk.ErrMultipleLinks},
	} {
		t.Run(testCase.name, func(t *testing.T) {
			directory := t.TempDir()
			first := writeFixture(t, directory, "first.go", "existing")
			source := writeFixture(t, directory, "source.go", "original")
			target := filepath.Join(directory, "target.go")
			require.NoError(t, testCase.link(source, target))
			sandbox, err := openDirectorySandbox(directory, ".", safedisk.ModeReadWrite, false)
			require.NoError(t, err)
			t.Cleanup(func() { require.NoError(t, sandbox.Close()) })
			err = writeFilesInSandbox(t.Context(), sandbox, []periwinkle.GeneratedFile{
				{Name: "first.go", Content: []byte("replacement")},
				{Name: "target.go", Content: []byte("replacement")},
			})
			require.ErrorIs(t, err, testCase.expected)
			for name, expected := range map[string]string{first: "existing", source: "original", target: "original"} {
				got, readErr := os.ReadFile(name)
				require.NoError(t, readErr)
				require.Equal(t, expected, string(got))
			}
		})
	}
}

func TestGeneratedOutputRejectsLinkedDirectories(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	require.NoError(t, os.Mkdir(filepath.Join(directory, "output"), 0o700))
	writeFixture(t, directory, "widget.pwk", testSchemaV0)
	require.NoError(t, os.Symlink("output", filepath.Join(directory, "linked")))
	for _, operation := range []string{"--check", "--diff"} {
		code, contents, report := runCLI([]string{
			"generate", "--root", directory, "--out", "linked", operation, "widget.pwk",
		}, "")
		assert.Equal(t, exitFailure, code)
		assert.Empty(t, contents)
		assert.Contains(t, report, safedisk.ErrSymlinkNotAllowed.Error())
	}
}

func TestOpenDirectorySandboxCreatesNestedOutput(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	output := filepath.Join(directory, "a", "b", "c")
	sandbox, err := openDirectorySandbox("", output, safedisk.ModeReadWrite, true)
	require.NoError(t, err)
	require.NoError(t, sandbox.WriteFile("x.go", []byte("package x\n"), generatedFileMode))
	require.NoError(t, sandbox.Close())

	got, err := os.ReadFile(filepath.Join(output, "x.go"))
	require.NoError(t, err)
	assert.Equal(t, "package x\n", string(got))

	again, err := openDirectorySandbox("", output, safedisk.ModeReadWrite, true)
	require.NoError(t, err)
	require.NoError(t, again.Close())
}

func TestNearestExistingDirectory(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	file := writeFixture(t, directory, "file.pwk", "x")
	_, err := nearestExistingDirectory(filepath.Join(file, "child"))
	require.Error(t, err)

	found, err := nearestExistingDirectory(filepath.Join(directory, "missing", "deeper"))
	require.NoError(t, err)
	assert.Equal(t, directory, found)
}

func TestReadFileInSandboxRejectsOversizedFileBeforeRead(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	writeFixture(t, directory, "large.pwk", "0123456789")
	sandbox, err := openDirectorySandbox(directory, ".", safedisk.ModeReadOnly, false)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, sandbox.Close()) })

	_, err = readFileInSandbox(sandbox, "large.pwk", 9)
	require.ErrorIs(t, err, errInputTooLarge)
	data, err := readFileInSandbox(sandbox, "large.pwk", 10)
	require.NoError(t, err)
	assert.Equal(t, "0123456789", string(data))
}

func TestLimitWithinBudget(t *testing.T) {
	t.Parallel()

	limit, err := limitWithinBudget(100, 40, "a.pwk")
	require.NoError(t, err)
	assert.Equal(t, int64(40), limit)

	limit, err = limitWithinBudget(25, 40, "a.pwk")
	require.NoError(t, err)
	assert.Equal(t, int64(25), limit)

	for _, remaining := range []int64{0, -1} {
		_, err = limitWithinBudget(remaining, 40, "b.pwk")
		require.ErrorIs(t, err, errInputTooLarge)
		assert.Contains(t, err.Error(), "total byte budget was used up before b.pwk")
	}
}

func TestOpenFileSandboxIsRootedAtParentDirectory(t *testing.T) {
	workspace := t.TempDir()
	nested := filepath.Join(workspace, "a", "b")
	require.NoError(t, os.MkdirAll(nested, 0o750))
	writeFixture(t, nested, "schema.pwk", testSchemaV0)
	writeFixture(t, workspace, "top.pwk", testSchemaV0)
	t.Chdir(workspace)

	for _, testCase := range []struct {
		root   string
		path   string
		parent string
	}{
		{root: "", path: filepath.Join("a", "b", "schema.pwk"), parent: nested},
		{root: "", path: filepath.Join(nested, "schema.pwk"), parent: nested},
		{root: workspace, path: filepath.Join("a", "b", "schema.pwk"), parent: nested},
		{root: "", path: "top.pwk", parent: workspace},
		{root: workspace, path: "top.pwk", parent: workspace},
	} {
		for _, mode := range []safedisk.Mode{safedisk.ModeReadOnly, safedisk.ModeReadWrite} {
			sandbox, name, err := openFileSandbox(testCase.root, testCase.path, mode)
			require.NoError(t, err, testCase.path)
			assert.Equal(t, testCase.parent, sandbox.Root(), testCase.path)
			assert.Equal(t, filepath.Base(testCase.path), name)
			_, err = sandbox.Stat(filepath.Join("..", "top.pwk"))
			assert.Error(t, err, "the sandbox must not reach above the parent directory")
			require.NoError(t, sandbox.Close())
		}
	}

	sandbox, _, err := openFileSandbox(workspace, filepath.Join("a", "missing", "schema.pwk"), safedisk.ModeReadWrite)
	if sandbox != nil {
		require.NoError(t, sandbox.Close())
		require.Fail(t, "missing directory returned a file sandbox")
	}
	require.ErrorIs(t, err, fs.ErrNotExist)
	assert.NoDirExists(t, filepath.Join(workspace, "a", "missing"))
	sandbox, _, err = openFileSandbox(workspace, filepath.Join("top.pwk", "schema.pwk"), safedisk.ModeReadOnly)
	if sandbox != nil {
		require.NoError(t, sandbox.Close())
		require.Fail(t, "non-directory parent returned a file sandbox")
	}
	require.ErrorIs(t, err, errNotDirectory)
	sandbox, _, err = openFileSandbox("", "", safedisk.ModeReadOnly)
	if sandbox != nil {
		require.NoError(t, sandbox.Close())
		require.Fail(t, "empty filename returned a file sandbox")
	}
	require.ErrorIs(t, err, errNotRegularFile)
}

func TestAbsoluteDirectory(t *testing.T) {
	_, err := absoluteDirectory("")
	require.ErrorIs(t, err, safedisk.ErrPathNotAllowed)
	workingDirectory, err := os.Getwd()
	require.NoError(t, err)
	absolute, err := absoluteDirectory(filepath.Join("a", "..", "b"))
	require.NoError(t, err)
	assert.Equal(t, filepath.Join(workingDirectory, "b"), absolute)
}

func TestCLIImportsResolveAgainstImportRoot(t *testing.T) {
	t.Parallel()

	rootDirectory := filepath.Join(t.TempDir(), "schemas")
	outputDirectory := filepath.Join(rootDirectory, "out")
	require.NoError(t, os.MkdirAll(filepath.Join(rootDirectory, "common"), 0o750))
	require.NoError(t, os.MkdirAll(outputDirectory, 0o750))
	writeSchemaFile(t, filepath.Join(rootDirectory, "common", "diag.pwk"), "package common\n\nschema diag\n\nimport \"common/types.pwk\"\n\ntype Diag record {\n\tMessage string\n\tCode    Code\n}\n")
	writeSchemaFile(t, filepath.Join(rootDirectory, "common", "types.pwk"), "package common\n\nschema types\n\ntype Code struct {\n\tValue uint32\n}\n")
	mainFile := filepath.Join(rootDirectory, "app.pwk")
	writeSchemaFile(t, mainFile, "package app\n\nschema app\n\nimport \"common/diag.pwk\"\n\n@root\ntype Report record {\n\tDiags []Diag\n}\n")

	t.Run("vet resolves nested imports from the root", func(t *testing.T) {
		t.Parallel()
		var stdout, stderr bytes.Buffer
		code := run([]string{"vet", "--root", rootDirectory, mainFile}, bytes.NewReader(nil), &stdout, &stderr)
		assert.Equal(t, exitSuccess, code, "stderr: %s", stderr.String())
	})

	t.Run("generate emits imported declarations", func(t *testing.T) {
		t.Parallel()
		var stdout, stderr bytes.Buffer
		code := run([]string{"generate", "--root", rootDirectory, "--out", outputDirectory, mainFile}, bytes.NewReader(nil), &stdout, &stderr)
		require.Equal(t, exitSuccess, code, "stderr: %s", stderr.String())
		generated, err := os.ReadFile(filepath.Join(outputDirectory, "app_pwk.go"))
		require.NoError(t, err)
		assert.Contains(t, string(generated), "type Diag struct")
	})

	t.Run("paths relative to the importing file are not found", func(t *testing.T) {
		t.Parallel()
		nested := filepath.Join(rootDirectory, "nested.pwk")
		writeSchemaFile(t, filepath.Join(rootDirectory, "common", "relative.pwk"), "package common\n\nschema relative\n\nimport \"types.pwk\"\n\ntype Rel struct {\n\tC Code\n}\n")
		writeSchemaFile(t, nested, "package app\n\nschema nested\n\nimport \"common/relative.pwk\"\n\n@root\ntype Root record {\n\tR Rel\n}\n")
		var stdout, stderr bytes.Buffer
		code := run([]string{"vet", "--root", rootDirectory, nested}, bytes.NewReader(nil), &stdout, &stderr)
		assert.Equal(t, exitFailure, code)
		assert.Contains(t, stderr.String(), "P072")
	})
}

func TestCLIRootIsResolvedOnce(t *testing.T) {
	const kindSchema = "package widget_pwk\n\nschema kind\n\n@open\ntype Kind enum uint8 {\n\tDefault = 0\n\tSpecial = 1\n}\n"
	entrySchema := strings.Replace(testSchemaV0, "@open\ntype Kind enum uint8 {\n\tDefault = 0\n\tSpecial = 1\n}\n", "import \"common/kind.pwk\"\n", 1)
	require.NotEqual(t, testSchemaV0, entrySchema)

	workspace := t.TempDir()
	rootDirectory := filepath.Join(workspace, "repo")
	require.NoError(t, os.MkdirAll(filepath.Join(rootDirectory, "common"), 0o750))
	writeSchemaFile(t, filepath.Join(rootDirectory, "common", "kind.pwk"), kindSchema)
	writeSchemaFile(t, filepath.Join(rootDirectory, "widget.pwk"), entrySchema)
	loader, err := periwinkle.NewMapLoader(map[string][]byte{"common/kind.pwk": []byte(kindSchema)})
	require.NoError(t, err)
	definition, err := periwinkle.ParseNamed("widget.pwk", []byte(entrySchema), periwinkle.WithImportLoader(loader))
	require.NoError(t, err)
	require.NoError(t, os.WriteFile(filepath.Join(rootDirectory, "widget.pwkbin"), buildValidWireForSchema(t, definition, false), 0o600))
	t.Chdir(workspace)

	roots := []struct {
		name string
		root string
	}{
		{name: "relative", root: "repo"},
		{name: "relative with trailing slash", root: "repo/"},
		{name: "relative with dot prefix", root: "./repo"},
		{name: "absolute", root: rootDirectory},
		{name: "absolute with trailing slash", root: rootDirectory + string(filepath.Separator)},
	}
	for index, rootCase := range roots {
		output := "gen" + strconv.Itoa(index)
		commands := []struct {
			name       string
			wantOutput string
			arguments  []string
			wantCode   int
		}{
			{name: "vet", arguments: []string{"vet", "--root", rootCase.root, "widget.pwk"}, wantCode: exitSuccess},
			{name: "compatibility", arguments: []string{"compatibility", "--root", rootCase.root, "widget.pwk", "widget.pwk"}, wantCode: exitSuccess},
			{name: "generate check before writing", arguments: []string{"generate", "--root", rootCase.root, "--out", output, "--check", "widget.pwk"}, wantCode: exitFailure},
			{name: "generate diff before writing", arguments: []string{"generate", "--root", rootCase.root, "--out", output, "--diff", "widget.pwk"}, wantCode: exitFailure},
			{name: "generate", arguments: []string{"generate", "--root", rootCase.root, "--out", output, "widget.pwk"}, wantCode: exitSuccess},
			{name: "generate check after writing", arguments: []string{"generate", "--root", rootCase.root, "--out", output, "--check", "widget.pwk"}, wantCode: exitSuccess},
			{name: "generate diff after writing", arguments: []string{"generate", "--root", rootCase.root, "--out", output, "--diff", "widget.pwk"}, wantCode: exitSuccess},
			{name: "generate rejects an escaping output", arguments: []string{"generate", "--root", rootCase.root, "--out", "../outside", "widget.pwk"}, wantCode: exitFailure},
			{
				name:       "inspect with schema",
				arguments:  []string{"inspect", "--root", rootCase.root, "--schema", "widget.pwk", "widget.pwkbin"},
				wantCode:   exitSuccess,
				wantOutput: "structure: OK",
			},
			{
				name:       "inspect JSON with schema",
				arguments:  []string{"inspect", "--root", rootCase.root, "--schema", "widget.pwk", "--json", "widget.pwkbin"},
				wantCode:   exitSuccess,
				wantOutput: `"payload":{`,
			},
		}
		t.Run(rootCase.name, func(t *testing.T) {
			for _, command := range commands {
				code, stdout, stderr := runCLI(command.arguments, "")
				assert.Equal(t, command.wantCode, code, "%s: stderr: %s", command.name, stderr)
				assert.Contains(t, stdout, command.wantOutput, command.name)
				assert.NotContains(t, stderr, filepath.Join("repo", "repo"), command.name)
				assert.NotContains(t, stderr, "P072", command.name)
			}
			assert.FileExists(t, filepath.Join(rootDirectory, output, "widget_pwk.go"))
			assert.NoDirExists(t, filepath.Join(workspace, "outside"))
		})
	}
}

func TestCLIImportSizeLimits(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	writeSchemaFile(t, filepath.Join(directory, "big.pwk"), "package p\n\nschema big\n\n// "+strings.Repeat("x", 4096)+"\ntype Big struct {\n\tX uint32\n}\n")
	mainFile := filepath.Join(directory, "main.pwk")
	writeSchemaFile(t, mainFile, "package p\n\nschema main\n\nimport \"big.pwk\"\n\n@root\ntype Root record {\n\tB Big\n}\n")

	var stdout, stderr bytes.Buffer
	code := run([]string{"vet", "--root", directory, "--max-bytes", "1024", mainFile}, bytes.NewReader(nil), &stdout, &stderr)
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr.String(), "P000")
	assert.NotContains(t, stderr.String(), "P072")
}

func TestSafediskImportLoaderLimits(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	writeSchemaFile(t, filepath.Join(directory, "a.pwk"), strings.Repeat("x", 100))

	t.Run("per-file limit", func(t *testing.T) {
		t.Parallel()
		loader := &safediskImportLoader{remaining: nil, rootDirectory: directory, importRoot: directory, maxFileBytes: 50}
		_, err := loader.LoadSchema(t.Context(), "a.pwk")
		require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)
		assert.Contains(t, err.Error(), "per-file limit of 50 bytes")
	})

	t.Run("parser budget", func(t *testing.T) {
		t.Parallel()
		loader := &safediskImportLoader{remaining: nil, rootDirectory: directory, importRoot: directory, maxFileBytes: 1000}
		_, err := loader.LoadSchemaWithLimit(t.Context(), "a.pwk", 40)
		require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)
		data, err := loader.LoadSchemaWithLimit(t.Context(), "a.pwk", 0)
		require.NoError(t, err)
		assert.Len(t, data, 100)
	})

	t.Run("remaining total budget", func(t *testing.T) {
		t.Parallel()
		remaining := int64(60)
		loader := &safediskImportLoader{remaining: &remaining, rootDirectory: directory, importRoot: directory, maxFileBytes: 1000}
		_, err := loader.LoadSchema(t.Context(), "a.pwk")
		require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)
		assert.Contains(t, err.Error(), "remaining total input budget of 60 bytes")
	})

	t.Run("budget used up and budget charged", func(t *testing.T) {
		t.Parallel()
		remaining := int64(150)
		loader := &safediskImportLoader{remaining: &remaining, rootDirectory: directory, importRoot: directory, maxFileBytes: 1000}
		_, err := loader.LoadSchema(t.Context(), "a.pwk")
		require.NoError(t, err)
		assert.Equal(t, int64(50), remaining)
		remaining = 0
		_, err = loader.LoadSchema(t.Context(), "a.pwk")
		require.ErrorIs(t, err, periwinkle.ErrSchemaLimit)
		assert.Contains(t, err.Error(), "used up")
	})
}

func writeSchemaFile(t *testing.T, path, content string) {
	t.Helper()
	require.NoError(t, os.WriteFile(path, []byte(content), 0o600))
}

type receiptSandbox struct {
	safedisk.Sandbox
	cancel      context.CancelFunc
	readFailure error
	payload     []byte
	writes      int
}

func (s *receiptSandbox) MkdirAll(name string, mode fs.FileMode) error {
	if err := s.Sandbox.MkdirAll(name, mode); err != nil {
		return err
	}
	s.cancel()
	return nil
}

func (s *receiptSandbox) ReadFileLimit(_ string, limit int64) ([]byte, int64, error) {
	size := int64(len(s.payload))
	if s.readFailure != nil {
		return s.payload, size, s.readFailure
	}
	if size > limit {
		return nil, size, safedisk.ErrFileExceedsLimit
	}
	return s.payload, size, nil
}

func (s *receiptSandbox) Lstat(name string) (fs.FileInfo, error) {
	if s.readFailure != nil {
		return nil, s.readFailure
	}
	if s.Sandbox == nil {
		return nil, fs.ErrNotExist
	}
	return s.Sandbox.Lstat(name)
}

func (s *receiptSandbox) WriteFileAtomic(name string, data []byte, mode fs.FileMode) error {
	s.writes++
	return s.Sandbox.WriteFileAtomic(name, data, mode)
}

func generateReadSandbox(mode uint8, data []byte) safedisk.Sandbox {
	if mode%7 == 6 {
		return nil
	}
	problems := [...]error{nil, fs.ErrNotExist, fs.ErrPermission, io.ErrUnexpectedEOF, errors.Join(fs.ErrNotExist, io.ErrClosedPipe), safedisk.ErrNotRegularFile}
	backend := safedisk.NewMockSandbox("/workspace", safedisk.ModeReadWrite)
	fixture := &receiptSandbox{Sandbox: backend, cancel: func() {}, payload: data, readFailure: problems[int(mode)%len(problems)]}
	if fixture.readFailure != nil {
		return fixture
	}
	for _, name := range []string{"v1.pwk", "v2.pwk"} {
		if err := backend.WriteFile(name, data, 0o600); err != nil {
			return nil
		}
	}
	directory := &lineageReadHandle{failure: io.EOF, entries: []fs.DirEntry{generateLineageEntry(2), generateLineageEntry(0)}}
	return &lineageReadSandbox{Sandbox: fixture, dir: directory}
}

func TestCLIOutputCancellation(t *testing.T) {
	t.Parallel()
	for _, empty := range []bool{false, true} {
		ctx, cancel := context.WithCancel(t.Context())
		sandbox := &receiptSandbox{Sandbox: safedisk.NewMockSandbox("/workspace", safedisk.ModeReadWrite), cancel: cancel}
		files := []periwinkle.GeneratedFile{{Name: "sub/new.go", Content: []byte("new")}}
		if empty {
			cancel()
			files = nil
		}
		err := writeFilesInSandbox(ctx, sandbox, files)
		cancel()
		require.NoError(t, sandbox.Close())
		assert.ErrorIs(t, err, context.Canceled, "empty=%t", empty)
		assert.Zero(t, sandbox.writes, "empty=%t", empty)
	}
}

func TestCLIMissingOnly(t *testing.T) {
	t.Parallel()
	missing := &fs.PathError{Op: "stat", Path: "x", Err: fs.ErrNotExist}
	for _, failure := range []error{missing, errors.Join(missing), errors.Join(missing, fs.ErrNotExist), errors.Join(fs.ErrNotExist, io.ErrUnexpectedEOF), errors.Join(io.ErrUnexpectedEOF, missing)} {
		sandbox := &receiptSandbox{readFailure: fmt.Errorf("read: %w", failure)}
		data, exists, err := readExistingSandboxFile(sandbox, "x", 16)
		mode, targetErr := checkOutputTarget(sandbox, "x")
		parentErr := checkOutputParents(sandbox, "x/y")
		if errors.Is(failure, io.ErrUnexpectedEOF) {
			assert.ErrorIs(t, err, io.ErrUnexpectedEOF, "read for %v", failure)
			assert.ErrorIs(t, targetErr, io.ErrUnexpectedEOF, "target for %v", failure)
			assert.ErrorIs(t, parentErr, io.ErrUnexpectedEOF, "parent for %v", failure)
			assert.Zero(t, mode, "mode for %v", failure)
			continue
		}
		assert.NoError(t, err, "read for %v", failure)
		assert.NoError(t, targetErr, "target for %v", failure)
		assert.NoError(t, parentErr, "parent for %v", failure)
		assert.Nil(t, data, "data for %v", failure)
		assert.False(t, exists, "existence for %v", failure)
		assert.Equal(t, generatedFileMode, mode, "mode for %v", failure)
	}
}

func TestCLIImportReceipts(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	require.NoError(t, os.WriteFile(filepath.Join(directory, "dep.pwk"), []byte("entry"), 0o600))
	for _, remaining := range []int64{0, 4, 5, 6} {
		for _, limit := range []int{-1, 0, 4, 5, 6} {
			available := remaining
			loader := &safediskImportLoader{rootDirectory: directory, importRoot: ".", remaining: &available, maxFileBytes: 5}
			data, err := loader.LoadSchemaWithLimit(t.Context(), "dep.pwk", limit)
			if remaining < 5 || limit == 4 {
				assert.ErrorIs(t, err, periwinkle.ErrSchemaLimit, "remaining=%d limit=%d", remaining, limit)
				assert.Nil(t, data, "remaining=%d limit=%d", remaining, limit)
				assert.Equal(t, remaining, available, "remaining=%d limit=%d", remaining, limit)
				continue
			}
			assert.NoError(t, err, "remaining=%d limit=%d", remaining, limit)
			assert.Equal(t, "entry", string(data), "remaining=%d limit=%d", remaining, limit)
			assert.Equal(t, remaining-5, available, "remaining=%d limit=%d", remaining, limit)
		}
	}
}

func TestCLINilImportLoader(t *testing.T) {
	t.Parallel()
	var loader *safediskImportLoader
	data, err := loader.LoadSchema(t.Context(), "dep.pwk")
	assert.ErrorIs(t, err, errNilImportLoader)
	assert.Nil(t, data)
	data, err = loader.LoadSchemaWithLimit(t.Context(), "dep.pwk", 1)
	assert.ErrorIs(t, err, errNilImportLoader)
	assert.Nil(t, data)
}

//rocq:generator *safediskImportLoader generateCommandLoader inputs=all
func generateCommandLoader(bound bool, remaining int64) *safediskImportLoader {
	if !bound {
		return nil
	}
	return &safediskImportLoader{rootDirectory: "invalid\x00root", importRoot: ".", remaining: &remaining, maxFileBytes: 256}
}

//rocq:ensures result claim=P-FS-CONFINED,P-CLI-EXIT
func probeCLIMissingOnly(joined, mixed, reversed bool) bool {
	var cause error = &fs.PathError{Op: "stat", Path: "x", Err: fs.ErrNotExist}
	if joined {
		cause = errors.Join(cause, fs.ErrNotExist)
	}
	if mixed {
		if reversed {
			cause = errors.Join(io.ErrClosedPipe, cause)
		} else {
			cause = errors.Join(cause, io.ErrClosedPipe)
		}
	}
	cause = fmt.Errorf("read: %w", cause)
	expected := exitFailure
	if mixed {
		expected = exitInternal
	}
	return onlyFileError(cause, fs.ErrNotExist) == !mixed && classifyReadError(cause) == expected
}

//rocq:fixture tempdir directory
//rocq:ensures result claim=P-FS-CONFINED,P-IMPORT-LOADER
func probeCLIBoundedRead(directory string, data []byte, mode uint8) bool {
	data = data[:min(len(data), 256)]
	if err := os.WriteFile(filepath.Join(directory, "dep.pwk"), data, 0o600); err != nil {
		return false
	}
	limit := int64(mode) + 1
	read, err := readFileBounded(directory, "dep.pwk", limit)
	remaining := limit
	loader := &safediskImportLoader{rootDirectory: directory, importRoot: ".", remaining: &remaining, maxFileBytes: 256}
	imported, loadErr := loader.LoadSchema(context.Background(), "dep.pwk")
	if int64(len(data)) > limit {
		return read == nil && imported == nil && errors.Is(err, errInputTooLarge) && errors.Is(loadErr, periwinkle.ErrSchemaLimit) && remaining == limit
	}
	return err == nil && loadErr == nil && string(read) == string(data) && string(imported) == string(data) && remaining == limit-int64(len(data))
}

func TestCLIFileReceipts(t *testing.T) {
	t.Parallel()
	for _, joined := range []bool{false, true} {
		for _, mixed := range []bool{false, true} {
			for _, reversed := range []bool{false, true} {
				require.True(t, probeCLIMissingOnly(joined, mixed, reversed), "joined=%t mixed=%t reversed=%t", joined, mixed, reversed)
			}
		}
	}
	for _, size := range []int{0, 1, 2, 255, 256, 257} {
		for _, mode := range []uint8{0, 1, 254, 255} {
			require.True(t, probeCLIBoundedRead(t.TempDir(), make([]byte, size), mode), "size=%d mode=%d", size, mode)
		}
	}
}

type excessiveReadSandbox struct {
	safedisk.Sandbox
	data []byte
}

func (s excessiveReadSandbox) ReadFileLimit(_ string, _ int64) ([]byte, int64, error) {
	return s.data, int64(len(s.data)), nil
}

//rocq:ensures result claim=P-FS-CONFINED
func probeExcessiveFile(limit, extra uint8) bool {
	maximum := int64(limit) + 1
	sandbox := excessiveReadSandbox{data: make([]byte, maximum+int64(extra))}
	data, err := readFileInSandbox(sandbox, "x", maximum)
	if extra == 0 {
		return err == nil && int64(len(data)) == maximum
	}
	return len(data) == 0 && errors.Is(err, errInputTooLarge)
}

func TestCLIFileFailureBoundaries(t *testing.T) {
	t.Parallel()
	for _, limit := range []uint8{0, 1, 16, 128, 255} {
		for _, extra := range []uint8{0, 1, 2, 255} {
			assert.True(t, probeExcessiveFile(limit, extra), "limit=%d extra=%d", limit, extra)
		}
	}
	file := periwinkle.GeneratedFile{Name: "x", Content: []byte("ok")}
	for _, failure := range []error{
		errors.Join(safedisk.ErrFileExceedsLimit, io.ErrClosedPipe),
		errors.Join(io.ErrClosedPipe, safedisk.ErrFileExceedsLimit),
	} {
		budget := int64(32)
		data, state, err := readExistingForCheck(&receiptSandbox{readFailure: failure}, file, false, &budget, 16)
		assert.Empty(t, data, "failure=%v", failure)
		assert.Equal(t, existingStale, state, "failure=%v", failure)
		assert.ErrorIs(t, err, io.ErrClosedPipe, "failure=%v", failure)
		assert.ErrorIs(t, err, safedisk.ErrFileExceedsLimit, "failure=%v", failure)
		assert.Equal(t, int64(32), budget, "failure=%v", failure)
	}
}

func TestCLIFormatWriteFaults(t *testing.T) {
	t.Parallel()
	backend := safedisk.NewMockSandbox("/out", safedisk.ModeReadWrite)
	t.Cleanup(func() { assert.NoError(t, backend.Close()) })
	require.NoError(t, backend.MkdirAll("folder", 0o700))
	for _, path := range []string{"folder", "missing"} {
		target := formatTarget{relativeName: path, displayPath: path, sandbox: backend}
		code, changed := applyFormattedFile(t.Context(), formatFlags{write: true}, target, []byte("a"), []byte("b"), io.Discard, io.Discard)
		assert.Equal(t, exitInternal, code, path)
		assert.True(t, changed, path)
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	for _, check := range []bool{false, true} {
		sink := &outputReceipt{mode: 6}
		settings := formatFlags{check: check}
		code, changed := applyFormattedFile(ctx, settings, formatTarget{}, []byte("a"), []byte("b"), sink, io.Discard)
		assert.Equal(t, exitInternal, code, "cancelled check=%t", check)
		assert.False(t, changed, "cancelled check=%t", check)
		assert.Zero(t, sink.calls, "cancelled check=%t", check)
		code, changed = applyFormattedFile(t.Context(), settings, formatTarget{}, []byte("a"), []byte("b"), sink, io.Discard)
		assert.Equal(t, exitInternal, code, "check=%t", check)
		assert.True(t, changed, "check=%t", check)
		assert.Equal(t, 1, sink.calls, "check=%t", check)
	}
}

type malformedReadError uint8

func (malformedReadError) Error() string { return "failed read" }
func (e malformedReadError) Is(error) bool {
	if e == 0 {
		panic("Is")
	}
	return false
}
func (e malformedReadError) As(any) bool {
	if e == 1 {
		panic("As")
	}
	return false
}
func (e malformedReadError) Unwrap() error {
	if e == 2 {
		panic("Unwrap")
	}
	return nil
}

//rocq:ensures result claim=P-FS-CONFINED,P-CLI-EXIT
func probeCLIMalformedRead(mode uint8, joined bool) bool {
	var failure error = malformedReadError(mode % 3)
	if joined {
		failure = errors.Join(fs.ErrNotExist, failure)
	}
	return !onlyFileError(failure, fs.ErrNotExist) && classifyReadError(failure) == exitInternal
}

func TestCLIMalformedReadErrors(t *testing.T) {
	t.Parallel()
	for mode := range uint8(3) {
		for _, joined := range []bool{false, true} {
			t.Run(fmt.Sprintf("%d/joined=%t", mode, joined), func(t *testing.T) {
				require.True(t, probeCLIMalformedRead(mode, joined), "malformed read error accepted")
			})
		}
	}
}

func TestGeneratedOutputRejectsAliases(t *testing.T) {
	t.Parallel()
	for _, pair := range [][2]string{
		{"name.go", "Name.go"}, {"sub/A.go", "SUB/a.go"}, {"ſ.go", "S.go"}, {"K.go", "k.go"}, {"ΐ.go", "ΐ.go"}, {"ΰ.go", "ΰ.go"}, {"İ.go", "i.go"}, {"ı.go", "i.go"}, {"bad\xff.go", "different.go"},
	} {
		t.Run(pair[0], func(t *testing.T) {
			t.Parallel()
			sandbox := safedisk.NewMockSandbox("/out", safedisk.ModeReadWrite)
			t.Cleanup(func() { _ = sandbox.Close() })
			files := []periwinkle.GeneratedFile{
				{Name: "first.go", Content: []byte("new")}, {Name: pair[0]}, {Name: pair[1]},
			}
			assert.ErrorIs(t, writeFilesInSandbox(t.Context(), sandbox, files), periwinkle.ErrInvalidPath, "alias %q / %q", pair[0], pair[1])
			_, err := sandbox.ReadFile("first.go")
			assert.ErrorIs(t, err, fs.ErrNotExist, "first file was published")
		})
	}
}

func TestGeneratedOutputRejectsAncestor(t *testing.T) {
	t.Parallel()
	for _, pair := range [][2]string{{"folder", "folder/child.go"}, {"folder/child.go", "folder"}, {"folder", "FOLDER/sub/child.go"}, {"a/b/c.go", "A/B"}} {
		t.Run(pair[0], func(t *testing.T) {
			t.Parallel()
			directory := t.TempDir()
			sandbox, err := openDirectorySandbox(directory, directory, safedisk.ModeReadWrite, false)
			require.NoError(t, err)
			t.Cleanup(func() { _ = sandbox.Close() })
			files := []periwinkle.GeneratedFile{
				{Name: "first.go", Content: []byte("new")}, {Name: pair[0]}, {Name: pair[1]},
			}
			assert.ErrorIs(t, writeFilesInSandbox(t.Context(), sandbox, files), periwinkle.ErrInvalidPath, "collision %q / %q", pair[0], pair[1])
			entries, err := os.ReadDir(directory)
			assert.NoError(t, err)
			assert.Empty(t, entries, "a file was published")
		})
	}
}

//rocq:ensures result claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
func probeGeneratedOutputTree(left, right string) bool {
	files := []periwinkle.GeneratedFile{{Name: left}, {Name: right}}
	sandbox := safedisk.NewMockSandbox("/out", safedisk.ModeReadWrite)
	modes, err := validateGeneratedPaths(context.Background(), sandbox, files)
	if sandbox.Close() != nil {
		return false
	}
	if periwinkle.ValidateOutputPaths(context.Background(), files) != nil {
		return modes == nil && errors.Is(err, periwinkle.ErrInvalidPath)
	}
	return err == nil && len(modes) == len(files)
}

func TestGeneratedOutputTreeModel(t *testing.T) {
	t.Parallel()
	for _, depth := range []int{0, 1, 16, 8192} {
		parent := strings.Repeat("a/", depth) + "dir"
		for _, suffix := range []string{"", "!", "/x", "/x/y", "/x/z", "0", "0/x", "//bad", ".go", "\x80"} {
			other := parent + suffix
			require.True(t, probeGeneratedOutputTree(parent, other), "depth=%d suffix=%q", depth, suffix)
			require.True(t, probeGeneratedOutputTree(other, parent), "reversed depth=%d suffix=%q", depth, suffix)
		}
		files := []periwinkle.GeneratedFile{{Name: parent}, {Name: parent + "!"}, {Name: parent + "."}, {Name: parent + "-"}, {Name: parent + "0"}, {Name: parent + "/x"}}
		sandbox := safedisk.NewMockSandbox("/out", safedisk.ModeReadWrite)
		_, err := validateGeneratedPaths(t.Context(), sandbox, files)
		assert.ErrorIs(t, err, periwinkle.ErrInvalidPath, "ancestor among adjacent names at depth=%d", depth)
		require.NoError(t, sandbox.Close())
	}
}
