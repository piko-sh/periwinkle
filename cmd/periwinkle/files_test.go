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
	"io/fs"
	"os"
	"path/filepath"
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
		require.ErrorIs(t, err, fs.ErrNotExist)
		assert.Nil(t, sandbox)
	}
	_, _, err := openFileSandbox(root, "widget.pwk", safedisk.ModeReadWrite)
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

	_, _, err := openFileSandbox(workspace, filepath.Join("a", "missing", "schema.pwk"), safedisk.ModeReadWrite)
	require.ErrorIs(t, err, fs.ErrNotExist)
	assert.NoDirExists(t, filepath.Join(workspace, "a", "missing"))
	_, _, err = openFileSandbox(workspace, filepath.Join("top.pwk", "schema.pwk"), safedisk.ModeReadOnly)
	require.ErrorIs(t, err, errNotDirectory)
	_, _, err = openFileSandbox("", "", safedisk.ModeReadOnly)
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
