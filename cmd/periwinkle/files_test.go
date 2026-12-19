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
