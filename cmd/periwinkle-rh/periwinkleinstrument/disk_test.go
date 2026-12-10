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

package periwinkleinstrument

import (
	"go/token"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"
	"piko.sh/safedisk"
)

func TestReadRegularLimits(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	require.NoError(t, os.WriteFile(filepath.Join(directory, "input"), []byte("text"), 0o600))
	root, err := OpenDirectory(directory, safedisk.ModeReadOnly)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })

	for _, limit := range []int64{4, 5} {
		data, err := ReadRegular(root, "input", limit)
		require.NoError(t, err)
		require.Equal(t, "text", string(data))
	}
	_, err = ReadRegular(root, "input", 3)
	require.ErrorIs(t, err, safedisk.ErrFileExceedsLimit)
	for _, limit := range []int64{0, -1} {
		_, err = ReadRegular(root, "input", limit)
		require.ErrorIs(t, err, safedisk.ErrInvalidLimit)
	}
	_, err = ReadRegular(root, "missing", 4)
	require.ErrorIs(t, err, os.ErrNotExist)
}

func TestReadRegularRefusesSpecialFilesAndLinks(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	require.NoError(t, os.WriteFile(filepath.Join(directory, "input"), []byte("text"), 0o600))
	require.NoError(t, os.Mkdir(filepath.Join(directory, "nested"), 0o700))
	require.NoError(t, os.WriteFile(filepath.Join(directory, "nested", "inner"), []byte("text"), 0o600))
	require.NoError(t, os.Symlink("input", filepath.Join(directory, "alias")))
	require.NoError(t, os.Symlink("nested", filepath.Join(directory, "linked")))
	root, err := OpenDirectory(directory, safedisk.ModeReadOnly)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })

	_, err = ReadRegular(root, ".", 4)
	require.ErrorIs(t, err, errInvalidPath)
	_, err = ReadRegular(root, "alias", 4)
	require.ErrorIs(t, err, ErrRefusedLink)
	_, err = ReadRegular(root, filepath.Join("linked", "inner"), 4)
	require.ErrorIs(t, err, ErrRefusedLink)
	require.ErrorContains(t, err, "linked")
}

func TestOpenDirectoryResolvesLinksAboveRoot(t *testing.T) {
	t.Parallel()
	target := t.TempDir()
	require.NoError(t, os.Mkdir(filepath.Join(target, "tree"), 0o700))
	require.NoError(t, os.WriteFile(filepath.Join(target, "tree", "input"), []byte("text"), 0o600))
	linkParent := t.TempDir()
	linked := filepath.Join(linkParent, "link")
	require.NoError(t, os.Symlink(target, linked))

	root, err := OpenDirectory(filepath.Join(linked, "tree"), safedisk.ModeReadOnly)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })
	resolved, err := filepath.EvalSymlinks(filepath.Join(target, "tree"))
	require.NoError(t, err)
	require.Equal(t, resolved, root.Root())
	data, err := ReadRegular(root, "input", 4)
	require.NoError(t, err)
	require.Equal(t, "text", string(data))

	created, err := OpenDirectory(filepath.Join(linked, "new", "deeper"), safedisk.ModeReadWrite)
	require.NoError(t, err)
	require.NoError(t, created.Close())
	require.DirExists(t, filepath.Join(target, "new", "deeper"))
}

func TestOpenDirectoryRejectsInvalidDirectories(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	file := filepath.Join(directory, "input")
	require.NoError(t, os.WriteFile(file, []byte("text"), 0o600))

	_, err := OpenDirectory("", safedisk.ModeReadWrite)
	require.ErrorIs(t, err, errInvalidPath)
	_, err = OpenDirectory(file, safedisk.ModeReadOnly)
	require.ErrorIs(t, err, errInvalidPath)
	_, err = OpenDirectory(filepath.Join(file, "below"), safedisk.ModeReadWrite)
	require.Error(t, err)
	_, err = OpenDirectory(filepath.Join(directory, "missing"), safedisk.ModeReadOnly)
	require.ErrorIs(t, err, os.ErrNotExist)
	require.NoDirExists(t, filepath.Join(directory, "missing"))
}

func TestReadEntriesLimits(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	require.NoError(t, os.WriteFile(filepath.Join(directory, "b"), nil, 0o600))
	require.NoError(t, os.WriteFile(filepath.Join(directory, "a"), nil, 0o600))

	_, err := readEntries(t.Context(), directory, ".", 1)
	require.ErrorIs(t, err, errBudget)
	for _, limit := range []int{2, 3} {
		entries, err := readEntries(t.Context(), directory, directory, limit)
		require.NoError(t, err)
		require.Len(t, entries, 2)
		require.Equal(t, "a", entries[0].Name())
	}
}

func TestReadEntriesRefusesLinksBelowRoot(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	require.NoError(t, os.Mkdir(filepath.Join(directory, "nested"), 0o700))
	require.NoError(t, os.Symlink("nested", filepath.Join(directory, "linked")))
	require.NoError(t, os.WriteFile(filepath.Join(directory, "file"), nil, 0o600))

	_, err := readEntries(t.Context(), directory, "linked", 4)
	require.ErrorIs(t, err, ErrRefusedLink)
	_, err = readEntries(t.Context(), directory, "file", 4)
	require.ErrorIs(t, err, errInvalidPath)
	_, err = readEntries(t.Context(), filepath.Join(directory, "nested"), directory, 4)
	require.ErrorIs(t, err, errInvalidPath)
	_, err = readEntries(t.Context(), directory, "..", 4)
	require.ErrorIs(t, err, errInvalidPath)
}

func TestParseSourceStaysBelowRoot(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	require.NoError(t, os.Mkdir(filepath.Join(directory, "nested"), 0o700))
	require.NoError(t, os.WriteFile(filepath.Join(directory, "nested", "a.go"), []byte("package a\n"), 0o600))
	require.NoError(t, os.Symlink("nested", filepath.Join(directory, "linked")))
	fileSet := token.NewFileSet()

	parsed, err := parseSource(fileSet, directory, filepath.Join(directory, "nested", "a.go"), 0)
	require.NoError(t, err)
	require.Equal(t, "a", parsed.Name.Name)
	_, err = parseSource(fileSet, directory, filepath.Join("linked", "a.go"), 0)
	require.ErrorIs(t, err, ErrRefusedLink)
	_, err = parseSource(fileSet, filepath.Join(directory, "nested"), filepath.Join(directory, "other.go"), 0)
	require.ErrorIs(t, err, errInvalidPath)
}

func TestRelativeWithin(t *testing.T) {
	t.Parallel()
	root := filepath.Join(string(filepath.Separator), "tree")
	for path, want := range map[string]string{
		root:                       ".",
		filepath.Join(root, "a"):   "a",
		filepath.Join("a", "b"):    filepath.Join("a", "b"),
		filepath.Join("a", ".."):   ".",
		filepath.Join(root, "..b"): "..b",
	} {
		relative, err := relativeWithin(root, path)
		require.NoError(t, err, path)
		require.Equal(t, want, relative, path)
	}
	for _, path := range []string{"..", filepath.Join(root, "..", "other"), filepath.Join(string(filepath.Separator), "other")} {
		_, err := relativeWithin(root, path)
		require.ErrorIs(t, err, errInvalidPath, path)
	}
}
