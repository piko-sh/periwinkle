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

package periwinkle

import (
	"bytes"
	"context"
	"errors"
	"go/build"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestWriteFilesAtomicAndSecurity(t *testing.T) {
	t.Parallel()

	err := WriteFiles(nil, []GeneratedFile{{Name: "a.go", Content: []byte("x")}})
	require.ErrorIs(t, err, ErrNilRoot)

	directory := t.TempDir()
	outsideDirectory := t.TempDir()
	require.NoError(t, os.MkdirAll(filepath.Join(directory, "sub"), 0o750))
	require.NoError(t, os.MkdirAll(filepath.Join(directory, "existingdir"), 0o750))

	root, err := os.OpenRoot(directory)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })

	err = WriteFiles(root, []GeneratedFile{
		{Name: "alpha_pwk.go", Content: []byte("package alpha\n")},
		{Name: "sub/beta_pwk.go", Content: []byte("package beta\n")},
	})
	require.NoError(t, err)

	gotAlpha, err := os.ReadFile(filepath.Join(directory, "alpha_pwk.go"))
	require.NoError(t, err)
	assert.Equal(t, "package alpha\n", string(gotAlpha))
	gotBeta, err := os.ReadFile(filepath.Join(directory, "sub", "beta_pwk.go"))
	require.NoError(t, err)
	assert.Equal(t, "package beta\n", string(gotBeta))

	badPaths := []string{
		"",
		".",
		"..",
		"../escape.go",
		"sub/../escape.go",
		"/abs/path.go",
		`back\slash.go`,
		"bad\x00name.go",
	}
	for _, bad := range badPaths {
		writeErr := WriteFiles(root, []GeneratedFile{{Name: bad, Content: []byte("x")}})
		assert.ErrorIsf(t, writeErr, ErrInvalidPath, "expected ErrInvalidPath for %q", bad)
	}

	duplicateErr := WriteFiles(root, []GeneratedFile{
		{Name: "dup.go", Content: []byte("1")},
		{Name: "dup.go", Content: []byte("2")},
	})
	assert.ErrorIs(t, duplicateErr, ErrInvalidPath)

	directoryErr := WriteFiles(root, []GeneratedFile{
		{Name: "existingdir", Content: []byte("1")},
	})
	assert.ErrorIs(t, directoryErr, ErrInvalidPath)

	outsideFile := filepath.Join(outsideDirectory, "secret.go")
	require.NoError(t, os.WriteFile(outsideFile, []byte("original"), 0o600))
	require.NoError(t, os.Symlink(outsideFile, filepath.Join(directory, "symlink_target.go")))
	symlinkErr := WriteFiles(root, []GeneratedFile{
		{Name: "symlink_target.go", Content: []byte("overwritten")},
	})
	require.ErrorIs(t, symlinkErr, ErrInvalidPath)
	outsideContent, err := os.ReadFile(outsideFile)
	require.NoError(t, err)
	assert.Equal(t, "original", string(outsideContent))

	require.NoError(t, os.Symlink(outsideDirectory, filepath.Join(directory, "linkdir")))
	symlinkDirectoryErr := WriteFiles(root, []GeneratedFile{
		{Name: "linkdir/escape.go", Content: []byte("escaped")},
	})
	require.Error(t, symlinkDirectoryErr)
	_, statErr := os.Stat(filepath.Join(outsideDirectory, "escape.go"))
	assert.ErrorIs(t, statErr, fs.ErrNotExist)

	missingParentErr := WriteFiles(root, []GeneratedFile{
		{Name: "nosuchdir/file.go", Content: []byte("x")},
	})
	require.Error(t, missingParentErr)

	original := []byte(strings.Repeat("AAAA", 1024))
	replacement := []byte(strings.Repeat("BBBB", 1024))
	require.NoError(t, WriteFiles(root, []GeneratedFile{{Name: "atomic.go", Content: original}}))

	var done atomic.Bool
	var waitGroup sync.WaitGroup
	var readerErr atomic.Pointer[error]
	waitGroup.Go(func() {
		for !done.Load() && t.Context().Err() == nil {
			data, readErr := os.ReadFile(filepath.Join(directory, "atomic.go"))
			if readErr != nil {
				readerErr.Store(new(readErr))
				return
			}
			if !bytes.Equal(data, original) && !bytes.Equal(data, replacement) {
				readerErr.Store(new(os.ErrInvalid))
				return
			}
		}
	})
	defer func() { done.Store(true); waitGroup.Wait() }()
	for index := range 20 {
		payload := replacement
		if index%2 == 1 {
			payload = original
		}
		require.NoError(t, WriteFiles(root, []GeneratedFile{{Name: "atomic.go", Content: payload}}))
	}
	done.Store(true)
	waitGroup.Wait()
	assert.Nil(t, readerErr.Load())

	for _, checkedDirectory := range []string{directory, filepath.Join(directory, "sub")} {
		entries, readErr := os.ReadDir(checkedDirectory)
		require.NoError(t, readErr)
		for _, entry := range entries {
			assert.Falsef(t, strings.HasPrefix(entry.Name(), temporaryFilePrefix), "leftover temp file %s", entry.Name())
		}
	}
}

func TestWriteFilesValidatesBatchBeforePublishing(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	root, err := os.OpenRoot(directory)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })
	require.NoError(t, root.WriteFile("existing.go", []byte("original"), 0o600))
	require.NoError(t, root.Mkdir("nested", 0o700))
	require.NoError(t, root.Symlink("nested", "alias"))
	require.NoError(t, root.Link("existing.go", "hardlink.go"))
	for _, invalid := range []string{"nested", "alias/other.go", "hardlink.go", "missing/file.go", "new.go", "../other.go", "first\nsecond.go", "first\rsecond.go"} {
		err = WriteFilesContext(t.Context(), root, []GeneratedFile{
			{Name: "new.go", Content: []byte("new")},
			{Name: invalid, Content: []byte("overwrite")},
		})
		require.Error(t, err, invalid)
		if invalid != "missing/file.go" {
			require.ErrorIs(t, err, ErrInvalidPath)
		}
		require.NoFileExists(t, filepath.Join(directory, "new.go"))
		require.NoFileExists(t, filepath.Join(directory, "nested", "other.go"))
		data, readErr := root.ReadFile("existing.go")
		require.NoError(t, readErr)
		require.Equal(t, "original", string(data))
	}
}

func TestWriteFilesContextCancellation(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	root, err := os.OpenRoot(directory)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })
	payload := bytes.Repeat([]byte("content"), 1<<18)
	files := []GeneratedFile{{Name: "payload.go", Content: payload}}
	ctx, cancel := context.WithCancelCause(t.Context())
	reason := errors.New("cancel publication")
	cancel(reason)
	require.ErrorIs(t, WriteFilesContext(ctx, nil, files), ErrNilRoot)
	require.ErrorIs(t, WriteFilesContext(ctx, root, files), reason)
	require.NoFileExists(t, filepath.Join(directory, "payload.go"))
	require.NoError(t, WriteFilesContext(t.Context(), root, files))
	data, err := root.ReadFile("payload.go")
	require.NoError(t, err)
	require.Equal(t, payload, data)
}

func TestWriteSingleFileAtomicCleansUp(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	root, err := os.OpenRoot(directory)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })
	require.NoError(t, root.Mkdir("target", 0o700))
	require.Error(t, writeSingleFileAtomic(t.Context(), root, "target", []byte("new")))
	require.DirExists(t, filepath.Join(directory, "target"))

	ctx, cancel := context.WithCancelCause(t.Context())
	reason := errors.New("cancel pending write")
	cancel(reason)
	require.ErrorIs(t, writeSingleFileAtomic(ctx, root, "other", []byte("new")), reason)
	entries, err := os.ReadDir(directory)
	require.NoError(t, err)
	require.Len(t, entries, 1)
	require.Equal(t, "target", entries[0].Name())
}

func TestWriteFilesKeepsTheModeOfReplacedFiles(t *testing.T) {
	t.Parallel()
	if runtime.GOOS == "windows" || runtime.GOOS == "plan9" || runtime.GOOS == "js" || runtime.GOOS == "wasip1" {
		t.Skip("permission bits are not POSIX modes on this platform")
	}
	directory := t.TempDir()
	root, err := os.OpenRoot(directory)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })

	modes := map[string]fs.FileMode{"shared.go": 0o644, "group.go": 0o664, "private.go": 0o600}
	files := make([]GeneratedFile, 0, len(modes)+1)
	for name, mode := range modes {
		require.NoError(t, os.WriteFile(filepath.Join(directory, name), []byte("old"), 0o600))
		require.NoError(t, os.Chmod(filepath.Join(directory, name), mode))
		files = append(files, GeneratedFile{Name: name, Content: []byte("new")})
	}
	files = append(files, GeneratedFile{Name: "fresh.go", Content: []byte("new")})
	require.NoError(t, WriteFiles(root, files))

	for name, mode := range modes {
		info, err := os.Stat(filepath.Join(directory, name))
		require.NoError(t, err)
		assert.Equalf(t, mode, info.Mode().Perm(), "mode of replaced %s", name)
	}
	info, err := os.Stat(filepath.Join(directory, "fresh.go"))
	require.NoError(t, err)
	assert.Zero(t, info.Mode().Perm()&^outputFileMode, "new files are private to the owner")
}

func TestWriteFilesRejectsNamesThatDifferOnlyInCase(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	root, err := os.OpenRoot(directory)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })

	for _, pair := range [][2]string{
		{"Event_pwk.go", "event_PWK.go"},
		{"sub/A.go", "SUB/a.go"},
		{"ſ.go", "S.go"},
		{"K.go", "k.go"},
	} {
		err := WriteFiles(root, []GeneratedFile{
			{Name: pair[0], Content: []byte("first")},
			{Name: pair[1], Content: []byte("second")},
		})
		require.ErrorIsf(t, err, ErrInvalidPath, "%q and %q", pair[0], pair[1])
		assert.True(t, strings.EqualFold(pair[0], pair[1]))
	}
	entries, err := os.ReadDir(directory)
	require.NoError(t, err)
	require.Empty(t, entries, "validation must fail before any file is written")

	require.NoError(t, WriteFiles(root, []GeneratedFile{
		{Name: "a.go", Content: []byte("a")},
		{Name: "b.go", Content: []byte("b")},
	}))
}

func TestSyncParentDirectory(t *testing.T) {
	t.Parallel()
	root, err := os.OpenRoot(t.TempDir())
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })
	require.NoError(t, syncParentDirectory(root, "."))
	err = syncParentDirectory(root, "missing")
	if directorySyncSupported {
		require.ErrorIs(t, err, fs.ErrNotExist)
		return
	}
	require.NoError(t, err, "platforms without directory sync must not open the directory")
}

func TestDirectorySyncMatchesPlatform(t *testing.T) {
	t.Parallel()
	assert.Equal(t, runtime.GOOS != "windows" && runtime.GOOS != "plan9", directorySyncSupported)
}

func TestDirectorySyncBuildSplit(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		goos   string
		goarch string
		want   string
	}{
		{goos: "linux", goarch: "amd64", want: "output_links_unix.go"},
		{goos: "darwin", goarch: "arm64", want: "output_links_unix.go"},
		{goos: "freebsd", goarch: "amd64", want: "output_links_unix.go"},
		{goos: "js", goarch: "wasm", want: "output_links_unix.go"},
		{goos: "wasip1", goarch: "wasm", want: "output_links_unix.go"},
		{goos: "windows", goarch: "amd64", want: "output_links_windows.go"},
		{goos: "plan9", goarch: "amd64", want: "output_links_plan9.go"},
	}
	filenames, err := filepath.Glob("output_links_*.go")
	require.NoError(t, err)
	for _, testCase := range testCases {
		t.Run(testCase.goos, func(t *testing.T) {
			t.Parallel()
			buildContext := build.Default
			buildContext.GOOS = testCase.goos
			buildContext.GOARCH = testCase.goarch
			var selected []string
			for _, filename := range filenames {
				match, err := buildContext.MatchFile(".", filename)
				require.NoError(t, err)
				if match {
					selected = append(selected, filename)
				}
			}
			assert.Equal(t, []string{testCase.want}, selected)
		})
	}
}

func FuzzGeneratedFilePath(f *testing.F) {
	for _, seed := range []string{"event/replay.go", ".hidden/x", "a\nb", "a\rb", "x\x00y", "../outside", "a\\b"} {
		f.Add(seed)
	}
	f.Fuzz(func(t *testing.T, name string) {
		err := validateRelativeFilePath(name)
		require.Equal(t, err == nil, ValidOutputPath(name))
		if err != nil {
			require.ErrorIs(t, err, ErrInvalidPath)
			return
		}
		require.True(t, fs.ValidPath(name))
		require.True(t, filepath.IsLocal(name))
		require.NotEqual(t, ".", name)
		require.False(t, strings.ContainsAny(name, "\\\x00\r\n"))
	})
}
