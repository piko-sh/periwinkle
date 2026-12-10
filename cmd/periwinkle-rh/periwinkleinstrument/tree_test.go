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
	"context"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

const (
	treeTestCommit      = "0123456789abcdef0123456789abcdef01234567"
	treeTestOtherCommit = "89abcdef0123456789abcdef0123456789abcdef"
)

func TestModuleScanLimits(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	deep := directory
	for range maxTreeDepth + 1 {
		deep = filepath.Join(deep, "nested")
	}
	require.NoError(t, os.MkdirAll(deep, 0o700))
	_, err := walkModuleGoFiles(t.Context(), directory)
	require.ErrorIs(t, err, errBudget)
	directory = t.TempDir()
	file, err := os.Create(filepath.Join(directory, "large.go"))
	require.NoError(t, err)
	require.NoError(t, file.Truncate(maxSourceBytes+1))
	require.NoError(t, file.Close())
	_, err = walkModuleGoFiles(t.Context(), directory)
	require.ErrorIs(t, err, errBudget)
	ctx, cancel := context.WithCancelCause(t.Context())
	reason := errors.New("stop scan")
	cancel(reason)
	_, err = walkModuleGoFiles(ctx, directory)
	require.ErrorIs(t, err, reason)
}

func TestModuleScanSkipsLinkedDirectoriesAndRefusesLinkedFiles(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	writeTreeFile(t, directory, "a.go", "package a\n")
	writeTreeFile(t, directory, "inner/b.go", "package inner\n")
	require.NoError(t, os.Symlink("inner", filepath.Join(directory, "linked")))

	scan, err := walkModuleGoFiles(t.Context(), directory)
	require.NoError(t, err)
	resolved, err := filepath.EvalSymlinks(directory)
	require.NoError(t, err)
	require.Equal(t, []string{filepath.Join(resolved, "a.go"), filepath.Join(resolved, "inner", "b.go")}, scan.goFiles)
	require.Equal(t, []string{".", "inner"}, scan.packages)

	require.NoError(t, os.Symlink("a.go", filepath.Join(directory, "alias.go")))
	_, err = walkModuleGoFiles(t.Context(), directory)
	require.ErrorIs(t, err, errInvalidPath)
}

func TestLocateAcceptsLinkAboveRoot(t *testing.T) {
	t.Parallel()
	tree := minimalTree(t)
	linked := filepath.Join(t.TempDir(), "link")
	require.NoError(t, os.Symlink(tree, linked))

	layout, err := locate(linked)
	require.NoError(t, err)
	resolved, err := filepath.EvalSymlinks(tree)
	require.NoError(t, err)
	require.Equal(t, resolved, layout.Root)
	require.Equal(t, filepath.Join(resolved, "wire", "header.go"), layout.WireHeaderFile)
	require.Empty(t, layout.MultiRootDir)
	require.Empty(t, layout.DigestDir)
}

func TestLocateRefusesLinksBelowRoot(t *testing.T) {
	t.Parallel()
	for _, linkedPath := range []string{"go.mod", "wire/header.go", "wire", "internal/parser/testdata/schemas"} {
		t.Run(linkedPath, func(t *testing.T) {
			t.Parallel()
			tree := minimalTree(t)
			original := filepath.Join(tree, filepath.FromSlash(linkedPath))
			moved := filepath.Join(t.TempDir(), "moved")
			require.NoError(t, os.Rename(original, moved))
			require.NoError(t, os.Symlink(moved, original))

			_, err := locate(tree)
			require.ErrorIs(t, err, ErrRefusedLink)
			require.NotErrorIs(t, err, ErrNotPeriwinkleTree)
			require.ErrorContains(t, err, "refused")
		})
	}
}

func TestLocateReportsIncompleteTree(t *testing.T) {
	t.Parallel()
	for _, missing := range []string{"go.mod", "wire/limits.go", "internal/parser/testdata/schemas"} {
		t.Run(missing, func(t *testing.T) {
			t.Parallel()
			tree := minimalTree(t)
			require.NoError(t, os.RemoveAll(filepath.Join(tree, filepath.FromSlash(missing))))
			_, err := locate(tree)
			require.ErrorIs(t, err, ErrNotPeriwinkleTree)
		})
	}
	tree := minimalTree(t)
	writeTreeFile(t, tree, "go.mod", "module example.com/other\n")
	_, err := locate(tree)
	require.ErrorIs(t, err, ErrNotPeriwinkleTree)

	tree = minimalTree(t)
	require.NoError(t, os.Remove(filepath.Join(tree, "wire", "limits.go")))
	require.NoError(t, os.Mkdir(filepath.Join(tree, "wire", "limits.go"), 0o700))
	_, err = locate(tree)
	require.ErrorIs(t, err, ErrNotPeriwinkleTree)
	require.ErrorContains(t, err, "wrong file type")
}

func TestGitRevisionInMainCheckout(t *testing.T) {
	t.Parallel()
	for name, testCase := range map[string]struct {
		files map[string]string
		want  string
	}{
		"detached head": {
			files: map[string]string{".git/HEAD": treeTestCommit + "\n"},
			want:  treeTestCommit,
		},
		"loose reference": {
			files: map[string]string{
				".git/HEAD":            "ref: refs/heads/main\n",
				".git/refs/heads/main": treeTestCommit + "\n",
			},
			want: treeTestCommit,
		},
		"packed reference": {
			files: map[string]string{
				".git/HEAD":        "ref: refs/heads/main\n",
				".git/packed-refs": "# pack-refs with: peeled\n" + treeTestOtherCommit + " refs/heads/other\n" + treeTestCommit + " refs/heads/main\n",
			},
			want: treeTestCommit,
		},
		"sha256 object name": {
			files: map[string]string{".git/HEAD": strings.Repeat("ab", 32) + "\n"},
			want:  strings.Repeat("ab", 32),
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			root := t.TempDir()
			for path, content := range testCase.files {
				writeTreeFile(t, root, path, content)
			}
			revision, err := gitRevision(root)
			require.NoError(t, err)
			require.Equal(t, testCase.want, revision)
		})
	}
}

func TestGitRevisionInLinkedWorktree(t *testing.T) {
	t.Parallel()
	common := t.TempDir()
	writeTreeFile(t, common, "refs/heads/feature", treeTestCommit+"\n")
	writeTreeFile(t, common, "packed-refs", treeTestOtherCommit+" refs/heads/packed\n")
	writeTreeFile(t, common, "worktrees/feature/HEAD", "ref: refs/heads/feature\n")
	writeTreeFile(t, common, "worktrees/feature/commondir", "../..\n")
	writeTreeFile(t, common, "worktrees/packed/HEAD", "ref: refs/heads/packed\n")
	writeTreeFile(t, common, "worktrees/packed/commondir", filepath.Clean(common)+"\n")
	writeTreeFile(t, common, "worktrees/local/HEAD", "ref: refs/bisect/bad\n")
	writeTreeFile(t, common, "worktrees/local/refs/bisect/bad", treeTestOtherCommit+"\n")

	for name, testCase := range map[string]struct {
		gitFile string
		want    string
	}{
		"absolute gitdir and relative commondir":  {gitFile: "gitdir: " + filepath.Join(common, "worktrees", "feature") + "\n", want: treeTestCommit},
		"absolute commondir and packed reference": {gitFile: "gitdir: " + filepath.Join(common, "worktrees", "packed"), want: treeTestOtherCommit},
		"reference of the worktree only":          {gitFile: "gitdir: " + filepath.Join(common, "worktrees", "local"), want: treeTestOtherCommit},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			root := t.TempDir()
			writeTreeFile(t, root, ".git", testCase.gitFile)
			revision, err := gitRevision(root)
			require.NoError(t, err)
			require.Equal(t, testCase.want, revision)
		})
	}

	root := t.TempDir()
	relative, err := filepath.Rel(root, filepath.Join(common, "worktrees", "feature"))
	require.NoError(t, err)
	writeTreeFile(t, root, ".git", "gitdir: "+relative+"\n")
	revision, err := gitRevision(root)
	require.NoError(t, err)
	require.Equal(t, treeTestCommit, revision)
}

func TestGitRevisionUnavailable(t *testing.T) {
	t.Parallel()
	for name, files := range map[string]map[string]string{
		"no git directory":        {},
		"empty gitdir file":       {".git": "gitdir:\n"},
		"gitdir file without tag": {".git": "/somewhere\n"},
		"missing gitdir target":   {".git": "gitdir: missing\n"},
		"malformed head":          {".git/HEAD": "not a commit\n"},
		"short commit":            {".git/HEAD": treeTestCommit[:39] + "\n"},
		"upper case commit":       {".git/HEAD": strings.ToUpper(treeTestCommit) + "\n"},
		"reference outside refs":  {".git/HEAD": "ref: HEAD\n"},
		"escaping reference":      {".git/HEAD": "ref: refs/../../escape\n"},
		"unknown reference":       {".git/HEAD": "ref: refs/heads/main\n"},
		"unlisted packed reference": {
			".git/HEAD":        "ref: refs/heads/main\n",
			".git/packed-refs": treeTestCommit + " refs/heads/other\n",
		},
		"malformed loose reference": {
			".git/HEAD":            "ref: refs/heads/main\n",
			".git/refs/heads/main": "junk\n",
		},
		"empty commondir": {
			".git/HEAD":      treeTestCommit + "\n",
			".git/commondir": "\n",
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			root := t.TempDir()
			for path, content := range files {
				writeTreeFile(t, root, path, content)
			}
			_, err := gitRevision(root)
			require.ErrorIs(t, err, ErrRevisionUnavailable)
		})
	}
}

func TestGitRevisionRefusesLinkedGitEntry(t *testing.T) {
	t.Parallel()
	source := t.TempDir()
	writeTreeFile(t, source, "HEAD", treeTestCommit+"\n")
	root := t.TempDir()
	require.NoError(t, os.Symlink(source, filepath.Join(root, ".git")))

	_, err := gitRevision(root)
	require.ErrorIs(t, err, ErrRevisionUnavailable)
	require.ErrorIs(t, err, ErrRefusedLink)
}

func TestIsCommitHash(t *testing.T) {
	t.Parallel()
	require.True(t, isCommitHash(treeTestCommit))
	require.True(t, isCommitHash(strings.Repeat("0", sha256HashLength)))
	for _, text := range []string{"", treeTestCommit[:39], treeTestCommit + "0", strings.Repeat("g", sha1HashLength), strings.Repeat("A", sha1HashLength), strings.Repeat("0", sha256HashLength-1)} {
		require.False(t, isCommitHash(text), text)
	}
}

func writeTreeFile(t *testing.T, root, relativePath, content string) {
	t.Helper()
	path := filepath.Join(root, filepath.FromSlash(relativePath))
	require.NoError(t, os.MkdirAll(filepath.Dir(path), 0o700))
	require.NoError(t, os.WriteFile(path, []byte(content), 0o600))
}

func minimalTree(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	writeTreeFile(t, root, "go.mod", "module "+modulePath+"\n\ngo 1.27.0\n")
	writeTreeFile(t, root, "wire/header.go", "package wire\n")
	writeTreeFile(t, root, "wire/limits.go", "package wire\n")
	require.NoError(t, os.MkdirAll(filepath.Join(root, "internal", "parser", "testdata", "schemas"), 0o700))
	return root
}
