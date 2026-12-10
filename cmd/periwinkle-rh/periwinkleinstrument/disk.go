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
	"cmp"
	"context"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"slices"

	"piko.sh/safedisk"
)

const (
	// maxMetadataBytes caps a revision or source label in bytes.
	maxMetadataBytes = 4096

	// maxSourceBytes caps one source file in bytes.
	maxSourceBytes = 16 << 20

	// maxTotalBytes bounds the aggregate byte count for each scan or staged output.
	maxTotalBytes = 256 << 20

	// maxSourceFiles limits the number of files examined or generated.
	maxSourceFiles = 4096

	// maxDirectoryEntries bounds the number of entries visited in a module.
	maxDirectoryEntries = 65536

	// maxTreeDepth limits the depth of nested source directories.
	maxTreeDepth = 64

	// maxCorpusFiles bounds the number of schemas generated in one run.
	maxCorpusFiles = 256

	// MaxFactBytes caps one encoded fact in bytes, as written and as read back.
	MaxFactBytes = 4 << 20
)

var (
	// errBudget reports an instrument resource limit.
	errBudget = errors.New("periwinkle instrument input exceeds limit")

	// errInvalidPath reports an unsafe path or missing instrument input.
	errInvalidPath = errors.New("invalid instrument path")

	// ErrRefusedLink reports a symbolic link below the sandbox root.
	ErrRefusedLink = errors.New("symbolic links below the directory are not allowed")
)

// OpenDirectory opens a sandbox that rejects symbolic links and multiply linked files
// below directory.
//
// Links at or above directory are allowed. A read-write sandbox creates missing
// directories below the nearest existing parent.
//
// Takes directory (string) which identifies the directory to open.
// Takes mode (safedisk.Mode) which selects the permitted filesystem operations.
//
// Returns safedisk.Sandbox which confines access to the directory and must be closed by
// the caller.
// Returns error which reports an invalid path, a file that is not a directory or a
// failure to open the sandbox.
func OpenDirectory(directory string, mode safedisk.Mode) (safedisk.Sandbox, error) {
	if directory == "" {
		return nil, fmt.Errorf("%w: empty directory", errInvalidPath)
	}
	absolute, err := filepath.Abs(directory)
	if err != nil {
		return nil, fmt.Errorf("resolve %s: %w", directory, err)
	}
	resolved, err := resolveDirectory(absolute, mode)
	if err != nil {
		return nil, err
	}
	return safedisk.NewSandboxWithOptions(resolved, mode, safedisk.WithNoSymlinks(), safedisk.WithRequireSingleLink())
}

// ReadRegular reads a regular file of at most limit bytes from root.
//
// A symbolic link is refused even when the sandbox would follow it.
//
// Takes root (safedisk.Sandbox) which confines access to the selected directory.
// Takes path (string) which names the file relative to the sandbox.
// Takes limit (int64) which caps the number of bytes accepted.
//
// Returns []byte which contains the complete file within the byte limit.
// Returns error which reports an invalid limit, a refused link, a special or oversized
// file, or an access or read failure.
func ReadRegular(root safedisk.Sandbox, path string, limit int64) ([]byte, error) {
	if limit <= 0 {
		return nil, fmt.Errorf("read %q: %w", path, safedisk.ErrInvalidLimit)
	}
	if _, err := lstatRefusingLink(root, path); err != nil {
		return nil, err
	}
	data, _, err := root.ReadFileLimit(path, limit)
	switch {
	case err == nil:
		return data, nil
	case errors.Is(err, safedisk.ErrNotRegularFile):
		return nil, fmt.Errorf("%w: expected regular file %q: %w", errInvalidPath, path, err)
	default:
		return nil, refusedLink(fmt.Errorf("read %q: %w", path, err), root.Root(), path)
	}
}

// lstatRefusingLink describes path without following it and rejects a symbolic link.
//
// Takes sandbox (safedisk.Sandbox) which confines the lookup.
// Takes path (string) which names the entry relative to the sandbox.
//
// Returns fs.FileInfo which describes the entry itself.
// Returns error which reports a symbolic link or a failed lookup.
func lstatRefusingLink(sandbox safedisk.Sandbox, path string) (fs.FileInfo, error) {
	metadata, err := sandbox.Lstat(path)
	if err != nil {
		return nil, refusedLink(fmt.Errorf("stat %q: %w", path, err), sandbox.Root(), path)
	}
	if metadata.Mode()&fs.ModeSymlink != 0 {
		return nil, fmt.Errorf("%w: refused %q below %s: %w", ErrRefusedLink, path, sandbox.Root(), safedisk.ErrSymlinkNotAllowed)
	}
	return metadata, nil
}

// resolveDirectory resolves symbolic links at or above directory.
//
// A read-write open may name a directory that does not exist yet. Its nearest existing
// parent is resolved and the missing names are joined to the result.
//
// Takes absolute (string) which gives a clean absolute path.
// Takes mode (safedisk.Mode) which allows a missing directory when read-write.
//
// Returns string which gives the path with no symbolic links in its existing part.
// Returns error which reports a missing directory, a file that is not a directory or a
// failure to resolve the path.
func resolveDirectory(absolute string, mode safedisk.Mode) (string, error) {
	existing, missing := absolute, ""
	for {
		resolved, err := filepath.EvalSymlinks(existing)
		if err == nil {
			metadata, statErr := os.Stat(resolved)
			if statErr != nil {
				return "", fmt.Errorf("stat directory %q: %w", existing, statErr)
			}
			if !metadata.IsDir() {
				return "", fmt.Errorf("%w: expected directory %q", errInvalidPath, existing)
			}
			return filepath.Join(resolved, missing), nil
		}
		parent := filepath.Dir(existing)
		if !errors.Is(err, fs.ErrNotExist) || mode != safedisk.ModeReadWrite || parent == existing {
			return "", fmt.Errorf("resolve directory %q: %w", absolute, err)
		}
		missing = filepath.Join(filepath.Base(existing), missing)
		existing = parent
	}
}

// relativeWithin maps path onto a clean relative path inside root.
//
// Takes root (string) which names the sandbox root.
// Takes path (string) which is absolute or relative to root.
//
// Returns string which names path relative to root.
// Returns error which reports a path outside root.
func relativeWithin(root, path string) (string, error) {
	if !filepath.IsAbs(path) {
		path = filepath.Join(root, path)
	}
	relative, err := filepath.Rel(root, path)
	if err != nil || !filepath.IsLocal(relative) && relative != "." {
		return "", fmt.Errorf("%w: %s is outside %s", errInvalidPath, path, root)
	}
	return relative, nil
}

// refusedLink gives a clear error when err comes from a symbolic link below a root.
//
// Takes err (error) which reports a sandbox failure.
// Takes root (string) which names the sandbox root.
// Takes path (string) which names the requested path.
//
// Returns error which wraps ErrRefusedLink for a refused link or preserves err.
func refusedLink(err error, root, path string) error {
	if errors.Is(err, safedisk.ErrSymlinkNotAllowed) {
		return fmt.Errorf("%w: refused %s below %s: %w", ErrRefusedLink, path, root, err)
	}
	return err
}

// parseSource parses a bounded Go file below root without resolving identifiers.
//
// Takes fileSet (*token.FileSet) which maps source positions to filenames and lines.
// Takes root (string) which names the directory that confines the read.
// Takes path (string) which locates the Go file, absolute or relative to root.
// Takes mode (parser.Mode) which selects the Go parser options.
//
// Returns *ast.File which holds the parsed syntax tree.
// Returns error which reports a read, size, link or syntax error.
func parseSource(fileSet *token.FileSet, root, path string, mode parser.Mode) (parsed *ast.File, err error) {
	directory, err := OpenDirectory(root, safedisk.ModeReadOnly)
	if err != nil {
		return nil, err
	}
	defer func() { err = errors.Join(err, directory.Close()) }()
	return parseSourceFromSandbox(fileSet, directory, root, path, mode)
}

// parseSourceFromSandbox parses a bounded Go file using an existing read-only sandbox.
//
// Takes fileSet (*token.FileSet) which maps source positions to filenames and lines.
// Takes directory (safedisk.Sandbox) which confines reads to root.
// Takes root (string) which names the directory that confines the read.
// Takes path (string) which locates the Go file, absolute or relative to root.
// Takes mode (parser.Mode) which selects the Go parser options.
//
// Returns *ast.File which holds the parsed syntax tree.
// Returns error which reports a read, size, link or syntax error.
func parseSourceFromSandbox(
	fileSet *token.FileSet,
	directory safedisk.Sandbox,
	root string,
	path string,
	mode parser.Mode,
) (*ast.File, error) {
	relative, err := relativeWithin(root, path)
	if err != nil {
		return nil, err
	}
	data, err := ReadRegular(directory, relative, maxSourceBytes)
	if err != nil {
		return nil, err
	}
	return parser.ParseFile(fileSet, filepath.Join(root, relative), data, mode|parser.SkipObjectResolution)
}

// optionalRegularFile checks whether relative names a regular file inside root.
//
// Takes root (safedisk.Sandbox) which confines access to the directory tree.
// Takes relative (string) which names the optional file relative to root.
//
// Returns bool which reports whether the input is an existing regular file.
// Returns error which reports a refused link, a non-regular file or an access error.
func optionalRegularFile(root safedisk.Sandbox, relative string) (bool, error) {
	info, err := root.Lstat(relative)
	if errors.Is(err, fs.ErrNotExist) {
		return false, nil
	}
	if err != nil {
		return false, refusedLink(fmt.Errorf("inspect %s: %w", relative, err), root.Root(), relative)
	}
	if info.Mode()&fs.ModeSymlink != 0 {
		return false, fmt.Errorf("%w: refused %q below %s", ErrRefusedLink, relative, root.Root())
	}
	if !info.Mode().IsRegular() {
		return false, fmt.Errorf("%w: expected regular file %q", errInvalidPath, filepath.Join(root.Root(), relative))
	}
	return true, nil
}

// readEntries reads a bounded, sorted directory listing below root.
//
// Takes root (string) which names the directory that confines the listing.
// Takes directory (string) which identifies the directory to list, absolute or relative
// to root.
// Takes limit (int) which bounds the number of directory entries.
//
// Returns []fs.DirEntry which lists the children in filename order.
// Returns error which reports cancellation, excessive entries, a refused link or a
// directory read failure.
func readEntries(ctx context.Context, root, directory string, limit int) (entries []fs.DirEntry, err error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	relative, err := relativeWithin(root, directory)
	if err != nil {
		return nil, err
	}
	sandbox, err := OpenDirectory(root, safedisk.ModeReadOnly)
	if err != nil {
		return nil, err
	}
	defer func() { err = errors.Join(err, sandbox.Close()) }()
	return listDirectory(ctx, sandbox, relative, limit)
}

// listDirectory reads a bounded, sorted listing of directory inside sandbox.
//
// Takes sandbox (safedisk.Sandbox) which confines the listing.
// Takes directory (string) which names the directory relative to the sandbox.
// Takes limit (int) which bounds the number of directory entries.
//
// Returns []fs.DirEntry which lists the children in filename order.
// Returns error which reports cancellation, excessive entries, a refused link or a
// directory read failure.
func listDirectory(ctx context.Context, sandbox safedisk.Sandbox, directory string, limit int) ([]fs.DirEntry, error) {
	metadata, err := lstatRefusingLink(sandbox, directory)
	if err != nil {
		return nil, err
	}
	if !metadata.IsDir() {
		return nil, fmt.Errorf("%w: expected directory %q below %s", errInvalidPath, directory, sandbox.Root())
	}
	entries, err := safedisk.ReadDirLimit(ctx, sandbox, directory, limit)
	if errors.Is(err, safedisk.ErrDirectoryExceedsLimit) {
		return nil, fmt.Errorf("%w: too many entries in %s: %w", errBudget, directory, err)
	}
	if err != nil {
		return nil, refusedLink(fmt.Errorf("list %s: %w", directory, err), sandbox.Root(), directory)
	}
	slices.SortFunc(entries, func(left, right fs.DirEntry) int { return cmp.Compare(left.Name(), right.Name()) })
	return entries, nil
}
