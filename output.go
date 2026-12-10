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
	"context"
	"crypto/rand"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path"
	"strings"

	"piko.sh/periwinkle/internal/codegen"
)

const (
	// initialTargetCapacity limits the initial allocation for duplicate checks.
	initialTargetCapacity = 1024

	// writeChunkSize bounds the bytes between cancellation checks.
	writeChunkSize = 1 << 20

	// temporaryFileAttempts caps attempts to obtain an exclusive temporary filename.
	temporaryFileAttempts = 8

	// outputFileMode restricts new output files to owner access.
	outputFileMode = fs.FileMode(0o600)

	// temporaryFilePrefix distinguishes temporary files from published files.
	temporaryFilePrefix = ".pwk.tmp-"
)

var (
	// ErrInvalidPath reports an unsafe or invalid output path.
	ErrInvalidPath = errors.New("periwinkle: invalid relative file path")

	// ErrNilRoot indicates that WriteFiles was called with a nil os.Root handle.
	ErrNilRoot = errors.New("periwinkle: root directory is nil")
)

// GeneratedFile pairs a clean relative output filename with formatted Go source.
type GeneratedFile struct {
	// Name gives a relative slash-separated path without line breaks.
	Name string

	// Content holds the caller-owned source bytes.
	Content []byte
}

// ValidOutputPath checks the syntax of an output path without accessing the filesystem.
//
// Takes name (string) which supplies the slash-separated path relative to the output
// directory.
//
// Returns bool which reports whether the path names a local file with no empty or dot
// components, and no line breaks, backslashes or NUL bytes.
//
//rocq:nopanic claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
//rocq:ensures name == "" ==> !result claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
//rocq:ensures name == "." ==> !result claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
func ValidOutputPath(name string) bool {
	return codegen.ValidOutputPath(name)
}

// WriteFiles checks all destinations before replacing each file atomically.
//
// Earlier replacements remain visible if a later write fails. New files use mode 0600
// subject to the umask. Replacements keep their permission bits. See [WriteFilesContext]
// for path and ownership requirements.
//
// Takes root (*os.Root) which confines writes and remains open for the caller.
// Takes files ([]GeneratedFile) which supplies the names and contents in write order.
//
// Returns error which reports validation or publication failures.
func WriteFiles(root *os.Root, files []GeneratedFile) error {
	return WriteFilesContext(context.Background(), root, files)
}

// WriteFilesContext validates all paths before publishing files in order.
//
// Each rename replaces one complete file. An error leaves earlier replacements in place.
// A directory sync error means the new file is visible but its durability is uncertain.
// Windows and Plan 9 cannot sync a directory, so there the rename itself is the last
// step. Cancellation stops further renames once observed.
//
// New files are created with mode 0600, subject to the umask. A replaced file keeps its
// permission bits. Names that differ only in letter case count as duplicates, because
// they name the same file on case-insensitive filesystems.
//
// The caller must keep the directory layout and file contents stable until return.
//
// Takes root (*os.Root) which confines writes and remains open for the caller.
// Takes files ([]GeneratedFile) which supplies the names and contents in write order.
//
// Returns error which wraps ErrInvalidPath for duplicate or unsafe paths and reports
// ErrNilRoot, cancellation or a filesystem failure.
//
//rocq:ensures root == nil ==> result != nil claim=P-FS-CONFINED
func WriteFilesContext(ctx context.Context, root *os.Root, files []GeneratedFile) error {
	if root == nil {
		return ErrNilRoot
	}
	if err := context.Cause(ctx); err != nil {
		return err
	}
	if err := validateWritePaths(ctx, files); err != nil {
		return err
	}
	for index := range files {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		if err := validateOutputTarget(ctx, root, files[index].Name); err != nil {
			return err
		}
	}
	for index := range files {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		if err := writeSingleFileAtomic(ctx, root, files[index].Name, files[index].Content); err != nil {
			return err
		}
	}
	return nil
}

// validateRelativeFilePath checks for a clean, relative, slash-separated path.
//
// Takes name (string) which supplies the relative destination path.
//
// Returns error which wraps ErrInvalidPath when the path is unsafe.
//
//rocq:establishes state=confined-rel-path name basis=definition claim=P-FS-CONFINED
//rocq:taint sanitises=cli-path guard=nil name claim=P-FS-CONFINED
//rocq:nopanic claim=P-FS-CONFINED
//rocq:ensures name == "" ==> result != nil claim=P-FS-CONFINED
//rocq:ensures name == "." ==> result != nil claim=P-FS-CONFINED
func validateRelativeFilePath(name string) error {
	if !codegen.ValidOutputPath(name) {
		return fmt.Errorf("%w: %q", ErrInvalidPath, name)
	}
	return nil
}

// validateWritePaths checks names and rejects duplicate destinations before any I/O.
//
// Takes files ([]GeneratedFile) which supplies the destination names in write order.
//
// Returns error which reports cancellation or wraps ErrInvalidPath for an unsafe name or
// for two names that are equal when letter case is ignored.
func validateWritePaths(ctx context.Context, files []GeneratedFile) error {
	seen := make(map[string]string, min(len(files), initialTargetCapacity))
	for index := range files {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		name := files[index].Name
		if err := validateRelativeFilePath(name); err != nil {
			return err
		}
		key := caseFoldedName(name)
		if previous, duplicate := seen[key]; duplicate {
			return fmt.Errorf("%w: duplicate target %q (also given as %q)", ErrInvalidPath, name, previous)
		}
		seen[key] = name
	}
	return nil
}

// caseFoldedName maps names that strings.EqualFold treats as equal to one key.
//
// Takes name (string) which supplies the destination path.
//
// Returns string which is equal for two names that differ only in letter case.
func caseFoldedName(name string) string {
	return strings.ToLower(strings.ToUpper(name))
}

// validateOutputTarget rejects links and non-regular destinations before publication.
//
// Takes root (*os.Root) which confines the target lookup.
// Takes target (string) which names a validated relative path.
//
// Returns error which reports an unsafe or missing parent or an invalid target.
func validateOutputTarget(ctx context.Context, root *os.Root, target string) error {
	for index, character := range target {
		if character != '/' {
			continue
		}
		if err := context.Cause(ctx); err != nil {
			return err
		}
		directory := target[:index]
		info, err := root.Lstat(directory)
		if err != nil {
			return fmt.Errorf("stat parent %q: %w", directory, err)
		}
		if !info.IsDir() {
			return fmt.Errorf("%w: expected directory %q", ErrInvalidPath, directory)
		}
	}
	info, err := root.Lstat(target)
	switch {
	case errors.Is(err, fs.ErrNotExist):
		return nil
	case err != nil:
		return fmt.Errorf("stat %q: %w", target, err)
	case !info.Mode().IsRegular():
		return fmt.Errorf("%w: expected regular file %q", ErrInvalidPath, target)
	default:
		return validateOutputLinks(root, target, info)
	}
}

// writeSingleFileAtomic publishes a file after writing and syncing a temporary copy.
//
// Takes root (*os.Root) which confines the temporary file and its destination.
// Takes target (string) which names the relative destination.
// Takes content ([]byte) which holds the complete output.
//
// Returns error which reports write, rename, sync or cancellation failures.
//
//rocq:expects state=confined-rel-path target claim=P-FS-CONFINED
//rocq:taint sink=cli-path target claim=P-FS-CONFINED
func writeSingleFileAtomic(ctx context.Context, root *os.Root, target string, content []byte) (err error) {
	//rocq:meter name=atomic_temp_file
	directory := path.Dir(target)
	mode, replacing, err := existingFileMode(root, target)
	if err != nil {
		return err
	}
	temporaryPath, file, err := openTemporaryFile(root, directory, mode)
	if err != nil {
		return fmt.Errorf("create temporary file for %q: %w", target, err)
	}
	published := false
	defer func() {
		if !published {
			if cleanupErr := root.Remove(temporaryPath); cleanupErr != nil {
				err = errors.Join(err, fmt.Errorf("remove temporary file %q: %w", temporaryPath, cleanupErr))
			}
		}
	}()
	if replacing {
		if err := file.Chmod(mode); err != nil {
			return errors.Join(fmt.Errorf("set mode of %q: %w", target, err), file.Close())
		}
	}
	if err := writeSyncClose(ctx, file, content); err != nil {
		return fmt.Errorf("write %q: %w", target, err)
	}
	if err := context.Cause(ctx); err != nil {
		return err
	}
	if err := root.Rename(temporaryPath, target); err != nil {
		return fmt.Errorf("publish %q: %w", target, err)
	}
	published = true
	if err := syncParentDirectory(root, directory); err != nil {
		return fmt.Errorf("published %q but failed to sync its directory: %w", target, err)
	}
	return nil
}

// existingFileMode reads the permission bits of a file that is about to be replaced.
//
// Takes root (*os.Root) which confines the lookup.
// Takes target (string) which names the relative destination.
//
// Returns fs.FileMode which holds the existing permission bits, or outputFileMode for a
// new file.
// Returns bool which reports whether a regular file is being replaced.
// Returns error which reports a failed lookup or wraps ErrInvalidPath for a non-regular
// file.
func existingFileMode(root *os.Root, target string) (fs.FileMode, bool, error) {
	info, err := root.Lstat(target)
	switch {
	case errors.Is(err, fs.ErrNotExist):
		return outputFileMode, false, nil
	case err != nil:
		return 0, false, fmt.Errorf("stat %q: %w", target, err)
	case !info.Mode().IsRegular():
		return 0, false, fmt.Errorf("%w: expected regular file %q", ErrInvalidPath, target)
	default:
		return info.Mode().Perm(), true, nil
	}
}

// syncParentDirectory flushes the directory entry after a successful rename.
//
// It does nothing where directories cannot be synced.
//
// Takes root (*os.Root) which confines the directory lookup.
// Takes directory (string) which names the parent of the published file.
//
// Returns error which reports failures to open, sync or close the directory.
func syncParentDirectory(root *os.Root, directory string) error {
	if !directorySyncSupported {
		return nil
	}
	handle, err := root.Open(directory)
	if err != nil {
		return fmt.Errorf("open directory %q: %w", directory, err)
	}
	return errors.Join(handle.Sync(), handle.Close())
}

// openTemporaryFile creates a private file without replacing an existing name.
//
// Takes root (*os.Root) which confines file creation.
// Takes directory (string) which keeps the temporary file beside its destination.
// Takes mode (fs.FileMode) which gives the permission bits before the umask.
//
// Returns string which names the temporary file relative to root.
// Returns *os.File which the caller must close before renaming or removing the file.
// Returns error which reports creation failure or exhausted filename attempts.
func openTemporaryFile(root *os.Root, directory string, mode fs.FileMode) (string, *os.File, error) {
	for range temporaryFileAttempts {
		name := path.Join(directory, temporaryFilePrefix+rand.Text())
		file, err := root.OpenFile(name, os.O_CREATE|os.O_EXCL|os.O_WRONLY, mode)
		if err == nil {
			return name, file, nil
		}
		if !errors.Is(err, fs.ErrExist) {
			return "", nil, err
		}
	}
	return "", nil, fmt.Errorf("create temporary file after %d attempts: %w", temporaryFileAttempts, fs.ErrExist)
}

// writeSyncClose writes bounded chunks and closes the file even on cancellation.
//
// Takes file (*os.File) which receives the data and is closed on return.
// Takes content ([]byte) which holds the output bytes.
//
// Returns error which combines any write, cancellation or sync error with a close error.
func writeSyncClose(ctx context.Context, file *os.File, content []byte) (err error) {
	defer func() { err = errors.Join(err, file.Close()) }()
	for len(content) > 0 {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		size := min(len(content), writeChunkSize)
		written, err := file.Write(content[:size])
		if err != nil {
			return err
		}
		if written != size {
			return fmt.Errorf("wrote %d of %d bytes: %w", written, size, io.ErrShortWrite)
		}
		content = content[size:]
	}
	if err := context.Cause(ctx); err != nil {
		return err
	}
	return file.Sync()
}
