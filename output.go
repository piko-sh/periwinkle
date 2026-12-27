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
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"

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
//rocq:ensures rocq.has_prefix(name,"/") || rocq.contains(name,"//") ==> !result claim=P-FS-CONFINED
func ValidOutputPath(name string) bool {
	return codegen.ValidOutputPath(name)
}

// ValidateOutputPaths checks the names of a batch without accessing the filesystem.
//
// Every name must satisfy [ValidOutputPath]. Names that differ only in letter case count
// as duplicates, and a name cannot also be a parent directory of another name.
//
// Takes files ([]GeneratedFile) which supplies the names. Their contents are not read.
//
// Returns error which reports cancellation or wraps ErrInvalidPath for an unsafe name, a
// duplicate name or a name that is also a parent directory.
//
//rocq:requires len(files) == 0 || ctx != nil claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
//rocq:ensures len(files) == 0 ==> result == nil claim=P-FS-CONFINED
func ValidateOutputPaths(ctx context.Context, files []GeneratedFile) error {
	seen := make(map[string]string, min(len(files), initialTargetCapacity))
	nested := false
	for index := range files {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		name := files[index].Name
		if err := validateRelativeFilePath(name); err != nil {
			return err
		}
		if len(files) == 1 {
			continue
		}
		key := caseFoldedName(name)
		if previous, duplicate := seen[key]; duplicate {
			return fmt.Errorf("%w: duplicate target %q (also given as %q)", ErrInvalidPath, name, previous)
		}
		seen[key] = name
		nested = nested || strings.IndexByte(key, '/') >= 0
	}
	if nested {
		if parent := outputAncestor(seen); parent != "" {
			return fmt.Errorf("%w: target %q is also a parent directory", ErrInvalidPath, parent)
		}
	}
	return nil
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
//
//rocq:ensures root == nil ==> result != nil claim=P-FS-CONFINED
//rocq:ensures root != nil && len(files) == 0 ==> result == nil claim=P-FS-CONFINED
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
// they name the same file on case-insensitive filesystems. A file cannot also be a
// parent directory of another target in the same batch.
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
//rocq:requires root == nil || ctx != nil claim=P-FS-CONFINED
func WriteFilesContext(ctx context.Context, root *os.Root, files []GeneratedFile) error {
	if root == nil {
		return ErrNilRoot
	}
	if err := context.Cause(ctx); err != nil {
		return err
	}
	if err := ValidateOutputPaths(ctx, files); err != nil {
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

// outputAncestor finds an output that is also required as a directory.
//
// It sorts the keys and searches them once per key. Looking up every parent of every key
// would hash the same bytes many times for deep paths.
//
// Takes names (map[string]string) which maps folded keys to validated names.
//
// Returns string which names a conflicting file or is empty for no conflict.
//
//rocq:requires len(names) > 1 claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
func outputAncestor(names map[string]string) string {
	var local [8]string
	keys := local[:0]
	if len(names) > len(local) {
		keys = make([]string, 0, len(names))
	}
	for key := range names {
		keys = append(keys, key)
	}
	slices.Sort(keys)
	for _, key := range keys {
		if _, exists := slices.BinarySearchFunc(keys, key, compareOutputDescendant); exists {
			return names[key]
		}
	}
	return ""
}

// compareOutputDescendant compares a key with the keys that lie inside parent.
//
// Those keys start with parent and a slash, so they are next to each other in sorted
// order. The parent itself sorts before them.
//
// Takes key (string) which holds a folded destination.
// Takes parent (string) which holds a possible ancestor.
//
// Returns int which is negative before the range, positive after it and zero
// inside it.
//
//rocq:allocates 0 claim=P-FS-CONFINED
//rocq:ensures key == parent ==> result < 0 claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
//rocq:ensures result == 0 ==> len(key) > len(parent) && key[len(parent)] == '/' claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
func compareOutputDescendant(key, parent string) int {
	if key == parent {
		return -1
	}
	if len(key) > len(parent) && strings.HasPrefix(key, parent) {
		return int(key[len(parent)]) - int('/')
	}
	return strings.Compare(key, parent)
}

// caseFoldedName gives the key that finds duplicate output names.
//
// Takes name (string) which holds a valid UTF-8 output path.
//
// Returns string which is equal for names that differ only in letter case, as decided by
// foldOutputRune.
//
//rocq:ensures (len(name) == 0) == (len(result) == 0) claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
func caseFoldedName(name string) string {
	upper := false
	for index := range len(name) {
		character := name[index]
		if character >= utf8.RuneSelf {
			return strings.Map(foldOutputRune, name)
		}
		upper = upper || ('A' <= character && character <= 'Z')
	}
	if upper {
		return strings.ToLower(name)
	}
	return name
}

// foldOutputRune gives one rune for all runes that differ only in letter case.
//
// It takes the smallest rune among the Unicode simple case variants, then converts it to
// upper case and back to lower case. The conversion also joins letters that simple
// folding keeps apart, such as i with the dotted capital and dotless small forms.
//
// Takes character (rune) which belongs to a validated output path.
//
// Returns rune which stands for every case variant of character.
//
//rocq:allocates 0 claim=P-FS-CONFINED
//rocq:ensures 'A' <= character && character <= 'Z' ==> result == character + ('a' - 'A') claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
//rocq:ensures 'a' <= character && character <= 'z' ==> result == character claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
func foldOutputRune(character rune) rune {
	for {
		next := unicode.SimpleFold(character)
		if next <= character {
			return unicode.ToLower(unicode.ToUpper(next))
		}
		character = next
	}
}

// validateOutputTarget rejects links and non-regular destinations before publication.
//
// Takes root (*os.Root) which confines the target lookup.
// Takes target (string) which names a validated relative path.
//
// Returns error which reports an unsafe or missing parent or an invalid target.
//
//rocq:requires root != nil && ctx != nil claim=P-FS-CONFINED
func validateOutputTarget(ctx context.Context, root *os.Root, target string) error {
	for index := range len(target) {
		if target[index] != '/' {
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
//rocq:requires root != nil && ctx != nil claim=P-FS-ATOMIC
//rocq:borrows content claim=P-FS-ATOMIC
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
//
//rocq:requires root != nil claim=P-FS-ATOMIC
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
		if err := validateOutputLinks(root, target, info); err != nil {
			return 0, false, err
		}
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
//
//rocq:requires !directorySyncSupported || root != nil claim=P-FS-ATOMIC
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
//
//rocq:requires root != nil claim=P-FS-ATOMIC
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
//
//rocq:requires file != nil && ctx != nil claim=P-FS-ATOMIC
//rocq:borrows content claim=P-FS-ATOMIC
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
