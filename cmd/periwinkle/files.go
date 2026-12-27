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
	"context"
	"errors"
	"fmt"
	"io/fs"
	"math"
	"os"
	"path"
	"path/filepath"
	"strings"

	"piko.sh/safedisk"

	"piko.sh/periwinkle"
)

const (
	// outputDirectoryMode sets permissions when creating an output directory.
	outputDirectoryMode = fs.FileMode(0o750)

	// generatedFileMode restricts generated files to owner access.
	generatedFileMode = fs.FileMode(0o600)
)

var (
	// errNilImportLoader reports an unbound schema loader.
	errNilImportLoader = errors.New("periwinkle: nil import loader")

	// errNotRegularFile reports a path that does not identify a regular file.
	errNotRegularFile = errors.New("path is not a regular file")
)

// safediskImportLoader reads imported schema files through safedisk confinement.
//
// Import paths are resolved against one import root, like Go module paths: the --root
// directory when it is set, and otherwise the directory of the entry schema. They are
// never resolved against the importing file.
type safediskImportLoader struct {
	// remaining tracks the shared batch byte budget when non-nil.
	remaining *int64

	// rootDirectory confines all reads when non-empty.
	rootDirectory string

	// importRoot names the directory that import paths are relative to.
	importRoot string

	// maxFileBytes caps the size of any single imported schema.
	maxFileBytes int64
}

// LoadSchema reads importPath relative to the import root under safedisk confinement.
//
// Takes importPath (string) which names the clean relative schema path.
//
// Returns []byte which contains the imported schema bytes on success.
// Returns error which reports cancellation, confinement or read failures, or wraps
// periwinkle.ErrSchemaLimit when a size limit is hit.
//
//rocq:requires ctx != nil claim=P-FS-CONFINED
//rocq:ensures self == nil ==> result.1 != nil claim=P-FS-CONFINED
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-FS-CONFINED
func (l *safediskImportLoader) LoadSchema(ctx context.Context, importPath string) ([]byte, error) {
	if l == nil {
		return nil, errNilImportLoader
	}
	return l.load(ctx, importPath, l.maxFileBytes)
}

// LoadSchemaWithLimit reads importPath relative to the import root, reading at most the
// smaller of maxBytes and the loader's own limits.
//
// Takes importPath (string) which names the clean relative schema path.
// Takes maxBytes (int) which is the parser's remaining budget, or is non-positive for
// none.
//
// Returns []byte which contains the imported schema bytes on success.
// Returns error which reports cancellation, confinement or read failures, or wraps
// periwinkle.ErrSchemaLimit when a size limit is hit.
//
//rocq:requires ctx != nil claim=P-FS-CONFINED
//rocq:ensures self == nil ==> result.1 != nil claim=P-FS-CONFINED
//rocq:ensures maxBytes > 0 ==> len(result.0) <= maxBytes claim=P-FS-CONFINED
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-FS-CONFINED
func (l *safediskImportLoader) LoadSchemaWithLimit(ctx context.Context, importPath string, maxBytes int) ([]byte, error) {
	if l == nil {
		return nil, errNilImportLoader
	}
	limit := l.maxFileBytes
	if maxBytes > 0 {
		limit = min(limit, int64(maxBytes))
	}
	return l.load(ctx, importPath, limit)
}

// load reads one import within limit and the shared batch budget.
//
// Takes importPath (string) which names the clean relative schema path.
// Takes limit (int64) which caps this file before the batch budget applies.
//
// Returns []byte which contains the imported schema bytes on success.
// Returns error which reports cancellation, confinement or read failures, or wraps
// periwinkle.ErrSchemaLimit when a size limit is hit.
//
//rocq:requires self != nil && ctx != nil claim=P-FS-CONFINED
//rocq:ensures limit > 0 ==> len(result.0) <= limit claim=P-FS-CONFINED
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-FS-CONFINED
func (l *safediskImportLoader) load(ctx context.Context, importPath string, limit int64) ([]byte, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	reason := "the per-file limit"
	if l.remaining != nil {
		if *l.remaining <= 0 {
			return nil, fmt.Errorf("%w: the total input budget was used up before import %s", periwinkle.ErrSchemaLimit, importPath)
		}
		if *l.remaining < limit {
			limit = *l.remaining
			reason = "the remaining total input budget"
		}
	}
	targetPath := filepath.Join(l.importRoot, filepath.FromSlash(importPath))
	data, err := readFileBounded(l.rootDirectory, targetPath, limit)
	if errors.Is(err, errInputTooLarge) {
		return nil, fmt.Errorf("%w: import %s is larger than %s of %d bytes: %w", periwinkle.ErrSchemaLimit, importPath, reason, limit, err)
	}
	if err != nil {
		return nil, err
	}
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if l.remaining != nil {
		*l.remaining -= int64(len(data))
	}
	return data, nil
}

// openFileSandbox opens a sandbox at the requested file's parent directory.
//
// The sandbox refuses symbolic links below the root and files with multiple hard links.
//
// Takes rootDirectory (string) which confines access or selects the implicit root when
// empty.
// Takes filePath (string) which identifies the requested file.
// Takes mode (safedisk.Mode) which specifies the access mode.
//
// Returns safedisk.Sandbox which the caller must close.
// Returns string which names the file within the sandbox.
// Returns error which reports a path or sandbox creation failure.
//
//rocq:requires mode == safedisk.ModeReadOnly || mode == safedisk.ModeReadWrite claim=P-FS-CONFINED
func openFileSandbox(
	rootDirectory string,
	filePath string,
	mode safedisk.Mode,
) (safedisk.Sandbox, string, error) {
	if rootDirectory == "" {
		var err error
		rootDirectory, filePath, err = implicitRoot(filePath)
		if err != nil {
			return nil, "", err
		}
	}
	absoluteRoot, err := absoluteDirectory(rootDirectory)
	if err != nil {
		return nil, "", err
	}
	relativePath, err := resolveRelativeToRoot(absoluteRoot, filePath)
	if err != nil {
		return nil, "", err
	}
	if relativePath == "." {
		return nil, "", fmt.Errorf("%w: %s", errNotRegularFile, filePath)
	}
	parent := filepath.Join(absoluteRoot, filepath.Dir(relativePath))
	sandbox, err := openConfinedDirectorySandbox(absoluteRoot, parent, mode, false)
	if err != nil {
		return nil, "", err
	}
	return sandbox, filepath.Base(relativePath), nil
}

// implicitRoot chooses the root for a path given without --root.
//
// A path inside the working directory uses the working directory as its root, so a
// relative path and its absolute form follow the same symbolic link rules. Any other path
// uses its parent directory.
//
// Takes targetPath (string) which identifies the requested path.
//
// Returns string which names the root directory.
// Returns string which gives the clean absolute form of targetPath.
// Returns error which reports a failure to read the working directory.
//
//rocq:ensures result.2 == nil ==> len(result.0) > 0 && len(result.1) > 0 claim=P-FS-CONFINED
//rocq:ensures (result.2 != nil) == (result.0 == "" && result.1 == "") claim=P-FS-CONFINED
func implicitRoot(targetPath string) (root, absolutePath string, err error) {
	workingDirectory, err := os.Getwd()
	if err != nil {
		return "", "", fmt.Errorf("get working directory: %w", err)
	}
	absolutePath = filepath.Clean(targetPath)
	if !filepath.IsAbs(absolutePath) {
		absolutePath = filepath.Join(workingDirectory, absolutePath)
	}
	if _, inside := relativeWithinDirectory(workingDirectory, absolutePath); inside {
		return workingDirectory, absolutePath, nil
	}
	return filepath.Dir(absolutePath), absolutePath, nil
}

// openDirectorySandbox opens a safedisk.Sandbox rooted at directory.
//
// When rootDirectory is set, directory must stay inside it. Otherwise the root is chosen
// as for a file, and when createIfMissing is set and that root is missing, its nearest
// existing ancestor serves as the root.
//
// Takes rootDirectory (string) which confines access when set.
// Takes directory (string) which identifies the directory to access.
// Takes mode (safedisk.Mode) which specifies the access mode.
// Takes createIfMissing (bool) which permits directory creation when true.
//
// Returns safedisk.Sandbox which the caller must close.
// Returns error which reports a path, creation or sandbox failure.
//
//rocq:requires !createIfMissing || mode == safedisk.ModeReadWrite claim=P-FS-CONFINED
func openDirectorySandbox(
	rootDirectory string,
	directory string,
	mode safedisk.Mode,
	createIfMissing bool,
) (safedisk.Sandbox, error) {
	if rootDirectory != "" {
		return openConfinedDirectorySandbox(rootDirectory, directory, mode, createIfMissing)
	}
	root, absoluteDirectory, err := implicitRoot(directory)
	if err != nil {
		return nil, err
	}
	if createIfMissing {
		root, err = nearestExistingDirectory(root)
		if err != nil {
			return nil, err
		}
	}
	return openConfinedDirectorySandbox(root, absoluteDirectory, mode, createIfMissing)
}

// nearestExistingDirectory finds the closest existing directory at or above directory.
//
// Takes directory (string) which gives a clean absolute path.
//
// Returns string which names the existing directory.
// Returns error which reports a failure other than a missing path.
//
//rocq:ensures result.1 == nil ==> len(result.0) > 0 claim=P-FS-CONFINED
func nearestExistingDirectory(directory string) (string, error) {
	candidate := directory
	for {
		probe, err := safedisk.NewSandboxWithOptions(
			candidate,
			safedisk.ModeReadOnly,
			safedisk.WithRequireSingleLink(), safedisk.WithNoSymlinks(),
		)
		if err == nil {
			return candidate, probe.Close()
		}
		parent := filepath.Dir(candidate)
		if !onlyFileError(err, fs.ErrNotExist) || parent == candidate {
			return "", err
		}
		candidate = parent
	}
}

// openConfinedDirectorySandbox opens directory from the original sandbox handle.
//
// Resolving child directories through the open root keeps access confined if a directory
// changes between validation and opening.
//
// Takes rootDirectory (string) which confines access when set.
// Takes directory (string) which identifies the directory to access.
// Takes mode (safedisk.Mode) which specifies the access mode.
// Takes createIfMissing (bool) which permits directory creation when true.
//
// Returns safedisk.Sandbox which the caller must close.
// Returns error which reports a path or sandbox creation failure.
//
//rocq:requires !createIfMissing || mode == safedisk.ModeReadWrite claim=P-FS-CONFINED
func openConfinedDirectorySandbox(
	rootDirectory string,
	directory string,
	mode safedisk.Mode,
	createIfMissing bool,
) (safedisk.Sandbox, error) {
	factory, absoluteRoot, err := newStrictRootFactory(rootDirectory)
	if err != nil {
		return nil, err
	}
	relativeDirectory, err := resolveRelativeToRoot(absoluteRoot, directory)
	if err != nil {
		return nil, err
	}
	root, err := createRootSandbox(factory, "directory-access", absoluteRoot, mode)
	if err != nil {
		return nil, err
	}
	if relativeDirectory == "." {
		return root, nil
	}
	if createIfMissing {
		if err := root.MkdirAll(relativeDirectory, outputDirectoryMode); err != nil {
			return nil, errors.Join(err, root.Close())
		}
	}
	metadata, statErr := root.Lstat(relativeDirectory)
	if statErr != nil {
		return nil, errors.Join(statErr, root.Close())
	}
	if err := verifyDirectoryFileInfo(metadata, directory); err != nil {
		return nil, errors.Join(err, root.Close())
	}
	child, openErr := root.OpenRoot(relativeDirectory, mode)
	closeErr := root.Close()
	if openErr != nil {
		return nil, errors.Join(openErr, closeErr)
	}
	if closeErr != nil {
		return nil, errors.Join(closeErr, child.Close())
	}
	return child, nil
}

// createRootSandbox opens an existing root directory.
//
// Checking for the root first prevents a read-write sandbox from silently creating a
// missing root.
//
// Takes factory (safedisk.Factory) which enforces the root and link restrictions.
// Takes purpose (string) which describes the sandbox in diagnostics.
// Takes absoluteRoot (string) which names the existing root directory.
// Takes mode (safedisk.Mode) which specifies the access mode.
//
// Returns safedisk.Sandbox which the caller must close.
// Returns error which reports a missing root or a sandbox creation failure.
//
//rocq:requires factory != nil claim=P-FS-CONFINED
func createRootSandbox(
	factory safedisk.Factory,
	purpose string,
	absoluteRoot string,
	mode safedisk.Mode,
) (safedisk.Sandbox, error) {
	if mode == safedisk.ModeReadWrite {
		probe, err := factory.Create(purpose, absoluteRoot, safedisk.ModeReadOnly)
		if err != nil {
			return nil, err
		}
		if err := probe.Close(); err != nil {
			return nil, err
		}
	}
	return factory.Create(purpose, absoluteRoot, mode)
}

// verifyDirectoryFileInfo rejects symlinks and non-directory entries.
//
// Takes metadata (fs.FileInfo) which describes the directory entry.
// Takes displayPath (string) which identifies the path in diagnostics.
//
// Returns error which reports a symbolic link or a non-directory.
//
//rocq:requires metadata != nil claim=P-FS-CONFINED
func verifyDirectoryFileInfo(metadata fs.FileInfo, displayPath string) error {
	if metadata.Mode()&fs.ModeSymlink != 0 {
		return fmt.Errorf(wrappedPathFormat, safedisk.ErrSymlinkNotAllowed, displayPath)
	}
	if !metadata.IsDir() {
		return fmt.Errorf(wrappedPathFormat, errNotDirectory, displayPath)
	}
	return nil
}

// newStrictRootFactory constructs a safedisk.Factory rooted at rootDirectory with
// symlinks and multi-link files disabled.
//
// Takes rootDirectory (string) which confines access when set.
//
// Returns safedisk.Factory which enforces the root and link restrictions.
// Returns string which gives the absolute root directory.
// Returns error which reports a path or sandbox creation failure.
//
//rocq:nopanic claim=P-FS-CONFINED
//rocq:ensures rootDirectory == "" ==> result.2 != nil claim=P-FS-CONFINED
//rocq:ensures result.2 == nil ==> len(result.1) > 0 claim=P-FS-CONFINED
func newStrictRootFactory(rootDirectory string) (safedisk.Factory, string, error) {
	absoluteRoot, err := absoluteDirectory(rootDirectory)
	if err != nil {
		return nil, "", err
	}
	factory, err := safedisk.NewFactory(safedisk.FactoryConfig{
		CWD:               absoluteRoot,
		AllowedPaths:      nil,
		Enabled:           true,
		RequireSingleLink: true,
		NoSymlinks:        true,
	})
	if err != nil {
		return nil, "", err
	}
	return factory, absoluteRoot, nil
}

// absoluteDirectory gives the clean absolute form of a root directory.
//
// Takes rootDirectory (string) which names the root.
//
// Returns string which gives the clean absolute path.
// Returns error which reports an empty root or a failure to resolve it.
//
//rocq:nopanic claim=P-FS-CONFINED
//rocq:ensures rootDirectory == "" ==> result.1 != nil claim=P-FS-CONFINED
//rocq:ensures result.1 == nil ==> len(result.0) > 0 claim=P-FS-CONFINED
func absoluteDirectory(rootDirectory string) (string, error) {
	if rootDirectory == "" {
		return "", fmt.Errorf("%w: empty root directory", safedisk.ErrPathNotAllowed)
	}
	absoluteRoot, err := filepath.Abs(filepath.Clean(rootDirectory))
	if err != nil {
		return "", fmt.Errorf("resolve root %q: %w", rootDirectory, err)
	}
	return absoluteRoot, nil
}

// resolveRelativeToRoot maps targetPath onto a relative path strictly inside
// absoluteRoot, rejecting any path that escapes absoluteRoot.
//
// Takes absoluteRoot (string) which specifies the absolute confinement directory.
// Takes targetPath (string) which identifies the requested path.
//
// Returns string which locates the target within the root.
// Returns error which reports an attempt to escape the root.
//
//rocq:ensures result.1 == nil ==> len(result.0) > 0 && result.0 != ".." claim=P-FS-CONFINED
//rocq:ensures result.1 != nil ==> result.0 == "" claim=P-FS-CONFINED
func resolveRelativeToRoot(absoluteRoot string, targetPath string) (string, error) {
	cleanTarget := filepath.Clean(targetPath)
	candidate := cleanTarget
	if !filepath.IsAbs(candidate) {
		candidate = filepath.Join(absoluteRoot, candidate)
	}
	relativePath, ok := relativeWithinDirectory(absoluteRoot, candidate)
	if !ok {
		return "", fmt.Errorf("%w: %s escapes root %s", safedisk.ErrPathNotAllowed, targetPath, absoluteRoot)
	}
	return relativePath, nil
}

// relativeWithinDirectory returns the relative path from directory to target when target
// lies inside or equals directory.
//
// Takes directory (string) which identifies the directory to access.
// Takes target (string) which identifies the target path.
//
// Returns string which gives the relative path when confined.
// Returns bool which reports whether the target stays within the directory.
//
//rocq:ensures result.1 ==> len(result.0) > 0 && result.0 != ".." claim=P-FS-CONFINED
//rocq:ensures !result.1 ==> result.0 == "" claim=P-FS-CONFINED
func relativeWithinDirectory(directory string, target string) (string, bool) {
	relativePath, err := filepath.Rel(directory, target)
	if err != nil {
		return "", false
	}
	if relativePath == ".." || strings.HasPrefix(relativePath, ".."+string(filepath.Separator)) {
		return "", false
	}
	return relativePath, true
}

// readFileBounded reads a regular file within a read-only sandbox and rejects oversized
// input.
//
// Takes rootDirectory (string) which confines access when set.
// Takes filePath (string) which identifies the requested file.
// Takes maxBytes (int64) which bounds the input size in bytes.
//
// Returns []byte which contains the input bytes on success.
// Returns error which reports access, size, read or close failures.
//
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-FS-CONFINED
//rocq:ensures maxBytes > 0 ==> len(result.0) <= maxBytes claim=P-FS-CONFINED
//rocq:fixture tempdir rootDirectory
func readFileBounded(rootDirectory string, filePath string, maxBytes int64) ([]byte, error) {
	sandbox, relativeName, err := openFileSandbox(rootDirectory, filePath, safedisk.ModeReadOnly)
	if err != nil {
		return nil, err
	}
	data, readErr := readFileInSandbox(sandbox, relativeName, maxBytes)
	closeErr := sandbox.Close()
	if readErr != nil {
		return nil, errors.Join(readErr, closeErr)
	}
	if closeErr != nil {
		return nil, closeErr
	}
	return data, nil
}

// readFileInSandbox reads a regular file of at most maxBytes from sandbox and reports
// refusals with the CLI's errors.
//
// Takes sandbox (safedisk.Sandbox) which controls file access.
// Takes name (string) which identifies the file.
// Takes maxBytes (int64) which bounds the input size in bytes.
//
// Returns []byte which contains the input bytes on success.
// Returns error which reports a non-regular file, excessive size or read failure.
//
//rocq:requires sandbox != nil claim=P-FS-CONFINED
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-FS-CONFINED
//rocq:ensures result.1 == nil ==> len(result.0) <= maxBytes claim=P-FS-CONFINED
//rocq:ensures maxBytes <= 0 ==> result.1 != nil claim=P-FS-CONFINED
func readFileInSandbox(sandbox safedisk.Sandbox, name string, maxBytes int64) ([]byte, error) {
	if maxBytes <= 0 || maxBytes >= math.MaxInt {
		return nil, fmt.Errorf("%w: invalid byte limit %d", errInputTooLarge, maxBytes)
	}
	data, size, err := sandbox.ReadFileLimit(name, maxBytes)
	if err == nil && int64(len(data)) > maxBytes {
		return nil, fmt.Errorf("%w (%d bytes): %s returned %d bytes", errInputTooLarge, maxBytes, name, len(data))
	}
	switch {
	case err == nil:
		return data, nil
	case errors.Is(err, safedisk.ErrNotRegularFile):
		return nil, fmt.Errorf("%w: %s: %w", errNotRegularFile, name, err)
	case onlyFileError(err, safedisk.ErrFileExceedsLimit):
		if size <= maxBytes {
			return nil, fmt.Errorf("%w (%d bytes): %s grew during the read: %w", errInputTooLarge, maxBytes, name, err)
		}
		return nil, fmt.Errorf("%w (%d bytes): %s is %d bytes: %w", errInputTooLarge, maxBytes, name, size, err)
	default:
		return nil, fmt.Errorf("read %s: %w", name, err)
	}
}

// limitWithinBudget gives the byte limit for one read from a shared total budget.
//
// Takes remaining (int64) which is the part of the total budget not yet used.
// Takes perFile (int64) which bounds a single file.
// Takes name (string) which identifies the file in diagnostics.
//
// Returns int64 which is the smaller of remaining and perFile.
// Returns error which reports that the total budget is used up.
//
//rocq:ensures remaining <= 0 ==> result.0 == 0 && result.1 != nil claim=P-FS-CONFINED
//rocq:ensures remaining > 0 ==> result.1 == nil && result.0 == min(remaining,perFile) claim=P-FS-CONFINED
func limitWithinBudget(remaining, perFile int64, name string) (int64, error) {
	if remaining <= 0 {
		return 0, fmt.Errorf("%w: the total byte budget was used up before %s", errInputTooLarge, name)
	}
	return min(remaining, perFile), nil
}

// readExistingSandboxFile reads a file when present and treats a nil sandbox as a missing
// file.
//
// Takes sandbox (safedisk.Sandbox) which controls file access.
// Takes name (string) which identifies the file.
// Takes maxBytes (int64) which bounds the input size in bytes.
//
// Returns []byte which contains the file contents on a successful read.
// Returns bool which is false only for a nil sandbox or a missing file.
// Returns error which reports access or size failures and is nil for missing files.
//
//rocq:ensures sandbox == nil ==> len(result.0) == 0 && !result.1 && result.2 == nil claim=P-FS-CONFINED
//rocq:ensures result.2 != nil ==> result.1 && len(result.0) == 0 claim=P-FS-CONFINED
//rocq:ensures !result.1 ==> len(result.0) == 0 && result.2 == nil claim=P-FS-CONFINED
func readExistingSandboxFile(
	sandbox safedisk.Sandbox,
	name string,
	maxBytes int64,
) ([]byte, bool, error) {
	if sandbox == nil {
		return nil, false, nil
	}
	data, err := readFileInSandbox(sandbox, name, maxBytes)
	if err != nil {
		if onlyFileError(err, fs.ErrNotExist) {
			return nil, false, nil
		}
		return nil, true, err
	}
	return data, true, nil
}

// rewriteFilePreservingMode atomically replaces a file and preserves its permission bits.
//
// Takes sandbox (safedisk.Sandbox) which controls file access.
// Takes name (string) which identifies the file.
// Takes content ([]byte) which supplies the replacement bytes.
//
// Returns error which reports a non-regular target or an atomic write failure.
//
//rocq:requires sandbox != nil claim=P-CLI-OUTPUT-PATH
func rewriteFilePreservingMode(
	sandbox safedisk.Sandbox,
	name string,
	content []byte,
) error {
	metadata, err := sandbox.Stat(name)
	if err != nil {
		return err
	}
	if !metadata.Mode().IsRegular() {
		return fmt.Errorf("%w: %s", errNotRegularFile, name)
	}
	return sandbox.WriteFileAtomic(name, content, metadata.Mode().Perm())
}

// writeFilesInSandbox checks all destinations before replacing files individually.
//
// Names must satisfy periwinkle.ValidOutputPath. Existing parents must be directories.
// The sandbox rejects symbolic links and hard-linked files below the root. Replacements
// keep their permission bits and new files use generatedFileMode.
//
// Takes sandbox (safedisk.Sandbox) which controls file access.
// Takes files ([]periwinkle.GeneratedFile) which lists the generated files.
//
// Returns error which reports invalid paths, cancellation or write failures.
//
//rocq:requires sandbox == nil || ctx != nil claim=P-CLI-OUTPUT-PATH
func writeFilesInSandbox(ctx context.Context,
	sandbox safedisk.Sandbox,
	files []periwinkle.GeneratedFile,
) error {
	if sandbox == nil {
		return periwinkle.ErrNilRoot
	}
	modes, err := validateGeneratedPaths(ctx, sandbox, files)
	if err != nil {
		return err
	}
	for index := range files {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		name, err := validateGeneratedRelativePath(files[index].Name)
		if err != nil {
			return err
		}
		if err := writeValidatedFileInSandbox(ctx, sandbox, name, files[index].Content, modes[index]); err != nil {
			return err
		}
	}
	return nil
}

// writeValidatedFileInSandbox creates any missing parent directories and writes a
// validated relative output path atomically inside sandbox.
//
// Takes sandbox (safedisk.Sandbox) which controls file access.
// Takes name (string) which holds the validated slash-separated path.
// Takes content ([]byte) which supplies the file bytes.
// Takes mode (fs.FileMode) which gives the permission bits to write.
//
// Returns error which reports cancellation, a directory failure or a write failure.
//
//rocq:requires ctx != nil && sandbox != nil claim=P-CLI-OUTPUT-PATH,P-FS-CONFINED
//rocq:expects state=confined-rel-path name claim=P-FS-CONFINED
//rocq:taint sink=cli-path name claim=P-FS-CONFINED
func writeValidatedFileInSandbox(
	ctx context.Context,
	sandbox safedisk.Sandbox,
	name string,
	content []byte,
	mode fs.FileMode,
) error {
	parent := path.Dir(name)
	if parent != "." {
		if err := sandbox.MkdirAll(filepath.FromSlash(parent), outputDirectoryMode); err != nil {
			return err
		}
		if err := context.Cause(ctx); err != nil {
			return err
		}
	}
	return sandbox.WriteFileAtomic(filepath.FromSlash(name), content, mode)
}

// validateGeneratedPaths checks every destination before replacing any files.
//
// Takes sandbox (safedisk.Sandbox) which enforces the output link policy.
// Takes files ([]periwinkle.GeneratedFile) which lists the generated files.
//
// Returns []fs.FileMode which gives the permission bits to write for each file.
// Returns error which reports invalid or duplicate targets or cancellation.
//
//rocq:requires ctx != nil && (sandbox != nil || len(files) == 0) claim=P-CLI-OUTPUT-PATH
func validateGeneratedPaths(ctx context.Context, sandbox safedisk.Sandbox, files []periwinkle.GeneratedFile) ([]fs.FileMode, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if err := periwinkle.ValidateOutputPaths(ctx, files); err != nil {
		return nil, err
	}
	modes := make([]fs.FileMode, len(files))
	for index := range files {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		name, err := validateGeneratedRelativePath(files[index].Name)
		if err != nil {
			return nil, err
		}
		mode, err := checkOutputTarget(sandbox, name)
		if err != nil {
			return nil, fmt.Errorf("check destination %q: %w", name, err)
		}
		modes[index] = mode
	}
	return modes, nil
}

// checkOutputTarget accepts a missing file or a regular file with one link.
//
// Every existing parent must be a directory.
//
// Takes sandbox (safedisk.Sandbox) which enforces the output link policy.
// Takes name (string) which identifies the validated slash-separated destination.
//
// Returns fs.FileMode which keeps an existing file's permission bits or gives
// generatedFileMode for a new file.
// Returns error which reports an unsafe destination or a filesystem failure.
//
//rocq:requires sandbox != nil claim=P-CLI-OUTPUT-PATH
//rocq:expects state=confined-rel-path name claim=P-FS-CONFINED
//rocq:taint sink=cli-path name claim=P-FS-CONFINED
func checkOutputTarget(sandbox safedisk.Sandbox, name string) (fs.FileMode, error) {
	if err := checkOutputParents(sandbox, name); err != nil {
		return 0, err
	}
	target := filepath.FromSlash(name)
	metadata, err := sandbox.Lstat(target)
	if onlyFileError(err, fs.ErrNotExist) {
		return generatedFileMode, nil
	}
	if err != nil {
		return 0, err
	}
	if err := verifyRegularEntryType(metadata.Mode(), target); err != nil {
		return 0, err
	}
	handle, err := sandbox.Open(target)
	if err != nil {
		return 0, err
	}
	return metadata.Mode().Perm(), handle.Close()
}

// checkOutputParents rejects an existing parent component that is not a directory.
//
// Missing parents are allowed because the writer creates them.
//
// Takes sandbox (safedisk.Sandbox) which confines the lookups.
// Takes name (string) which identifies the validated slash-separated destination.
//
// Returns error which wraps periwinkle.ErrInvalidPath for a parent that is not a
// directory, or reports a filesystem failure.
//
//rocq:requires sandbox != nil claim=P-CLI-OUTPUT-PATH
func checkOutputParents(sandbox safedisk.Sandbox, name string) error {
	for index := range len(name) {
		if name[index] != '/' {
			continue
		}
		directory := name[:index]
		metadata, err := sandbox.Lstat(filepath.FromSlash(directory))
		if onlyFileError(err, fs.ErrNotExist) {
			return nil
		}
		if err != nil {
			return fmt.Errorf("stat parent %q: %w", directory, err)
		}
		if !metadata.IsDir() {
			return fmt.Errorf("%w: expected directory %q", periwinkle.ErrInvalidPath, directory)
		}
	}
	return nil
}

// validateGeneratedRelativePath applies the library's output path rules to name.
//
// Takes name (string) which identifies the file.
//
// Returns string which contains the validated relative path.
// Returns error which wraps periwinkle.ErrInvalidPath for a path that
// periwinkle.ValidOutputPath rejects.
//
//rocq:establishes state=confined-rel-path result.0 basis=definition claim=P-FS-CONFINED
//rocq:taint sanitises=cli-path claim=P-FS-CONFINED
//rocq:nopanic claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
//rocq:ensures name == "" ==> result.1 != nil claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
//rocq:ensures name == "." ==> result.1 != nil claim=P-FS-CONFINED,P-CLI-OUTPUT-PATH
//rocq:ensures result.1 == nil ==> result.0 == name claim=P-CLI-OUTPUT-PATH
func validateGeneratedRelativePath(name string) (string, error) {
	if !periwinkle.ValidOutputPath(name) {
		return "", fmt.Errorf("%w: %q", periwinkle.ErrInvalidPath, name)
	}
	return name, nil
}

// onlyFileError reports whether every cause of err matches target.
//
// A second failure joined to a missing file or an end of directory is a real failure, so
// it gives false. An error whose methods panic also gives false.
//
// Takes err (error) which may wrap or join several causes.
// Takes target (error) which every cause must match.
//
// Returns bool which is false when err or target is nil.
//
//rocq:ensures err == nil || target == nil ==> !result claim=P-FS-CONFINED
func onlyFileError(err, target error) (matches bool) {
	defer func() {
		if recover() != nil {
			matches = false
		}
	}()
	if err == nil || target == nil {
		return false
	}
	type joinedFileError interface {
		error
		Unwrap() []error
	}
	joined, ok := errors.AsType[joinedFileError](err)
	if !ok {
		return errors.Is(err, target)
	}
	causes := joined.Unwrap()
	for _, cause := range causes {
		if !onlyFileError(cause, target) {
			return false
		}
	}
	return len(causes) != 0
}
