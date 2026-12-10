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
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/mod/modfile"

	"piko.sh/periwinkle/internal/archtest"

	"piko.sh/safedisk"
)

const (
	// modulePath is the Go module path of the root Periwinkle library.
	modulePath = archtest.ModulePath

	// sha1HashLength counts the hexadecimal digits in a SHA-1 Git object name.
	sha1HashLength = 40

	// sha256HashLength counts the hexadecimal digits in a SHA-256 Git object name.
	sha256HashLength = 64

	// gitDirectoryName names the Git metadata entry at the top of a checkout.
	gitDirectoryName = ".git"

	// gitDirectoryPrefix starts the .git file of a linked worktree or submodule.
	gitDirectoryPrefix = "gitdir:"

	// unreviewedRevision marks a tree with no readable Git revision in the inventory.
	unreviewedRevision = "unreviewed"

	// testdataDirectoryName names Go test fixture directories.
	testdataDirectoryName = "testdata"

	// internalDirectoryName names the internal package root directory.
	internalDirectoryName = "internal"

	// codegenDirectoryName names the code generator package directory.
	codegenDirectoryName = "codegen"
)

var (
	// ErrNotPeriwinkleTree reports that a directory is not a Periwinkle source tree.
	ErrNotPeriwinkleTree = errors.New("periwinkleinstrument: not a Periwinkle tree")

	// ErrRevisionUnavailable reports a failure to read the Git revision.
	ErrRevisionUnavailable = errors.New("cannot read the Git revision of the tree")
)

// treeLayout holds the resolved paths of a Periwinkle source tree.
type treeLayout struct {
	// Root locates the Periwinkle source tree, with symbolic links resolved.
	Root string

	// GoModFile locates the root module manifest.
	GoModFile string

	// WireHeaderFile locates the wire header declarations.
	WireHeaderFile string

	// WireLimitsFile locates the wire limits.
	WireLimitsFile string

	// SchemaCorpusDir locates the schema fixtures.
	SchemaCorpusDir string

	// MultiRootDir names the multi-root fixture directory or is empty when absent.
	MultiRootDir string

	// DigestDir names the digest fixture directory or is empty when absent.
	DigestDir string

	// CyclicRootDir names the cyclic-root fixture directory or is empty when absent.
	CyclicRootDir string

	// LineagesDir names the lineage fixture directory or is empty when absent.
	LineagesDir string

	// DigestLineageDir names the digest lineage directory or is empty when absent.
	DigestLineageDir string
}

// moduleScan holds the sorted Go files, assembly files and package directories of one
// module.
type moduleScan struct {
	// goFiles lists absolute Go file paths in sorted order.
	goFiles []string

	// asmFiles lists absolute Go assembly file paths in sorted order.
	asmFiles []string

	// packages lists sorted package directories relative to the module root.
	packages []string
}

// addFile checks file type and size before recording a module source path.
//
// Takes root (safedisk.Sandbox) which confines the scan to the module.
// Takes relative (string) which names the Go file relative to the module root.
// Takes bytesLeft (*int64) which tracks the remaining aggregate source budget.
//
// Returns error which reports an unreadable file or a source limit violation.
func (s *moduleScan) addFile(root safedisk.Sandbox, relative string, bytesLeft *int64) error {
	path, err := validateScannedSourceFile(root, relative, len(s.goFiles)+len(s.asmFiles), bytesLeft)
	if err != nil {
		return err
	}
	s.goFiles = append(s.goFiles, path)
	return nil
}

// addAssemblyFile checks file type and size before recording a module assembly path.
//
// Takes root (safedisk.Sandbox) which confines the scan to the module.
// Takes relative (string) which names the assembly file relative to the module root.
// Takes bytesLeft (*int64) which tracks the remaining aggregate source budget.
//
// Returns error which reports an unreadable file or a source limit violation.
func (s *moduleScan) addAssemblyFile(root safedisk.Sandbox, relative string, bytesLeft *int64) error {
	path, err := validateScannedSourceFile(root, relative, len(s.goFiles)+len(s.asmFiles), bytesLeft)
	if err != nil {
		return err
	}
	s.asmFiles = append(s.asmFiles, path)
	return nil
}

// scanDirectory records Go and assembly files and returns the child directories to
// inspect.
//
// Takes root (safedisk.Sandbox) which confines the scan to the module.
// Takes relative (string) which names the directory relative to the module root.
// Takes entries ([]os.DirEntry) which lists the children of the directory.
// Takes bytesLeft (*int64) which tracks the remaining aggregate source budget.
//
// Returns []string which lists child directories still to visit.
// Returns error which reports cancellation or a source file validation failure.
func (s *moduleScan) scanDirectory(ctx context.Context, root safedisk.Sandbox, relative string, entries []os.DirEntry, bytesLeft *int64) ([]string, error) {
	var pending []string
	before := len(s.goFiles)
	for _, entry := range entries {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		switch {
		case entry.IsDir() && !shouldSkipDirectory(entry.Name()):
			pending = append(pending, filepath.Join(relative, entry.Name()))
		case filepath.Ext(entry.Name()) == ".go":
			if err := s.addFile(root, filepath.Join(relative, entry.Name()), bytesLeft); err != nil {
				return nil, err
			}
		case filepath.Ext(entry.Name()) == ".s":
			if err := s.addAssemblyFile(root, filepath.Join(relative, entry.Name()), bytesLeft); err != nil {
				return nil, err
			}
		}
	}
	if len(s.goFiles) > before {
		s.packages = append(s.packages, filepath.ToSlash(relative))
	}
	return pending, nil
}

// gitLocation names the directories that hold the state of one Git checkout.
type gitLocation struct {
	// directory holds HEAD and the references of this checkout only.
	directory string

	// common holds the branches and packed references shared by all worktrees.
	common string
}

// head resolves HEAD to a commit hash.
//
// Returns string which gives the commit hash.
// Returns error which reports an unreadable HEAD or an unknown reference.
func (l gitLocation) head() (string, error) {
	headBytes, err := readGitFile(l.directory, "HEAD")
	if err != nil {
		return "", err
	}
	headText := strings.TrimSpace(string(headBytes))
	if isCommitHash(headText) {
		return headText, nil
	}
	referencePath, ok := strings.CutPrefix(headText, "ref:")
	if !ok {
		return "", fmt.Errorf("%w: HEAD in %s is not a commit or reference", errInvalidPath, l.directory)
	}
	referenceName := strings.TrimSpace(referencePath)
	if !filepath.IsLocal(referenceName) || !strings.HasPrefix(referenceName, "refs/") {
		return "", fmt.Errorf("%w: HEAD in %s names reference %q", errInvalidPath, l.directory, referenceName)
	}
	for _, directory := range []string{l.directory, l.common} {
		referenceBytes, err := readGitFile(directory, referenceName)
		if errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil {
			return "", err
		}
		if candidate := strings.TrimSpace(string(referenceBytes)); isCommitHash(candidate) {
			return candidate, nil
		}
		return "", fmt.Errorf("%w: reference %s in %s is not a commit", errInvalidPath, referenceName, directory)
	}
	return lookupPackedReference(l.common, referenceName)
}

// locate checks that root points to a Periwinkle source tree and returns its layout.
//
// Symbolic links at or above root are resolved first. Links below it are refused.
//
// Takes root (string) which names the checkout or selects the current directory when
// empty.
//
// Returns *treeLayout which locates the validated source tree.
// Returns error which wraps ErrNotPeriwinkleTree for an incomplete or unrecognised tree
// and ErrRefusedLink for a symbolic link inside it.
func locate(root string) (layout *treeLayout, err error) {
	if root == "" {
		root = "."
	}
	rootDirectory, err := OpenDirectory(root, safedisk.ModeReadOnly)
	if err != nil {
		return nil, fmt.Errorf("%w: open root %s: %w", ErrNotPeriwinkleTree, root, err)
	}
	defer func() { err = errors.Join(err, rootDirectory.Close()) }()
	absoluteRoot := rootDirectory.Root()

	moduleBytes, err := ReadRegular(rootDirectory, "go.mod", maxSourceBytes)
	if errors.Is(err, ErrRefusedLink) {
		return nil, err
	}
	if err != nil {
		return nil, fmt.Errorf("%w: read go.mod: %w", ErrNotPeriwinkleTree, err)
	}
	if modfile.ModulePath(moduleBytes) != modulePath {
		return nil, fmt.Errorf("%w: go.mod does not declare module %s", ErrNotPeriwinkleTree, modulePath)
	}
	wireHeader, wireLimits := filepath.Join("wire", "header.go"), filepath.Join("wire", "limits.go")
	for _, required := range []string{wireHeader, wireLimits} {
		if err := requireEntry(rootDirectory, required, false); err != nil {
			return nil, err
		}
	}
	corpus := filepath.Join(internalDirectoryName, "parser", testdataDirectoryName, "schemas")
	if err := requireEntry(rootDirectory, corpus, true); err != nil {
		return nil, err
	}
	multiRootDirectory := optionalDirectoryPath(rootDirectory, absoluteRoot, filepath.Join(internalDirectoryName, codegenDirectoryName, testdataDirectoryName, "multiroot"))
	digestDirectory := optionalDirectoryPath(rootDirectory, absoluteRoot, filepath.Join(internalDirectoryName, codegenDirectoryName, testdataDirectoryName, "digest"))
	cyclicRootDirectory := optionalDirectoryPath(rootDirectory, absoluteRoot, filepath.Join(internalDirectoryName, codegenDirectoryName, testdataDirectoryName, "cyclicroot"))
	lineagesDirectory := optionalDirectoryPath(rootDirectory, absoluteRoot, filepath.Join(internalDirectoryName, codegenDirectoryName, testdataDirectoryName, "lineages"))
	digestLineageDirectory := optionalDirectoryPath(rootDirectory, absoluteRoot, filepath.Join(internalDirectoryName, codegenDirectoryName, testdataDirectoryName, "digest", "lineage"))
	return &treeLayout{
		Root:             absoluteRoot,
		GoModFile:        filepath.Join(absoluteRoot, "go.mod"),
		WireHeaderFile:   filepath.Join(absoluteRoot, wireHeader),
		WireLimitsFile:   filepath.Join(absoluteRoot, wireLimits),
		SchemaCorpusDir:  filepath.Join(absoluteRoot, corpus),
		MultiRootDir:     multiRootDirectory,
		DigestDir:        digestDirectory,
		CyclicRootDir:    cyclicRootDirectory,
		LineagesDir:      lineagesDirectory,
		DigestLineageDir: digestLineageDirectory,
	}, nil
}

// optionalDirectoryPath returns the absolute path when relative names a directory below
// root, or empty when absent.
//
// Takes root (safedisk.Sandbox) which confines the check.
// Takes absoluteRoot (string) which locates the sandbox root.
// Takes relative (string) which names the optional directory relative to root.
//
// Returns string which gives the absolute directory path or is empty when absent.
func optionalDirectoryPath(root safedisk.Sandbox, absoluteRoot, relative string) string {
	if !isDirectory(root, relative) {
		return ""
	}
	return filepath.Join(absoluteRoot, relative)
}

// validateScannedSourceFile verifies file type, link confinement and byte budgets.
//
// Takes root (safedisk.Sandbox) which confines the scan to the module.
// Takes relative (string) which names the source file relative to the module root.
// Takes currentCount (int) which counts source files already recorded.
// Takes bytesLeft (*int64) which tracks the remaining aggregate source budget.
//
// Returns string which gives the absolute path of the validated file.
// Returns error which reports an unreadable file or a resource budget violation.
func validateScannedSourceFile(root safedisk.Sandbox, relative string, currentCount int, bytesLeft *int64) (string, error) {
	metadata, err := root.Lstat(relative)
	if err != nil {
		return "", refusedLink(fmt.Errorf("stat %s: %w", relative, err), root.Root(), relative)
	}
	fullPath := filepath.Join(root.Root(), relative)
	if !metadata.Mode().IsRegular() {
		return "", fmt.Errorf("%w: expected source file %s", errInvalidPath, fullPath)
	}
	*bytesLeft -= metadata.Size()
	if metadata.Size() > maxSourceBytes || *bytesLeft < 0 || currentCount >= maxSourceFiles {
		return "", fmt.Errorf("%w: source at %q", errBudget, fullPath)
	}
	return fullPath, nil
}

// requireEntry checks that a file or directory the tree needs exists below root.
//
// Takes root (safedisk.Sandbox) which confines the check to the tree.
// Takes relative (string) which names the entry relative to the tree.
// Takes directory (bool) which selects a directory rather than a regular file.
//
// Returns error which wraps ErrRefusedLink for a symbolic link and ErrNotPeriwinkleTree
// for a missing entry or one of the wrong type.
func requireEntry(root safedisk.Sandbox, relative string, directory bool) error {
	metadata, err := root.Lstat(relative)
	switch {
	case errors.Is(err, safedisk.ErrSymlinkNotAllowed):
		return refusedLink(err, root.Root(), relative)
	case err == nil && metadata.Mode()&fs.ModeSymlink != 0:
		return fmt.Errorf("%w: refused %s below %s", ErrRefusedLink, relative, root.Root())
	case err != nil:
		return fmt.Errorf("%w: missing %s: %w", ErrNotPeriwinkleTree, filepath.ToSlash(relative), err)
	case directory && metadata.IsDir(), !directory && metadata.Mode().IsRegular():
		return nil
	default:
		return fmt.Errorf("%w: %s has the wrong file type", ErrNotPeriwinkleTree, filepath.ToSlash(relative))
	}
}

// walkModuleGoFiles lists the root module without following links or nested modules.
//
// Takes root (string) which identifies the Periwinkle source tree.
//
// Returns moduleScan which lists sorted Go source files, assembly files and package
// directories.
// Returns error which reports cancellation, a failed directory scan or a resource limit.
func walkModuleGoFiles(ctx context.Context, root string) (scan moduleScan, err error) {
	if err := context.Cause(ctx); err != nil {
		return moduleScan{}, err
	}
	rootDirectory, err := OpenDirectory(root, safedisk.ModeReadOnly)
	if err != nil {
		return moduleScan{}, err
	}
	defer func() { err = errors.Join(err, rootDirectory.Close()) }()
	return walkModuleGoFilesWithSandbox(ctx, rootDirectory)
}

// walkModuleGoFilesWithSandbox lists one module using an open read-only sandbox.
//
// Takes rootDirectory (safedisk.Sandbox) which confines the scan to the module root.
//
// Returns moduleScan which lists sorted Go source files, assembly files and package
// directories.
// Returns error which reports cancellation, a failed directory scan or a resource limit.
func walkModuleGoFilesWithSandbox(ctx context.Context, rootDirectory safedisk.Sandbox) (moduleScan, error) {
	var scan moduleScan
	pending := []string{"."}
	remaining, bytesLeft := maxDirectoryEntries, int64(maxTotalBytes)
	for len(pending) > 0 {
		relative := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if strings.Count(relative, string(filepath.Separator)) >= maxTreeDepth {
			return moduleScan{}, fmt.Errorf("%w: tree depth at %q", errBudget, filepath.Join(rootDirectory.Root(), relative))
		}
		entries, err := listDirectory(ctx, rootDirectory, relative, remaining)
		if err != nil {
			return moduleScan{}, err
		}
		remaining -= len(entries)
		if relative != "." && slices.ContainsFunc(entries, func(entry os.DirEntry) bool { return entry.Name() == "go.mod" }) {
			continue
		}
		children, err := scan.scanDirectory(ctx, rootDirectory, relative, entries, &bytesLeft)
		if err != nil {
			return moduleScan{}, err
		}
		pending = append(pending, children...)
	}
	slices.Sort(scan.goFiles)
	slices.Sort(scan.asmFiles)
	slices.Sort(scan.packages)
	return scan, nil
}

// gitRevision reads the HEAD commit of a Git checkout or linked worktree.
//
// Takes root (string) which locates the Git checkout.
//
// Returns string which gives the commit hash.
// Returns error which wraps ErrRevisionUnavailable when the tree has no readable Git
// revision.
func gitRevision(root string) (string, error) {
	location, err := locateGit(root)
	if err != nil {
		return "", fmt.Errorf("%w: %w", ErrRevisionUnavailable, err)
	}
	revision, err := location.head()
	if err != nil {
		return "", fmt.Errorf("%w: %w", ErrRevisionUnavailable, err)
	}
	return revision, nil
}

// locateGit finds the Git directories of the checkout at root.
//
// Takes root (string) which locates the Git checkout.
//
// Returns gitLocation which names the checkout and common Git directories.
// Returns error which reports a missing, linked or malformed .git entry.
func locateGit(root string) (location gitLocation, err error) {
	rootDirectory, err := OpenDirectory(root, safedisk.ModeReadOnly)
	if err != nil {
		return gitLocation{}, err
	}
	defer func() { err = errors.Join(err, rootDirectory.Close()) }()
	metadata, err := rootDirectory.Lstat(gitDirectoryName)
	if err != nil {
		return gitLocation{}, fmt.Errorf("stat %s: %w", filepath.Join(rootDirectory.Root(), gitDirectoryName), err)
	}
	gitDirectory := filepath.Join(rootDirectory.Root(), gitDirectoryName)
	switch {
	case metadata.IsDir():
	case metadata.Mode().IsRegular():
		content, readErr := ReadRegular(rootDirectory, gitDirectoryName, maxMetadataBytes)
		if readErr != nil {
			return gitLocation{}, readErr
		}
		target, ok := strings.CutPrefix(strings.TrimSpace(string(content)), gitDirectoryPrefix)
		target = strings.TrimSpace(target)
		if !ok || target == "" {
			return gitLocation{}, fmt.Errorf("%w: %s does not name a Git directory", errInvalidPath, gitDirectory)
		}
		gitDirectory = resolveFrom(rootDirectory.Root(), target)
	default:
		return gitLocation{}, fmt.Errorf("%w: refused %s", ErrRefusedLink, gitDirectory)
	}
	common, err := commonGitDirectory(gitDirectory)
	if err != nil {
		return gitLocation{}, err
	}
	return gitLocation{directory: gitDirectory, common: common}, nil
}

// commonGitDirectory reads the commondir file of a linked worktree.
//
// Takes gitDirectory (string) which names the Git directory of the checkout.
//
// Returns string which names the shared Git directory, which is gitDirectory itself for a
// main checkout.
// Returns error which reports an unreadable commondir file.
func commonGitDirectory(gitDirectory string) (string, error) {
	content, err := readGitFile(gitDirectory, "commondir")
	if errors.Is(err, fs.ErrNotExist) {
		return gitDirectory, nil
	}
	if err != nil {
		return "", err
	}
	target := strings.TrimSpace(string(content))
	if target == "" {
		return "", fmt.Errorf("%w: empty commondir in %s", errInvalidPath, gitDirectory)
	}
	return resolveFrom(gitDirectory, target), nil
}

// readGitFile reads one small file from a Git directory.
//
// Takes directory (string) which names the Git directory.
// Takes name (string) which names the file relative to directory.
//
// Returns []byte which contains the file.
// Returns error which reports a missing, linked, special or oversized file.
func readGitFile(directory, name string) (data []byte, err error) {
	root, err := OpenDirectory(directory, safedisk.ModeReadOnly)
	if err != nil {
		return nil, err
	}
	defer func() { err = errors.Join(err, root.Close()) }()
	limit := int64(maxMetadataBytes)
	if name == "packed-refs" {
		limit = maxSourceBytes
	}
	return ReadRegular(root, filepath.FromSlash(name), limit)
}

// resolveFrom joins a relative target to base and cleans an absolute one.
//
// Takes base (string) which names the directory a relative target starts from.
// Takes target (string) which is absolute or relative to base.
//
// Returns string which gives the clean absolute path.
func resolveFrom(base, target string) string {
	if filepath.IsAbs(target) {
		return filepath.Clean(target)
	}
	return filepath.Join(base, target)
}

// lookupPackedReference searches packed-refs in the common Git directory.
//
// Takes common (string) which names the shared Git directory.
// Takes referenceName (string) which names the Git reference to resolve.
//
// Returns string which gives the matching commit hash.
// Returns error which reports an unreadable file or a reference that is not listed.
func lookupPackedReference(common, referenceName string) (string, error) {
	packedBytes, err := readGitFile(common, "packed-refs")
	if err != nil {
		return "", fmt.Errorf("reference %s: %w", referenceName, err)
	}
	for line := range strings.SplitSeq(string(packedBytes), "\n") {
		fields := strings.Fields(line)
		if len(fields) == 2 && fields[1] == referenceName && isCommitHash(fields[0]) {
			return fields[0], nil
		}
	}
	return "", fmt.Errorf("%w: reference %s is not in %s", fs.ErrNotExist, referenceName, filepath.Join(common, "packed-refs"))
}

// shouldSkipDirectory identifies directories excluded from module scans.
//
// Takes name (string) which names a child directory.
//
// Returns bool which reports whether the scan should skip this directory.
func shouldSkipDirectory(name string) bool {
	if strings.HasPrefix(name, ".") {
		return true
	}
	switch name {
	case "vendor", testdataDirectoryName, "bin", "hack", "node_modules":
		return true
	default:
		return false
	}
}

// isRegularFile reports whether relative names a regular file below root.
//
// Takes root (safedisk.Sandbox) which confines the check.
// Takes relative (string) which names the file relative to root.
//
// Returns bool which reports whether the path names a regular file reached without a
// symbolic link.
func isRegularFile(root safedisk.Sandbox, relative string) bool {
	metadata, err := root.Lstat(relative)
	return err == nil && metadata.Mode().IsRegular()
}

// isDirectory reports whether relative names a directory below root.
//
// Takes root (safedisk.Sandbox) which confines the check.
// Takes relative (string) which names the directory relative to root.
//
// Returns bool which reports whether the path names a directory reached without a
// symbolic link.
func isDirectory(root safedisk.Sandbox, relative string) bool {
	metadata, err := root.Lstat(relative)
	return err == nil && metadata.IsDir()
}

// treeHasRegularFile reports whether relative names a regular file below the tree root.
//
// Takes root (string) which names the tree root.
// Takes relative (string) which names the file relative to root.
//
// Returns bool which reports whether the file exists and is reached without a link.
// Returns error which reports a failure to open the tree root.
func treeHasRegularFile(root, relative string) (bool, error) {
	directory, err := OpenDirectory(root, safedisk.ModeReadOnly)
	if err != nil {
		return false, err
	}
	present := isRegularFile(directory, relative)
	return present, directory.Close()
}

// isCommitHash reports whether text is a SHA-1 or SHA-256 Git commit name.
//
// Takes text (string) which supplies the text to inspect.
//
// Returns bool which reports whether the text contains exactly 40 or 64 lower-case
// hexadecimal digits.
func isCommitHash(text string) bool {
	if len(text) != sha1HashLength && len(text) != sha256HashLength {
		return false
	}
	for index := range len(text) {
		character := text[index]
		isDigit := character >= '0' && character <= '9'
		isLowerHex := character >= 'a' && character <= 'f'
		if !isDigit && !isLowerHex {
			return false
		}
	}
	return true
}
