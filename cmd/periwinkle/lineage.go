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
	"cmp"
	"context"
	"errors"
	"flag"
	"fmt"
	"go/token"
	"io"
	"io/fs"
	"math"
	"path/filepath"
	"slices"
	"strings"

	"piko.sh/safedisk"

	"piko.sh/periwinkle"
)

const (
	// lineageReadBatch bounds one directory read even for the largest entry limit.
	lineageReadBatch = 256

	// defaultMaxLineageDirectoryEntries limits directory entries scanned by default.
	defaultMaxLineageDirectoryEntries = 1024

	// minimumRevisionStemLength counts the shortest revision stem in bytes.
	minimumRevisionStemLength = 2

	// schemaFileSuffix identifies schema files in a lineage directory.
	schemaFileSuffix = ".pwk"

	// schemaFileSuffixLength stores the byte length of the schema file suffix.
	schemaFileSuffixLength = len(schemaFileSuffix)

	// minimumRevisionNameLength counts the shortest revision filename in bytes.
	minimumRevisionNameLength = minimumRevisionStemLength + schemaFileSuffixLength

	// decimalBase sets the radix for revision numbers.
	decimalBase = 10

	// wrappedPathFormat formats a wrapped error with its associated path.
	wrappedPathFormat = "%w: %s"
)

var (
	// errNotDirectory reports a path that does not identify a directory.
	errNotDirectory = errors.New("path is not a directory")

	// errEmptyLineageDirectory reports a directory with no schema revisions.
	errEmptyLineageDirectory = errors.New("lineage directory contains no .pwk files")

	// errInvalidRevisionFilename identifies malformed revision filenames.
	errInvalidRevisionFilename = errors.New("invalid lineage revision filename")

	// errTooManyDirectoryEntries reports an exceeded directory scan limit.
	errTooManyDirectoryEntries = errors.New("directory entry count exceeds limit")

	// errLineageParse identifies a revision that failed to parse.
	errLineageParse = errors.New("parse lineage schema")
)

// lineageOptions holds bounded loading parameters for a lineage directory.
type lineageOptions struct {
	// packageName overrides the Go package name when set, so revisions may declare different
	// package names.
	packageName string

	// schemaInputFlags sets the input directory and byte limits.
	schemaInputFlags

	// maxRevisions limits the number of schema revisions.
	maxRevisions int

	// maxDirectoryEntries caps the entries scanned in a lineage directory.
	maxDirectoryEntries int
}

// validate checks the package override and the schema and directory limits for a lineage.
//
// Takes flagSet (*flag.FlagSet) which holds the parsed command flags.
//
// Returns bool which reports whether the settings are usable.
//
//rocq:requires self != nil && flagSet != nil claim=P-LINEAGE-CAPS
//rocq:ensures self.maxRevisions <= 0 || self.maxDirectoryEntries <= 0 ==> !result claim=P-LINEAGE-CAPS
//rocq:ensures self.packageName == "_" ==> !result claim=P-LINEAGE-CAPS
func (o *lineageOptions) validate(flagSet *flag.FlagSet) bool {
	if o.packageName != "" && (!token.IsIdentifier(o.packageName) || o.packageName == "_") {
		fmt.Fprintf(flagSet.Output(), "periwinkle %s: invalid package name %q for --pkg\n", flagSet.Name(), o.packageName)
		return false
	}
	if !o.validateFileLimit(flagSet) {
		return false
	}
	if o.maxRevisions <= 0 {
		fmt.Fprintf(flagSet.Output(), "periwinkle %s: --max-revisions must be positive\n", flagSet.Name())
		return false
	}
	if o.maxDirectoryEntries <= 0 {
		fmt.Fprintf(flagSet.Output(), "periwinkle %s: --max-dir-entries must be positive\n", flagSet.Name())
		return false
	}
	return o.validateTotalLimit(flagSet)
}

// discoveredRevision pairs a validated revision filename with its version number.
type discoveredRevision struct {
	// name names the revision file.
	name string

	// version identifies the revision by its positive version number.
	version uint32
}

// registerLineageFlags binds shared lineage CLI flags onto flagSet.
//
// Takes flagSet (*flag.FlagSet) which holds the command flags.
// Takes lineage (*bool) which receives the flag selecting lineage mode.
// Takes options (*lineageOptions) which receives the configured input limits.
//
//rocq:requires flagSet != nil && lineage != nil && options != nil claim=P-LINEAGE-CAPS
func registerLineageFlags(
	flagSet *flag.FlagSet,
	lineage *bool,
	options *lineageOptions,
) {
	options.registerInputs(flagSet)
	flagSet.BoolVar(lineage, "lineage", false, "treat each input directory as a schema lineage")
	flagSet.IntVar(&options.maxRevisions, "max-revisions", periwinkle.DefaultMaxLineageRevisions, "maximum revisions per lineage")
	flagSet.IntVar(&options.maxDirectoryEntries, "max-dir-entries", defaultMaxLineageDirectoryEntries, "maximum entries scanned per lineage directory")
	flagSet.StringVar(&options.packageName, "pkg", "", "override the Go package name; lineage revisions may then declare different names")
}

// statPathConfined checks whether a path names a directory without following symbolic
// links below the sandbox root.
//
// Takes rootDirectory (string) which confines access when set.
// Takes targetPath (string) which identifies the requested path.
//
// Returns bool which reports whether the path identifies a directory.
// Returns error which reports a path inspection failure.
//
//rocq:fixture tempdir rootDirectory
//rocq:ensures targetPath == "" ==> !result.0 && result.1 == nil claim=P-LINEAGE-CONFINEMENT
//rocq:ensures result.1 != nil ==> !result.0 claim=P-LINEAGE-CONFINEMENT
func statPathConfined(rootDirectory, targetPath string) (bool, error) {
	if targetPath == "" {
		return false, nil
	}
	if rootDirectory != "" {
		return statPathInRoot(rootDirectory, targetPath)
	}
	return statPathDirect(targetPath)
}

// statPathInRoot inspects targetPath relative to a strict root factory.
//
// Takes rootDirectory (string) which confines access when set.
// Takes targetPath (string) which identifies the requested path.
//
// Returns bool which reports whether the path identifies a directory.
// Returns error which reports a path inspection failure.
//
//rocq:fixture tempdir rootDirectory
//rocq:ensures result.1 != nil ==> !result.0 claim=P-LINEAGE-CONFINEMENT
func statPathInRoot(rootDirectory, targetPath string) (bool, error) {
	factory, absoluteRoot, err := newStrictRootFactory(rootDirectory)
	if err != nil {
		return false, err
	}
	relativePath, err := resolveRelativeToRoot(absoluteRoot, targetPath)
	if err != nil {
		return false, err
	}
	sandbox, err := factory.Create("stat-target", absoluteRoot, safedisk.ModeReadOnly)
	if err != nil {
		return false, err
	}
	metadata, statErr := sandbox.Lstat(relativePath)
	closeErr := sandbox.Close()
	if statErr != nil {
		if onlyFileError(statErr, fs.ErrNotExist) {
			return false, closeErr
		}
		return false, errors.Join(statErr, closeErr)
	}
	if closeErr != nil {
		return false, closeErr
	}
	return metadata.IsDir(), nil
}

// statPathDirect inspects targetPath inside its implicit root.
//
// Takes targetPath (string) which identifies the requested path.
//
// Returns bool which reports whether the path identifies a directory.
// Returns error which reports a path inspection failure.
//
//rocq:fixture tempdir targetPath
//rocq:ensures result.0 ==> result.1 == nil claim=P-LINEAGE-CONFINEMENT
func statPathDirect(targetPath string) (bool, error) {
	root, absolutePath, err := implicitRoot(targetPath)
	if err != nil {
		return false, err
	}
	isDirectory, err := statPathInRoot(root, absolutePath)
	if onlyFileError(err, fs.ErrNotExist) {
		return false, nil
	}
	return isDirectory, err
}

// countDirectoryPaths counts how many paths stat as directories inside safedisk.
//
// Takes rootDirectory (string) which confines access when set.
// Takes paths ([]string) which lists the input paths.
//
// Returns int which counts paths identifying directories.
// Returns error which reports a path inspection failure.
//
//rocq:fixture tempdir rootDirectory
//rocq:requires ctx != nil claim=P-LINEAGE-CONFINEMENT
//rocq:ensures 0 <= result.0 && result.0 <= len(paths) claim=P-LINEAGE-CONFINEMENT
//rocq:ensures result.1 != nil ==> result.0 == 0 claim=P-LINEAGE-CONFINEMENT
func countDirectoryPaths(ctx context.Context, rootDirectory string, paths []string) (int, error) {
	directoryCount := 0
	for _, targetPath := range paths {
		if err := context.Cause(ctx); err != nil {
			return 0, err
		}
		isDirectory, err := statPathConfined(rootDirectory, targetPath)
		if err != nil {
			return 0, err
		}
		if isDirectory {
			directoryCount++
		}
	}
	return directoryCount, nil
}

// openLineageSandbox opens a read-only directory and rejects symbolic links and files
// with multiple hard links.
//
// Takes rootDirectory (string) which confines access when set.
// Takes directory (string) which identifies the directory to access.
//
// Returns safedisk.Sandbox which the caller must close.
// Returns error which reports a path or sandbox creation failure.
//
//rocq:generator string generateUnavailableDirectory
//rocq:ensures directory == "" ==> result.1 != nil claim=P-LINEAGE-CONFINEMENT
func openLineageSandbox(rootDirectory, directory string) (safedisk.Sandbox, error) {
	if directory == "" {
		return nil, fmt.Errorf("%w: empty directory path", errNotDirectory)
	}
	if rootDirectory == "" {
		var err error
		rootDirectory, directory, err = implicitRoot(directory)
		if err != nil {
			return nil, err
		}
	}
	return openConfinedDirectorySandbox(rootDirectory, directory, safedisk.ModeReadOnly, false)
}

// readDirectoryBounded rejects directories with more than maxEntries entries.
//
// Unlike safedisk.ReadDirLimit, it returns a close failure instead of only logging it. It
// also reports a cancellation that arrives while the directory closes.
//
// Takes sandbox (safedisk.Sandbox) which controls file access.
// Takes maxEntries (int) which caps the number of directory entries.
//
// Returns []fs.DirEntry which lists entries in directory order.
// Returns error which reports open, read, limit, cancellation or close failures.
//
//rocq:requires ctx != nil claim=P-LINEAGE-CAPS
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-LINEAGE-CAPS
//rocq:ensures maxEntries > 0 ==> len(result.0) <= maxEntries claim=P-LINEAGE-CAPS
//rocq:ensures maxEntries <= 0 || sandbox == nil ==> result.1 != nil claim=P-LINEAGE-CAPS
func readDirectoryBounded(ctx context.Context, sandbox safedisk.Sandbox, maxEntries int) (entries []fs.DirEntry, err error) {
	if maxEntries <= 0 {
		return nil, fmt.Errorf("%w: invalid directory entry limit %d", errTooManyDirectoryEntries, maxEntries)
	}
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if sandbox == nil {
		return nil, periwinkle.ErrNilRoot
	}
	directory, err := sandbox.Open(".")
	if err != nil {
		return nil, err
	}
	defer func() {
		if directory == nil {
			return
		}
		if closeErr := directory.Close(); closeErr != nil {
			entries = nil
			err = errors.Join(err, closeErr)
		}
		if cause := context.Cause(ctx); cause != nil && !errors.Is(err, cause) {
			entries = nil
			err = errors.Join(err, cause)
		}
	}()
	if directory == nil {
		return nil, fs.ErrInvalid
	}
	return collectLineageEntries(ctx, directory, maxEntries)
}

// collectLineageEntries reads an open directory in pages until its end.
//
// Each page asks for one entry more than the limit allows, so a directory that is too
// large is found without reading all of it. Unlike safedisk.ReadDirLimit, it rejects a nil
// entry and reports an error that is joined with io.EOF.
//
// Takes directory (safedisk.FileHandle) which supplies the entries. The caller closes it.
// Takes maxEntries (int) which caps the number of directory entries.
//
// Returns []fs.DirEntry which lists entries in directory order.
// Returns error which reports read, limit or cancellation failures, or a directory that
// keeps returning no entries.
//
//rocq:requires ctx != nil && directory != nil && maxEntries > 0 claim=P-LINEAGE-CAPS
//rocq:ensures len(result.0) <= maxEntries claim=P-LINEAGE-CAPS
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-LINEAGE-CAPS
func collectLineageEntries(ctx context.Context, directory safedisk.FileHandle, maxEntries int) ([]fs.DirEntry, error) {
	var entries []fs.DirEntry
	empty := 0
	for empty < maxEmptyReads {
		remaining := maxEntries - len(entries)
		page, err := directory.ReadDir(min(remaining, lineageReadBatch-1) + 1)
		var failure error
		if err != nil && !onlyFileError(err, io.EOF) {
			failure = fmt.Errorf("read lineage directory: %w", err)
		}
		if len(page) > remaining {
			failure = errors.Join(failure, fmt.Errorf("%w (max %d): %w", errTooManyDirectoryEntries, maxEntries, safedisk.ErrDirectoryExceedsLimit))
		}
		if cause := context.Cause(ctx); cause != nil {
			failure = errors.Join(failure, cause)
		}
		switch {
		case failure != nil:
			return nil, failure
		case slices.Contains(page, nil):
			return nil, fs.ErrInvalid
		}
		entries = append(entries, page...)
		if err != nil {
			return entries, nil
		}
		if len(page) == 0 {
			empty++
		} else {
			empty = 0
		}
	}
	return nil, io.ErrNoProgress
}

// parseRevisionFilename parses a canonical v<N>[_<label>].pwk revision filename.
//
// Takes name (string) which identifies the file.
//
// Returns uint32 which gives the version or zero on failure.
// Returns bool which reports whether the filename is valid.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:generator string generateRevisionFilename
//rocq:terminates claim=P-LINEAGE-CONFINEMENT
//rocq:ensures len(name) < minimumRevisionNameLength ==> !result.1 claim=P-LINEAGE-CONFINEMENT
//rocq:ensures result.1 ==> result.0 >= 1 claim=P-LINEAGE-CONFINEMENT
//rocq:ensures !result.1 ==> result.0 == 0 claim=P-LINEAGE-CONFINEMENT
//rocq:ensures result.1 ==> rocq.has_suffix(name, schemaFileSuffix) && name[0] == 'v' claim=P-LINEAGE-CONFINEMENT
func parseRevisionFilename(name string) (uint32, bool) {
	if len(name) < minimumRevisionNameLength {
		return 0, false
	}
	stemLength := len(name) - schemaFileSuffixLength
	if name[stemLength:] != schemaFileSuffix {
		return 0, false
	}
	if name[0] != 'v' || name[1] < '1' || name[1] > '9' {
		return 0, false
	}
	var parsedVersion uint64
	digitEnd := 1
	//rocq:invariant 1 <= digitEnd && digitEnd <= stemLength
	//rocq:decreases stemLength - digitEnd
	for digitEnd < stemLength && name[digitEnd] >= '0' && name[digitEnd] <= '9' {
		parsedVersion = parsedVersion*decimalBase + uint64(name[digitEnd]-'0')
		if parsedVersion > math.MaxUint32 {
			return 0, false
		}
		digitEnd++
	}
	if digitEnd == stemLength {
		return uint32(parsedVersion), true
	}
	if name[digitEnd] != '_' || digitEnd+1 >= stemLength {
		return 0, false
	}
	//rocq:invariant digitEnd + 1 <= index && index <= stemLength
	//rocq:decreases stemLength - index
	for index := digitEnd + 1; index < stemLength; index++ {
		if !isRevisionLabelByte(name[index]) {
			return 0, false
		}
	}
	return uint32(parsedVersion), true
}

// isRevisionLabelByte reports whether a byte is valid in a revision label.
//
// Takes symbol (byte) which supplies the filename byte to check.
//
// Returns bool which reports whether the byte is permitted in a revision label.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-LINEAGE-CONFINEMENT
//rocq:ensures result == (('a' <= symbol && symbol <= 'z') || ('A' <= symbol && symbol <= 'Z') || ('0' <= symbol && symbol <= '9') || symbol == '_' || symbol == '-') claim=P-LINEAGE-CONFINEMENT
func isRevisionLabelByte(symbol byte) bool {
	return (symbol >= 'a' && symbol <= 'z') ||
		(symbol >= 'A' && symbol <= 'Z') ||
		(symbol >= '0' && symbol <= '9') ||
		symbol == '_' ||
		symbol == '-'
}

// discoverLineageRevisions validates revision files within the directory and revision
// limits.
//
// Takes sandbox (safedisk.Sandbox) which controls file access.
// Takes maxEntries (int) which caps the number of directory entries.
// Takes maxRevisions (int) which caps the number of accepted revisions.
//
// Returns []discoveredRevision which lists revision files in ascending version order.
// Returns error which reports invalid revisions, limits or access failures.
//
//rocq:requires ctx != nil claim=P-LINEAGE-CAPS
//rocq:ensures maxEntries <= 0 || maxRevisions <= 0 ==> result.1 != nil claim=P-LINEAGE-CAPS
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-LINEAGE-CAPS
//rocq:ensures result.1 == nil ==> len(result.0) > 0 && len(result.0) <= min(maxEntries,maxRevisions) claim=P-LINEAGE-CAPS
func discoverLineageRevisions(ctx context.Context,
	sandbox safedisk.Sandbox,
	maxEntries int,
	maxRevisions int,
) ([]discoveredRevision, error) {
	if maxRevisions <= 0 {
		return nil, fmt.Errorf("%w: invalid revision limit %d", periwinkle.ErrTooManyRevisions, maxRevisions)
	}
	entries, err := readDirectoryBounded(ctx, sandbox, maxEntries)
	if err != nil {
		return nil, err
	}
	slices.SortFunc(entries, func(left, right fs.DirEntry) int {
		return cmp.Compare(left.Name(), right.Name())
	})

	discovered := make([]discoveredRevision, 0, min(len(entries), maxRevisions))
	for _, entry := range entries {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		revision, isSchema, entryErr := validateDiscoveredEntry(sandbox, entry)
		if entryErr != nil {
			return nil, entryErr
		}
		if !isSchema {
			continue
		}
		discovered = append(discovered, revision)
		if len(discovered) > maxRevisions {
			return nil, fmt.Errorf("%w: exceeds max %d", periwinkle.ErrTooManyRevisions, maxRevisions)
		}
	}

	if err := validateDiscoveredOrder(discovered); err != nil {
		return nil, err
	}
	return discovered, nil
}

// validateDiscoveredEntry validates one directory entry for lineage discovery.
//
// Takes sandbox (safedisk.Sandbox) which controls file access.
// Takes entry (fs.DirEntry) which supplies the directory entry.
//
// Returns discoveredRevision which identifies the revision when accepted.
// Returns bool which reports whether the entry is a revision.
// Returns error which reports an unsafe entry or invalid revision filename.
//
//rocq:requires sandbox != nil && entry != nil claim=P-LINEAGE-CONFINEMENT
//rocq:ensures result.1 ==> result.2 == nil && result.0.version > 0 claim=P-LINEAGE-CONFINEMENT
func validateDiscoveredEntry(
	sandbox safedisk.Sandbox,
	entry fs.DirEntry,
) (discoveredRevision, bool, error) {
	name := entry.Name()
	if !strings.HasSuffix(name, schemaFileSuffix) {
		return discoveredRevision{}, false, nil
	}
	if err := verifyRegularEntryType(entry.Type(), name); err != nil {
		return discoveredRevision{}, false, err
	}
	metadata, err := sandbox.Lstat(name)
	if err != nil {
		return discoveredRevision{}, false, err
	}
	if err := verifyRegularEntryType(metadata.Mode().Type(), name); err != nil {
		return discoveredRevision{}, false, err
	}
	version, ok := parseRevisionFilename(name)
	if !ok {
		return discoveredRevision{}, false, fmt.Errorf(wrappedPathFormat, errInvalidRevisionFilename, name)
	}
	return discoveredRevision{name: name, version: version}, true, nil
}

// verifyRegularEntryType rejects symlinks, directories, FIFOs, sockets, and devices.
//
// Takes mode (fs.FileMode) which describes the entry type and permissions.
// Takes name (string) which identifies the file.
//
// Returns error which reports a non-regular directory entry.
//
//rocq:ensures (mode & fs.ModeType == 0) == (result == nil) claim=P-LINEAGE-CONFINEMENT
func verifyRegularEntryType(mode fs.FileMode, name string) error {
	if mode&fs.ModeSymlink != 0 {
		return fmt.Errorf(wrappedPathFormat, safedisk.ErrSymlinkNotAllowed, name)
	}
	if !mode.IsRegular() {
		return fmt.Errorf(wrappedPathFormat, errNotRegularFile, name)
	}
	return nil
}

// validateDiscoveredOrder enforces non-empty, unique, contiguous ascending revisions.
//
// Takes discovered ([]discoveredRevision) which lists the discovered revisions.
//
// Returns error which reports a duplicate version or a gap in the sequence.
//
//rocq:ensures len(discovered) == 0 ==> result != nil claim=P-LINEAGE-CONFINEMENT
//rocq:ensures len(discovered) == 1 ==> result == nil claim=P-LINEAGE-CONFINEMENT
func validateDiscoveredOrder(discovered []discoveredRevision) error {
	if len(discovered) == 0 {
		return errEmptyLineageDirectory
	}
	slices.SortFunc(discovered, func(left, right discoveredRevision) int {
		return cmp.Or(
			cmp.Compare(left.version, right.version),
			cmp.Compare(left.name, right.name),
		)
	})
	for index := 1; index < len(discovered); index++ {
		previous := discovered[index-1]
		current := discovered[index]
		if current.version == previous.version {
			return fmt.Errorf(
				"%w: V%d (%s and %s)",
				periwinkle.ErrDuplicateRevisionVersion,
				current.version,
				previous.name,
				current.name,
			)
		}
		if current.version != previous.version+1 {
			return fmt.Errorf(
				"%w: missing V%d between %s and %s",
				periwinkle.ErrNonContiguousRevision,
				previous.version+1,
				previous.name,
				current.name,
			)
		}
	}
	return nil
}

// loadLineageDirectory discovers, reads, parses, and constructs an immutable Lineage.
//
// Takes directory (string) which identifies the directory to access.
// Takes options (lineageOptions) which supplies lineage settings and input limits.
//
// Returns *periwinkle.Lineage which contains the ordered schema revisions.
// Returns error which reports directory, parsing, limit or revision errors.
//
//rocq:requires ctx != nil claim=P-LINEAGE-CONFINEMENT
func loadLineageDirectory(ctx context.Context, directory string, options lineageOptions) (*periwinkle.Lineage, error) {
	sandbox, err := openLineageSandbox(options.rootDirectory, directory)
	if err != nil {
		return nil, err
	}
	lineage, loadErr := loadLineageFromSandbox(ctx, sandbox, directory, options)
	closeErr := sandbox.Close()
	if loadErr != nil {
		return nil, errors.Join(loadErr, closeErr)
	}
	if closeErr != nil {
		return nil, closeErr
	}
	return lineage, nil
}

// loadLineageFromSandbox executes discovery, bounded reads, and parsing inside sandbox.
//
// Takes sandbox (safedisk.Sandbox) which controls file access.
// Takes directory (string) which identifies the directory to access.
// Takes options (lineageOptions) which supplies lineage settings and input limits.
//
// Returns *periwinkle.Lineage which contains the ordered schema revisions.
// Returns error which reports invalid revisions, access failures or cancellation.
//
//rocq:requires ctx != nil && sandbox != nil claim=P-LINEAGE-CONFINEMENT
func loadLineageFromSandbox(ctx context.Context,
	sandbox safedisk.Sandbox,
	directory string,
	options lineageOptions,
) (*periwinkle.Lineage, error) {
	discovered, err := discoverLineageRevisions(ctx, sandbox, options.maxDirectoryEntries, options.maxRevisions)
	if err != nil {
		return nil, err
	}
	revisions, err := readAndParseLineageRevisions(ctx, sandbox, directory, discovered, options)
	if err != nil {
		return nil, err
	}
	return periwinkle.NewLineage(revisions, periwinkle.WithMaxRevisions(options.maxRevisions))
}

// readAndParseLineageRevisions parses the revisions within per-file and total byte
// limits.
//
// Takes sandbox (safedisk.Sandbox) which controls file access.
// Takes directory (string) which identifies the directory to access.
// Takes discovered ([]discoveredRevision) which lists the discovered revisions.
// Takes options (lineageOptions) which supplies lineage settings and input limits.
//
// Returns []periwinkle.LineageRevision which pairs parsed schemas with their versions.
// Returns error which reports read, parsing, limit or cancellation failures.
//
//rocq:requires ctx != nil && sandbox != nil claim=P-LINEAGE-CAPS
func readAndParseLineageRevisions(ctx context.Context,
	sandbox safedisk.Sandbox,
	directory string,
	discovered []discoveredRevision,
	options lineageOptions,
) ([]periwinkle.LineageRevision, error) {
	revisions := make([]periwinkle.LineageRevision, 0, len(discovered))
	remaining := options.maxTotalBytes

	for index := range discovered {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		item := discovered[index]
		if remaining <= 0 {
			return nil, fmt.Errorf("%w (%d total bytes)", errInputTooLarge, options.maxTotalBytes)
		}
		fileLimit := min(options.maxBytes, remaining)
		source, readErr := readFileInSandbox(sandbox, item.name, fileLimit)
		if readErr != nil {
			return nil, fmt.Errorf("read %s: %w", item.name, readErr)
		}
		remaining -= int64(len(source))
		displayPath := filepath.Join(directory, item.name)
		parseOptions := schemaParseOptionsWithImports(options.rootDirectory, directory, options.maxBytes, int64(len(source)), &remaining)
		parsed, parseErr := periwinkle.ParseNamedContext(ctx, displayPath, source, parseOptions...)
		if parseErr != nil {
			return nil, fmt.Errorf("%w: %w", errLineageParse, parseErr)
		}
		revisions = append(revisions, periwinkle.LineageRevision{
			Schema:  parsed,
			Version: item.version,
		})
	}
	return revisions, nil
}

// classifyLineageError maps validation failures, exceeded limits and rejected input to
// exitFailure. Other failures give exitInternal.
//
// Takes err (error) which supplies the error to classify.
//
// Returns int which gives the command exit status.
//
//rocq:ensures result == exitFailure || result == exitInternal claim=P-CLI-EXIT
//rocq:ensures err == nil ==> result == exitInternal claim=P-CLI-EXIT
func classifyLineageError(err error) int {
	switch {
	case errors.Is(err, context.Canceled), errors.Is(err, context.DeadlineExceeded):
		return exitInternal
	case errors.Is(err, errNotDirectory),
		errors.Is(err, errEmptyLineageDirectory),
		errors.Is(err, errInvalidRevisionFilename),
		errors.Is(err, errTooManyDirectoryEntries),
		errors.Is(err, errInputTooLarge),
		errors.Is(err, errLineageParse),
		errors.Is(err, periwinkle.ErrTooManyRevisions),
		errors.Is(err, periwinkle.ErrDuplicateRevisionVersion),
		errors.Is(err, periwinkle.ErrNonContiguousRevision),
		errors.Is(err, periwinkle.ErrInvalidRevisionVersion):
		return exitFailure
	default:
		return classifyReadError(err)
	}
}

// reportLineageDiagnostics prints the lineage diagnostics and classifies the result.
//
// Takes lineage (*periwinkle.Lineage) which supplies the revisions to validate.
// Takes stderr (io.Writer) which receives diagnostics.
// Takes options (...periwinkle.GenerateOption) which select the package override and
// other generation settings that change the checks.
//
// Returns int which is exitSuccess for a valid lineage, exitFailure for an error
// diagnostic or exitInternal when vetting itself fails or is cancelled.
//
//rocq:ensures result == exitSuccess || result == exitFailure || result == exitInternal claim=P-CLI-EXIT
//rocq:ensures lineage == nil ==> result == exitInternal claim=P-CLI-EXIT
func reportLineageDiagnostics(ctx context.Context,
	lineage *periwinkle.Lineage,
	stderr io.Writer,
	options ...periwinkle.GenerateOption,
) int {
	diagnostics, err := periwinkle.VetLineageContext(ctx, lineage, options...)
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle: %v\n", err)
		return exitInternal
	}
	failed := printDiagnostics(ctx, diagnostics, stderr)
	if ctx.Err() != nil {
		return exitInternal
	}
	if failed {
		return exitFailure
	}
	return exitSuccess
}

// printDiagnostics prints diagnostics to stderr and reports whether any is an error.
//
// Takes diagnostics ([]periwinkle.Diagnostic) which lists the findings to report.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns bool which reports a fatal diagnostic or cancellation.
//
//rocq:requires ctx != nil && stderr != nil claim=P-CLI-EXIT
func printDiagnostics(ctx context.Context, diagnostics []periwinkle.Diagnostic, stderr io.Writer) bool {
	hasError := false
	for index := range diagnostics {
		if ctx.Err() != nil {
			return true
		}
		fmt.Fprintln(stderr, diagnostics[index].String())
		if diagnostics[index].Severity == periwinkle.SeverityError {
			hasError = true
		}
	}
	return hasError || ctx.Err() != nil
}

// runVetLineage loads and semantically vets a multi-revision lineage directory.
//
// Takes directory (string) which identifies the directory to access.
// Takes options (lineageOptions) which supplies lineage settings and input limits.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil claim=P-CLI-EXIT
func runVetLineage(ctx context.Context, directory string, options lineageOptions, stderr io.Writer) int {
	lineage, err := loadLineageDirectory(ctx, directory, options)
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle vet: %s: %v\n", directory, err)
		return classifyLineageError(err)
	}
	return reportLineageDiagnostics(ctx, lineage, stderr, periwinkle.WithPackageOverride(options.packageName))
}

// runGenerateLineage loads, vets, and generates code for a lineage directory.
//
// Takes configuration (generateFlags) which supplies the effective limits and settings.
// Takes directory (string) which identifies the directory to access.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil && (!configuration.diff || stdout != nil) claim=P-CLI-EXIT
func runGenerateLineage(ctx context.Context,
	configuration generateFlags,
	directory string,
	stdout, stderr io.Writer,
) int {
	lineage, err := loadLineageDirectory(ctx, directory, configuration.inputs)
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle generate: %s: %v\n", directory, err)
		return classifyLineageError(err)
	}
	generateOptions := configuration.generateOptions(configuration.maxGeneratedTotalBytes)
	result, generationErr := periwinkle.GenerateLineageWithDiagnosticsContext(ctx, lineage, generateOptions...)
	if generationErr != nil {
		return configuration.reportGenerationError(ctx, directory, generationErr, stderr)
	}
	printDiagnostics(ctx, result.Diagnostics, stderr)
	return publishGeneratedFiles(ctx, configuration, result.Files, stdout, stderr)
}

// runCompatibilityLineageSingle validates all lineage invariants for one directory.
//
// Takes directory (string) which identifies the directory to access.
// Takes options (lineageOptions) which supplies lineage settings and input limits.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil claim=P-CLI-EXIT
func runCompatibilityLineageSingle(ctx context.Context,
	directory string,
	options lineageOptions,
	stderr io.Writer,
) int {
	lineage, err := loadLineageDirectory(ctx, directory, options)
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle compatibility: %s: %v\n", directory, err)
		return classifyLineageError(err)
	}
	return reportLineageDiagnostics(ctx, lineage, stderr, periwinkle.WithPackageOverride(options.packageName))
}

// runCompatibilityLineageCompare checks the proposed lineage and verifies that each
// published revision remains present and compatible.
//
// Takes oldDirectory (string) which names the published lineage directory.
// Takes newDirectory (string) which names the proposed lineage directory.
// Takes options (lineageOptions) which supplies lineage settings and input limits.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil claim=P-CLI-EXIT
func runCompatibilityLineageCompare(ctx context.Context,
	oldDirectory string,
	newDirectory string,
	options lineageOptions,
	stderr io.Writer,
) int {
	oldLineage, err := loadLineageDirectory(ctx, oldDirectory, options)
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle compatibility: %s: %v\n", oldDirectory, err)
		return classifyLineageError(err)
	}
	newLineage, err := loadLineageDirectory(ctx, newDirectory, options)
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle compatibility: %s: %v\n", newDirectory, err)
		return classifyLineageError(err)
	}

	newRevisions := newLineage.Revisions()
	newByVersion := make(map[uint32]*periwinkle.Schema, len(newRevisions))
	for index := range newRevisions {
		newByVersion[newRevisions[index].Version] = newRevisions[index].Schema
	}

	preserved := checkPreservedRevisions(ctx, oldLineage.Revisions(), newByVersion, oldDirectory, newDirectory, stderr)
	if preserved == exitInternal {
		return exitInternal
	}
	vetted := reportLineageDiagnostics(ctx, newLineage, stderr, periwinkle.WithPackageOverride(options.packageName))
	if vetted == exitInternal {
		return exitInternal
	}
	return max(preserved, vetted)
}

// checkPreservedRevisions ensures every revision in oldRevisions remains present in
// newByVersion and passes periwinkle.CheckCompatibilityContext.
//
// Takes oldRevisions ([]periwinkle.LineageRevision) which lists the published revisions.
// Takes newByVersion (map[uint32]*periwinkle.Schema) which indexes proposed schemas by
// version.
// Takes oldDirectory (string) which names the published lineage directory.
// Takes newDirectory (string) which names the proposed lineage directory.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which is exitSuccess when every published revision is preserved,
// exitFailure when one is missing or incompatible, or exitInternal when the comparison
// fails or is cancelled.
//
//rocq:ensures result == exitSuccess || result == exitFailure || result == exitInternal claim=P-CLI-EXIT
//rocq:ensures len(oldRevisions) == 0 ==> result != exitFailure claim=P-CLI-EXIT
//rocq:ensures len(oldRevisions) > 0 && len(newByVersion) == 0 ==> result != exitSuccess claim=P-CLI-EXIT
func checkPreservedRevisions(ctx context.Context,
	oldRevisions []periwinkle.LineageRevision,
	newByVersion map[uint32]*periwinkle.Schema,
	oldDirectory string,
	newDirectory string,
	stderr io.Writer,
) int {
	code := exitSuccess
	for index := range oldRevisions {
		if ctx.Err() != nil {
			return exitInternal
		}
		oldRevision := oldRevisions[index]
		newSchema, exists := newByVersion[oldRevision.Version]
		if !exists {
			fmt.Fprintf(
				stderr,
				"periwinkle compatibility: published revision V%d from %s is missing in %s\n",
				oldRevision.Version,
				oldDirectory,
				newDirectory,
			)
			code = exitFailure
			continue
		}
		compatibilityErrors, err := periwinkle.CheckCompatibilityContext(ctx, oldRevision.Schema, newSchema)
		if err != nil {
			fmt.Fprintf(stderr, "periwinkle compatibility: %v\n", err)
			return exitInternal
		}
		for errorIndex := range compatibilityErrors {
			if ctx.Err() != nil {
				return exitInternal
			}
			fmt.Fprintf(stderr, "V%d: %s\n", oldRevision.Version, compatibilityErrors[errorIndex].String())
			code = exitFailure
		}
	}
	if ctx.Err() != nil {
		return exitInternal
	}
	return code
}
