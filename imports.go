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
	"fmt"
	"io"
	"io/fs"
	"maps"
	"os"
	"slices"

	"piko.sh/periwinkle/internal/parser"
)

const (
	// errorPathFormat wraps a sentinel error with the quoted path it refers to.
	errorPathFormat = "%w: %q"
)

var (
	// errNilRootLoader reports a nil *os.Root passed to NewRootLoader.
	errNilRootLoader = errors.New("periwinkle: root schema loader has nil os.Root")

	// errNonRegularImport reports an imported path that is not a regular file.
	errNonRegularImport = errors.New("periwinkle: imported schema is not a regular file")

	// errInvalidLoaderPath reports an invalid or escaping path passed to a SchemaLoader.
	errInvalidLoaderPath = errors.New("periwinkle: invalid import path")
)

// SchemaLoader reads imported schema files by clean relative slash-separated path.
//
// Paths are relative to the import root, not to the importing file. A loader that also
// has a LoadSchemaWithLimit(ctx, importPath, maxBytes int) method receives the smaller of
// the per-file and remaining total byte budgets, and should fail with an error wrapping
// ErrSchemaLimit when a file is larger. The loaders from NewRootLoader and NewMapLoader
// both have that method.
//
// The parser keys imported files by path. Two paths that reach the same file, for example
// through a link inside the root, load as two modules, and any clashing type names are
// reported as P073.
type SchemaLoader interface {
	// LoadSchema reads the imported schema file at importPath.
	//
	// Takes importPath (string) which names the clean relative schema file.
	//
	// Returns []byte which contains the file contents on success.
	// Returns error which reports cancellation, invalid paths or I/O failures.
	LoadSchema(ctx context.Context, importPath string) ([]byte, error)
}

// rootSchemaLoader reads imported schemas confined strictly inside an *os.Root.
type rootSchemaLoader struct {
	// root confines every file open to a single directory tree.
	root *os.Root

	// maxBytes bounds one file read before parser size checks run.
	maxBytes int64
}

// LoadSchema opens and reads importPath from the confined *os.Root.
//
// The entry is checked before it is opened, and opened without blocking where the
// platform allows, so a named pipe or device cannot stall the parse.
//
// Takes importPath (string) which names the clean relative schema file.
//
// Returns []byte which contains the file contents on success.
// Returns error which reports cancellation, invalid paths, non-regular files, I/O errors
// or ErrSchemaLimit when the file is larger than the loader allows.
func (l *rootSchemaLoader) LoadSchema(ctx context.Context, importPath string) ([]byte, error) {
	if l == nil {
		return nil, errNilRootLoader
	}
	return l.load(ctx, importPath, l.maxBytes)
}

// LoadSchemaWithLimit opens and reads importPath from the confined *os.Root, reading at
// most maxBytes.
//
// Takes importPath (string) which names the clean relative schema file.
// Takes maxBytes (int) which caps the file, or selects the loader limit when
// non-positive.
//
// Returns []byte which contains the file contents on success.
// Returns error which reports cancellation, invalid paths, non-regular files, I/O errors
// or ErrSchemaLimit when the file holds more than maxBytes.
func (l *rootSchemaLoader) LoadSchemaWithLimit(ctx context.Context, importPath string, maxBytes int) ([]byte, error) {
	if l == nil {
		return nil, errNilRootLoader
	}
	limit := l.maxBytes
	if maxBytes > 0 {
		limit = int64(maxBytes)
	}
	return l.load(ctx, importPath, limit)
}

// load checks, opens and reads importPath with the given byte limit.
//
// Takes importPath (string) which names the clean relative schema file.
// Takes maxBytes (int64) which caps the read.
//
// Returns []byte which contains the file contents on success.
// Returns error which reports cancellation, invalid paths, non-regular files, I/O errors
// or ErrSchemaLimit.
func (l *rootSchemaLoader) load(ctx context.Context, importPath string, maxBytes int64) ([]byte, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if l.root == nil {
		return nil, errNilRootLoader
	}
	cleanPath, ok := parser.ValidateImportPath(importPath)
	if !ok {
		return nil, fmt.Errorf(errorPathFormat, errInvalidLoaderPath, importPath)
	}
	info, err := l.root.Stat(cleanPath)
	if err != nil {
		return nil, fmt.Errorf("stat %q: %w", cleanPath, err)
	}
	if !info.Mode().IsRegular() {
		return nil, fmt.Errorf(errorPathFormat, errNonRegularImport, cleanPath)
	}
	if maxBytes > 0 && info.Size() > maxBytes {
		return nil, fmt.Errorf("%w: %q is %d bytes, limit %d", ErrSchemaLimit, cleanPath, info.Size(), maxBytes)
	}
	file, err := openSchemaFile(l.root, cleanPath)
	if err != nil {
		return nil, fmt.Errorf("open %q: %w", cleanPath, err)
	}
	return readSchemaFile(file, cleanPath, maxBytes)
}

// mapSchemaLoader serves imported schemas from an immutable in-memory map.
type mapSchemaLoader struct {
	// files maps clean relative paths to copied schema bytes.
	files map[string][]byte
}

// LoadSchema returns a copy of the schema bytes stored for importPath.
//
// Takes importPath (string) which names the clean relative schema file.
//
// Returns []byte which contains the stored schema source.
// Returns error which reports cancellation, invalid paths or a missing entry.
func (l *mapSchemaLoader) LoadSchema(ctx context.Context, importPath string) ([]byte, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	cleanPath, ok := parser.ValidateImportPath(importPath)
	if !ok {
		return nil, fmt.Errorf(errorPathFormat, errInvalidLoaderPath, importPath)
	}
	data, exists := l.files[cleanPath]
	if !exists {
		return nil, fmt.Errorf("%q: %w", cleanPath, fs.ErrNotExist)
	}
	return bytes.Clone(data), nil
}

// LoadSchemaWithLimit returns a copy of the schema bytes stored for importPath when they
// fit in maxBytes.
//
// Takes importPath (string) which names the clean relative schema file.
// Takes maxBytes (int) which caps the entry, or allows any size when non-positive.
//
// Returns []byte which contains the stored schema source.
// Returns error which reports cancellation, invalid paths, a missing entry or
// ErrSchemaLimit when the entry holds more than maxBytes.
func (l *mapSchemaLoader) LoadSchemaWithLimit(ctx context.Context, importPath string, maxBytes int) ([]byte, error) {
	data, err := l.LoadSchema(ctx, importPath)
	if err != nil {
		return nil, err
	}
	if maxBytes > 0 && len(data) > maxBytes {
		return nil, fmt.Errorf("%w: %q is %d bytes, limit %d", ErrSchemaLimit, importPath, len(data), maxBytes)
	}
	return data, nil
}

// NewRootLoader constructs a SchemaLoader confined strictly to root.
//
// The parser passes its per-file and total byte budgets to the loader. A direct
// LoadSchema call reads at most DefaultMaxSchemaBytes.
//
// Takes root (*os.Root) which confines all schema reads to one directory tree.
//
// Returns SchemaLoader which reads regular files below root without following escaping
// links.
func NewRootLoader(root *os.Root) SchemaLoader {
	return &rootSchemaLoader{
		root:     root,
		maxBytes: DefaultMaxSchemaBytes,
	}
}

// NewMapLoader constructs an immutable in-memory SchemaLoader from files.
//
// Every key must already be a clean relative slash-separated path, such as
// "common/types.pwk". Byte slices are copied so later caller changes do not affect
// loading.
//
// Takes files (map[string][]byte) which supplies imported schema sources by path.
//
// Returns SchemaLoader which serves imported schemas from memory.
// Returns error which reports the first invalid key in sorted order.
func NewMapLoader(files map[string][]byte) (SchemaLoader, error) {
	copied := make(map[string][]byte, len(files))
	for _, rawPath := range slices.Sorted(maps.Keys(files)) {
		cleanPath, ok := parser.ValidateImportPath(rawPath)
		if !ok || cleanPath != rawPath {
			return nil, fmt.Errorf(errorPathFormat, errInvalidLoaderPath, rawPath)
		}
		copied[cleanPath] = bytes.Clone(files[rawPath])
	}
	return &mapSchemaLoader{files: copied}, nil
}

// readSchemaFile reads at most maxBytes from file, closes it and reports truncation.
//
// Takes file (*os.File) which is the opened schema file. It is always closed.
// Takes cleanPath (string) which names the file in errors.
// Takes maxBytes (int64) which caps the read, or selects DefaultMaxSchemaBytes when
// non-positive.
//
// Returns []byte which contains the file contents on success.
// Returns error which reports stat, type, read or close failures, or ErrSchemaLimit when
// the file holds more than maxBytes.
func readSchemaFile(file *os.File, cleanPath string, maxBytes int64) ([]byte, error) {
	info, err := file.Stat()
	if err != nil {
		return nil, errors.Join(fmt.Errorf("stat %q: %w", cleanPath, err), file.Close())
	}
	if !info.Mode().IsRegular() {
		return nil, errors.Join(fmt.Errorf(errorPathFormat, errNonRegularImport, cleanPath), file.Close())
	}
	limit := maxBytes
	if limit <= 0 {
		limit = DefaultMaxSchemaBytes
	}
	data, readErr := io.ReadAll(io.LimitReader(file, limit+1))
	closeErr := file.Close()
	if readErr != nil {
		return nil, errors.Join(fmt.Errorf("read %q: %w", cleanPath, readErr), closeErr)
	}
	if closeErr != nil {
		return nil, fmt.Errorf("close %q: %w", cleanPath, closeErr)
	}
	if int64(len(data)) > limit {
		return nil, fmt.Errorf("%w: %q exceeds %d bytes", ErrSchemaLimit, cleanPath, limit)
	}
	return data, nil
}
