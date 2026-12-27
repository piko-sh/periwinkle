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
	"os"
	"slices"

	"piko.sh/periwinkle/internal/parser"
)

const (
	// errorPathFormat wraps a sentinel error with the quoted path it refers to.
	errorPathFormat = "%w: %q"

	// schemaReadChunk bounds each file read between cancellation checks.
	schemaReadChunk = 64 << 10

	// schemaEmptyReadLimit bounds retries when a reader reports no progress.
	schemaEmptyReadLimit = 100
)

var (
	// errNilRootLoader reports a nil *os.Root passed to NewRootLoader.
	errNilRootLoader = errors.New("periwinkle: root schema loader has nil os.Root")

	// errNonRegularImport reports an imported path that is not a regular file.
	errNonRegularImport = errors.New("periwinkle: imported schema is not a regular file")

	// errInvalidLoaderPath reports an invalid or escaping path passed to a SchemaLoader.
	errInvalidLoaderPath = errors.New("periwinkle: invalid import path")

	// errInvalidReadCount reports a count outside the supplied read buffer.
	errInvalidReadCount = errors.New("periwinkle: invalid schema read count")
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
//
//rocq:requires ctx != nil claim=P-IMPORT-LOADER
//rocq:ensures self == nil || self.root == nil ==> result.1 != nil claim=P-IMPORT-LOADER
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-IMPORT-LOADER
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
//
//rocq:requires ctx != nil claim=P-IMPORT-LOADER
//rocq:ensures self == nil || self.root == nil ==> result.1 != nil claim=P-IMPORT-LOADER
//rocq:ensures maxBytes > 0 ==> len(result.0) <= maxBytes claim=P-IMPORT-LOADER
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-IMPORT-LOADER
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
//
//rocq:requires self != nil && ctx != nil claim=P-IMPORT-LOADER
//rocq:ensures maxBytes > 0 ==> int64(len(result.0)) <= maxBytes claim=P-IMPORT-LOADER
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-IMPORT-LOADER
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
	return readSchemaFile(ctx, file, cleanPath, maxBytes)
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
//
//rocq:requires self != nil && ctx != nil claim=P-IMPORT-LOADER
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-IMPORT-LOADER
func (l *mapSchemaLoader) LoadSchema(ctx context.Context, importPath string) ([]byte, error) {
	return l.LoadSchemaWithLimit(ctx, importPath, 0)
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
//
//rocq:requires self != nil && ctx != nil claim=P-IMPORT-LOADER
//rocq:ensures maxBytes > 0 ==> len(result.0) <= maxBytes claim=P-IMPORT-LOADER
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-IMPORT-LOADER
func (l *mapSchemaLoader) LoadSchemaWithLimit(ctx context.Context, importPath string, maxBytes int) ([]byte, error) {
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
	if maxBytes > 0 && len(data) > maxBytes {
		return nil, fmt.Errorf("%w: %q is %d bytes, limit %d", ErrSchemaLimit, importPath, len(data), maxBytes)
	}
	return bytes.Clone(data), nil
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
//
//rocq:ensures result != nil claim=P-IMPORT-LOADER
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
//
//rocq:ensures (result.0 == nil) == (result.1 != nil) claim=P-IMPORT-LOADER
//rocq:ensures len(files) == 0 ==> result.1 == nil claim=P-IMPORT-LOADER
func NewMapLoader(files map[string][]byte) (SchemaLoader, error) {
	if invalid, found := firstInvalidPath(files); found {
		return nil, fmt.Errorf(errorPathFormat, errInvalidLoaderPath, invalid)
	}
	copied := make(map[string][]byte, len(files))
	for name, data := range files {
		copied[name] = bytes.Clone(data)
	}
	return &mapSchemaLoader{files: copied}, nil
}

// firstInvalidPath selects the smallest invalid key before copying any file.
//
// Takes files (map[string][]byte) which supplies possible import paths.
//
// Returns string which holds the first invalid key in byte order.
// Returns bool which distinguishes an invalid empty key from a valid map.
//
//rocq:allocates 0 claim=P-IMPORT-LOADER
//rocq:ensures !result.1 ==> result.0 == "" claim=P-IMPORT-LOADER
//rocq:ensures len(files) == 0 ==> !result.1 claim=P-IMPORT-LOADER
func firstInvalidPath(files map[string][]byte) (string, bool) {
	var invalid string
	found := false
	for name := range files {
		if found && name >= invalid {
			continue
		}
		if _, ok := parser.ValidateImportPath(name); !ok {
			invalid, found = name, true
		}
	}
	return invalid, found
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
//
//rocq:requires file != nil && ctx != nil claim=P-IMPORT-LOADER
func readSchemaFile(ctx context.Context, file *os.File, cleanPath string, maxBytes int64) ([]byte, error) {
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
	if info.Size() > limit {
		return nil, errors.Join(fmt.Errorf("%w: %q is %d bytes, limit %d", ErrSchemaLimit, cleanPath, info.Size(), limit), file.Close())
	}
	data, readErr := readSchemaBytes(ctx, file, info.Size(), limit)
	closeErr := file.Close()
	if readErr != nil {
		return nil, errors.Join(fmt.Errorf("read %q: %w", cleanPath, readErr), closeErr)
	}
	if closeErr != nil {
		return nil, fmt.Errorf("close %q: %w", cleanPath, closeErr)
	}
	return data, nil
}

// readSchemaBytes reads a regular file in cancellable chunks.
//
// The size from Stat is a hint, as a file can shrink or grow while it is being read.
//
// Takes source (io.Reader) which supplies the schema contents.
// Takes size (int64) which estimates the initial capacity.
// Takes limit (int64) which bounds accepted bytes.
//
// Returns []byte which contains the complete schema on success.
// Returns error which reports cancellation, an incomplete read or ErrSchemaLimit.
//
//rocq:requires source != nil && ctx != nil && limit >= 0 claim=P-IMPORT-LOADER
//rocq:ensures int64(len(result.0)) <= limit claim=P-IMPORT-LOADER
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-IMPORT-LOADER
func readSchemaBytes(ctx context.Context, source io.Reader, size, limit int64) ([]byte, error) {
	if cause := context.Cause(ctx); cause != nil {
		return nil, cause
	}
	capacity := max(0, min(size, limit, DefaultMaxSchemaBytes))
	data := make([]byte, 0, int(capacity)+1)
	stalls := 0
	for {
		data = slices.Grow(data, 1)
		window := schemaReadWindow(cap(data)-len(data), limit-int64(len(data)))
		count, done, err := readSchemaChunk(ctx, source, data[len(data):len(data)+window])
		if err != nil {
			return nil, err
		}
		data = data[:len(data)+count]
		if int64(len(data)) > limit {
			return nil, fmt.Errorf("%w: more than %d bytes", ErrSchemaLimit, limit)
		}
		if done {
			return data, nil
		}
		if count > 0 {
			stalls = 0
			continue
		}
		stalls++
		if stalls >= schemaEmptyReadLimit {
			return nil, io.ErrNoProgress
		}
	}
}

// readSchemaChunk reads one chunk and checks cancellation and the reported byte count.
//
// Takes source (io.Reader) which supplies one chunk.
// Takes buffer ([]byte) which receives at most one chunk of the schema.
//
// Returns int which counts usable bytes read into buffer.
// Returns bool which is true for a clean EOF, including EOF with data.
// Returns error which reports cancellation or a read failure.
//
//rocq:requires source != nil && ctx != nil claim=P-IMPORT-LOADER
//rocq:ensures 0 <= result.0 && result.0 <= len(buffer) claim=P-IMPORT-LOADER
//rocq:ensures result.2 != nil ==> result.0 == 0 && !result.1 claim=P-IMPORT-LOADER
func readSchemaChunk(ctx context.Context, source io.Reader, buffer []byte) (int, bool, error) {
	count, err := source.Read(buffer)
	if cause := context.Cause(ctx); cause != nil {
		return 0, false, cause
	}
	if count < 0 || count > len(buffer) {
		return 0, false, errInvalidReadCount
	}
	if err == io.EOF {
		return count, true, nil
	}
	if err != nil {
		return 0, false, err
	}
	return count, false, nil
}

// schemaReadWindow gives the size of the next read.
//
// The last read may take one byte more than the limit allows, which shows that the file is
// too large.
//
// Takes free (int) which counts available buffer bytes.
// Takes remaining (int64) which counts bytes left in the limit.
//
// Returns int which bounds the next read.
//
//rocq:allocates 0 claim=P-IMPORT-LOADER
//rocq:no-narrowing claim=P-IMPORT-LOADER
//rocq:ensures 0 <= result && result <= schemaReadChunk claim=P-IMPORT-LOADER
//rocq:ensures (free <= 0 || remaining < 0) == (result == 0) claim=P-IMPORT-LOADER
//rocq:ensures free > 0 ==> result <= free claim=P-IMPORT-LOADER
//rocq:ensures result > 0 ==> int64(result) - 1 <= remaining claim=P-IMPORT-LOADER
//rocq:ensures free > 0 && remaining >= 0 && remaining < int64(free) && remaining < schemaReadChunk ==> int64(result) == remaining + 1 claim=P-IMPORT-LOADER
//rocq:ensures free > 0 && free <= schemaReadChunk && int64(free) <= remaining ==> result == free claim=P-IMPORT-LOADER
func schemaReadWindow(free int, remaining int64) int {
	if free <= 0 || remaining < 0 {
		return 0
	}
	window := min(free, schemaReadChunk)
	if int64(window) > remaining {
		return int(remaining) + 1
	}
	return window
}
