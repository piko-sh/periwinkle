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

//rocq:generator map[string][]byte generateImportFiles inputs=all
//rocq:generator io.Reader generateSchemaReader inputs=all
package periwinkle

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestImportLoaderBoundary(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	body := []byte("package p\nschema child\n")
	require.NoError(t, os.WriteFile(filepath.Join(directory, "child.pwk"), body, 0o600))
	root, err := os.OpenRoot(directory)
	require.NoError(t, err)
	t.Cleanup(func() { _ = root.Close() })
	files := map[string][]byte{"child.pwk": bytes.Clone(body)}
	mapped, err := NewMapLoader(files)
	require.NoError(t, err)
	clear(files["child.pwk"])
	delete(files, "child.pwk")
	for method, loader := range map[string]SchemaLoader{"root": NewRootLoader(root), "map": mapped} {
		t.Run(method, func(t *testing.T) {
			t.Parallel()
			limited, ok := loader.(interface {
				LoadSchemaWithLimit(context.Context, string, int) ([]byte, error)
			})
			require.True(t, ok, "expected a budgeted loader")
			for _, limit := range []int{math.MaxInt, math.MinInt, 0, len(body), len(body) + 1} {
				got, loadErr := limited.LoadSchemaWithLimit(t.Context(), "child.pwk", limit)
				assert.NoError(t, loadErr, "limit=%d", limit)
				assert.Equal(t, body, got, "limit=%d", limit)
				clear(got)
			}
			canceled, cancel := context.WithCancelCause(t.Context())
			cause := errors.New("stop reading")
			cancel(cause)
			for _, sample := range []struct {
				ctx  context.Context
				path string
				want error
			}{
				{t.Context(), "child.pwk", ErrSchemaLimit},
				{t.Context(), "missing.pwk", fs.ErrNotExist},
				{t.Context(), "a/../child.pwk", errInvalidLoaderPath},
				{t.Context(), "a\u0085b", errInvalidLoaderPath},
				{canceled, "a/../child.pwk", cause},
				{canceled, "child.pwk", cause},
			} {
				got, loadErr := limited.LoadSchemaWithLimit(sample.ctx, sample.path, len(body)-1)
				assert.ErrorIs(t, loadErr, sample.want, "path %q", sample.path)
				assert.Nil(t, got, "path %q", sample.path)
			}
		})
	}
}

func TestImportLoaderFirstInvalidPath(t *testing.T) {
	t.Parallel()
	files := map[string][]byte{
		"bad/../path": nil, "lib.pwk": []byte("valid"),
		"z/\u0080": nil, "a\u009f.pwk": nil,
	}
	for range 32 {
		loader, err := NewMapLoader(files)
		require.Nil(t, loader)
		require.ErrorIs(t, err, errInvalidLoaderPath)
		require.True(t, strings.HasSuffix(err.Error(), `"a\u009f.pwk"`), "first invalid key was not reported in %v", err)
	}
	files[""] = nil
	loader, err := NewMapLoader(files)
	require.Nil(t, loader)
	require.ErrorIs(t, err, errInvalidLoaderPath)
	require.True(t, strings.HasSuffix(err.Error(), `""`), "empty key must sort first in %v", err)
}

func generateImportFiles(name string, data []byte, mode uint8) map[string][]byte {
	switch mode % 4 {
	case 0:
		return nil
	case 1:
		return map[string][]byte{"child.pwk": data}
	case 2:
		return map[string][]byte{name: data}
	default:
		return map[string][]byte{"child.pwk": data, "z/../x": nil, "x//x": nil, name: nil}
	}
}

//rocq:generator *mapSchemaLoader generateImportMap inputs=all
func generateImportMap(name string, data []byte) *mapSchemaLoader {
	return &mapSchemaLoader{files: map[string][]byte{"child.pwk": data, name: data}}
}

//rocq:generator *rootSchemaLoader generateUnboundRoot inputs=all
func generateUnboundRoot(nilReceiver bool) *rootSchemaLoader {
	if nilReceiver {
		return nil
	}
	return &rootSchemaLoader{maxBytes: DefaultMaxSchemaBytes}
}

func generateSchemaReader(data []byte) io.Reader {
	return bytes.NewReader(data)
}

//rocq:ensures result claim=P-IMPORT-LOADER
func probeImportDetachment(data []byte, limit int) bool {
	const key = "lib/child.pwk"
	source := bytes.Clone(data)
	files := map[string][]byte{key: source}
	loader, err := NewMapLoader(files)
	if err != nil {
		return false
	}
	mapped, ok := loader.(*mapSchemaLoader)
	if !ok {
		return false
	}
	if len(source) != 0 {
		source[0] ^= 0xff
	}
	delete(files, key)
	ctx := context.Background()
	got, err := mapped.LoadSchemaWithLimit(ctx, key, limit)
	if limit > 0 && len(data) > limit {
		if got != nil || !errors.Is(err, ErrSchemaLimit) {
			return false
		}
	} else if err != nil || !bytes.Equal(got, data) || (got == nil) != (data == nil) {
		return false
	}
	if len(got) != 0 {
		got[0] ^= 0xff
	}
	again, err := loader.LoadSchema(ctx, key)
	return err == nil && bytes.Equal(again, data) && (again == nil) == (data == nil)
}

//rocq:ensures result claim=P-IMPORT-LOADER
func probeInvalidImportOrder(left, right string) bool {
	a, b := left+"/../a", right+"//b"
	expected := min(a, b)
	files := map[string][]byte{"valid/child.pwk": nil, a: nil, b: nil}
	bad, found := firstInvalidPath(files)
	loader, err := NewMapLoader(files)
	return found && bad == expected && loader == nil && errors.Is(err, errInvalidLoaderPath)
}

type importDripReader struct {
	source    []byte
	err       error
	cancel    context.CancelCauseFunc
	cause     error
	width     int
	retries   int
	calls     int
	read      int
	maxWindow int
}

func (r *importDripReader) Read(buffer []byte) (int, error) {
	r.calls++
	r.maxWindow = max(r.maxWindow, len(buffer))
	if r.retries > 0 {
		r.retries--
		return 0, nil
	}
	if r.cancel != nil {
		r.cancel(r.cause)
	}
	size := min(len(buffer), len(r.source), r.width)
	copy(buffer, r.source[:size])
	r.source = r.source[size:]
	r.read += size
	if len(r.source) == 0 {
		return size, r.err
	}
	return size, nil
}

//rocq:ensures result claim=P-IMPORT-LOADER
func probeImportRead(data []byte, estimate uint16, bound uint16, piece uint8, stalls uint8) bool {
	limit := int64(bound)
	reader := &importDripReader{source: data, width: int(piece) + 1, retries: int(stalls) % 4, err: io.EOF}
	got, err := readSchemaBytes(context.Background(), reader, int64(estimate), limit)
	if reader.maxWindow > schemaReadChunk || int64(reader.read) > limit+1 {
		return false
	}
	if int64(len(data)) > limit {
		return errors.Is(err, ErrSchemaLimit) && got == nil && reader.read == int(limit)+1
	}
	return err == nil && bytes.Equal(got, data) && reader.read == len(data)
}

func TestImportLoaderProbes(t *testing.T) {
	t.Parallel()
	for _, size := range []int{0, 1, 2, 63, 512, 4096, 65535, 65536, 65537} {
		data := bytes.Repeat([]byte{0xaa}, size)
		for _, limit := range []int{-1, 0, 1, size - 1, size, size + 1, math.MaxInt} {
			require.True(t, probeImportDetachment(data, limit), "detachment size=%d limit=%d", size, limit)
			require.True(t, probeImportDetachment(nil, limit), "detachment of nil data limit=%d", limit)
		}
		for _, limit := range []uint16{0, 1, 255, 65535} {
			for _, width := range []uint8{0, 7, 255} {
				require.True(t, probeImportRead(data, uint16(size), limit, width, 3), "read size=%d limit=%d width=%d", size, limit, width)
			}
		}
	}
	for _, s := range []string{"", "x", "../", "é", "a\u0090", "\xff"} {
		require.True(t, probeInvalidImportOrder(s, "a"), "invalid key ordering for %q first", s)
		require.True(t, probeInvalidImportOrder("z", s), "invalid key ordering for %q last", s)
	}
}

type importInvalidReader int

func (r importInvalidReader) Read(buffer []byte) (int, error) {
	if r < 0 {
		return -1, nil
	}
	return len(buffer) + 1, io.EOF
}

func TestImportReadFailure(t *testing.T) {
	t.Parallel()
	const body = "some data"
	for _, failure := range []error{io.ErrUnexpectedEOF, errors.Join(io.EOF, io.ErrUnexpectedEOF), io.EOF} {
		for _, cancelDuring := range []bool{false, true} {
			reader := &importDripReader{source: []byte(body), width: 3, err: failure}
			ctx, cancel := context.WithCancelCause(t.Context())
			if cancelDuring {
				reader.cancel, reader.cause = cancel, failure
			}
			got, err := readSchemaBytes(ctx, reader, 2, math.MaxInt64)
			cancel(nil)
			if !cancelDuring && !errors.Is(failure, io.ErrUnexpectedEOF) {
				require.NoError(t, err, "clean EOF")
				require.Equal(t, body, string(got), "clean EOF")
				continue
			}
			assert.ErrorIs(t, err, failure, "cancel=%t", cancelDuring)
			assert.Nil(t, got, "failure=%v cancel=%t", failure, cancelDuring)
			if cancelDuring {
				assert.Equal(t, 1, reader.calls, "reads after failure=%v", failure)
			}
		}
	}
	stalled := &importDripReader{retries: schemaEmptyReadLimit, err: io.EOF}
	got, err := readSchemaBytes(t.Context(), stalled, 0, 20)
	require.ErrorIs(t, err, io.ErrNoProgress)
	require.Nil(t, got)
	require.Equal(t, schemaEmptyReadLimit, stalled.calls)
	for _, reader := range []importInvalidReader{-1, 1} {
		got, err := readSchemaBytes(t.Context(), reader, 0, 20)
		assert.ErrorIs(t, err, errInvalidReadCount, "count %d", reader)
		assert.Nil(t, got, "count %d", reader)
	}
	got, err = readSchemaBytes(t.Context(), strings.NewReader(body), 2, 5)
	require.ErrorIs(t, err, ErrSchemaLimit)
	require.ErrorContains(t, err, "5 bytes")
	require.Nil(t, got)
}

func TestImportReadClosesFile(t *testing.T) {
	t.Parallel()
	root := t.TempDir()
	path := filepath.Join(root, "file")
	require.NoError(t, os.WriteFile(path, []byte("data"), 0o600))
	canceled, cancel := context.WithCancelCause(t.Context())
	cause := errors.New("stop")
	cancel(cause)
	for _, item := range []struct {
		ctx   context.Context
		path  string
		limit int64
		want  error
	}{
		{t.Context(), path, 4, nil},
		{t.Context(), path, 3, ErrSchemaLimit},
		{t.Context(), path, math.MaxInt64, nil},
		{t.Context(), root, 8, errNonRegularImport},
		{canceled, path, 4, cause},
	} {
		file, err := os.Open(item.path)
		require.NoError(t, err)
		handle, handleErr := file.SyscallConn()
		canInspect := handleErr == nil && handle.Control(func(uintptr) {}) == nil
		data, readErr := readSchemaFile(item.ctx, file, "file", item.limit)
		if item.want == nil {
			assert.NoError(t, readErr, "path=%q limit=%d", item.path, item.limit)
			assert.Equal(t, "data", string(data), "path=%q limit=%d", item.path, item.limit)
		} else {
			assert.ErrorIs(t, readErr, item.want, "path=%q limit=%d", item.path, item.limit)
			assert.Nil(t, data, "path=%q limit=%d", item.path, item.limit)
		}
		if canInspect {
			assert.Error(t, handle.Control(func(uintptr) {}), "read left the file handle open")
		}
	}
}

func TestImportLoaderAllocations(t *testing.T) {
	ctx := context.Background()
	body := bytes.Repeat([]byte("x"), 1<<16)
	reader := bytes.NewReader(body)
	var data []byte
	var err error
	reads := testing.AllocsPerRun(25, func() {
		reader.Reset(body)
		data, err = readSchemaBytes(ctx, reader, int64(len(body)), int64(len(body)))
	})
	require.NoError(t, err)
	require.True(t, bytes.Equal(data, body), "known-size read returned %d bytes", len(data))
	require.LessOrEqual(t, reads, float64(1), "known-size read allocations")
	for _, n := range []int{0, 1, 2, 8, 64, 256} {
		files := make(map[string][]byte, n+1)
		for i := range n {
			files[fmt.Sprintf("lib/%d.pwk", i)] = []byte("file")
		}
		var loader SchemaLoader
		valid := testing.AllocsPerRun(25, func() { loader, err = NewMapLoader(files) })
		require.NoError(t, err, "valid map size=%d", n)
		require.NotNil(t, loader, "valid map size=%d", n)
		require.LessOrEqual(t, valid, float64(n+8), "allocations for valid map size=%d", n)
		files["zzz//bad"] = nil
		invalid := testing.AllocsPerRun(25, func() { loader, err = NewMapLoader(files) })
		require.Nil(t, loader, "invalid map size=%d", n)
		require.ErrorIs(t, err, errInvalidLoaderPath, "invalid map size=%d", n)
		require.LessOrEqual(t, invalid, float64(5), "allocations for invalid map size=%d", n)
	}
	mapped := &mapSchemaLoader{files: map[string][]byte{"lib": body}}
	allocs := testing.AllocsPerRun(25, func() { data, err = mapped.LoadSchemaWithLimit(ctx, "lib", len(body)) })
	require.NoError(t, err)
	require.Equal(t, float64(1), allocs, "map snapshot allocations")
	require.True(t, bytes.Equal(data, body), "map snapshot returned %d bytes", len(data))
}
