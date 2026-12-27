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

//rocq:generator *bufio.Writer generateDiffBuffer inputs=all
package main

import (
	"bufio"
	"bytes"
	"context"
	"io"
	"math"
	"slices"
	"strconv"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestWriteUnifiedDiffLineEndings(t *testing.T) {
	t.Parallel()
	for _, test := range []struct{ before, after, hunk string }{
		{"a\nb", "a\nb\n", "@@ -2,1 +2,1 @@\n-b\n\\ No newline at end of file\n+b\n"},
		{"a\n", "a", "@@ -1,1 +1,1 @@\n-a\n+a\n\\ No newline at end of file\n"},
		{"", "one\n", "@@ -0,0 +1,1 @@\n+one\n"},
		{"one\nkeep\n", "keep\n", "@@ -1,1 +0,0 @@\n-one\n"},
		{"a\nkeep", "b\nkeep", "@@ -1,1 +1,1 @@\n-a\n+b\n"},
	} {
		var output bytes.Buffer
		require.NoError(t, writeUnifiedDiff(t.Context(), &output, "x", []byte(test.before), []byte(test.after), true))
		require.Equal(t, "--- a/x\n+++ b/x\n"+test.hunk, output.String())
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	require.ErrorIs(t, writeUnifiedDiff(ctx, io.Discard, "x", []byte("one"), []byte("two"), true), context.Canceled)
}

func TestWriteUnifiedDiffMissingFile(t *testing.T) {
	t.Parallel()
	var output bytes.Buffer
	require.NoError(t, writeUnifiedDiff(t.Context(), &output, "dir/x.go", nil, []byte("one\n"), false))
	require.Equal(t, "--- /dev/null\n+++ b/dir/x.go\n@@ -0,0 +1,1 @@\n+one\n", output.String())
}

func generateDiffBuffer(small bool) *bufio.Writer {
	if small {
		return bufio.NewWriterSize(io.Discard, 1)
	}
	return bufio.NewWriter(io.Discard)
}

func TestCLIDiffCancellation(t *testing.T) {
	t.Parallel()
	for _, size := range []int{1, 8192} {
		ctx, cancel := context.WithCancel(t.Context())
		writer := &cancelOnLineageWrite{cancel: cancel}
		err := writeUnifiedDiff(ctx, writer, "out", []byte("old"), bytes.Repeat([]byte{'a'}, size), true)
		cancel()
		assert.ErrorIs(t, err, context.Canceled, "size=%d", size)
		assert.NotZero(t, writer.writes, "size=%d", size)
	}
}

//rocq:ensures result claim=P-FS-CONFINED
func probeCLIDiff(old, next []byte) bool {
	before, after := slices.Collect(bytes.Lines(old)), slices.Collect(bytes.Lines(next))
	prefix := 0
	for len(before) > 0 && len(after) > 0 && bytes.Equal(before[0], after[0]) && bytes.HasSuffix(before[0], []byte{'\n'}) {
		prefix++
		before, after = before[1:], after[1:]
	}
	for len(before) > 0 && len(after) > 0 && bytes.Equal(before[len(before)-1], after[len(after)-1]) {
		before, after = before[:len(before)-1], after[:len(after)-1]
	}
	actual, removed, added := changedLines(context.Background(), old, next)
	return actual == prefix && matchesDiffSide(prefix, removed, before) && matchesDiffSide(prefix, added, after)
}

func matchesDiffSide(prefix int, data []byte, want [][]byte) bool {
	start, count := hunkRange(prefix, data)
	if len(want) == 0 {
		return len(data) == 0 && start == prefix && count == 0
	}
	return start == prefix+1 && count == len(want) && bytes.Equal(data, bytes.Join(want, nil)) && &data[0] == &want[0][0]
}

func TestCLIDiffModel(t *testing.T) {
	t.Parallel()
	lines := []string{"", "a", "a\n", "\n", "a\r\n", "é\n", "a\nb", "\n\n", "\x00", "\x00\n"}
	for i, old := range lines {
		t.Run(strconv.Itoa(i), func(t *testing.T) {
			for _, next := range lines {
				for _, prefix := range []string{"", "a\n", "\n\n"} {
					for _, suffix := range []string{"", "\nb\n", "\nb"} {
						require.True(t, probeCLIDiff([]byte(prefix+old+suffix), []byte(prefix+next+suffix)), "prefix=%q before=%q after=%q suffix=%q", prefix, old, next, suffix)
					}
				}
			}
		})
	}
}

func TestCLIDiffWriteFaults(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	assert.ErrorIs(t, writeChangedLines(ctx, bufio.NewWriter(io.Discard), '+', []byte("x")), context.Canceled)
	for _, input := range []struct {
		label    string
		capacity int
		prime    bool
	}{
		{label: "marker", capacity: 1, prime: true},
		{label: "text", capacity: 1},
		{label: "missing newline marker", capacity: 2},
	} {
		stream := &outputReceipt{mode: 6}
		writer := bufio.NewWriterSize(stream, input.capacity)
		if input.prime {
			require.NoError(t, writer.WriteByte('p'))
		}
		err := writeChangedLines(t.Context(), writer, '+', []byte("x"))
		assert.ErrorIs(t, err, io.ErrClosedPipe, input.label)
		assert.Equal(t, 1, stream.calls, input.label)
	}
}

func TestCLIDiffBoundaries(t *testing.T) {
	for _, test := range []struct {
		prefix       int
		text         string
		start, count int
	}{
		{0, "", 0, 0},
		{math.MaxInt, "", math.MaxInt, 0},
		{math.MaxInt, "x", math.MaxInt, 1},
		{math.MaxInt - 1, "x\ny", math.MaxInt, 2},
		{1, "first\nsecond\n", 2, 2},
	} {
		start, count := hunkRange(test.prefix, []byte(test.text))
		assert.Equal(t, test.start, start, "start for prefix=%d text=%q", test.prefix, test.text)
		assert.Equal(t, test.count, count, "count for prefix=%d text=%q", test.prefix, test.text)
	}
	for i, data := range [][]byte{nil, {}, []byte("x"), bytes.Repeat([]byte{'a'}, 1<<16), bytes.Repeat([]byte{'\n'}, 1<<16), bytes.Repeat([]byte("abcd\n"), 1<<14)} {
		var start, count int
		allocations := testing.AllocsPerRun(25, func() { start, count = hunkRange(3, data) })
		assert.Zero(t, allocations, "case=%d", i)
		assert.Equal(t, len(slices.Collect(bytes.Lines(data))), count, "case=%d", i)
		assert.Equal(t, 3+min(1, len(data)), start, "case=%d", i)
	}
}
