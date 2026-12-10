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
	"bytes"
	"context"
	"io"
	"testing"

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
