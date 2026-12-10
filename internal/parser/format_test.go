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

package parser

import (
	"bytes"
	"math"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestFormatterReserve(t *testing.T) {
	t.Parallel()
	var missing *formatter
	require.False(t, missing.reserve(0))
	testCases := []struct {
		name  string
		limit int
		count int
		fits  bool
	}{
		{name: "negative limit refuses everything", limit: math.MinInt},
		{name: "zero limit refuses the existing byte", limit: 0},
		{name: "limit equal to the buffer", limit: 1, fits: true},
		{name: "request up to the limit", limit: 2, count: 1, fits: true},
		{name: "negative request", limit: 2, count: -1},
		{name: "request that would overflow", limit: math.MaxInt, count: math.MaxInt},
		{name: "largest request that fits", limit: math.MaxInt, count: math.MaxInt - 1, fits: true},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			output := formatter{buffer: []byte("a"), limit: testCase.limit}
			require.Equal(t, testCase.fits, output.reserve(testCase.count))
			require.Equal(t, !testCase.fits, output.stopped)
			require.Equal(t, testCase.fits, output.reserve(0))
			require.Equal(t, []byte("a"), output.buffer)
		})
	}
}

func TestFormatStringDefault(t *testing.T) {
	t.Parallel()
	const literal = "café\u00a0🌷\u2028\u200b\x00\x07\b\f\v"
	source := []byte("package p\nschema Demo\n@root\ntype Root record {\nTitle string = \"" +
		literal + "\\n\\r\\t\\\"\\\\\"\n}\n")
	formatted, err := FormatContext(t.Context(), source, ParseOptions{})
	require.NoError(t, err)
	parsed, err := ParseContext(t.Context(), "demo.pwk", formatted, ParseOptions{})
	require.NoError(t, err)
	require.Equal(t, literal+"\n\r\t\"\\", parsed.Records[0].Fields[0].Default.StringValue)
	repeated, err := FormatContext(t.Context(), formatted, ParseOptions{})
	require.NoError(t, err)
	require.Equal(t, formatted, repeated)
	truncated, err := FormatContext(t.Context(), source, ParseOptions{MaxFormattedBytes: len(formatted) - 8})
	require.ErrorIs(t, err, ErrLimitExceeded)
	require.Nil(t, truncated)
}

func TestFormatKeepsEveryComment(t *testing.T) {
	t.Parallel()
	source := []byte("// file\npackage b // package\n// schema\nschema a // schema line\n\n" +
		"// enum\ntype E enum int8 { // open\n\t// before\n\tA = -1 // value\n\t// trailing\n} // close\n\n" +
		"@root // attribute\ntype R record {\n\tX int8 = -5 // default \"quoted\"\n\tY string = \"// not a comment\" // real\n} // end\n// eof\n")
	formatted, err := FormatContext(t.Context(), source, ParseOptions{})
	require.NoError(t, err)
	want := []string{
		"// file", "// package", "// schema", "// schema line", "// enum", "// open", "// before", "// value",
		"// trailing", "// close", "// attribute", "// default \"quoted\"", "// real", "// end", "// eof",
	}
	for _, comment := range want {
		require.Equal(t, 1, bytes.Count(formatted, []byte(comment+"\n")), "comment %q in:\n%s", comment, formatted)
	}
	require.Equal(t, len(want)+1, bytes.Count(formatted, []byte("//")), "only the string literal adds a //:\n%s", formatted)
}
