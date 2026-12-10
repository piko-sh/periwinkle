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

package parser_test

import (
	"errors"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

func TestOverflowingIntegerDiagnosticIsBounded(t *testing.T) {
	t.Parallel()

	digits := strings.Repeat("9", 64<<10)
	testCases := []struct {
		name string
		body string
	}{
		{name: "array_length", body: "\tX [" + digits + "]uint8\n"},
		{name: "since_epoch", body: "\tX uint8 @since(" + digits + ")\n"},
		{name: "negative_default", body: "\tX int64 = -" + digits + "\n"},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			source := "package b\n\nschema a\n\n@root\ntype R record {\n" + testCase.body + "}\n"
			_, err := parser.Parse("overflow.pwk", []byte(source))
			require.Error(t, err)
			assert.True(t, errors.Is(err, parser.ErrSyntax))
			assert.Contains(t, err.Error(), "(truncated)")
			assert.Less(t, len(err.Error()), 1024)
		})
	}
}

func TestUnknownAttributeDiagnosticIsBounded(t *testing.T) {
	t.Parallel()

	name := strings.Repeat("a", 2048)
	source := "package b\n\nschema a\n\n@" + name + "\ntype R record {\n\tX uint8 @" + name + "\n}\n"
	_, err := parser.Parse("attribute.pwk", []byte(source))
	require.Error(t, err)
	assert.True(t, errors.Is(err, parser.ErrSyntax))
	assert.Less(t, len(err.Error()), 2048)
}

func TestSignedLiteralKeepsItsNumberOnTheMinusLine(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name   string
		body   string
		accept bool
	}{
		{name: "adjacent", body: "type R record {\n\tX int8 = -5\n}\n", accept: true},
		{name: "spaced", body: "type R record {\n\tX int8 = - 5\n}\n", accept: true},
		{name: "enum value", body: "type E enum int8 {\n\tA = - 1\n}\n", accept: true},
		{name: "default across lines", body: "type R record {\n\tX int8 = -\n\n\n5\n}\n"},
		{name: "float default across lines", body: "type R record {\n\tX float64 = -\n1.5\n}\n"},
		{name: "default comment", body: "type R record {\n\tX int8 = - // c\n\t\t5\n}\n"},
		{name: "enum comment", body: "type E enum int8 {\n\tA = - // keep me\n\t\t1\n}\n"},
		{name: "end of file", body: "type E enum int8 {\n\tA = -"},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			source := []byte("package b\n\nschema a\n\n" + testCase.body)
			_, err := parser.Parse("signed.pwk", source)
			if testCase.accept {
				require.NoError(t, err)
				return
			}
			require.ErrorIs(t, err, parser.ErrSyntax)
			assert.Contains(t, err.Error(), "expected number on the same line as '-'")
			_, err = parser.FormatContext(t.Context(), source, parser.ParseOptions{})
			require.ErrorIs(t, err, parser.ErrSyntax, "Format must not drop the comment silently")
		})
	}
}

func TestOutOfRangeLiteralsShareOneCode(t *testing.T) {
	t.Parallel()
	for _, body := range []string{
		"\tX float64 = 1e999\n",
		"\tX float64 = -1e999\n",
		"\tX uint64 = 99999999999999999999999999\n",
		"\tX int64 = -99999999999999999999999999\n",
	} {
		source := "package b\n\nschema a\n\n@root\ntype R record {\n" + body + "}\n"
		_, err := parser.Parse("range.pwk", []byte(source))
		var parseError *parser.ParseError
		require.ErrorAs(t, err, &parseError, body)
		require.Len(t, parseError.Diagnostics, 1, body)
		assert.Equal(t, schema.CodeInvalidNumericLiteral, parseError.Diagnostics[0].Code, body)
		assert.Contains(t, parseError.Diagnostics[0].Message, "is outside the", body)
	}
}
