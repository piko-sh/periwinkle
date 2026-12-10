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
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/parser"
)

func TestDigestFieldAttributes(t *testing.T) {
	t.Parallel()
	source := "package p\n\nschema s\n\n@root\ntype R record {\n\tA string @field_id(4)\n\tB uint32 @renamed_from(Old) @field_id(0)\n\tC bool\n}\n"
	definition, err := parser.Parse("digest.pwk", []byte(source))
	require.NoError(t, err)
	root := definition.Records[0]
	require.True(t, root.Fields[0].HasFieldID)
	require.Equal(t, uint32(4), root.Fields[0].FieldID)
	require.Empty(t, root.Fields[0].RenamedFrom)
	require.True(t, root.Fields[1].HasFieldID)
	require.Equal(t, uint32(0), root.Fields[1].FieldID)
	require.Equal(t, "Old", root.Fields[1].RenamedFrom)
	require.False(t, root.Fields[2].HasFieldID)

	formatted, err := parser.FormatContext(t.Context(), []byte(source), parser.ParseOptions{})
	require.NoError(t, err)
	require.Contains(t, string(formatted), "\tA string @field_id(4)\n")
	require.Contains(t, string(formatted), "\tB uint32 @field_id(0) @renamed_from(Old)\n")
	again, err := parser.FormatContext(t.Context(), formatted, parser.ParseOptions{})
	require.NoError(t, err)
	require.Equal(t, string(formatted), string(again))

	plain, err := parser.Parse("plain.pwk", []byte("package p\n\nschema s\n\n@root\ntype R record {\n\tA string\n}\n"))
	require.NoError(t, err)
	resolveSchema(t, plain)
	require.NotZero(t, plain.Fingerprint)
	require.Equal(t, plain.Fingerprint, func() [16]byte {
		pinned, pinnedErr := parser.Parse("pinned.pwk", []byte("package p\n\nschema s\n\n@root\ntype R record {\n\tA string @field_id(0)\n}\n"))
		require.NoError(t, pinnedErr)
		resolveSchema(t, pinned)
		require.Equal(t, plain.CompatibilityID, pinned.CompatibilityID)
		return pinned.Fingerprint
	}(), "digest attributes do not change the wire identity")
}

func TestDigestFieldAttributeErrors(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		attribute string
		message   string
	}{
		{"@field_id(1) @field_id(2)", "duplicate @field_id"},
		{"@field_id(-1)", "non-negative 32-bit"},
		{"@field_id(4294967296)", "non-negative 32-bit"},
		{"@field_id", "expected '('"},
		{"@field_id(x)", "field ID"},
		{"@field_id(1", "expected ')'"},
		{"@renamed_from(A) @renamed_from(B)", "duplicate @renamed_from"},
		{"@renamed_from", "expected '('"},
		{"@renamed_from(1)", "renamed_from field name"},
		{"@renamed_from(A", "expected ')'"},
	}
	for _, testCase := range testCases {
		t.Run(testCase.attribute, func(t *testing.T) {
			t.Parallel()
			source := "package p\n\nschema s\n\n@root\ntype R record {\n\tA string " + testCase.attribute + "\n}\n"
			_, err := parser.Parse("invalid.pwk", []byte(source))
			require.Error(t, err)
			require.Contains(t, err.Error(), testCase.message)
		})
	}
}
