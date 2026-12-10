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
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func TestParseEmitBlockAllOptionsAndFormatRoundTrip(t *testing.T) {
	t.Parallel()

	source := `package ast_pwk

schema template_ast

// Surface settings for Piko consumers.
emit { // header note
	encoder          true
	builder          false
	views            true
	decode           root          // root decode only

	// Disable cold paths.
	partial          false
	trusted          true
	accessors        bytes, pinned // unordered input gets canonicalised
	identity         false
	verify_on_encode false
	// trailing note
} // end emit

@root
type Document record {
	Name string
}
`

	parsed, err := Parse("template_ast.pwk", []byte(source))
	require.NoError(t, err)
	require.NotNil(t, parsed.Emit)

	assert.True(t, parsed.Emit.HasEncoder)
	assert.True(t, parsed.Emit.Encoder)
	assert.True(t, parsed.Emit.HasBuilder)
	assert.False(t, parsed.Emit.Builder)
	assert.True(t, parsed.Emit.HasViews)
	assert.True(t, parsed.Emit.Views)
	assert.Equal(t, schema.EmitDecodeRoot, parsed.Emit.Decode)
	assert.True(t, parsed.Emit.HasPartial)
	assert.False(t, parsed.Emit.Partial)
	assert.True(t, parsed.Emit.HasTrusted)
	assert.True(t, parsed.Emit.Trusted)
	assert.True(t, parsed.Emit.HasAccessors)
	assert.Equal(t, schema.EmitAccessorPinned|schema.EmitAccessorBytes, parsed.Emit.Accessors)
	assert.True(t, parsed.Emit.HasIdentity)
	assert.False(t, parsed.Emit.Identity)
	assert.True(t, parsed.Emit.HasVerifyOnEncode)
	assert.False(t, parsed.Emit.VerifyOnEncode)

	formatted, err := FormatContext(t.Context(), []byte(source), ParseOptions{})
	require.NoError(t, err)
	formattedText := string(formatted)
	assert.Contains(t, formattedText, "emit { // header note\n")
	assert.Contains(t, formattedText, "\taccessors        pinned, bytes // unordered input gets canonicalised\n")
	assert.Contains(t, formattedText, "\tverify_on_encode false\n")
	assert.Contains(t, formattedText, "\t// trailing note\n} // end emit\n")

	formattedAgain, err := FormatContext(t.Context(), formatted, ParseOptions{})
	require.NoError(t, err)
	assert.Equal(t, formattedText, string(formattedAgain), "Format must be idempotent")

	reparsed, err := Parse("formatted.pwk", formatted)
	require.NoError(t, err)
	require.NotNil(t, reparsed.Emit)
	assert.Equal(t, parsed.Emit.Encoder, reparsed.Emit.Encoder)
	assert.Equal(t, parsed.Emit.Builder, reparsed.Emit.Builder)
	assert.Equal(t, parsed.Emit.Views, reparsed.Emit.Views)
	assert.Equal(t, parsed.Emit.Decode, reparsed.Emit.Decode)
	assert.Equal(t, parsed.Emit.Partial, reparsed.Emit.Partial)
	assert.Equal(t, parsed.Emit.Trusted, reparsed.Emit.Trusted)
	assert.Equal(t, parsed.Emit.Accessors, reparsed.Emit.Accessors)
	assert.Equal(t, parsed.Emit.Identity, reparsed.Emit.Identity)
	assert.Equal(t, parsed.Emit.VerifyOnEncode, reparsed.Emit.VerifyOnEncode)
}

func TestParseEmitBlockVariantsAndContextualKeyword(t *testing.T) {
	t.Parallel()

	emptySource := "package demo_pwk\n\nschema demo\n\nemit {\n}\n\n@root\ntype emit record {\n\temit uint32\n}\n"
	parsed, err := Parse("empty.pwk", []byte(emptySource))
	require.NoError(t, err)
	require.NotNil(t, parsed.Emit)
	assert.False(t, parsed.Emit.HasEncoder)
	assert.Equal(t, schema.EmitDecodeDefault, parsed.Emit.Decode)
	require.Len(t, parsed.Records, 1)
	assert.Equal(t, "emit", parsed.Records[0].Name)

	formatted, err := FormatContext(t.Context(), []byte(emptySource), ParseOptions{})
	require.NoError(t, err)
	assert.Equal(t, emptySource, string(formatted))

	noEmitSource := "package demo_pwk\n\nschema demo\n\n@root\ntype Doc record {\n\tID uint32\n}\n"
	noEmit, err := Parse("plain.pwk", []byte(noEmitSource))
	require.NoError(t, err)
	assert.Nil(t, noEmit.Emit)

	testCases := []struct {
		name      string
		line      string
		decode    schema.EmitDecodeMode
		accessors schema.EmitAccessors
	}{
		{name: "decode none", line: "decode none", decode: schema.EmitDecodeNone},
		{name: "decode root", line: "decode root", decode: schema.EmitDecodeRoot},
		{name: "decode full", line: "decode full", decode: schema.EmitDecodeFull},
		{name: "accessors all", line: "accessors all", accessors: schema.EmitAccessorsAll},
		{name: "accessors none", line: "accessors none", accessors: 0},
		{name: "accessors all five", line: "accessors counts, iter, reference, bytes, pinned", accessors: schema.EmitAccessorsAll},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			src := "package demo_pwk\n\nschema demo\n\nemit {\n\t" + testCase.line + "\n}\n\n@root\ntype Doc record {\n\tID uint32\n}\n"
			got, parseErr := Parse("variant.pwk", []byte(src))
			require.NoError(t, parseErr)
			require.NotNil(t, got.Emit)
			assert.Equal(t, testCase.decode, got.Emit.Decode)
			assert.Equal(t, testCase.accessors, got.Emit.Accessors)
		})
	}
}

func TestParseEmitBlockRejectsInvalidSyntax(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name    string
		source  string
		message string
	}{
		{
			name:    "unknown key",
			source:  "package p\nschema s\nemit {\n\tdocs minimal\n}\n@root\ntype R record { ID uint32 }\n",
			message: `unknown emit option "docs"`,
		},
		{
			name:    "invalid bool value",
			source:  "package p\nschema s\nemit {\n\tencoder yes\n}\n@root\ntype R record { ID uint32 }\n",
			message: `invalid value "yes" for emit option "encoder"`,
		},
		{
			name:    "missing bool value",
			source:  "package p\nschema s\nemit {\n\tencoder\n}\n@root\ntype R record { ID uint32 }\n",
			message: `expected true or false for emit option "encoder"`,
		},
		{
			name:    "invalid decode mode",
			source:  "package p\nschema s\nemit {\n\tdecode partial\n}\n@root\ntype R record { ID uint32 }\n",
			message: `invalid value "partial" for emit option "decode"`,
		},
		{
			name:    "unknown accessor family",
			source:  "package p\nschema s\nemit {\n\taccessors pinned, bogus\n}\n@root\ntype R record { ID uint32 }\n",
			message: `unknown accessor family "bogus"`,
		},
		{
			name:    "combine all with family",
			source:  "package p\nschema s\nemit {\n\taccessors all, pinned\n}\n@root\ntype R record { ID uint32 }\n",
			message: `cannot combine "all" with other accessor families`,
		},
		{
			name:    "combine family with none",
			source:  "package p\nschema s\nemit {\n\taccessors pinned, none\n}\n@root\ntype R record { ID uint32 }\n",
			message: `cannot combine "none" with other accessor families`,
		},
		{
			name:    "duplicate accessor family",
			source:  "package p\nschema s\nemit {\n\taccessors pinned, pinned\n}\n@root\ntype R record { ID uint32 }\n",
			message: `duplicate accessor family "pinned"`,
		},
		{
			name:    "trailing comma in accessors",
			source:  "package p\nschema s\nemit {\n\taccessors pinned,\n\tviews true\n}\n@root\ntype R record { ID uint32 }\n",
			message: "expected accessor family",
		},
		{
			name:    "duplicate key",
			source:  "package p\nschema s\nemit {\n\tbuilder false\n\tbuilder true\n}\n@root\ntype R record { ID uint32 }\n",
			message: `duplicate emit option "builder"`,
		},
		{
			name:    "duplicate emit block",
			source:  "package p\nschema s\nemit {\n\tbuilder false\n}\nemit {\n\tviews true\n}\n@root\ntype R record { ID uint32 }\n",
			message: "duplicate emit block",
		},
		{
			name:    "emit block after declaration",
			source:  "package p\nschema s\n@root\ntype R record { ID uint32 }\nemit {\n\tbuilder false\n}\n",
			message: "emit block must appear before type declarations",
		},
	}

	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			_, err := Parse("invalid.pwk", []byte(testCase.source))
			require.ErrorIs(t, err, ErrSyntax)
			assert.ErrorContains(t, err, testCase.message)
		})
	}
}

func TestUnknownEmitOptionDiagnosticIsBounded(t *testing.T) {
	t.Parallel()
	key := "k" + strings.Repeat("x", 4000)
	source := "package p\nschema s\nemit {\n\t" + key + " true\n}\n@root\ntype R record { ID uint32 }\n"
	_, err := ParseContext(t.Context(), "emit.pwk", []byte(source), ParseOptions{})
	var parseError *ParseError
	require.ErrorAs(t, err, &parseError)
	require.NotEmpty(t, parseError.Diagnostics)
	message := parseError.Diagnostics[0].Message
	require.Contains(t, message, "unknown emit option")
	require.Contains(t, message, "(truncated)")
	require.Less(t, len(message), 256)
}
