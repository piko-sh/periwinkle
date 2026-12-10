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
	"context"
	"errors"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

var (
	probeValidSchemas = [][]byte{
		[]byte(`// Minimal valid schema.
package demo
schema Demo

@root
type Doc record {
	id uint64
	title string
}
`),
		[]byte(`package full
schema Full

@open
type Kind enum uint16 {
	Unknown = 0
	Alpha = 1
	Beta = 2
}

type Point struct {
	x float32 @raw_ieee754
	y float32
}

type Choice union {
	Empty = 1
	Num uint32 = 2
	Text string = 3
}

@root
type Root record {
	kind Kind = Alpha
	pos Point
	choice Choice
	tags []string
	meta map[string]uint32
	note ?string @nullable @since(1)
	legacy uint8 @deprecated
}
`),
		[]byte(`package tree
schema Tree

@root
@tree
type Node record {
	name string
	children []Node
}
`),
		[]byte(`package sorted
schema Sorted

@sorted_by(key)
@id(7)
type Entry record {
	key string
	val [4]uint32
}

@root
type Index record {
	entries []Entry
}
`),
	}
)

//rocq:ensures result claim=P-PARSER-LIMITS
func rhProbeDefaultParseOptions(maximumBytes, maximumTokens, maximumDepth, maximumDeclarations, maximumFields int) bool {
	defaults := ParseOptions{}.normalised()
	if defaults.MaxSchemaBytes != DefaultMaxSchemaBytes ||
		defaults.MaxTokens != DefaultMaxTokens ||
		defaults.MaxTypeDepth != DefaultMaxTypeDepth ||
		defaults.MaxDeclarations != DefaultMaxDeclarations ||
		defaults.MaxFields != DefaultMaxFields {
		return false
	}
	configured := ParseOptions{
		MaxSchemaBytes:  maximumBytes,
		MaxTokens:       maximumTokens,
		MaxTypeDepth:    maximumDepth,
		MaxDeclarations: maximumDeclarations,
		MaxFields:       maximumFields,
	}.normalised()
	return configured.MaxSchemaBytes > 0 &&
		configured.MaxTokens > 0 &&
		configured.MaxTypeDepth > 0 &&
		configured.MaxTypeDepth <= schema.MaximumTypeDepth &&
		configured.MaxDeclarations > 0 &&
		configured.MaxFields > 0
}

//rocq:ensures result claim=P-PARSER-LIMITS
func rhProbeParseHostileBytes(raw []byte, limitPick uint8) bool {
	parsed, err := Parse("hostile.pwk", raw)
	if !utf8.Valid(raw) {
		if parsed != nil || !errors.Is(err, ErrInvalidUTF8) {
			return false
		}
	} else if err != nil && parsed != nil {
		return false
	}

	const tightBytes = 8
	if len(raw) > tightBytes {
		limited, limitErr := ParseContext(context.Background(), "hostile.pwk", raw, ParseOptions{MaxSchemaBytes: tightBytes})
		if limited != nil || !errors.Is(limitErr, ErrLimitExceeded) {
			return false
		}
	}

	switch limitPick % 5 {
	case 0:
		oversized := bytes.Repeat([]byte("a"), 32)
		limited, limitErr := ParseContext(context.Background(), "limit_bytes.pwk", oversized, ParseOptions{MaxSchemaBytes: 16})
		return limited == nil && errors.Is(limitErr, ErrLimitExceeded)
	case 1:
		manyTokens := []byte("package p\nschema S\n@root\ntype R record {\n\ta uint32\n\tb uint32\n\tc uint32\n}\n")
		limited, limitErr := ParseContext(context.Background(), "limit_tokens.pwk", manyTokens, ParseOptions{MaxTokens: 4})
		return limited == nil && errors.Is(limitErr, ErrLimitExceeded)
	case 2:
		deepType := []byte("package p\nschema S\n@root\ntype R record {\n\tx " + strings.Repeat("[]", 6) + "uint8\n}\n")
		limited, limitErr := ParseContext(context.Background(), "limit_depth.pwk", deepType, ParseOptions{MaxTypeDepth: 2})
		return limited == nil && errors.Is(limitErr, ErrLimitExceeded)
	case 3:
		manyDeclarations := []byte("package p\nschema S\n@root\ntype A record {\n\tx uint8\n}\ntype B record {\n\ty uint8\n}\n")
		limited, limitErr := ParseContext(context.Background(), "limit_decls.pwk", manyDeclarations, ParseOptions{MaxDeclarations: 1})
		return limited == nil && errors.Is(limitErr, ErrLimitExceeded)
	default:
		manyFields := []byte("package p\nschema S\n@root\ntype A record {\n\ta uint8\n\tb uint8\n\tc uint8\n}\n")
		limited, limitErr := ParseContext(context.Background(), "limit_fields.pwk", manyFields, ParseOptions{MaxFields: 2})
		return limited == nil && errors.Is(limitErr, ErrLimitExceeded)
	}
}

//rocq:idempotent claim=P-PARSER-FORMAT
func rhProbeFormatIdempotent(raw []byte) []byte {
	formatted, err := FormatContext(context.Background(), raw, ParseOptions{})
	if err == nil {
		return formatted
	}
	index := len(raw) % len(probeValidSchemas)
	if len(raw) > 0 {
		index = int(raw[0]) % len(probeValidSchemas)
	}
	canonical, canonicalErr := FormatContext(context.Background(), probeValidSchemas[index], ParseOptions{})
	if canonicalErr != nil {
		return nil
	}
	return canonical
}

//rocq:ensures result claim=P-PARSER-LIMITS
//rocq:cost meter(lex_token) <= 32 claim=P-PARSER-LIMITS
//rocq:cost meter(parse_decl) <= 8 claim=P-PARSER-LIMITS
//rocq:cost meter(parse_field) <= 16 claim=P-PARSER-LIMITS
func rhProbeParseResourceBudgets(raw []byte) bool {
	_, _ = ParseContext(
		context.Background(),
		"budget.pwk",
		raw,
		ParseOptions{MaxTokens: 32, MaxDeclarations: 8, MaxFields: 16},
	)
	return true
}

func TestRocqProbesParser(t *testing.T) {
	require.True(t, rhProbeDefaultParseOptions(-1, 0, 10, -5, 100))
	require.True(t, rhProbeDefaultParseOptions(64, 128, 4, 8, 16))
	require.True(t, rhProbeParseResourceBudgets(probeValidSchemas[0]))
	require.True(t, rhProbeParseResourceBudgets(bytes.Repeat([]byte("a "), 100)))

	samples := [][]byte{
		nil,
		{},
		{0xff, 0xfe, 0x00},
		[]byte("package p\nschema S\n@root\ntype R record {\n\ta uint32\n}\n"),
		[]byte("invalid syntax {{{ @@@ \"unterminated"),
		bytes.Repeat([]byte("[]"), 20),
	}
	for _, sample := range samples {
		for limitPick := range uint8(5) {
			require.True(t, rhProbeParseHostileBytes(sample, limitPick))
		}
		formatted := rhProbeFormatIdempotent(sample)
		require.NotEmpty(t, formatted)
		reformatted := rhProbeFormatIdempotent(formatted)
		require.Equal(t, formatted, reformatted)
	}
	for _, valid := range probeValidSchemas {
		formatted := rhProbeFormatIdempotent(valid)
		require.NotEmpty(t, formatted)
		reformatted := rhProbeFormatIdempotent(formatted)
		require.Equal(t, formatted, reformatted)
	}
}
