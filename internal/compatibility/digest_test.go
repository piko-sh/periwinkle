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

package compatibility_test

import (
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	"piko.sh/periwinkle/internal/schema"
)

func digestSchema(fields string) string {
	return "package ledger_pwk\n\nschema ledger\n\ntype Money struct {\n\tUnits int64\n}\n\n" +
		"type Kind enum uint8 {\n\tZero = 0\n\tOne  = 1\n}\n\n@root\ntype Entry record {\n" + fields + "}\n"
}

func digestCodes(diagnostics []schema.Diagnostic, code string) []schema.Diagnostic {
	var matching []schema.Diagnostic
	for _, diagnostic := range diagnostics {
		if diagnostic.Code == code {
			matching = append(matching, diagnostic)
		}
	}
	return matching
}

func TestVetRejectsSharedDigestFieldIDs(t *testing.T) {
	t.Parallel()
	definition := parseLineageSchema(t, "ids.pwk", digestSchema("\tA string\n\tB string @field_id(0)\n"))
	diagnostics := digestCodes(compatibility.Vet(definition), schema.CodeDigestIdentity)
	require.Len(t, diagnostics, 1)
	require.Contains(t, diagnostics[0].Message, "share logical digest ID 0")

	pinned := parseLineageSchema(t, "pinned.pwk", digestSchema("\tA string @field_id(7)\n\tB string\n"))
	require.Empty(t, digestCodes(compatibility.Vet(pinned), schema.CodeDigestIdentity))
}

func TestCheckRejectsChangedDigestFieldID(t *testing.T) {
	t.Parallel()
	published := parseLineageSchema(t, "old.pwk", digestSchema("\tA string\n\tB uint32\n"))
	same := parseLineageSchema(t, "same.pwk", digestSchema("\tA string\n\tB uint32 @field_id(1)\n"))
	require.Empty(t, compatibility.Check(published, same))
	moved := parseLineageSchema(t, "moved.pwk", digestSchema("\tA string\n\tB uint32 @field_id(9)\n"))
	issues := compatibility.Check(published, moved)
	require.Len(t, issues, 1)
	require.Equal(t, schema.CodeDigestIdentity, issues[0].Code)

	inserted := parseLineageSchema(t, "inserted.pwk", digestSchema("\tA string\n\tNew string @since(1)\n\tB uint32\n"))
	require.Empty(t, compatibility.Check(published, inserted), "an @since field declared mid-record keeps the other IDs")
}

func TestVetDigestRejectsDeprecatedNonzeroDefault(t *testing.T) {
	t.Parallel()
	definition := parseLineageSchema(t, "defaults.pwk", digestSchema(
		"\tA uint32 = 5 @deprecated\n\tB uint32 = 0 @deprecated\n\tC bool = false @deprecated\n\tD Kind = Zero @deprecated\n"+
			"\tE Kind = One @deprecated\n\tF float64 = 0 @deprecated\n\tG uint32 = 7\n"))
	diagnostics := compatibility.VetDigest(definition)
	require.Len(t, diagnostics, 2)
	for _, diagnostic := range diagnostics {
		require.Equal(t, schema.CodeDigestDeprecatedDefault, diagnostic.Code)
	}
	require.Contains(t, diagnostics[0].Message, "Entry.A")
	require.Contains(t, diagnostics[1].Message, "Entry.E")
	require.Nil(t, compatibility.VetDigest(nil))
}

func TestVetLineageDigestIdentity(t *testing.T) {
	t.Parallel()
	revision := func(version uint32, fields string) schema.LineageRevision {
		return schema.LineageRevision{Version: version, Schema: parseLineageSchema(t, "v.pwk", digestSchema(fields))}
	}
	testCases := []struct {
		name     string
		v1, v2   string
		message  string
		errors   int
		warnings int
	}{
		{"reuse for another kind", "\tA string\n\tB uint32\n", "\tA string\n\tB Money\n", "different value kind", 1, 0},
		{"reuse for another name", "\tA string\n\tB uint32\n", "\tA string\n\tC uint32\n", "@renamed_from(B)", 1, 0},
		{"declared rename", "\tA string\n\tB uint32\n", "\tA string\n\tC uint32 @renamed_from(B)\n", "", 0, 0},
		{"retired ID reused", "\tA string\n\tB uint32\n\tC string\n", "\tA string\n\tC string\n", "reuses logical digest ID 1", 1, 1},
		{"pinned after a removal", "\tA string\n\tB uint32\n\tC string\n", "\tA string\n\tC string @field_id(2)\n", "", 0, 0},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			revisions := []schema.LineageRevision{revision(1, testCase.v1), revision(2, testCase.v2)}
			without := compatibility.VetLineage(revisions)
			require.Empty(t, digestCodes(without, schema.CodeDigestIdentity), "digest checks run only with digests enabled")
			diagnostics := digestCodes(compatibility.VetLineage(revisions, compatibility.WithLineageEmitDigest(true)), schema.CodeDigestIdentity)
			errors, warnings := 0, 0
			for _, diagnostic := range diagnostics {
				if diagnostic.Severity == schema.SeverityWarning {
					warnings++
					continue
				}
				errors++
				require.True(t, strings.Contains(diagnostic.Message, testCase.message), diagnostic.Message)
			}
			require.Equal(t, testCase.errors, errors, "%v", diagnostics)
			require.Equal(t, testCase.warnings, warnings, "%v", diagnostics)
		})
	}
}

func TestDigestNodeShape(t *testing.T) {
	t.Parallel()
	definition := parseLineageSchema(t, "shapes.pwk", `package shapes_pwk

schema shapes

type Kind enum uint8 {
	Zero = 0
}

type Point struct {
	X int32
}

type Choice union {
	Empty = 1
}

@dag
type Graph record {
	Next []Graph
}

type Plain record {
	Name string
}

@root
type Root record {
	A bool
	B uint16
	C float32
	D float64 @raw_ieee754
	E string
	F []byte
	G [4]uint8
	H [2]int16
	I []Plain
	J map[string]?Kind
	K Point
	L Choice
	M ?Graph
	N Plain
	O float32 @raw_ieee754
}
`)
	root, ok := definition.RootRecord()
	require.True(t, ok)
	var shapes []string
	for index := range root.Fields {
		field := &root.Fields[index]
		shapes = append(shapes, schema.DigestNodeShape(definition, &field.Type, field.RawIEEE754))
	}
	require.Equal(t, []string{
		"bool", "int", "float", "raw64", "string", "bytes", "bytes", "list<int>", "list<record>", "map<int>",
		"record", "tagged", "link", "record", "raw32",
	}, shapes)
	require.Equal(t, "none", schema.DigestNodeShape(definition, nil, false))
}
