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

package periwinkle_test

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle"
)

func TestSchemaDeclarations(t *testing.T) {
	t.Parallel()

	const source = `package symbols_pwk

schema symbols

type Status enum uint8 {
	Unknown = 0
	Active  = 1
}

type Point struct {
	X int32
	Y int32
}

type Payload union {
	Empty       = 0
	Text string = 1
	At   Point  = 2
}

@root
type Event record {
	ID      uint64
	Status  Status
	Payload Payload
}
`
	parsed, err := periwinkle.ParseNamed("symbols.pwk", []byte(source))
	require.NoError(t, err)

	declarations := parsed.Declarations()
	require.Len(t, declarations, 4)

	assert.Equal(t, "Status", declarations[0].Name)
	assert.Equal(t, periwinkle.DeclarationEnum, declarations[0].Kind)
	assert.Equal(t, "enum", declarations[0].Kind.String())
	assert.False(t, declarations[0].IsRoot)
	assert.Equal(t, "symbols.pwk", declarations[0].Position.File)
	assert.Equal(t, 5, declarations[0].Position.Line)
	require.Len(t, declarations[0].Members, 2)
	assert.Equal(t, "Unknown", declarations[0].Members[0].Name)
	assert.Equal(t, "uint8", declarations[0].Members[0].TypeName)
	assert.Equal(t, 6, declarations[0].Members[0].Position.Line)

	assert.Equal(t, "Point", declarations[1].Name)
	assert.Equal(t, periwinkle.DeclarationStruct, declarations[1].Kind)
	assert.Equal(t, "struct", declarations[1].Kind.String())
	assert.Equal(t, 10, declarations[1].Position.Line)
	require.Len(t, declarations[1].Members, 2)
	assert.Equal(t, "X", declarations[1].Members[0].Name)
	assert.Equal(t, "int32", declarations[1].Members[0].TypeName)

	assert.Equal(t, "Payload", declarations[2].Name)
	assert.Equal(t, periwinkle.DeclarationUnion, declarations[2].Kind)
	assert.Equal(t, "union", declarations[2].Kind.String())
	assert.Equal(t, 15, declarations[2].Position.Line)
	require.Len(t, declarations[2].Members, 3)
	assert.Equal(t, "Empty", declarations[2].Members[0].Name)
	assert.Empty(t, declarations[2].Members[0].TypeName)
	assert.Equal(t, "Text", declarations[2].Members[1].Name)
	assert.Equal(t, "string", declarations[2].Members[1].TypeName)

	assert.Equal(t, "Event", declarations[3].Name)
	assert.Equal(t, periwinkle.DeclarationRecord, declarations[3].Kind)
	assert.Equal(t, "record", declarations[3].Kind.String())
	assert.True(t, declarations[3].IsRoot)
	assert.Equal(t, 21, declarations[3].Position.Line)
	require.Len(t, declarations[3].Members, 3)
	assert.Equal(t, "ID", declarations[3].Members[0].Name)
	assert.Equal(t, "uint64", declarations[3].Members[0].TypeName)

	declarations[0].Name = "Mutated"
	declarations[0].Members[0].Name = "MutatedMember"
	fresh := parsed.Declarations()
	assert.Equal(t, "Status", fresh[0].Name)
	assert.Equal(t, "Unknown", fresh[0].Members[0].Name)

	var nilSchema *periwinkle.Schema
	assert.Nil(t, nilSchema.Declarations())
	assert.Equal(t, "unknown", periwinkle.DeclarationKind(99).String())
}

func TestSchemaDeclarationsSortByFileThenLine(t *testing.T) {
	t.Parallel()

	loader := newMapLoader(t, map[string][]byte{
		"b/second.pwk": []byte("package p\nschema second\n\ntype Second struct { X uint32 }\n"),
		"a/first.pwk":  []byte("package p\nschema first\n\ntype First struct { X uint32 }\n"),
	})
	source := "package p\nschema entry\nimport \"b/second.pwk\"\nimport \"a/first.pwk\"\n\n@root\ntype Root record {\n\tA First\n\tB Second\n}\n"
	parsed, err := periwinkle.ParseNamed("main.pwk", []byte(source), periwinkle.WithImportLoader(loader))
	require.NoError(t, err)

	declarations := parsed.Declarations()
	files := make([]string, 0, len(declarations))
	for _, declaration := range declarations {
		files = append(files, declaration.Position.File)
	}
	assert.Equal(t, []string{"a/first.pwk", "b/second.pwk", "main.pwk"}, files)
}

func BenchmarkSchemaDeclarations(b *testing.B) {
	const source = `package decl_pwk

schema decl

type Status enum uint8 {
	OK = 0
	Err = 1
}

type Point struct {
	X int32
	Y int32
}

@root
type Doc record {
	ID     uint64
	Status Status
	Point  Point
	Label  string
}
`
	parsed, err := periwinkle.Parse([]byte(source))
	if err != nil {
		b.Fatal(err)
	}
	b.ReportAllocs()
	for b.Loop() {
		declarations := parsed.Declarations()
		if len(declarations) != 3 {
			b.Fatal(len(declarations))
		}
	}
}
