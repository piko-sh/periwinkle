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

package codegen

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

const (
	builderSchema = `
package builder_pwk

schema builder

type Colour enum uint8 {
	RED   = 0
	GREEN = 1
}

type Point struct {
	X int32
	Y int32
}

@dag
type Expr record {
	Name string
	Args []Expr
}

type Item record {
	Name   string
	Tags   []string
	Data   []byte
	Score  ?uint32
	Spot   ?Point
	Note   ?string @nullable
	Hue    ?Colour
	Hues   []Colour
	Chunks [][]byte
	Corner ?[2]int32
	Formula ?Expr
}

@tree
type Node record {
	Label string
	Kids  []Node
}

type Shape union {
	Circle Item = 1
	Empty = 2
	Radius uint32 = 3
}

@root
type Doc record {
	Items  []Item
	Exprs  []Expr
	ByName map[string]Item
	Tree   ?Node
	Shapes []Shape
	Blob   []byte
	Spots  []Point
}
`
	builderTests = `package builder_pwk

import (
	"bytes"
	"testing"

	"piko.sh/periwinkle/wire"
)

var builderNames = []string{"alpha", "beta", "gamma", "delta", "epsilon", "zeta", "eta"}

type allocator struct {
	builder *DocBuilder
}

func (a allocator) doc() *Doc {
	if a.builder == nil {
		return new(Doc)
	}
	return a.builder.NewDoc()
}

func (a allocator) item() *Item {
	if a.builder == nil {
		return new(Item)
	}
	return a.builder.NewItem()
}

func (a allocator) items(count int) []Item {
	if a.builder == nil {
		return make([]Item, count)
	}
	return a.builder.MakeItems(count)
}

func (a allocator) strings(count int) []string {
	if a.builder == nil {
		return make([]string, count)
	}
	return a.builder.MakeStrings(count)
}

func (a allocator) bytes(count int) []byte {
	if a.builder == nil {
		return make([]byte, count)
	}
	return a.builder.MakeBytes(count)
}

func (a allocator) byteSlices(count int) [][]byte {
	if a.builder == nil {
		return make([][]byte, count)
	}
	return a.builder.MakeByteSlices(count)
}

func (a allocator) colours(count int) []Colour {
	if a.builder == nil {
		return make([]Colour, count)
	}
	return a.builder.MakeColours(count)
}

func (a allocator) score() *uint32 {
	if a.builder == nil {
		return new(uint32)
	}
	return a.builder.NewUint32()
}

func (a allocator) point() *Point {
	if a.builder == nil {
		return new(Point)
	}
	return a.builder.NewPoint()
}

func (a allocator) note() *string {
	if a.builder == nil {
		return new(string)
	}
	return a.builder.NewString()
}

func (a allocator) colour() *Colour {
	if a.builder == nil {
		return new(Colour)
	}
	return a.builder.NewColour()
}

func (a allocator) corner() *[2]int32 {
	if a.builder == nil {
		return new([2]int32)
	}
	return a.builder.NewInt32Array()
}

func (a allocator) expr() *Expr {
	if a.builder == nil {
		return new(Expr)
	}
	return a.builder.NewExpr()
}

func (a allocator) exprs(count int) []*Expr {
	if a.builder == nil {
		return make([]*Expr, count)
	}
	return a.builder.MakeExprPointers(count)
}

func (a allocator) node() *Node {
	if a.builder == nil {
		return new(Node)
	}
	return a.builder.NewNode()
}

func (a allocator) nodes(count int) []Node {
	if a.builder == nil {
		return make([]Node, count)
	}
	return a.builder.MakeNodes(count)
}

func (a allocator) shapes(count int) []Shape {
	if a.builder == nil {
		return make([]Shape, count)
	}
	return a.builder.MakeShapes(count)
}

func (a allocator) spots(count int) []Point {
	if a.builder == nil {
		return make([]Point, count)
	}
	return a.builder.MakePoints(count)
}

func fillNode(a allocator, node *Node, seed, depth int) {
	node.Label = builderNames[(seed+depth)%len(builderNames)]
	if depth == 0 {
		return
	}
	node.Kids = a.nodes((seed + depth) % 3)
	for index := range node.Kids {
		fillNode(a, &node.Kids[index], seed+index, depth-1)
	}
}

// buildDoc creates the same document for a given seed with either allocator.
//
// Takes a (allocator) which supplies heap or builder storage.
// Takes seed (int) which selects the document contents.
// Takes plain (bool) which excludes maps and boxed union payloads when true.
//
// Returns *Doc which uses storage from a.
func buildDoc(a allocator, seed int, plain bool) *Doc {
	doc := a.doc()
	leaf := a.expr()
	leaf.Name = builderNames[seed%len(builderNames)]
	shared := a.expr()
	shared.Name = "shared"
	shared.Args = a.exprs(2)
	shared.Args[0] = leaf
	shared.Args[1] = leaf
	doc.Exprs = a.exprs(1 + seed%3)
	for index := range doc.Exprs {
		doc.Exprs[index] = shared
	}
	doc.Items = a.items(1 + seed%5)
	for index := range doc.Items {
		item := &doc.Items[index]
		item.Name = builderNames[(seed+index)%len(builderNames)]
		item.Tags = a.strings((seed + index) % 4)
		for tag := range item.Tags {
			item.Tags[tag] = builderNames[(seed*3+tag)%len(builderNames)]
		}
		item.Data = a.bytes((seed + 2*index) % 9)
		for position := range item.Data {
			item.Data[position] = byte(seed + position)
		}
		if (seed+index)%2 == 0 {
			item.Score = a.score()
			*item.Score = uint32(seed * index)
			item.Spot = a.point()
			*item.Spot = Point{X: int32(seed), Y: int32(-index)}
			item.Note = a.note()
			*item.Note = builderNames[index%len(builderNames)]
			item.Hue = a.colour()
			*item.Hue = ColourGREEN
			item.Corner = a.corner()
			item.Corner[1] = int32(seed)
			item.Formula = shared
		}
		item.Hues = a.colours(index % 3)
		item.Chunks = a.byteSlices(index % 2)
		for chunk := range item.Chunks {
			item.Chunks[chunk] = a.bytes(3)
			item.Chunks[chunk][0] = byte(chunk + 1)
		}
	}
	if seed%3 != 0 {
		doc.Tree = a.node()
		fillNode(a, doc.Tree, seed, 3)
	}
	doc.Shapes = a.shapes(3)
	circle := a.item()
	circle.Name = "circle"
	circle.Tags = a.strings(1)
	circle.Tags[0] = builderNames[seed%len(builderNames)]
	doc.Shapes[0] = ShapeCircle{Value: circle}
	doc.Shapes[1] = ShapeEmpty{}
	if plain {
		doc.Shapes[2] = ShapeEmpty{}
	} else {
		doc.Shapes[2] = ShapeRadius{Value: uint32(seed + 300)}
		doc.ByName = map[string]Item{"first": doc.Items[0]}
	}
	doc.Blob = a.bytes(seed % 7)
	doc.Spots = a.spots(seed % 4)
	return doc
}

func TestBuilderMatchesHeapAcrossReuse(t *testing.T) {
	var builder DocBuilder
	var buffer []byte
	for round := range 64 {
		plain := round%4 == 0
		want, err := EncodeDoc(nil, buildDoc(allocator{}, round, plain))
		if err != nil {
			t.Fatalf("heap encode failed in round %d: %v", round, err)
		}
		root := buildDoc(allocator{builder: &builder}, round, plain)
		items := root.Items
		buffer, err = builder.Encode(buffer[:0], root)
		if err != nil {
			t.Fatalf("builder encode failed in round %d: %v", round, err)
		}
		if !bytes.Equal(want, buffer) {
			t.Fatalf("builder output differs from heap output in round %d", round)
		}
		if root.Items != nil || items[0].Name != "" {
			t.Fatalf("Encode did not reset the builder in round %d", round)
		}
	}
	root := buildDoc(allocator{builder: &builder}, 5, true)
	builder.Reset()
	if root.Items != nil {
		t.Fatalf("Reset did not clear builder values")
	}
}

func TestBuilderEncodeVariants(t *testing.T) {
	var builder DocBuilder
	want, err := EncodeDoc(nil, buildDoc(allocator{}, 7, false), wire.WithChecksum(true))
	if err != nil {
		t.Fatal(err)
	}
	got, err := builder.EncodeWithOptions(nil, buildDoc(allocator{builder: &builder}, 7, false), wire.ApplyEncodeOptions(wire.WithChecksum(true)))
	if err != nil || !bytes.Equal(want, got) {
		t.Fatalf("EncodeWithOptions differs: %v", err)
	}
	identity := NewDocIdentity([]byte("salt"))
	var encoder DocEncoder
	want, err = encoder.EncodeWithIdentity(nil, buildDoc(allocator{}, 8, true), identity, wire.EncodeOptions{})
	if err != nil {
		t.Fatal(err)
	}
	got, err = builder.EncodeWithIdentity(nil, buildDoc(allocator{builder: &builder}, 8, true), identity, wire.EncodeOptions{})
	if err != nil || !bytes.Equal(want, got) {
		t.Fatalf("EncodeWithIdentity differs: %v", err)
	}
	if _, err := builder.Encode(nil, nil); err == nil {
		t.Fatalf("Encode accepted a nil root")
	}
}

func TestBuilderSteadyStateAllocations(t *testing.T) {
	var builder DocBuilder
	buffer := make([]byte, 0, 1<<16)
	encode := func() {
		var err error
		buffer, err = builder.Encode(buffer[:0], buildDoc(allocator{builder: &builder}, 11, true))
		if err != nil {
			t.Fatal(err)
		}
	}
	encode()
	encode()
	if allocations := testing.AllocsPerRun(20, encode); allocations != 0 {
		t.Fatalf("warm builder encode allocated %v times", allocations)
	}
}

func FuzzBuilderMatchesHeap(f *testing.F) {
	f.Add(uint8(0), uint8(1))
	f.Add(uint8(17), uint8(4))
	var builder DocBuilder
	f.Fuzz(func(t *testing.T, first, second uint8) {
		for _, seed := range []int{int(first), int(second), int(first)} {
			want, wantErr := EncodeDoc(nil, buildDoc(allocator{}, seed, seed%2 == 0))
			got, gotErr := builder.Encode(nil, buildDoc(allocator{builder: &builder}, seed, seed%2 == 0))
			if (wantErr == nil) != (gotErr == nil) || !bytes.Equal(want, got) {
				t.Fatalf("seed %d: builder output differs: %v, %v", seed, gotErr, wantErr)
			}
		}
	})
}
`
)

func TestBuilderMethodNamesAreUnique(t *testing.T) {
	t.Parallel()
	files, err := generate(parseAndVetInline(t, adversarialNameSchemas["builderstems"]), Options{})
	require.NoError(t, err)
	methods := builderMethods(t, files[0].Content, "RBuilder")
	for _, name := range []string{"NewR", "MakeEntries", "MakeEntrie2s", "MakeBoxes", "MakeBoxe2s", "NewPair", "NewPair2", "NewPair22"} {
		require.Contains(t, methods, name)
	}
}

func TestBuilderEncoderFieldOrder(t *testing.T) {
	t.Parallel()
	fixed := `
package fixedbuilder

schema fixedbuilder

@root
type R record {
	A uint32
	B ?uint32
}
`
	testCases := []struct {
		name   string
		source string
		first  bool
	}{
		{name: "fixed-size root", source: fixed, first: true},
		{name: "arena stems", source: adversarialNameSchemas["builderstems"], first: false},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			files, err := generate(parseAndVetInline(t, testCase.source), Options{})
			require.NoError(t, err)
			fields := builderFields(t, files[0].Content, "RBuilder")
			require.Greater(t, len(fields), 1)
			if testCase.first {
				require.Equal(t, "encoder", fields[0], "an empty encoder must not be the final field")
			} else {
				require.Equal(t, "encoder", fields[len(fields)-1], "the arenas hold only pointers and come first")
			}
		})
	}
}

func builderFields(t *testing.T, source []byte, builder string) []string {
	t.Helper()
	file, err := parser.ParseFile(token.NewFileSet(), "", source, parser.SkipObjectResolution)
	require.NoError(t, err)
	for _, declaration := range file.Decls {
		general, ok := declaration.(*ast.GenDecl)
		if !ok || general.Tok != token.TYPE {
			continue
		}
		specification, ok := general.Specs[0].(*ast.TypeSpec)
		if !ok || specification.Name.Name != builder {
			continue
		}
		structure, ok := specification.Type.(*ast.StructType)
		require.True(t, ok)
		names := make([]string, 0, len(structure.Fields.List))
		for _, field := range structure.Fields.List {
			names = append(names, field.Names[0].Name)
		}
		return names
	}
	require.Fail(t, "builder type is missing", builder)
	return nil
}

func builderMethods(t *testing.T, source []byte, builder string) map[string]bool {
	t.Helper()
	file, err := parser.ParseFile(token.NewFileSet(), "", source, parser.SkipObjectResolution)
	require.NoError(t, err)
	methods := make(map[string]bool)
	for _, declaration := range file.Decls {
		function, ok := declaration.(*ast.FuncDecl)
		if !ok || function.Recv == nil {
			continue
		}
		if star, ok := function.Recv.List[0].Type.(*ast.StarExpr); ok {
			if name, ok := star.X.(*ast.Ident); ok && name.Name == builder {
				methods[function.Name.Name] = true
			}
		}
	}
	return methods
}

func TestGeneratedBuilder(t *testing.T) {
	t.Parallel()
	schema := parseAndVetInline(t, builderSchema)
	files, err := generate(schema, Options{EmitTests: true})
	require.NoError(t, err)
	code := string(files[0].Content)
	for _, accessor := range []string{
		"func (b *DocBuilder) NewDoc() *Doc {",
		"func (b *DocBuilder) MakeItems(count int) []Item {",
		"func (b *DocBuilder) MakeExprPointers(count int) []*Expr {",
		"func (b *DocBuilder) NewExpr() *Expr {",
		"func (b *DocBuilder) MakeByteSlices(count int) [][]byte {",
		"func (b *DocBuilder) MakeBytes(count int) []byte {",
		"func (b *DocBuilder) NewInt32Array() *[2]int32 {",
		"func (b *DocBuilder) Reset() {",
	} {
		require.Contains(t, code, accessor)
	}
	require.NotContains(t, code, ") NewShape(", "unions get no arena")
	require.NotContains(t, code, ") NewTree(", "accessors are named after types, not fields")
	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, schema.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "builder_test.go"), []byte(builderTests), 0o600))
	runGoTest(t, directory, "-count=1", "./...")
	runGoTest(t, directory, "-tags", "safe", "-count=1", "-run", "Builder", "./...")
}

func TestPluralName(t *testing.T) {
	t.Parallel()
	for singular, plural := range map[string]string{
		"Item": "Items", "Bytes": "Byteses", "Box": "Boxes", "Match": "Matches", "Entry": "Entries",
		"Day": "Days", "Y": "Ys", "OnEventEntry": "OnEventEntries", "Wish": "Wishes", "Leaf": "Leafs", "Bus": "Buses",
	} {
		require.Equal(t, plural, pluralName(singular))
	}
	require.False(t, strings.HasSuffix(pluralName("Status"), "ss"))
}
