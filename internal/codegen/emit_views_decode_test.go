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
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

const (
	arenaDecodeSchema = `
package arena_pwk

schema arena

type Point struct {
	X int32
	Y int32
}

type Item record {
	Name  string
	Tags  []string
	Data  []byte
	Score ?uint32
	Spot  ?Point
	Note  ?string @nullable
}

@tree
type Node record {
	Label string
	Kids  []Node
}

type Shape union {
	Circle Item = 1
	Empty = 2
}

@root
type Doc record {
	Items  []Item
	Groups []Item
	ByName map[string]Item
	Tree   ?Node
	Shapes []Shape
	Blob   []byte
	Lookup map[string][]byte
}
`
	arenaDecodeTests = `package arena_pwk

import (
	"fmt"
	"reflect"
	"testing"

	"piko.sh/periwinkle/wire"
)

func sampleItem(name string, tags ...string) Item {
	score := uint32(len(name))
	note := name + "!"
	return Item{Name: name, Tags: tags, Data: []byte(name), Score: &score, Spot: &Point{X: int32(len(name)), Y: -1}, Note: &note}
}

func sampleDoc(extra int) *Doc {
	document := &Doc{
		Items:  []Item{sampleItem("alpha", "a", "b"), sampleItem("beta", "c")},
		Groups: []Item{sampleItem("gamma", "d", "e", "f")},
		ByName: map[string]Item{"delta": sampleItem("delta", "g"), "epsilon": sampleItem("epsilon")},
		Tree:   &Node{Label: "root", Kids: []Node{{Label: "left", Kids: []Node{{Label: "leaf"}}}, {Label: "right"}}},
		Shapes: []Shape{ShapeCircle{Value: &Item{Name: "circle"}}, ShapeEmpty{}},
		Blob:   []byte("blob"),
		Lookup: map[string][]byte{"one": []byte("1"), "two": []byte("22")},
	}
	for index := range extra {
		document.Items = append(document.Items, sampleItem(fmt.Sprintf("extra%d", index), "x", "y"))
	}
	return document
}

func openSampleWithBuffer(t *testing.T, document *Doc) (*DocView, []byte) {
	t.Helper()
	data, err := EncodeDoc(nil, document)
	if err != nil { t.Fatal(err) }
	strictLimits := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	view, err := OpenDoc(data, &strictLimits)
	if err != nil { t.Fatal(err) }
	return &view, data
}

func openSample(t *testing.T, document *Doc) *DocView {
	t.Helper()
	view, _ := openSampleWithBuffer(t, document)
	return view
}

func TestArenaDecodeMatchesInput(t *testing.T) {
	expected := sampleDoc(2)
	view := openSample(t, expected)
	if decoded := view.Decode(); !reflect.DeepEqual(decoded, *expected) { t.Fatalf("Decode gave %#v", decoded) }
	for _, mode := range []wire.StringMode{wire.CopyStrings, wire.PinStrings} {
		var decoder DocDecoder
		decoder.SetStrings(mode)
		var destination Doc
		view.DecodeInto(&destination, &decoder)
		if !reflect.DeepEqual(destination, *expected) { t.Fatalf("DecodeInto mode %d gave %#v", mode, destination) }
	}
	if item := view.ItemsAt(1).Decode(); !reflect.DeepEqual(item, expected.Items[1]) { t.Fatalf("detached item %#v", item) }
	if tree, ok := view.Tree(); !ok || !reflect.DeepEqual(tree.Decode(), *expected.Tree) { t.Fatal("detached tree differs") }
}

func TestArenaSlicesAreCapped(t *testing.T) {
	expected := sampleDoc(1)
	view := openSample(t, expected)
	decoded := view.Decode()
	checkCapped := func(name string, length, capacity int) {
		t.Helper()
		if length != capacity { t.Fatalf("%s has len %d but cap %d", name, length, capacity) }
	}
	grow := func(name string, length, capacity int, appendOne func()) {
		t.Helper()
		checkCapped(name, length, capacity)
		appendOne()
		if !reflect.DeepEqual(decoded, *expected) { t.Fatalf("appending to %s changed a neighbour", name) }
	}
	grow("Items", len(decoded.Items), cap(decoded.Items), func() { _ = append(decoded.Items, Item{Name: "z"}) })
	grow("Groups", len(decoded.Groups), cap(decoded.Groups), func() { _ = append(decoded.Groups, Item{Name: "z"}) })
	grow("Shapes", len(decoded.Shapes), cap(decoded.Shapes), func() { _ = append(decoded.Shapes, ShapeEmpty{}) })
	grow("Blob", len(decoded.Blob), cap(decoded.Blob), func() { _ = append(decoded.Blob, 'z') })
	grow("Tree.Kids", len(decoded.Tree.Kids), cap(decoded.Tree.Kids), func() { _ = append(decoded.Tree.Kids, Node{Label: "z"}) })
	grow("Tree.Kids[0].Kids", len(decoded.Tree.Kids[0].Kids), cap(decoded.Tree.Kids[0].Kids), func() { _ = append(decoded.Tree.Kids[0].Kids, Node{Label: "z"}) })
	for index := range decoded.Items {
		item := decoded.Items[index]
		grow(fmt.Sprintf("Items[%d].Tags", index), len(item.Tags), cap(item.Tags), func() { _ = append(item.Tags, "z") })
		grow(fmt.Sprintf("Items[%d].Data", index), len(item.Data), cap(item.Data), func() { _ = append(item.Data, 'z') })
	}
	for key, value := range decoded.Lookup {
		grow("Lookup["+key+"]", len(value), cap(value), func() { _ = append(value, 'z') })
	}
	for key, value := range decoded.ByName {
		grow("ByName["+key+"].Tags", len(value.Tags), cap(value.Tags), func() { _ = append(value.Tags, "z") })
	}
}

func TestArenaOptionalValuesAreDistinct(t *testing.T) {
	view := openSample(t, sampleDoc(0))
	decoded := view.Decode()
	first, second := decoded.Items[0], decoded.Items[1]
	if first.Score == second.Score || first.Spot == second.Spot || first.Note == second.Note { t.Fatal("optional values share storage") }
	*first.Score = 99
	first.Spot.X = 99
	*first.Note = "changed"
	if *second.Score != 4 || second.Spot.X != 4 || *second.Note != "beta!" { t.Fatalf("writing one optional value changed another: %#v", second) }
}

func TestArenaDecodeIntoReuse(t *testing.T) {
	small, large := sampleDoc(0), sampleDoc(6)
	smallView, largeView := openSample(t, small), openSample(t, large)
	var decoder DocDecoder
	var destination Doc
	smallView.DecodeInto(&destination, &decoder)
	byName := reflect.ValueOf(destination.ByName).Pointer()
	for round, step := range []struct {
		view     *DocView
		expected *Doc
		mode     wire.StringMode
	}{
		{largeView, large, wire.PinStrings},
		{smallView, small, wire.CopyStrings},
		{largeView, large, wire.CopyStrings},
		{smallView, small, wire.PinStrings},
	} {
		decoder.SetStrings(step.mode)
		step.view.DecodeInto(&destination, &decoder)
		if !reflect.DeepEqual(destination, *step.expected) { t.Fatalf("round %d decoded %#v", round, destination) }
		if reflect.ValueOf(destination.ByName).Pointer() != byName { t.Fatalf("round %d did not reuse the root map", round) }
	}
	decoder.Reset()
	largeView.DecodeInto(&destination, &decoder)
	if !reflect.DeepEqual(destination, *large) { t.Fatal("DecodeInto after Reset differs") }
	var empty Doc
	emptyView := openSample(t, &empty)
	emptyView.DecodeInto(&destination, &decoder)
	if !reflect.DeepEqual(destination, empty) { t.Fatalf("empty frame decoded %#v", destination) }
}

func TestArenaDecodeIntoSteadyState(t *testing.T) {
	view := openSample(t, sampleDoc(8))
	for _, mode := range []wire.StringMode{wire.CopyStrings, wire.PinStrings} {
		var decoder DocDecoder
		decoder.SetStrings(mode)
		var destination Doc
		view.DecodeInto(&destination, &decoder)
		if allocs := testing.AllocsPerRun(20, func() { view.DecodeInto(&destination, &decoder) }); allocs != 0 {
			t.Fatalf("warm DecodeInto mode %d allocated %v times", mode, allocs)
		}
	}
}

func TestArenaDecodeIntoOwnsReusedStrings(t *testing.T) {
	for _, mode := range []wire.StringMode{wire.CopyStrings, wire.PinStrings} {
		if mode == wire.PinStrings && !wire.SafeBuild { continue }
		first, firstBuffer := openSampleWithBuffer(t, &Doc{Items: []Item{{Name: "a"}, {Name: "bc"}}})
		split, splitBuffer := openSampleWithBuffer(t, &Doc{Items: []Item{{Name: "ab"}, {Name: "c"}}})
		changed, changedBuffer := openSampleWithBuffer(t, &Doc{Items: []Item{{Name: "ab"}, {Name: "d"}}})
		var decoder DocDecoder
		decoder.SetStrings(mode)
		var destination Doc
		first.DecodeInto(&destination, &decoder)
		oldName := destination.Items[1].Name
		if allocs := testing.AllocsPerRun(20, func() {
			first.DecodeInto(&destination, &decoder)
			split.DecodeInto(&destination, &decoder)
		}); allocs != 0 {
			t.Fatalf("mode %d allocated %v times for matching string tables", mode, allocs)
		}
		splitName := destination.Items[0].Name
		if splitName != "ab" || destination.Items[1].Name != "c" {
			t.Fatalf("mode %d reused offsets from the previous frame: %#v", mode, destination.Items)
		}
		clear(firstBuffer)
		clear(splitBuffer)
		changed.DecodeInto(&destination, &decoder)
		newName := destination.Items[1].Name
		clear(changedBuffer)
		decoder.Reset()
		if oldName != "bc" || splitName != "ab" || newName != "d" {
			t.Fatalf("mode %d retained strings changed: %q, %q, %q", mode, oldName, splitName, newName)
		}
	}
}

func TestArenaDecodeIntoCopiesAfterPinning(t *testing.T) {
	document := sampleDoc(0)
	borrowed, borrowedBuffer := openSampleWithBuffer(t, document)
	next, nextBuffer := openSampleWithBuffer(t, document)
	var decoder DocDecoder
	var destination Doc
	decoder.SetStrings(wire.PinStrings)
	borrowed.DecodeInto(&destination, &decoder)
	decoder.SetStrings(wire.CopyStrings)
	next.DecodeInto(&destination, &decoder)
	clear(borrowedBuffer)
	clear(nextBuffer)
	if !reflect.DeepEqual(destination, *document) {
		t.Fatalf("CopyStrings after PinStrings retained frame data: %#v", destination)
	}
}
`
	childDecodeSchema = `
package childdecode_pwk

schema childdecode

@tree
type Branch record {
	Value    uint32
	Children []Branch
	Kids     map[string]Branch
}

@dag
type Link record {
	Value uint32
	Next  ?Link
}

type Holder record {
	Tree  ?Branch
	First ?Link
	Other ?Link
}

@root
type Doc record {
	Holders []Holder
}
`
	childDecodeTests = `package childdecode_pwk

import (
	"runtime/debug"
	"testing"

	"piko.sh/periwinkle/wire"
)

const (
	deepChainLength = 20_000
	decodeStackLimit = 256 << 10
)

func openDoc(t *testing.T, doc *Doc, limits *wire.VerifyLimits) DocView {
	t.Helper()
	frame, err := EncodeDoc(nil, doc)
	if err != nil {
		t.Fatalf("EncodeDoc: %v", err)
	}
	view, err := OpenDoc(frame, limits)
	if err != nil {
		t.Fatalf("OpenDoc: %v", err)
	}
	return view
}

func bytesForOneChildDecode(t *testing.T, holders int) int64 {
	t.Helper()
	doc := Doc{Holders: make([]Holder, holders)}
	for index := range doc.Holders {
		doc.Holders[index].First = &Link{Value: uint32(index)}
	}
	view := openDoc(t, &doc, nil)
	holder := view.HoldersAt(0)
	if got := holder.Decode(); got.First == nil || got.First.Value != 0 {
		t.Fatalf("decoded holder = %+v", got)
	}
	return testing.Benchmark(func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			_ = holder.Decode()
		}
	}).AllocedBytesPerOp()
}

func TestChildDecodeAllocatesForWhatItReaches(t *testing.T) {
	small := bytesForOneChildDecode(t, 1)
	large := bytesForOneChildDecode(t, 60_000)
	if large > small {
		t.Fatalf("Decode reaching one node allocates %d bytes with 60000 nodes in the frame and %d bytes with one", large, small)
	}
}

func TestChildDecodeKeepsDAGSharing(t *testing.T) {
	tail := &Link{Value: 3}
	shared := &Link{Value: 2, Next: tail}
	view := openDoc(t, &Doc{Holders: []Holder{{First: &Link{Value: 1, Next: shared}, Other: shared}}}, nil)
	decoded := view.HoldersAt(0).Decode()
	if decoded.First == nil || decoded.Other == nil || decoded.First.Next != decoded.Other || decoded.Other.Next == nil || decoded.Other.Next.Value != 3 {
		t.Fatalf("detached decode lost DAG sharing: %+v", decoded)
	}
}

func deepDoc() *Doc {
	sliceRoot := &Branch{Value: 0}
	current := sliceRoot
	for index := 1; index < deepChainLength; index++ {
		current.Children = []Branch{{Value: uint32(index)}}
		current = &current.Children[0]
	}
	links := make([]Link, deepChainLength)
	for index := range links {
		links[index].Value = uint32(index)
		if index+1 < len(links) {
			links[index].Next = &links[index+1]
		}
	}
	return &Doc{Holders: []Holder{{Tree: sliceRoot, First: &links[0]}}}
}

func decodeOnFreshStack(holder HolderView) Holder {
	result := make(chan Holder, 1)
	go func() { result <- holder.Decode() }()
	return <-result
}

func TestChildDecodeConstantStack(t *testing.T) {
	limits := wire.DefaultVerifyLimits(wire.WithMaxDepth(deepChainLength), wire.WithMaxDAGNodes(deepChainLength))
	view := openDoc(t, deepDoc(), &limits)
	previous := debug.SetMaxStack(decodeStackLimit)
	defer debug.SetMaxStack(previous)
	decoded := decodeOnFreshStack(view.HoldersAt(0))
	length := 0
	for node := decoded.Tree; node != nil; length++ {
		if node.Value != uint32(length) {
			t.Fatalf("branch %d decoded as %d", length, node.Value)
		}
		if len(node.Children) == 0 {
			node = nil
			continue
		}
		node = &node.Children[0]
	}
	if length != deepChainLength {
		t.Fatalf("decoded branch chain length %d, want %d", length, deepChainLength)
	}
	length = 0
	for node := decoded.First; node != nil; node = node.Next {
		if node.Value != uint32(length) {
			t.Fatalf("link %d decoded as %d", length, node.Value)
		}
		length++
	}
	if length != deepChainLength {
		t.Fatalf("decoded link chain length %d, want %d", length, deepChainLength)
	}
}

func TestChildDecodeConstantStackThroughMapValues(t *testing.T) {
	levels := make([]Branch, deepChainLength)
	for index := deepChainLength - 1; index > 0; index-- {
		levels[index].Value = uint32(index)
		if index+1 < deepChainLength {
			levels[index].Kids = map[string]Branch{"next": levels[index+1]}
		}
	}
	levels[0].Kids = map[string]Branch{"next": levels[1]}
	limits := wire.DefaultVerifyLimits(wire.WithMaxDepth(deepChainLength))
	view := openDoc(t, &Doc{Holders: []Holder{{Tree: &levels[0]}}}, &limits)
	previous := debug.SetMaxStack(decodeStackLimit)
	defer debug.SetMaxStack(previous)
	decoded := decodeOnFreshStack(view.HoldersAt(0))
	length := 0
	for node, ok := decoded.Tree, decoded.Tree != nil; ok; length++ {
		if node.Value != uint32(length) {
			t.Fatalf("map level %d decoded as %d", length, node.Value)
		}
		next, found := node.Kids["next"]
		node, ok = &next, found
	}
	if length != deepChainLength {
		t.Fatalf("decoded map chain length %d, want %d", length, deepChainLength)
	}
}
`
	cyclicChildDecodeSchema = `
package cyclicchild_pwk

schema cyclicchild

@root
@tree
type Outline record {
	Value    uint32
	Children []Outline
	Kids     map[string]Outline
}
`
	cyclicChildDecodeTests = `package cyclicchild_pwk

import (
	"runtime/debug"
	"testing"

	"piko.sh/periwinkle/wire"
)

const (
	deepChainLength = 20_000
	decodeStackLimit = 256 << 10
)

func TestRecursiveRootChildDecodeConstantStack(t *testing.T) {
	levels := make([]Outline, deepChainLength)
	for index := deepChainLength - 1; index >= 0; index-- {
		levels[index].Value = uint32(index)
		if index+1 >= deepChainLength {
			continue
		}
		levels[index].Children = []Outline{levels[index+1]}
	}
	frame, err := EncodeOutline(nil, &levels[0])
	if err != nil {
		t.Fatalf("EncodeOutline: %v", err)
	}
	deepLimits := wire.DefaultVerifyLimits(wire.WithMaxDepth(deepChainLength))
	view, err := OpenOutline(frame, &deepLimits)
	if err != nil {
		t.Fatalf("OpenOutline: %v", err)
	}
	child := view.ChildrenAt(0)
	previous := debug.SetMaxStack(decodeStackLimit)
	defer debug.SetMaxStack(previous)
	result := make(chan Outline, 1)
	go func() { result <- child.Decode() }()
	decoded := <-result
	length := 1
	for node := &decoded; ; length++ {
		if node.Value != uint32(length) {
			t.Fatalf("level %d decoded as %d", length, node.Value)
		}
		if len(node.Children) != 1 {
			break
		}
		node = &node.Children[0]
	}
	if length != deepChainLength-1 {
		t.Fatalf("decoded chain length %d, want %d", length, deepChainLength-1)
	}
}
`
)

const (
	sharedStringSchema = `
package sharedstring_pwk

schema sharedstring

type Item record {
	Title  string
	Labels []string
	Tags   map[string]string
	Note   Note
}

type Note union {
	Text string = 1
	Size uint32 = 2
}

@tree
type Branch record {
	Title    string
	Children []Branch
}

type Group record {
	Items []Item
	Tree  ?Branch
}

@root
type Doc record {
	Groups []Group
	Notes  []Note
}
`
	sharedStringTests = `package sharedstring_pwk

import (
	"runtime"
	"strings"
	"testing"

	"piko.sh/periwinkle/wire"
)

const (
	sharedStringBytes = 256 << 10
	sharingItems = 200
	sharingDepth = 100
)

func bytesAllocated(decode func()) uint64 {
	var before, after runtime.MemStats
	runtime.GC()
	runtime.ReadMemStats(&before)
	decode()
	runtime.ReadMemStats(&after)
	return after.TotalAlloc - before.TotalAlloc
}

func sharedStringView(t *testing.T) (DocView, string) {
	t.Helper()
	big := strings.Repeat("s", sharedStringBytes)
	items := make([]Item, sharingItems)
	for index := range items {
		items[index] = Item{Title: big, Labels: []string{big, big}, Tags: map[string]string{"k": big}, Note: NoteText{Value: big}}
	}
	tree := &Branch{Title: big}
	for node, depth := tree, 1; depth < sharingDepth; depth++ {
		node.Children = []Branch{{Title: big}}
		node = &node.Children[0]
	}
	frame, err := EncodeDoc(nil, &Doc{
		Groups: []Group{{Items: items, Tree: tree}, {Items: []Item{{Title: "small", Note: NoteSize{Value: 1}}}}},
		Notes:  []Note{NoteText{Value: big}},
	})
	if err != nil {
		t.Fatalf("EncodeDoc: %v", err)
	}
	if len(frame) > 2*sharedStringBytes {
		t.Fatalf("frame has %d bytes; the encoder should store the shared string once", len(frame))
	}
	limits := wire.DefaultVerifyLimits(wire.WithMaxDepth(2 * sharingDepth))
	view, err := OpenDoc(frame, &limits)
	if err != nil {
		t.Fatalf("OpenDoc: %v", err)
	}
	return view, big
}

func TestChildDecodeCopiesASharedStringABoundedNumberOfTimes(t *testing.T) {
	view, big := sharedStringView(t)
	var decoded Group
	copied := bytesAllocated(func() { decoded = view.GroupsAt(0).Decode() })
	if len(decoded.Items) != sharingItems {
		t.Fatalf("decoded %d items, want %d", len(decoded.Items), sharingItems)
	}
	for index, item := range decoded.Items {
		text, ok := item.Note.(NoteText)
		if item.Title != big || len(item.Labels) != 2 || item.Labels[1] != big || item.Tags["k"] != big || !ok || text.Value != big {
			t.Fatalf("item %d did not decode the shared string", index)
		}
	}
	depth := 0
	for node := decoded.Tree; node != nil; depth++ {
		if node.Title != big {
			t.Fatalf("branch %d did not decode the shared string", depth)
		}
		if len(node.Children) == 0 {
			node = nil
			continue
		}
		node = &node.Children[0]
	}
	if depth != sharingDepth {
		t.Fatalf("decoded %d branches, want %d", depth, sharingDepth)
	}
	if limit := uint64(4 * sharedStringBytes); copied > limit {
		t.Fatalf("child Decode allocated %d bytes for a %d-byte shared string, want at most %d", copied, sharedStringBytes, limit)
	}
}

func TestChildDecodeCopiesOnlyTheStringsItReaches(t *testing.T) {
	view, _ := sharedStringView(t)
	var decoded Group
	copied := bytesAllocated(func() { decoded = view.GroupsAt(1).Decode() })
	if len(decoded.Items) != 1 || decoded.Items[0].Title != "small" {
		t.Fatalf("decoded %+v", decoded)
	}
	if copied >= sharedStringBytes {
		t.Fatalf("child Decode of a small group allocated %d bytes, want less than the %d-byte slab", copied, sharedStringBytes)
	}
}

func TestUnionChildDecodeCopiesItsString(t *testing.T) {
	view, big := sharedStringView(t)
	text, ok := view.NotesAt(0).Decode().(NoteText)
	if !ok || text.Value != big {
		t.Fatalf("union Decode did not decode the shared string")
	}
}

func TestRootDecodeCopiesTheSlabOnce(t *testing.T) {
	view, big := sharedStringView(t)
	var decoded Doc
	copied := bytesAllocated(func() { decoded = view.Decode() })
	if len(decoded.Groups) != 2 || decoded.Groups[0].Items[sharingItems-1].Title != big {
		t.Fatalf("root Decode lost the shared string")
	}
	if limit := uint64(2 * sharedStringBytes); copied > limit {
		t.Fatalf("root Decode allocated %d bytes, want at most %d", copied, limit)
	}
}
`
)

func TestGeneratedArenaDecode(t *testing.T) {
	t.Parallel()
	schema := parseAndVetInline(t, arenaDecodeSchema)
	files, err := generate(schema, Options{EmitTests: true})
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, schema.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "arena_test.go"), []byte(arenaDecodeTests), 0o600))
	runGoTest(t, directory, "-count=1", "./...")
	runGoTest(t, directory, "-tags", "safe", "-count=1", "./...")
}

func TestGeneratedDecodeHotHelpersShape(t *testing.T) {
	t.Parallel()
	schema := parseAndVetInline(t, arenaDecodeSchema)
	files, err := generate(schema, Options{EmitRocqDirectives: true})
	require.NoError(t, err)
	require.NotEmpty(t, files)
	source := string(files[0].Content)
	for _, fragment := range []string{
		"func (v *DocView) pwkDecodeString(arena string, reference uint32) string {",
		"\treturn string(v.stringData[reference:end])\n}",
		"\treturn append(output, v.blobData[reference:end]...)\n}",
		"//rocq:inline callers=(*DocView).pwkFill,(*DocView).pwkFillMapValues,ItemView.pwkFill,NodeView.pwkFill claim=P-CODEGEN-PERF\n" +
			"//rocq:borrows arena claim=P-CODEGEN-PERF\nfunc (v *DocView) pwkDecodeString(",
		"//rocq:inline callers=(*DocView).pwkFill,ItemView.pwkFill claim=P-CODEGEN-PERF\nfunc (v *DocView) pwkDecodeBlob(",
		"\tfor index, table := 0, decodeContext.arena_Item; index < len(table); index++ {\n\t\tv.pwkGet_Item(uint32(index)).pwkFill(&table[index], decodeContext)\n",
		"if decoder.strings == wire.PinStrings && !wire.SafeBuild {",
		"} else if decodeContext.stringArena != string(v.stringData) {",
		"if d.strings != mode {\n\t\td.context.stringArena = \"\"\n\t}",
		"decodeContext.blobArena = decoder.blobs.Copy(v.blobData)",
		"\tif c.arenas {\n\t\treturn &c.arena_Item[index]\n\t}\n\treturn c.detached_Item(document, index)\n}",
		"//go:noinline\nfunc (c *pwkDecodeContext) detached_Item(document *DocView, index uint32) *Item {",
	} {
		assert.Contains(t, source, fragment)
	}
	for _, removed := range []string{"pwkDecodeStringFallback", "pwkDecodeBlobFallback"} {
		assert.NotContains(t, source, removed)
	}
}

func TestGeneratedChildDecodeIsBoundedByWhatItReaches(t *testing.T) {
	t.Parallel()
	directory := createTempConsumerModule(t)
	for _, fixture := range []struct {
		schema, tests, name string
	}{
		{schema: childDecodeSchema, tests: childDecodeTests, name: "child_decode_test.go"},
		{schema: cyclicChildDecodeSchema, tests: cyclicChildDecodeTests, name: "cyclic_child_decode_test.go"},
		{schema: sharedStringSchema, tests: sharedStringTests, name: "shared_string_test.go"},
	} {
		definition := parseAndVetInline(t, fixture.schema)
		files, err := generate(definition, Options{EmitTests: true})
		require.NoError(t, err)
		source := string(files[0].Content)
		assert.NotContains(t, source, "make([]bool", "detached decoding must not size its memo by the section")
		assert.Contains(t, source, "func (c *pwkDecodeContext) drain(document *")
		generated := writeGeneratedPackage(t, directory, definition.Package, files)
		require.NoError(t, os.WriteFile(filepath.Join(generated, fixture.name), []byte(fixture.tests), 0o600))
	}
	runGoTest(t, directory, "-count=1", "./...")
	runGoTest(t, directory, "-tags", "safe", "-count=1", "./...")
}
