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
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

const (
	canonicalDigest = "7c596caf5d6ee9c7fe463eb78796acbade5cb272cea3344a72572a47b7bbe5c0"
)

const (
	canonicalSchema = `
package canonical_pwk

schema canonical

type Colour enum uint8 {
	RED   = 0
	GREEN = 1
}

@sorted_by(Key)
type Entry record {
	Key    string
	Count  uint32
	Labels map[string]string
}

@sorted_by(ID)
type Numbered record {
	ID   uint32
	Name string
}

type Inner record {
	Weights map[string]uint32
	Notes   []string
}

@root
type Doc record {
	Title   string
	Entries []Entry
	Numbers []Numbered
	ByName  map[string]Inner
	Tags    map[string]string
	Hue     Colour
	Payload []byte
	Score   float64
}
`
	canonicalTests = `package canonical_pwk

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"math/rand/v2"
	"slices"
	"strconv"
	"testing"
)

const wantDigest = "` + canonicalDigest + `"

var canonicalKeys = []string{"alpha", "beta", "gamma", "delta", "epsilon", "zeta", "eta", "theta", "iota", "kappa", "lambda", "mu"}

type allocator struct {
	builder *DocBuilder
}

func (a allocator) doc() *Doc {
	if a.builder == nil {
		return new(Doc)
	}
	return a.builder.NewDoc()
}

func (a allocator) entries(count int) []Entry {
	if a.builder == nil {
		return make([]Entry, count)
	}
	return a.builder.MakeEntries(count)
}

func (a allocator) numbers(count int) []Numbered {
	if a.builder == nil {
		return make([]Numbered, count)
	}
	return a.builder.MakeNumbereds(count)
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

// canonicalDoc varies the order of entries without changing the logical document.
//
// Takes alloc (allocator) which supplies document storage.
// Takes order ([]int) which permutes map insertions and @sorted_by elements.
//
// Returns *Doc which holds the permuted document.
func canonicalDoc(alloc allocator, order []int) *Doc {
	doc := alloc.doc()
	doc.Title = "canonical"
	doc.Hue = ColourGREEN
	doc.Score = 2.5
	doc.Payload = alloc.bytes(3)
	copy(doc.Payload, "pwk")
	doc.Entries = alloc.entries(len(order))
	doc.Numbers = alloc.numbers(len(order))
	doc.ByName = make(map[string]Inner, len(order))
	doc.Tags = make(map[string]string, len(order))
	for position, index := range order {
		key := canonicalKeys[index]
		labels := make(map[string]string, len(order))
		for _, labelIndex := range order {
			labels[canonicalKeys[labelIndex]] = key + "-" + strconv.Itoa(labelIndex)
		}
		doc.Entries[position] = Entry{Key: key, Count: uint32(index * 7), Labels: labels}
		doc.Numbers[position] = Numbered{ID: uint32(1000 - index), Name: key}
		weights := make(map[string]uint32, len(order))
		for _, weightIndex := range order {
			weights[canonicalKeys[weightIndex]] = uint32(index*100 + weightIndex)
		}
		notes := alloc.strings(2)
		notes[0], notes[1] = key, "note"
		doc.ByName[key] = Inner{Weights: weights, Notes: notes}
		doc.Tags[key] = "tag-" + key
	}
	return doc
}

func canonicalOrders() [][]int {
	ascending := make([]int, len(canonicalKeys))
	for index := range ascending {
		ascending[index] = index
	}
	descending := slices.Clone(ascending)
	slices.Reverse(descending)
	orders := [][]int{ascending, descending}
	random := rand.New(rand.NewPCG(1, 2))
	for range 6 {
		orders = append(orders, random.Perm(len(canonicalKeys)))
	}
	return orders
}

func TestCanonicalEncodingIsAContentDigest(t *testing.T) {
	want, err := EncodeDoc(nil, canonicalDoc(allocator{}, canonicalOrders()[0]))
	if err != nil {
		t.Fatal(err)
	}
	digest := sha256.Sum256(want)
	t.Logf("PWKDIGEST %s", hex.EncodeToString(digest[:]))
	if got := hex.EncodeToString(digest[:]); got != wantDigest {
		t.Errorf("canonical digest %s, want %s", got, wantDigest)
	}
	var encoder DocEncoder
	var builder DocBuilder
	for round, order := range canonicalOrders() {
		heap, heapErr := EncodeDoc(nil, canonicalDoc(allocator{}, order))
		if _, err := encoder.Encode(nil, &Doc{Entries: []Entry{{Key: "x"}, {Key: "x"}}}); err == nil {
			t.Fatalf("duplicate sort keys encoded")
		}
		reused, reusedErr := encoder.Encode(nil, canonicalDoc(allocator{}, order))
		built, builtErr := builder.Encode(nil, canonicalDoc(allocator{builder: &builder}, order))
		if heapErr != nil || reusedErr != nil || builtErr != nil {
			t.Fatalf("order %d: %v, %v, %v", round, heapErr, reusedErr, builtErr)
		}
		if !bytes.Equal(want, heap) || !bytes.Equal(want, reused) || !bytes.Equal(want, built) {
			t.Fatalf("order %d: encoding depends on construction order or storage", round)
		}
	}
}

func TestByteKeyLookups(t *testing.T) {
	frame, err := EncodeDoc(nil, canonicalDoc(allocator{}, canonicalOrders()[2]))
	if err != nil {
		t.Fatal(err)
	}
	view, err := OpenDoc(frame, nil)
	if err != nil {
		t.Fatal(err)
	}
	keys := make([][]byte, 0, len(canonicalKeys)+3)
	for _, key := range canonicalKeys {
		keys = append(keys, []byte(key))
	}
	keys = append(keys, []byte("missing"), []byte(""), []byte("zzz"))
	for _, key := range keys {
		text := string(key)
		wantEntry, wantFound := view.FindEntries(text)
		gotEntry, gotFound := view.FindEntriesByBytes(key)
		if wantFound != gotFound || (wantFound && wantEntry.Key() != gotEntry.Key()) {
			t.Fatalf("FindEntriesByBytes(%q) differs", text)
		}
		if view.LowerBoundEntries(text) != view.LowerBoundEntriesByBytes(key) {
			t.Fatalf("LowerBoundEntriesByBytes(%q) differs", text)
		}
		wantInner, wantFound := view.FindByName(text)
		gotInner, gotFound := view.FindByNameByBytes(key)
		if wantFound != gotFound || (wantFound && wantInner.NotesLen() != gotInner.NotesLen()) {
			t.Fatalf("FindByNameByBytes(%q) differs", text)
		}
		if view.LowerBoundByName(text) != view.LowerBoundByNameByBytes(key) {
			t.Fatalf("LowerBoundByNameByBytes(%q) differs", text)
		}
		wantTag, wantFound := view.FindTags(text)
		gotTag, gotFound := view.FindTagsByBytes(key)
		gotTagBytes, gotBytesFound := view.FindTagsBytesByBytes(key)
		if wantFound != gotFound || wantFound != gotBytesFound || wantTag != gotTag || wantTag != string(gotTagBytes) {
			t.Fatalf("FindTagsByBytes(%q) differs", text)
		}
		if entry, found := view.FindEntries(text); found {
			wantLabel, labelFound := entry.FindLabels("beta")
			gotLabel, gotLabelFound := entry.FindLabelsBytesByBytes([]byte("beta"))
			if !labelFound || !gotLabelFound || wantLabel != string(gotLabel) {
				t.Fatalf("nested FindLabelsBytesByBytes differs for %q", text)
			}
		}
	}
	found := 0
	allocations := testing.AllocsPerRun(50, func() {
		for _, key := range keys {
			if _, ok := view.FindEntriesByBytes(key); ok {
				found++
			}
			found += view.LowerBoundEntriesByBytes(key)
			if _, ok := view.FindByNameByBytes(key); ok {
				found++
			}
			found += view.LowerBoundByNameByBytes(key)
			if _, ok := view.FindTagsBytesByBytes(key); ok {
				found++
			}
			found += view.LowerBoundTagsByBytes(key)
		}
	})
	if allocations != 0 {
		t.Fatalf("byte-key lookups allocated %v times", allocations)
	}
	if found == 0 {
		t.Fatalf("lookups found nothing")
	}
}
`
)

const (
	sortedGraphSchema = `
package sortedgraph

schema sortedgraph

@shared
@sorted_by(Key)
type Person record {
	Key string
}

@tree
@sorted_by(Key)
type Branch record {
	Key int32
	Children []Branch
}

@sorted_by(Rank)
type Edge record {
	Rank uint32
	Child Vertex
}

@dag
@sorted_by(Key)
type Vertex record {
	Key uint32
	Edges []Edge
	Links []Vertex
}

@root
type Document record {
	Forest []Branch
	People []Person
	Owners []Person
	Owner ?Person
	Heads []Vertex
	Other ?Vertex
}
`
	sortedGraphTests = `package sortedgraph

import (
	"bytes"
	"encoding/binary"
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestGraphSorting(t *testing.T) {
	ada, beatrice := &Person{Key: "Ada"}, &Person{Key: "Beatrice"}
	leaf, second := &Vertex{Key: 4}, &Vertex{Key: 5}
	child := &Vertex{Key: 3, Links: []*Vertex{second, leaf}}
	start := &Vertex{Key: 2, Edges: []Edge{{Rank: 2, Child: leaf}, {Rank: 1, Child: child}}}
	root := &Document{
		People: []*Person{beatrice, ada},
		Owners: []*Person{ada},
		Owner:  &Person{Key: "Clare"},
		Forest: []Branch{
			{Key: 1, Children: []Branch{{Key: 5}, {Key: -1, Children: []Branch{{Key: 1}, {Key: 0}}}}},
			{Key: 0, Children: []Branch{{Key: 4}, {Key: 2}}},
		},
		Heads: []*Vertex{start, {Key: 1}},
		Other: leaf,
	}
	var encoder DocumentEncoder
	for range 2 {
		encoded, err := encoder.Encode(nil, root)
		if err != nil {
			t.Fatal(err)
		}
		strictLimits := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
		view, err := OpenDocument(encoded, &strictLimits)
		if err != nil {
			t.Fatal(err)
		}
		if person, ok := view.FindPeople("Ada"); !ok || person.Key() != "Ada" {
			t.Fatal("shared search failed")
		}
		if vertex, ok := view.FindHeads(1); !ok || vertex.Key() != 1 {
			t.Fatal("graph search failed")
		}
		if root.People[0] != beatrice || root.Heads[0] != start || root.Forest[0].Key != 1 ||
			root.Forest[0].Children[0].Key != 5 || start.Edges[0].Rank != 2 || child.Links[0] != second {
			t.Fatal("encoder changed caller data")
		}
		decoded := view.Decode()
		if decoded.People[0] != decoded.Owners[0] || decoded.People[0].Key != "Ada" {
			t.Fatal("shared identity lost")
		}
		if decoded.Forest[0].Key != 0 || decoded.Forest[1].Children[0].Key != -1 ||
			decoded.Forest[1].Children[0].Children[0].Key != 0 {
			t.Fatal("tree order mismatch")
		}
		edges := decoded.Heads[1].Edges
		if edges[0].Rank != 1 || edges[0].Child.Links[0] != decoded.Other || edges[1].Child != decoded.Other {
			t.Fatal("graph identity or order mismatch")
		}
		repeated, err := encoder.Encode(nil, &decoded)
		if err != nil || !bytes.Equal(repeated, encoded) {
			t.Fatalf("unstable encoding %v", err)
		}
	}
}

func TestInvalidGraphKeys(t *testing.T) {
	var encoder DocumentEncoder
	for _, root := range []*Document{
		{People: []*Person{{Key: "same"}, {Key: "same"}}},
		{Heads: []*Vertex{{Key: 1}, {Key: 1}}},
		{Heads: []*Vertex{{Links: []*Vertex{{Key: 2}, {Key: 2}}}}},
		{Forest: []Branch{{Children: []Branch{{Key: 1}, {Key: 1}}}}},
	} {
		if _, err := encoder.Encode(nil, root); !errors.Is(err, wire.ErrUnsorted) {
			t.Fatalf("duplicate keys gave %v", err)
		}
	}
	for _, root := range []*Document{
		{People: []*Person{nil, {}}},
		{Heads: []*Vertex{{Links: []*Vertex{{}, nil}}}},
	} {
		if _, err := encoder.Encode(nil, root); !errors.Is(err, wire.ErrInvalidValue) {
			t.Fatalf("nil pointer gave %v", err)
		}
	}
}

func TestReferenceKeyChecks(t *testing.T) {
	root := &Document{People: []*Person{{Key: "a"}, {Key: "b"}}}
	encoded, err := EncodeDocument(nil, root)
	if err != nil {
		t.Fatal(err)
	}
	limits := wire.DefaultVerifyLimits()
	section, err := wire.OpenSection(encoded, pwkSectionID__Vector_Document_People, &limits)
	if err != nil {
		t.Fatal(err)
	}
	raw := section.Data
	binary.LittleEndian.PutUint32(raw, 2)
	binary.LittleEndian.PutUint32(raw[4:], 1)
	if err := VerifyDocument(encoded, &limits); !errors.Is(err, wire.ErrUnsorted) {
		t.Fatalf("reversed references gave %v", err)
	}
	binary.LittleEndian.PutUint32(raw, ^uint32(0))
	if err := VerifyDocument(encoded, &limits); !errors.Is(err, wire.ErrBoundsViolation) {
		t.Fatalf("invalid reference gave %v", err)
	}
	binary.LittleEndian.PutUint32(raw, 0)
	if err := VerifyDocument(encoded, &limits); !errors.Is(err, wire.ErrInvalidValue) {
		t.Fatalf("absent reference gave %v", err)
	}
}

func TestTreeRangeBeforeKeyOrder(t *testing.T) {
	root := &Document{Forest: []Branch{{Key: 100, Children: []Branch{{Key: 1}, {Key: 2}}}}}
	encoded, err := EncodeDocument(nil, root)
	if err != nil {
		t.Fatal(err)
	}
	limits := wire.DefaultVerifyLimits()
	section, err := wire.OpenSection(encoded, pwkSectionID_Branch, &limits)
	if err != nil {
		t.Fatal(err)
	}
	binary.LittleEndian.PutUint32(section.Data[section.Descriptor.RecordStride:], 42)
	if err := VerifyDocument(encoded, &limits); !errors.Is(err, wire.ErrUnsorted) {
		t.Fatalf("unsorted children gave %v", err)
	}
	binary.LittleEndian.PutUint32(section.Data[4:], 0)
	if err := VerifyDocument(encoded, &limits); !errors.Is(err, wire.ErrCycleOrDAGBomb) {
		t.Fatalf("overlapping range gave %v", err)
	}
}
`
)

func TestGeneratedSortedGraph(t *testing.T) {
	t.Parallel()
	schema := parseAndVetInline(t, sortedGraphSchema)
	files, err := generate(schema, Options{EmitJSONInspect: true})
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, schema.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "graph_test.go"), []byte(sortedGraphTests), 0o600))
	runGoTest(t, directory, "-count=1", "./...")
}

func TestGeneratedCanonicalEncodingAndByteKeyLookups(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, canonicalSchema)
	files, err := generate(definition, Options{EmitTests: true})
	require.NoError(t, err)
	code := string(files[0].Content)
	for _, method := range []string{
		"func (v *DocView) FindEntriesByBytes(key []byte) (EntryView, bool) {",
		"func (v *DocView) LowerBoundEntriesByBytes(prefix []byte) int {",
		"func (v *DocView) FindByNameByBytes(key []byte) (InnerView, bool) {",
		"func (v *DocView) FindTagsBytesByBytes(key []byte) ([]byte, bool) {",
		"func (v EntryView) FindLabelsByBytes(key []byte) (string, bool) {",
	} {
		require.Contains(t, code, method)
	}
	require.NotContains(t, code, "FindNumbersByBytes", "integer sort keys get no byte-key lookup")
	withoutBytes, err := generate(definition, Options{OmitAccessors: AccessorBytes})
	require.NoError(t, err)
	require.NotContains(t, string(withoutBytes[0].Content), "ByBytes(")

	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, definition.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "canonical_test.go"), []byte(canonicalTests), 0o600))
	output := runGoTest(t, directory, "-count=1", "-v", "-run", "CanonicalEncodingIsAContentDigest|ByteKeyLookups|SharedView", "./...")
	require.True(t, strings.Contains(output, "PWKDIGEST "+canonicalDigest), "unexpected canonical digest:\n%s", output)
	runGoTest(t, directory, "-tags", "safe", "-count=1", "./...")
}

const (
	sortedPostingSchema = `package posting_pwk

schema posting

@sorted_by(DocID)
type Posting struct {
	DocID uint32
	Freq  uint16
	Flags uint16
}

@root
type Index record {
	Term     string
	Postings []Posting
	Payload  []byte
}
`
	sortedPostingRuntimeTest = `package posting_pwk

import (
	"bytes"
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func samplePostingIndex() Index {
	return Index{
		Term: "periwinkle",
		Postings: []Posting{
			{DocID: 30, Freq: 3, Flags: 1},
			{DocID: 10, Freq: 1, Flags: 2},
			{DocID: 20, Freq: 2, Flags: 3},
		},
		Payload: []byte{0xca, 0xfe},
	}
}

func TestSortedStructVectors(t *testing.T) {
	input := samplePostingIndex()
	var encoder IndexEncoder
	frame, err := encoder.Encode(nil, &input)
	if err != nil {
		t.Fatalf("Encode failed: %v", err)
	}
	if input.Postings[0].DocID != 30 {
		t.Fatalf("the caller's slice was changed: %+v", input.Postings)
	}

	duplicate := Index{Term: "duplicate", Postings: []Posting{{DocID: 5, Freq: 1}, {DocID: 5, Freq: 2}}}
	if _, err := encoder.Encode(nil, &duplicate); !errors.Is(err, wire.ErrUnsorted) {
		t.Fatalf("duplicate key encode = %v, want ErrUnsorted", err)
	}

	view, err := OpenIndex(frame, nil)
	if err != nil {
		t.Fatalf("OpenIndex failed: %v", err)
	}
	if view.PostingsAt(0).DocID() != 10 || view.PostingsAt(1).DocID() != 20 || view.PostingsAt(2).DocID() != 30 {
		t.Fatal("postings are not sorted on the wire")
	}
	found, ok := view.FindPostings(20)
	if !ok || found.Freq() != 2 || found.Flags() != 3 {
		t.Fatalf("FindPostings(20) = (%+v, %v)", found, ok)
	}
	if _, ok := view.FindPostings(25); ok {
		t.Fatal("FindPostings(25) matched")
	}
	if lowerBound := view.LowerBoundPostings(25); lowerBound != 2 {
		t.Fatalf("LowerBoundPostings(25) = %d, want 2", lowerBound)
	}
	searchAllocations := testing.AllocsPerRun(100, func() {
		item, hit := view.FindPostings(30)
		if !hit || item.DocID() != 30 || view.LowerBoundPostings(15) != 1 {
			t.Fatal("binary search failed")
		}
	})
	if searchAllocations != 0 {
		t.Fatalf("binary search allocations = %v, want 0", searchAllocations)
	}

	corrupt := bytes.Clone(frame)
	first := bytes.Index(corrupt, []byte{10, 0, 0, 0, 1, 0, 2, 0})
	second := bytes.Index(corrupt, []byte{20, 0, 0, 0, 2, 0, 3, 0})
	if first < 0 || second < 0 {
		t.Fatalf("packed struct bytes not found: %d %d", first, second)
	}
	var swap [8]byte
	copy(swap[:], corrupt[first:first+8])
	copy(corrupt[first:first+8], corrupt[second:second+8])
	copy(corrupt[second:second+8], swap[:])
	if _, err := OpenIndex(corrupt, nil); !errors.Is(err, wire.ErrUnsorted) {
		t.Fatalf("unsorted struct vector = %v, want ErrUnsorted", err)
	}
}
`
)

func TestGeneratedSortedStructVectors(t *testing.T) {
	t.Parallel()
	files, err := generate(parseAndVetInline(t, sortedPostingSchema), Options{})
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	packageDirectory := writeGeneratedPackage(t, directory, "posting", files)
	require.NoError(t, os.WriteFile(filepath.Join(packageDirectory, "posting_runtime_test.go"), []byte(sortedPostingRuntimeTest), 0o600))
	runGoTest(t, directory, "./...")
}
