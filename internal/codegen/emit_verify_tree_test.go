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
	"fmt"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

const (
	treeRoundTripHelpers = `
func roundTrip(t *testing.T, value *Doc) []byte {
	t.Helper()
	frame, err := EncodeDoc(nil, value)
	if err != nil {
		t.Fatal(err)
	}
	strictLimits := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	if err := VerifyDoc(frame, &strictLimits); err != nil {
		t.Fatalf("strict verification: %v", err)
	}
	view, err := OpenDoc(frame, nil)
	if err != nil {
		t.Fatalf("compatible verification: %v", err)
	}
	decoded := view.Decode()
	if !reflect.DeepEqual(&decoded, value) {
		t.Fatalf("decoded %#v\nwant %#v", decoded, *value)
	}
	again, err := EncodeDoc(nil, &decoded)
	if err != nil || !bytes.Equal(frame, again) {
		t.Fatalf("encoding the decoded value again gave other bytes: %v", err)
	}
	return frame
}
`
	treeOwnedClaimSchema = `
package treeowned_pwk

schema treeowned

type Sub record {
	Tag  string
	Back ?Node
}

type Mid record {
	Tag   string
	Child ?Node
	Sub   ?Sub
}

@tree
type Node record {
	Label string
	One   ?Mid
	Subs  []Sub
	Kids  []Node
}

@root
type Doc record {
	Top   ?Node
	Nodes []Node
}
`
	treeOwnedClaimTests = `package treeowned_pwk

import (
	"bytes"
	"encoding/binary"
	"errors"
	"reflect"
	"testing"

	"piko.sh/periwinkle/wire"
)
` + treeRoundTripHelpers + `
func TestOwnedRecordsInsideATreeFollowTheWalk(t *testing.T) {
	roundTrip(t, &Doc{Top: &Node{
		Label: "root",
		One:   &Mid{Tag: "mid", Sub: &Sub{Tag: "inner", Back: &Node{Label: "back"}}, Child: &Node{Label: "child"}},
		Subs:  []Sub{{Tag: "s0"}, {Tag: "s1", Back: &Node{Label: "s1 back", One: &Mid{Tag: "deep", Sub: &Sub{Tag: "deep sub"}}}}},
		Kids:  []Node{{Label: "kid", One: &Mid{Tag: "kid mid"}, Subs: []Sub{{Tag: "kid sub"}}}},
	}})
	roundTrip(t, &Doc{
		Top:   &Node{Label: "a", One: &Mid{Tag: "a mid", Sub: &Sub{Tag: "a sub"}}},
		Nodes: []Node{{Label: "b", Subs: []Sub{{Tag: "b sub"}}, One: &Mid{Tag: "b mid"}}},
	})
}

func TestTreeWalkClaimsAreChecked(t *testing.T) {
	frame := roundTrip(t, &Doc{Top: &Node{Label: "root", One: &Mid{Tag: "first"}, Kids: []Node{{Label: "kid", One: &Mid{Tag: "second"}}}}})
	strict := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	compatible := wire.DefaultVerifyLimits()
	patch := func(first, second uint32) []byte {
		patched := bytes.Clone(frame)
		section, err := OpenDocSection(patched, pwkSectionID_Node, &compatible)
		if err != nil {
			t.Fatal(err)
		}
		records := section.Bytes()
		stride := int(section.Stride())
		binary.LittleEndian.PutUint32(records[4:8], first)
		binary.LittleEndian.PutUint32(records[stride+4:stride+8], second)
		return patched
	}
	swapped := patch(2, 1)
	if err := VerifyDoc(swapped, &strict); !errors.Is(err, wire.ErrNonCanonical) {
		t.Fatalf("strict verification of claims out of walk order gave %v", err)
	}
	if err := VerifyDoc(swapped, &compatible); !errors.Is(err, wire.ErrNonCanonical) {
		t.Fatalf("compatible verification of claims out of walk order gave %v", err)
	}
	shared := patch(1, 1)
	if err := VerifyDoc(shared, &compatible); !errors.Is(err, wire.ErrNonCanonical) {
		t.Fatalf("compatible verification of a record with two owners gave %v", err)
	}
	skipped := patch(0, 2)
	if err := VerifyDoc(skipped, &strict); !errors.Is(err, wire.ErrNonCanonical) {
		t.Fatalf("strict verification of an unclaimed record gave %v", err)
	}
	view, err := OpenDoc(skipped, &compatible)
	if err != nil {
		t.Fatalf("compatible verification of a skipped record: %v", err)
	}
	if decoded := view.Decode(); decoded.Top.One != nil || decoded.Top.Kids[0].One.Tag != "second" {
		t.Fatalf("decoded %#v", decoded)
	}
}

func TestTreeExternalRootCountIsChecked(t *testing.T) {
	frame := roundTrip(t, &Doc{Top: &Node{Label: "root", Kids: []Node{{Label: "kid"}}}})
	limits := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	header, err := wire.OpenHeader(frame, &limits)
	if err != nil {
		t.Fatal(err)
	}
	var sections [pwkSlotCount]pwkSectionMeta
	var diagnostic wire.VerifyDiagnostic
	if err := pwkVerifyDirectory(frame, header.SectionCount, &limits, &sections, &diagnostic); err != nil {
		t.Fatal(err)
	}
	nodeCount := uint64(sections[pwkSlot_Node].Count)
	for _, check := range []struct {
		message       string
		externalCount uint64
	}{
		{message: "tree has no external roots", externalCount: 0},
		{message: "tree has more external roots than nodes", externalCount: nodeCount + 1},
	} {
		diagnostic = wire.VerifyDiagnostic{}
		err := pwkVerifyTree_Node(frame, &limits, &sections, check.externalCount, &diagnostic)
		if !errors.Is(err, wire.ErrNonCanonical) || diagnostic.Message != check.message {
			t.Fatalf("external count %d gave %v with message %q, want %q", check.externalCount, err, diagnostic.Message, check.message)
		}
	}
	diagnostic = wire.VerifyDiagnostic{}
	if err := pwkVerifyTree_Node(frame, &limits, &sections, nodeCount, &diagnostic); errors.Is(err, wire.ErrNonCanonical) && diagnostic.Message == "tree has more external roots than nodes" {
		t.Fatalf("external count equal to the node count was rejected as too many roots")
	}
}
`
	treeMapClaimSchema = `
package treemap_pwk

schema treemap

type Mid record {
	Tag   string
	Child ?Node
}

@tree
type Node record {
	Label string
	One   ?Mid
	ByKey map[string]Mid
	Kids  []Node
}

@root
type Doc record {
	Top   ?Node
	Nodes []Node
}
`
	treeMapClaimTests = `package treemap_pwk

import (
	"bytes"
	"reflect"
	"testing"

	"piko.sh/periwinkle/wire"
)
` + treeRoundTripHelpers + `
func TestMapEntriesInsideATreeFollowTheWalk(t *testing.T) {
	roundTrip(t, &Doc{Top: &Node{
		Label: "root",
		One:   &Mid{Tag: "one", Child: &Node{Label: "one child", ByKey: map[string]Mid{"z": {Tag: "z"}}}},
		ByKey: map[string]Mid{
			"b": {Tag: "b", Child: &Node{Label: "b child", One: &Mid{Tag: "b one"}}},
			"a": {Tag: "a"},
		},
		Kids: []Node{{Label: "kid", ByKey: map[string]Mid{"k": {Tag: "k"}}, One: &Mid{Tag: "kid one"}}},
	}})
}
`
	treeUnionClaimSchema = `
package treeunion_pwk

schema treeunion

type Leaf record {
	Name string
}

type Mid record {
	Tag   string
	Child ?Node
	Leaf  ?Leaf
	Kids  []Node
}

type Arm union {
	Node Node = 1
	Mid  Mid  = 2
	Leaf Leaf = 3
}

@tree
type Node record {
	Label string
	One   ?Mid
	Mids  []Mid
	ByKey map[string]Mid
	Kids  []Node
	Arm   ?Arm
	Arms  []Arm
	Leaf  ?Leaf
}

type Out union {
	Node Node = 1
	Leaf Leaf = 2
}

@root
type Doc record {
	Top   ?Node
	Out   ?Out
	Arms  []Out
	Nodes []Node
	Leafs []Leaf
}
`
	treeUnionClaimTests = `package treeunion_pwk

import (
	"bytes"
	"reflect"
	"testing"

	"piko.sh/periwinkle/wire"
)
` + treeRoundTripHelpers + `
func TestUnionArmsInsideATreeFollowTheWalk(t *testing.T) {
	roundTrip(t, &Doc{
		Top: &Node{
			Label: "root",
			One:   &Mid{Tag: "one", Leaf: &Leaf{Name: "one leaf"}, Kids: []Node{{Label: "one kid", Arm: ArmMid{Value: &Mid{Tag: "arm in kid"}}}}},
			Mids:  []Mid{{Tag: "m0", Child: &Node{Label: "m0 child"}}, {Tag: "m1", Leaf: &Leaf{Name: "m1 leaf"}}},
			ByKey: map[string]Mid{"k": {Tag: "k", Leaf: &Leaf{Name: "k leaf"}}},
			Arm:   ArmMid{Value: &Mid{Tag: "arm", Child: &Node{Label: "arm child"}}},
			Arms:  []Arm{ArmLeaf{Value: &Leaf{Name: "arms leaf"}}, ArmMid{Value: &Mid{Tag: "arms mid"}}, ArmNode{Value: &Node{Label: "arms node"}}},
			Leaf:  &Leaf{Name: "root leaf"},
		},
		Out:   OutNode{Value: &Node{Label: "out", One: &Mid{Tag: "out one"}}},
		Arms:  []Out{OutLeaf{Value: &Leaf{Name: "out leaf"}}},
		Nodes: []Node{{Label: "n", Arms: []Arm{ArmMid{Value: &Mid{Tag: "n arm"}}}}},
		Leafs: []Leaf{{Name: "doc leaf"}},
	})
}
`
	treeRootMapSchema = `
package treerootmap_pwk

schema treerootmap

@root
@tree
type Doc record {
	Label string
	Kids  map[string]Doc
}
`
	treeRootMapTests = `package treerootmap_pwk

import (
	"bytes"
	"reflect"
	"testing"

	"piko.sh/periwinkle/wire"
)
` + treeRoundTripHelpers + `
func TestRecursiveRootWithAMapOfItself(t *testing.T) {
	roundTrip(t, &Doc{Label: "a", Kids: map[string]Doc{"x": {Label: "b"}}})
	roundTrip(t, &Doc{Label: "a", Kids: map[string]Doc{
		"x": {Label: "b", Kids: map[string]Doc{"y": {Label: "c"}, "z": {Label: "d"}}},
		"w": {Label: "e", Kids: map[string]Doc{"q": {Label: "f", Kids: map[string]Doc{"r": {Label: "g"}}}}},
	}})
	var encoder DocEncoder
	for range 3 {
		if _, err := encoder.Encode(nil, &Doc{Label: "warm", Kids: map[string]Doc{"a": {Label: "1"}, "b": {Label: "2"}, "c": {Label: "3"}}}); err != nil {
			t.Fatal(err)
		}
	}
	value := Doc{Label: "a", Kids: map[string]Doc{"x": {Label: "b", Kids: map[string]Doc{"y": {Label: "c"}}}}}
	frame, err := encoder.Encode(nil, &value)
	if err != nil {
		t.Fatal(err)
	}
	strictLimits := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	if err := VerifyDoc(frame, &strictLimits); err != nil {
		t.Fatalf("strict verification after reuse: %v", err)
	}
	var decoder DocDecoder
	view, err := OpenDoc(frame, nil)
	if err != nil {
		t.Fatal(err)
	}
	var decoded Doc
	view.DecodeInto(&decoded, &decoder)
	if !reflect.DeepEqual(decoded, value) {
		t.Fatalf("DecodeInto gave %#v", decoded)
	}
}
`
)

func TestGeneratedTreeOwnedClaimsFollowTheWalk(t *testing.T) {
	t.Parallel()
	for name, probe := range map[string][2]string{
		"fields and slices": {treeOwnedClaimSchema, treeOwnedClaimTests},
		"maps":              {treeMapClaimSchema, treeMapClaimTests},
		"unions":            {treeUnionClaimSchema, treeUnionClaimTests},
		"root map":          {treeRootMapSchema, treeRootMapTests},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			runGeneratedEncodeProbe(t, probe[0], probe[1])
		})
	}
}

func sortedTreeSchema(keyType string) string {
	return fmt.Sprintf(`
package sortedtree_pwk

schema sortedtree

type Level enum int16 {
	LOW  = -1
	HIGH = 1
}

@tree
@sorted_by(Key)
type Branch record {
	Key      %s
	Children []Branch
}

@root
type Doc record {
	Forest []Branch
}
`, keyType)
}

func TestTreeAnchorSortKeysCheckEveryScalarAndEnumKind(t *testing.T) {
	t.Parallel()
	for keyType, kind := range map[string]string{
		"string": "SortKeyString",
		"uint8":  "SortKeyU8",
		"int8":   "SortKeyI8",
		"uint16": "SortKeyU16",
		"int16":  "SortKeyI16",
		"uint32": "SortKeyU32",
		"int32":  "SortKeyI32",
		"uint64": "SortKeyU64",
		"int64":  "SortKeyI64",
		"Level":  "SortKeyI16",
	} {
		t.Run(keyType, func(t *testing.T) {
			t.Parallel()
			files, err := generate(parseAndVetInline(t, sortedTreeSchema(keyType)), Options{})
			require.NoError(t, err)
			assert.Contains(t, string(files[0].Content), "AnchorSortKeyKind: wire."+kind)
		})
	}
}

func TestScalarSortKeyKindNamesEveryScalar(t *testing.T) {
	t.Parallel()
	for kind, name := range map[schema.ScalarKind]string{
		schema.ScalarNone: "",
		schema.ScalarBool: "SortKeyBool",
		schema.ScalarU8:   "SortKeyU8",
		schema.ScalarI8:   "SortKeyI8",
		schema.ScalarU16:  "SortKeyU16",
		schema.ScalarI16:  "SortKeyI16",
		schema.ScalarU32:  "SortKeyU32",
		schema.ScalarI32:  "SortKeyI32",
		schema.ScalarU64:  "SortKeyU64",
		schema.ScalarI64:  "SortKeyI64",
		schema.ScalarF32:  "SortKeyF32",
		schema.ScalarF64:  "SortKeyF64",
	} {
		assert.Equal(t, name, scalarSortKeyKindName(kind), "scalar kind %d", kind)
	}
}

func TestTreeAnchorWithAnUnsupportedSortKeyFailsGeneration(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, sortedTreeSchema("uint32"))
	anchor := sortedTreeAnchor(t, definition)
	anchor.Fields[anchor.SortedByFieldIndex].Type = schema.TypeExpression{Kind: schema.TypeBytes}
	_, err := generate(definition, Options{})
	require.Error(t, err)
	assert.Contains(t, err.Error(), "unsupported @sorted_by key type on tree anchor Branch")
}

func sortedTreeAnchor(t *testing.T, definition *schema.Schema) *schema.RecordDeclaration {
	t.Helper()
	for index := range definition.Records {
		if record := &definition.Records[index]; record.Name == "Branch" {
			require.NotEmpty(t, record.SortedBy)
			return record
		}
	}
	require.FailNow(t, "missing Branch record")
	return nil
}
