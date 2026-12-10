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
	"bytes"
	"context"
	"fmt"
	"go/format"
	"go/token"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

const (
	seedSchema = `package seed_pwk
schema seed

type State enum uint8 {
 Ready = 7
 Done = 8
}

type Item struct {
 States [2][3]State
}

type Choice union {
 More Node = 1
 Last State = 2
}

@tree
type Node record {
 Choice Choice
 Next ?Node
}

@root
type Root record {
 Head Node
 Items [3]Item
 Optional ?State
}
`
	largeDAGSchema = `package largedag_pwk
schema large_dag

@dag
type Node record {
 Label string
 Next ?Node
}

@root
type Graph record {
 Head ?Node
}
`
	largeDAGCorpusTestSource = `package largedag_pwk

import (
	"fmt"
	"os"
	"path/filepath"
	"testing"
)

func TestWriteLargeDAGCorpus(t *testing.T) {
	var head *Node
	for index := 2100; index >= 0; index-- {
		head = &Node{Label: fmt.Sprintf("n%04d", index), Next: head}
	}
	encoded, err := EncodeGraph(nil, &Graph{Head: head})
	if err != nil {
		t.Fatal(err)
	}
	directory := filepath.Join("testdata", "fuzz", "FuzzVerifyGraphNoPanicAndZeroAlloc")
	if err := os.MkdirAll(directory, 0o750); err != nil {
		t.Fatal(err)
	}
	entry := fmt.Appendf(nil, "go test fuzz v1\n[]byte(%q)\n", encoded)
	if err := os.WriteFile(filepath.Join(directory, "large-dag"), entry, 0o600); err != nil {
		t.Fatal(err)
	}
}
`
)

func TestGeneratedSeedRequiredValues(t *testing.T) {
	t.Parallel()
	parsed := parseAndVetInline(t, seedSchema)
	options := Options{EmitTests: true}
	files, err := GenerateContext(t.Context(), parsed, options)
	require.NoError(t, err)
	require.Len(t, files, 2)
	require.Contains(t, string(files[1].Content), "ChoiceLast{Value: StateReady}")
	require.Contains(t, string(files[1].Content), "[2][3]State")
	require.Contains(t, string(files[1].Content), "[3]Item")
	module := createTempConsumerModule(t)
	writeGeneratedPackage(t, module, "seed", files)
	runGoCommand(t, module, "test", "-short", "./seed")
}

func TestGeneratedFuzzAllocationCheckAcceptsLargeDAG(t *testing.T) {
	t.Parallel()
	if testing.Short() {
		t.Skip("builds and runs a generated package")
	}
	parsed := parseAndVetInline(t, largeDAGSchema)
	files, err := GenerateContext(t.Context(), parsed, Options{EmitTests: true})
	require.NoError(t, err)
	require.Len(t, files, 2)
	require.Contains(t, string(files[1].Content), "allocationLimits.Scratch = new(wire.VerifyScratch)")
	module := createTempConsumerModule(t)
	packageDirectory := writeGeneratedPackage(t, module, "largedag_pwk", files)
	require.NoError(t, os.WriteFile(filepath.Join(packageDirectory, "corpus_test.go"), []byte(largeDAGCorpusTestSource), 0o600))
	runGoCommand(t, module, "test", "-count=1", "-run", "^TestWriteLargeDAGCorpus$", "./largedag_pwk")
	runGoCommand(t, module, "test", "-count=1", "-run", "^FuzzVerifyGraphNoPanicAndZeroAlloc$", "./largedag_pwk")
}

func TestSeedRequiredRecordChain(t *testing.T) {
	t.Parallel()
	var declarations strings.Builder
	declarations.WriteString("package deep_pwk\nschema deep\n@root\n")
	for index := range 12 {
		fmt.Fprintf(&declarations, "type Layer%d record {\n Child Layer%d\n}\n", index, index+1)
	}
	declarations.WriteString("type Layer12 record {\n Value uint16\n}\n")
	parsed := parseAndVetInline(t, declarations.String())
	files, err := GenerateContext(t.Context(), parsed, Options{EmitTests: true})
	require.NoError(t, err)
	require.Len(t, files, 2)
	require.Contains(t, string(files[1].Content), "&Layer12{}")
}

func TestSeedRejectsRequiredCycle(t *testing.T) {
	t.Parallel()
	parsed := parseAndVetInline(t, seedSchema)
	parsed.Unions[0].Variants = parsed.Unions[0].Variants[:1]
	source := newEmitter(parsed, &parsed.Records[1], "seed_pwk", emitScope{})
	_, err := source.emitTestFile()
	require.ErrorIs(t, err, errSeedCycle)
	require.ErrorContains(t, err, "Choice")
	_, err = emitLineageTestFile(nil, false)
	require.ErrorIs(t, err, errSyntax)
	_, err = emitLineageTestFile(&lineageEmitter{syntax: new(syntax), revisions: []schema.LineageRevision{{Version: 1}}, emitters: []*emitter{source}}, false)
	require.ErrorIs(t, err, errSeedCycle)
	require.ErrorContains(t, err, "revision 1")
}

func TestSeedInvalidTypes(t *testing.T) {
	t.Parallel()
	parsed := parseAndVetInline(t, seedSchema)
	source := newEmitter(parsed, &parsed.Records[0], "seed_pwk", emitScope{})
	builder := seedBuilder{source: source, active: map[string]bool{}, remaining: maxSeedWork}
	_, err := builder.record(nil, 0)
	require.ErrorIs(t, err, errSyntax)
	_, err = builder.enumeration(&schema.EnumDeclaration{Name: "Empty"})
	require.ErrorIs(t, err, errSyntax)
	_, err = builder.union(&schema.UnionDeclaration{Name: "Empty"}, 0)
	require.ErrorIs(t, err, errSyntax)
	for _, expression := range []*schema.TypeExpression{
		nil,
		{Kind: schema.TypeNamed, Name: "Missing"},
		{Kind: schema.TypeArray},
		{Kind: schema.TypeArray, ArrayLength: 1},
		{Kind: schema.TypeNamed, Name: "Choice"},
		{Kind: schema.TypeNamed, Name: "Node"},
		{Kind: schema.TypeNamed, Name: "State", Optional: true},
		{Kind: schema.TypeString},
		{Kind: schema.TypeSlice},
		{Kind: schema.TypeMap},
	} {
		_, err = builder.field(expression, 0, true)
		require.ErrorIs(t, err, errSyntax)
	}
	for _, variant := range []*schema.UnionVariant{
		{Name: "Empty", PayloadKind: schema.UnionPayloadRecord},
		{Name: "Empty", PayloadKind: schema.UnionPayloadEnum},
		{Name: "Bad", PayloadKind: schema.UnionPayloadEnum, Payload: &schema.TypeExpression{Kind: schema.TypeNamed, Name: "Missing"}},
		{Name: "Bad", PayloadKind: schema.UnionPayloadRecord, Payload: &schema.TypeExpression{Kind: schema.TypeNamed, Name: "Missing"}},
		{Name: "Wide", PayloadKind: schema.UnionPayloadScalar, Payload: &schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU64}},
		{Name: "Bad", PayloadKind: schema.UnionPayloadString, Payload: &schema.TypeExpression{Kind: schema.TypeBytes}},
	} {
		_, err = builder.payload(variant, 0)
		require.ErrorIs(t, err, errSyntax)
	}
}

func TestSeedBoundsAndCancellation(t *testing.T) {
	t.Parallel()
	parsed := parseAndVetInline(t, seedSchema)
	source := newEmitter(parsed, &parsed.Records[0], "seed_pwk", emitScope{})
	builder := seedBuilder{source: source, active: map[string]bool{}, remaining: maxSeedWork}
	_, err := builder.record(source.root, wire.DefaultMaxDepth+1)
	require.ErrorIs(t, err, ErrOutputLimit)
	expression := schema.TypeExpression{Kind: schema.TypeArray, ArrayLength: wire.DefaultMaxRecordStride, Element: &schema.TypeExpression{Kind: schema.TypeNamed, Name: "State"}}
	value, err := builder.field(&expression, 0, false)
	require.NoError(t, err)
	var rendered bytes.Buffer
	require.NoError(t, format.Node(&rendered, token.NewFileSet(), value.value))
	require.Less(t, rendered.Len(), 256)
	require.Equal(t, 1, strings.Count(rendered.String(), "StateReady"))
	nested := schema.TypeExpression{Kind: schema.TypeArray, ArrayLength: 2, Element: &expression}
	_, err = builder.field(&nested, 0, false)
	require.ErrorIs(t, err, ErrOutputLimit)
	builder.remaining = 1
	_, err = builder.record(source.root, 0)
	require.ErrorIs(t, err, ErrOutputLimit)
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	source.output = outputFor(ctx, Options{})
	_, err = source.emitTestFile()
	require.ErrorIs(t, err, context.Canceled)
}
