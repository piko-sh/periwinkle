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

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

const (
	jsonDepthRootSchema = `
package jsondepthroot_pwk

schema jsondepthroot

type Pos struct {
	X uint32
}

type Meta record {
	P Pos
}

@root
@tree
type Node record {
	M        Meta
	Children []Node
}
`
	jsonDepthRootTests = `package jsondepthroot_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func chain(length int) *Node {
	root := &Node{M: &Meta{}}
	current := root
	for index := 1; index < length; index++ {
		current.Children = []Node{{M: &Meta{P: Pos{X: uint32(index)}}}}
		current = &current.Children[0]
	}
	return root
}

func TestJSONDepthMatchesVerification(t *testing.T) {
	for _, length := range []int{1, 2, 64, int(wire.DefaultMaxDepth)} {
		frame, err := EncodeNode(nil, chain(length))
		if err != nil {
			t.Fatalf("EncodeNode: %v", err)
		}
		for _, maxDepth := range []uint32{uint32(length) - 1, uint32(length), uint32(length) + 1} {
			if maxDepth == 0 {
				continue
			}
			limits := wire.DefaultVerifyLimits(wire.WithMaxDepth(maxDepth))
			verifyErr := VerifyNode(frame, &limits)
			_, inspectErr := InspectNodeJSON(frame, &limits)
			if (verifyErr == nil) != (inspectErr == nil) {
				t.Fatalf("depth %d with MaxDepth %d: VerifyNode = %v, InspectNodeJSON = %v", length, maxDepth, verifyErr, inspectErr)
			}
			if verifyErr != nil {
				if !errors.Is(inspectErr, wire.ErrLimitExceeded) {
					t.Fatalf("depth %d with MaxDepth %d: InspectNodeJSON = %v", length, maxDepth, inspectErr)
				}
				continue
			}
			view, err := OpenNode(frame, &limits)
			if err != nil {
				t.Fatalf("OpenNode: %v", err)
			}
			if _, err := view.AppendJSON(nil, 1<<26); err != nil {
				t.Fatalf("depth %d with MaxDepth %d: AppendJSON = %v", length, maxDepth, err)
			}
			if maxDepth != uint32(length) || maxDepth == 1 {
				continue
			}
			if _, err := view.AppendJSONLimits(nil, 1<<26, maxDepth-1); !errors.Is(err, wire.ErrLimitExceeded) {
				t.Fatalf("depth %d with JSON depth limit %d: AppendJSONLimits = %v", length, maxDepth-1, err)
			}
		}
	}
}
`
	jsonDepthChildSchema = `
package jsondepthchild_pwk

schema jsondepthchild

type Pos struct {
	X uint32
}

type Meta record {
	P Pos
}

@tree
type Branch record {
	M        Meta
	Children []Branch
}

type Holder record {
	Top ?Branch
}

@root
type Forest record {
	Holder Holder
	Top    ?Branch
}
`
	jsonDepthChildTests = `package jsondepthchild_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func chain(length int) *Branch {
	root := &Branch{M: &Meta{}}
	current := root
	for index := 1; index < length; index++ {
		current.Children = []Branch{{M: &Meta{P: Pos{X: uint32(index)}}}}
		current = &current.Children[0]
	}
	return root
}

func TestJSONDepthMatchesVerificationBelowRoot(t *testing.T) {
	length := int(wire.DefaultMaxDepth)
	frame, err := EncodeForest(nil, &Forest{Holder: &Holder{Top: chain(length)}, Top: chain(length)})
	if err != nil {
		t.Fatalf("EncodeForest: %v", err)
	}
	for _, maxDepth := range []uint32{uint32(length) - 1, uint32(length)} {
		limits := wire.DefaultVerifyLimits(wire.WithMaxDepth(maxDepth))
		verifyErr := VerifyForest(frame, &limits)
		_, inspectErr := InspectForestJSON(frame, &limits)
		if (verifyErr == nil) != (inspectErr == nil) {
			t.Fatalf("MaxDepth %d: VerifyForest = %v, InspectForestJSON = %v", maxDepth, verifyErr, inspectErr)
		}
		if verifyErr != nil && !errors.Is(inspectErr, wire.ErrLimitExceeded) {
			t.Fatalf("MaxDepth %d: InspectForestJSON = %v", maxDepth, inspectErr)
		}
	}
}
`
)

func TestGeneratedJSONDepthMatchesVerification(t *testing.T) {
	t.Parallel()
	directory := createTempConsumerModule(t)
	for _, fixture := range []struct {
		schema, tests, name string
	}{
		{schema: jsonDepthRootSchema, tests: jsonDepthRootTests, name: "json_depth_test.go"},
		{schema: jsonDepthChildSchema, tests: jsonDepthChildTests, name: "json_depth_test.go"},
	} {
		definition := parseAndVetInline(t, fixture.schema)
		files, err := generate(definition, Options{EmitJSONInspect: true})
		require.NoError(t, err)
		generated := writeGeneratedPackage(t, directory, definition.Package, files)
		require.NoError(t, os.WriteFile(filepath.Join(generated, fixture.name), []byte(fixture.tests), 0o600))
	}
	runGoTest(t, directory, "-count=1", "./...")
}

func scanUnionCycle(generator *emitter, declaration *schema.UnionDeclaration) int {
	payloadCycles := generator.unionPayloadCycles(declaration)
	for index := range generator.schema.Records {
		record := &generator.schema.Records[index]
		if !record.InCyclicSCC || !payloadCycles[record.SCCIndex] {
			continue
		}
		for fieldIndex := range record.Fields {
			if typeNames(&record.Fields[fieldIndex].Type, declaration.Name) {
				return record.SCCIndex
			}
		}
	}
	return -1
}

func typeNames(expression *schema.TypeExpression, name string) bool {
	if expression == nil {
		return false
	}
	if expression.Kind == schema.TypeNamed && expression.Name == name {
		return true
	}
	return typeNames(expression.Element, name) || typeNames(expression.Value, name)
}

func TestUnionCyclesMatchAFullScan(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, `
package unioncycles_pwk

schema unioncycles

type Leaf record {
	Value uint32
}

type Step union {
	Next Node  = 1
	Stop Leaf  = 2
}

type Unused union {
	Next Node = 1
}

type Outside union {
	Value Leaf = 1
}

@tree
type Node record {
	Steps   []Step
	ByName  map[string]Step
	Outside ?Outside
}

@root
type Doc record {
	Top    ?Node
	Unused ?Unused
}
`)
	root, ok := definition.RootRecord()
	require.True(t, ok)
	generator := newEmitter(definition, root, definition.Package, defaultSingleScope())
	cycles := make(map[string]int, len(definition.Unions))
	for index := range definition.Unions {
		declaration := &definition.Unions[index]
		cycles[declaration.Name] = generator.unionCycle(declaration)
		require.Equal(t, scanUnionCycle(generator, declaration), cycles[declaration.Name], declaration.Name)
	}
	require.GreaterOrEqual(t, cycles["Step"], 0)
	require.Equal(t, -1, cycles["Unused"])
	require.Equal(t, -1, cycles["Outside"])
}
