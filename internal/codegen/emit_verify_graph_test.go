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
	"math"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

const (
	bigDAGRuntimeTestSource = `// Copyright 2026 PolitePixels Limited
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

package bigdag_pwk

import (
	"fmt"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestLargeDAGScratchZeroAllocWarmVerify(t *testing.T) {
	const nodeCount = 2100
	var head *Node
	for index := nodeCount - 1; index >= 0; index-- {
		head = &Node{
			Label: fmt.Sprintf("n%04d", index),
			Next:  head,
		}
	}
	graph := &Graph{Head: head}
	wireBytes, err := EncodeGraphWithOptions(nil, graph, wire.EncodeOptions{})
	if err != nil {
		t.Fatalf("EncodeGraphWithOptions failed: %v", err)
	}

	var scratch wire.VerifyScratch
	limits := wire.DefaultVerifyLimits()
	limits.MaxDepth = 4096
	limits.Scratch = &scratch

	if err := VerifyGraph(wireBytes, &limits); err != nil {
		t.Fatalf("VerifyGraph warm-up failed: %v", err)
	}
	allocs := testing.AllocsPerRun(10, func() {
		if err := VerifyGraph(wireBytes, &limits); err != nil {
			t.Fatal(err)
		}
	})
	if allocs != 0 {
		t.Fatalf("warm large-DAG VerifyGraph allocs = %v, want 0", allocs)
	}
}
`
)

func TestLargeDAGVerificationScratchReuse(t *testing.T) {
	t.Parallel()

	schemaSource := `
package bigdag_pwk

schema big_dag

@dag
type Node record {
	Label string
	Next  ?Node
}

@root
type Graph record {
	Head ?Node
}
`
	parsed := parseAndVetInline(t, schemaSource)
	files, err := generate(parsed, Options{
		EmitTests:       false,
		EmitJSONInspect: false,
	})
	require.NoError(t, err)

	moduleDirectory := createTempConsumerModule(t)
	packageDirectory := writeGeneratedPackage(t, moduleDirectory, "bigdag_pwk", files)
	require.NoError(t, os.WriteFile(
		filepath.Join(packageDirectory, "bigdag_runtime_test.go"),
		[]byte(bigDAGRuntimeTestSource),
		0o600,
	))

	runGoTest(t, moduleDirectory, "-v", "-count=1", "./bigdag_pwk")
}

func TestSpecTableRangeConvertsFittingRange(t *testing.T) {
	t.Parallel()
	generator := &emitter{syntax: newSyntax(nil, false)}
	start, count := generator.specTableRange(3, 7, "DAG edge")
	assert.Equal(t, uint16(3), start)
	assert.Equal(t, uint16(4), count)
	require.NoError(t, generator.err)
}

func TestSpecTableRangeFailsGenerationOnOverflow(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name  string
		first int
		end   int
	}{
		{name: "end beyond uint16", first: math.MaxUint16 - 1, end: math.MaxUint16 + 1},
		{name: "negative first", first: -1, end: 2},
		{name: "end before first", first: 5, end: 4},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			generator := &emitter{syntax: newSyntax(nil, false)}
			start, count := generator.specTableRange(testCase.first, testCase.end, "DAG union arm")
			assert.Zero(t, start)
			assert.Zero(t, count)
			require.ErrorIs(t, generator.err, errVerifierSpecOverflow)
		})
	}
}
