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

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestGeneratedFrame(t *testing.T) {
	t.Parallel()
	schema := parseAndVetInline(t, string(testdataSource(t, "encode", "runtime.pwk")))
	files, err := generate(schema, Options{EmitJSONInspect: true})
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, schema.Package, files)
	copyTestdataFile(t, filepath.Join(generated, "frame_test.go"), "encode", "runtime_test.go.txt")
	runGoTest(t, directory, "-count=1", "./...")
}

func TestGeneratedRecordPrefixTailDiagnostics(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, `package records_pwk
schema records

type Item record {
	ID uint64
	Name string
	Label string
	Code uint32
}

type PartialItem record {
	Name string
	Data [5]uint8
}

@root
type Root record {
	Items []Item
	PartialItems []PartialItem
}
`)
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, definition.Package, files)
	copyTestdataFile(t, filepath.Join(generated, "records_test.go"), "encode", "record_prefix_tail_test.go.txt")
	runGoCommand(t, directory, "test", "-count=1", "./...")
	runGoCommand(t, directory, "test", "-tags", "safe", "-count=1", "./...")
}

func TestGeneratedSortedKeyUTF8Policy(t *testing.T) {
	t.Parallel()
	runEncodeProbeFixture(t, "sorted_key")
}

func TestGeneratedRecursiveRoot(t *testing.T) {
	t.Parallel()
	for _, annotation := range []string{"@tree", "@dag"} {
		t.Run(annotation, func(t *testing.T) {
			schema := parseAndVetInline(t, "package nodes\nschema nodes\n@root\n"+annotation+"\ntype Node record {\n Number uint32\n Next ?Node\n}\n")
			files, err := generate(schema, Options{EmitJSONInspect: true})
			require.NoError(t, err)
			directory := createTempConsumerModule(t)
			generated := writeGeneratedPackage(t, directory, schema.Package, files)
			copyTestdataFile(t, filepath.Join(generated, "node_test.go"), "encode", "recursive_frame_test.go.txt")
			runGoTest(t, directory, "-count=1", "./...")
		})
	}
}

func TestGeneratedPrivateTypeNames(t *testing.T) {
	t.Parallel()

	parsed := parseAndVetInline(t, `
package sample
schema sample

type buffer enum uint8 {
	Zero = 0
	One = 1
}
type index enum uint8 {
	Zero = 0
	One = 1
}
type v struct {
	Number buffer
}
type count record {
	Values []index
}

@root
type document record {
	Value buffer
	Items []index
	Choices map[string]index
	Detail v
	Rows []count
}
`)
	files, err := GenerateContext(t.Context(), parsed, Options{EmitJSONInspect: true, EmitTests: true})
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	writeGeneratedPackage(t, directory, parsed.Package, files)
	runGoCommand(t, directory, "test", "./...")
}

func TestGeneratedUnionSliceRecordOrder(t *testing.T) {
	t.Parallel()
	runEncodeProbeFixture(t, "union_order")
}

func TestGeneratedDAGIntermediateClaimOrder(t *testing.T) {
	t.Parallel()
	runEncodeProbeFixture(t, "dag_order")
}

func TestGeneratedTreeEdgesThroughUnionsAndMaps(t *testing.T) {
	t.Parallel()
	runEncodeProbeFixture(t, "tree_edges")
}

func TestGeneratedOpenEnumAndInternOrder(t *testing.T) {
	t.Parallel()
	runEncodeProbeFixture(t, "encode_rules")
}

func runEncodeProbeFixture(t *testing.T, name string) {
	t.Helper()
	runGeneratedEncodeProbe(t,
		string(testdataSource(t, "encode", name+".pwk")),
		string(testdataSource(t, "encode", name+"_test.go.txt")))
}

func runGeneratedEncodeProbe(t *testing.T, schemaSource, testSource string) {
	t.Helper()
	definition := parseAndVetInline(t, schemaSource)
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, definition.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "probe_test.go"), []byte(testSource), 0o600))
	runGoTest(t, directory, "-count=1", "./...")
}

func TestGeneratedEncoderRejectsCyclicValues(t *testing.T) {
	t.Parallel()
	runEncodeProbeFixture(t, "cyclic_values")
}

func TestGeneratedStringFreeRootBesideValueRoot(t *testing.T) {
	t.Parallel()
	runEncodeProbeFixture(t, "string_free_value_roots")
}

func TestDirectRecordSliceAllocations(t *testing.T) {
	t.Parallel()
	runEncodeProbeFixture(t, "readings")
}

func TestDirectStringSlots(t *testing.T) {
	t.Parallel()
	runEncodeProbeFixture(t, "labels")
}

func TestRecordAllocationDirectives(t *testing.T) {
	t.Parallel()

	definition := parseAndVetInline(t, `package sample

schema sample

type Item record {
	Label string
}

@root
type Batch record {
	Items  []Item
	Chunks [][]byte
}
`)
	files, err := generate(definition, Options{EmitRocqDirectives: true})
	require.NoError(t, err)
	source := string(files[0].Content)
	const noAlloc = "//rocq:allocates 0 claim=P-CODEGEN-PERF\nfunc "
	require.Contains(t, source, noAlloc+"(e *BatchEncoder) pwkWriteRecord_Item(")
	require.NotContains(t, source, noAlloc+"(e *BatchEncoder) pwkWriteRecord_Batch(")
	require.Contains(t, source, noAlloc+"pwkVerifyRecord_Item(")
	require.Contains(t, source, noAlloc+"pwkVerifyVector_")
}

func TestDirectRecordSliceEligibility(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name       string
		annotation string
		fields     string
		extra      string
		borrow     bool
	}{
		{name: "sole owner", borrow: true},
		{name: "unrelated root", extra: "@root\ntype Other record { ID uint64 }\n", borrow: true},
		{name: "other root owner", extra: "@root\ntype Other record { Items []Item }\n"},
		{name: "deprecated owner", extra: "@root\ntype Other record { Legacy []Item @deprecated }\n"},
		{name: "second slice", fields: "Again []Item\n"},
		{name: "record reference", fields: "Extra ?Item\n"},
		{name: "map value", fields: "Other map[string]Item\n"},
		{name: "union payload", fields: "Value Choice\n", extra: "type Choice union { Child Item = 1 }\n"},
		{name: "sorted", annotation: "@sorted_by(ID)\n"},
		{name: "shared", annotation: "@shared\n"},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			definition := parseAndVetInline(t, "package sample\n\nschema sample\n\n"+
				testCase.annotation+"type Item record { ID uint64 }\n\n"+testCase.extra+
				"@root\ntype Root record {\nItems []Item\n"+testCase.fields+"}\n")
			files, err := generate(definition, Options{})
			require.NoError(t, err)
			source := string(files[0].Content)
			if testCase.borrow {
				require.Contains(t, source, "pwkWriteRecord_Item(output, sectionOffsets, root.Items, &ownedCursor)")
				require.NotContains(t, source, "pwkPlanRecord_Item(")
				require.NotContains(t, source, "queue_Item")
				return
			}
			require.Contains(t, source, "queue_Item")
		})
	}
}

func TestEncoderInlineStringsArenaDecodeAndAppendJSON(t *testing.T) {
	t.Parallel()

	schemaSource := `
package opt_pwk

schema opt_test

type Status enum uint8 {
	Pending = 0
	Active  = 1
	Done    = 2
}

type Tag record {
	Key    string
	Value  string
	Weight uint32
}

@root
type Envelope record {
	Title  string
	Region string
	Status Status
	Tags   []Tag
	Note   string @since(1)
	Code   uint32 @since(1)
}
`
	parsed := parseAndVetInline(t, schemaSource)
	files, err := generate(parsed, Options{
		EmitTests:       false,
		EmitJSONInspect: true,
	})
	require.NoError(t, err)

	moduleDirectory := createTempConsumerModule(t)
	packageDirectory := writeGeneratedPackage(t, moduleDirectory, "opt_pwk", files)
	copyTestdataFile(t, filepath.Join(packageDirectory, "opt_runtime_test.go"), "encode", "opt_runtime_test.go.txt")

	compilerOutput := runGoCommand(t, moduleDirectory, "build", "-gcflags=-m=2", "./opt_pwk")
	assert.NotContains(t, compilerOutput, "moved to heap: encoder")
	assert.NotContains(t, compilerOutput, "moved to heap: view")
	assert.NotContains(t, compilerOutput, "moved to heap: sections")

	runGoTest(t, moduleDirectory, "-v", "-count=1", "./opt_pwk")
}

func TestGeneratedEncoderLimits(t *testing.T) {
	t.Parallel()

	const limitsSource = `package enc_limits_pwk

schema enc_limits

@root
type Envelope record {
	Name  string
	Items []uint32
}
`
	const defaultVerifySource = `package enc_default_pwk

schema enc_default

emit {
	verify_on_encode_default true
}

@root
type Packet record {
	Name string
}
`
	const contradictoryEmitSource = `package bad_emit_pwk

schema bad_emit

emit {
	verify_on_encode         false
	verify_on_encode_default true
}

@root
type Packet record {
	ID uint64
}
`

	_, err := generate(parseAndVetInline(t, contradictoryEmitSource), Options{})
	require.ErrorIs(t, err, ErrIncompatibleOptions)

	directory := createTempConsumerModule(t)
	limitsFiles, err := generate(parseAndVetInline(t, limitsSource), Options{EmitJSONInspect: true})
	require.NoError(t, err)
	limitsDirectory := writeGeneratedPackage(t, directory, "enclimits", limitsFiles)

	const limitsRuntimeTest = `package enc_limits_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle"
	"piko.sh/periwinkle/wire"
)

func TestEncoderAndBuilderSetLimits(t *testing.T) {
	tight := wire.DefaultVerifyLimits(wire.WithMaxSliceLength(2))
	encoder := NewEnvelopeEncoderWithLimits(&tight)
	// Changing the caller's limits after construction does not affect the encoder.
	tight.MaxSliceLength = 100

	oversized := &Envelope{Name: "a", Items: []uint32{1, 2, 3}}
	if _, err := encoder.Encode(nil, oversized); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("expected ErrLimitExceeded from NewEnvelopeEncoderWithLimits, got %v", err)
	}

	// Encoder limits persist across Reset and subsequent encodes.
	encoder.Reset()
	if _, err := encoder.Encode(nil, oversized); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("expected limits to persist after Reset, got %v", err)
	}

	// Per-call WithEncodeLimits overrides encoder limits.
	generous := wire.DefaultVerifyLimits(wire.WithMaxSliceLength(10))
	if _, err := encoder.Encode(nil, oversized, wire.WithEncodeLimits(generous)); err != nil {
		t.Fatalf("per-call limits override failed: %v", err)
	}

	// Clearing limits disables default verification.
	encoder.SetLimits(nil)
	if _, err := encoder.Encode(nil, oversized); err != nil {
		t.Fatalf("cleared limits failed: %v", err)
	}

	// The builder also accepts limits.
	builderLimits := wire.DefaultVerifyLimits(wire.WithMaxSliceLength(1))
	builder := NewEnvelopeBuilderWithLimits(&builderLimits)
	root := builder.NewEnvelope()
	root.Items = builder.MakeUint32s(2)
	if _, err := builder.Encode(nil, root); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("expected ErrLimitExceeded from NewEnvelopeBuilderWithLimits, got %v", err)
	}
	builder.SetLimits(nil)
	secondRoot := builder.NewEnvelope()
	secondRoot.Items = builder.MakeUint32s(2)
	if _, err := builder.Encode(nil, secondRoot); err != nil {
		t.Fatalf("builder after clearing limits failed: %v", err)
	}

	// The package level options helper applies limits too.
	options := EnvelopeEncodeOptions(wire.DefaultVerifyLimits(wire.WithMaxSliceLength(1)))
	if _, err := EncodeEnvelopeWithOptions(nil, oversized, options); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("expected ErrLimitExceeded from EnvelopeEncodeOptions, got %v", err)
	}

	// The generated JSON matches the runtime periwinkle.InspectJSON output byte for byte.
	frame, err := EncodeEnvelope(nil, &Envelope{Name: "parity", Items: []uint32{7, 8, 9}})
	if err != nil {
		t.Fatalf("EncodeEnvelope failed: %v", err)
	}
	generatedJSON, err := InspectEnvelopeJSON(frame, nil)
	if err != nil {
		t.Fatalf("InspectEnvelopeJSON failed: %v", err)
	}
	parsedSchema, err := periwinkle.Parse([]byte(` + "`" + limitsSource + "`" + `))
	if err != nil {
		t.Fatalf("periwinkle.Parse failed: %v", err)
	}
	runtimeJSON, err := periwinkle.InspectJSON(parsedSchema, frame, nil, 0)
	if err != nil {
		t.Fatalf("periwinkle.InspectJSON failed: %v", err)
	}
	if string(runtimeJSON) != string(generatedJSON) {
		t.Fatalf("runtime JSON mismatch:\ngot:  %s\nwant: %s", runtimeJSON, generatedJSON)
	}
}
`
	require.NoError(t, os.WriteFile(filepath.Join(limitsDirectory, "limits_runtime_test.go"), []byte(limitsRuntimeTest), 0o600))

	defaultFiles, err := generate(parseAndVetInline(t, defaultVerifySource), Options{})
	require.NoError(t, err)
	defaultDirectory := writeGeneratedPackage(t, directory, "encdefault", defaultFiles)

	const defaultRuntimeTest = `package enc_default_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestVerifyOnEncodeDefault(t *testing.T) {
	// Default encode succeeds for valid input.
	frame, err := EncodePacket(nil, &Packet{Name: "ok"})
	if err != nil {
		t.Fatalf("EncodePacket failed: %v", err)
	}
	if _, err := OpenPacket(frame, nil); err != nil {
		t.Fatalf("OpenPacket failed: %v", err)
	}
	// Tight per-call limit overrides default verification.
	tight := wire.DefaultVerifyLimits(wire.WithMaxStringBytes(1))
	if _, err := EncodePacket(nil, &Packet{Name: "too-long"}, wire.WithEncodeLimits(tight)); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("expected ErrLimitExceeded, got %v", err)
	}
}
`
	require.NoError(t, os.WriteFile(filepath.Join(defaultDirectory, "default_runtime_test.go"), []byte(defaultRuntimeTest), 0o600))

	runGoTest(t, directory, "./...")
}

func TestEmittedEncoderLimitsUseNewExpressions(t *testing.T) {
	t.Parallel()
	const source = `package salted_limits_pwk

schema salted_limits

@root
type Packet record {
	Name  string
	Items []uint32
}
`
	files, err := generate(parseAndVetInline(t, source), Options{EmitJSONInspect: true})
	require.NoError(t, err)
	require.NotEmpty(t, files)
	var combined strings.Builder
	for _, file := range files {
		combined.Write(file.Content)
	}
	text := combined.String()
	assert.Contains(t, text, "e.limits = new(*limits)")
	assert.NotContains(t, text, "copied := *limits")
	assert.NotContains(t, text, "computedIdentity")
	assert.Contains(t, text, "identity = new(NewPacketIdentity(")
	assert.Contains(t, text, "wire.PrepareEncodeOptions(&options, e.limits)")
}
