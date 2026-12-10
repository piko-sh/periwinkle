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
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	pwkparser "piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

const (
	multiRootTelemetryFixture = "telemetry_multiroot.pwk"
	multiRootTemplateFixture  = "template_ast_multiroot.pwk"
	multiRootTelemetryPackage = "telemetry_multiroot_pwk"
	multiRootTemplatePackage  = "template_ast_multiroot_pwk"
	twinRoot                  = `
@root
type Twin record {
%s}
`
	peekRootSchema = `
package peekroot_pwk

schema peekroot

@root
type Batch record {
	Data []byte
}

@root
type Ack record {
	OK bool
}
`
	peekRootTests = `package peekroot_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestPeekRootIgnoresDefaultLimits(t *testing.T) {
	frame, err := EncodeBatch(nil, &Batch{Data: make([]byte, 65<<20)})
	if err != nil {
		t.Fatalf("EncodeBatch: %v", err)
	}
	if _, err := OpenBatch(frame, nil); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("OpenBatch with the default limits: %v", err)
	}
	wideLimits := wire.DefaultVerifyLimits(wire.WithMaxBytes(128 << 20))
	if _, err := OpenBatch(frame, &wideLimits); err != nil {
		t.Fatalf("OpenBatch with a 128 MiB limit: %v", err)
	}
	kind, err := PeekPeekrootRoot(frame)
	if err != nil || kind != PeekrootRootKindBatch {
		t.Fatalf("PeekPeekrootRoot on a %d-byte frame: kind=%d err=%v", len(frame), kind, err)
	}
	ack, err := EncodeAck(nil, &Ack{OK: true})
	if err != nil {
		t.Fatalf("EncodeAck: %v", err)
	}
	if kind, err := PeekPeekrootRoot(ack); err != nil || kind != PeekrootRootKindAck {
		t.Fatalf("PeekPeekrootRoot on an ack: kind=%d err=%v", kind, err)
	}
	if _, err := PeekPeekrootRoot(ack[:len(ack)-8]); err == nil {
		t.Fatal("PeekPeekrootRoot accepted a truncated frame")
	}
}
`
)

var (
	benchMultiRootSink []GeneratedFile
)

func syntheticMultiRootSchema(rootCount int) string {
	var builder strings.Builder
	builder.WriteString("package synthetic_pwk\n\nschema synthetic\n\ntype Common record {\n\tNote string\n}\n")
	for index := range rootCount {
		fmt.Fprintf(&builder, `
type Point%[1]d struct {
	X uint32
	Y uint32
}

type Leaf%[1]d record {
	Value uint64
}

type Choice%[1]d union {
	Leaf Leaf%[1]d = 1
	Text string = 2
}

type Item%[1]d record {
	Name string
	Value uint32
	Point Point%[1]d
}

@root
type Root%[1]d record {
	Label string
	Items []Item%[1]d
	Shared ?Common
	Pick Choice%[1]d
}
`, index)
	}
	return builder.String()
}

func BenchmarkGenerateMultiRoot(b *testing.B) {
	for _, rootCount := range []int{50, 400} {
		source := syntheticMultiRootSchema(rootCount)
		definition, diagnostics := pwkparser.Parse("synthetic.pwk", []byte(source))
		require.Empty(b, diagnostics)
		require.Empty(b, compatibility.Vet(definition))
		b.Run(fmt.Sprintf("roots=%d", rootCount), func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				files, err := generate(definition, Options{EmitTests: false})
				require.NoError(b, err)
				benchMultiRootSink = files
			}
		})
	}
}

func loadMultiRootFixture(t testing.TB, filename string) *schema.Schema {
	t.Helper()
	path := filepath.Join(repositoryRoot(t), "internal", "codegen", "testdata", "multiroot", filename)
	source, err := os.ReadFile(path)
	require.NoError(t, err)
	definition, diagnostics := pwkparser.Parse(filename, source)
	require.Empty(t, diagnostics, "parse failed for %s: %v", filename, diagnostics)
	require.Empty(t, compatibility.Vet(definition), "vet failed for %s", filename)
	return definition
}

func multiRootCrossRootTests(t *testing.T) string {
	t.Helper()
	source, err := os.ReadFile(filepath.Join(repositoryRoot(t), "internal", "codegen", "testdata", "multiroot", "telemetry_crossroot_test.go.txt"))
	require.NoError(t, err)
	return strings.Replace(string(source), "package telemetry_multiroot\n", "package "+multiRootTelemetryPackage+"\n", 1)
}

func writeMultiRootPackages(t *testing.T, moduleDirectory string, options Options) {
	t.Helper()
	for _, fixture := range []struct {
		filename    string
		packageName string
	}{
		{multiRootTelemetryFixture, multiRootTelemetryPackage},
		{multiRootTemplateFixture, multiRootTemplatePackage},
	} {
		definition := loadMultiRootFixture(t, fixture.filename)
		options.PackageOverride = fixture.packageName
		first, err := generate(definition, options)
		require.NoError(t, err)
		second, err := generate(definition, options)
		require.NoError(t, err)
		require.Len(t, second, len(first))
		for index := range first {
			require.True(t, bytes.Equal(first[index].Content, second[index].Content), "non-deterministic output for %s", first[index].Name)
		}
		directory := writeGeneratedPackage(t, moduleDirectory, fixture.packageName, first)
		if fixture.filename == multiRootTelemetryFixture {
			require.NoError(t, os.WriteFile(filepath.Join(directory, "crossroot_test.go"), []byte(multiRootCrossRootTests(t)), 0o600))
		}
	}
}

func TestMultiRootSchemaShape(t *testing.T) {
	t.Parallel()
	definition := loadMultiRootFixture(t, multiRootTelemetryFixture)
	roots := definition.RootRecords()
	require.Len(t, roots, 2)
	require.Equal(t, "TelemetryBatch", roots[0].Name)
	require.Equal(t, "IngestAck", roots[1].Name)
	require.Equal(t, roots[0].SectionID, definition.RootSectionID, "fingerprints keep the primary root")

	reachable := recordsReachableFrom(t, definition, roots[1])
	for index := range definition.Records {
		record := &definition.Records[index]
		require.Equal(t, record.Name == "IngestAck", reachable[index], "IngestAck reaches only itself, not %s", record.Name)
	}
	fromBatch := recordsReachableFrom(t, definition, roots[0])
	for index := range definition.Records {
		record := &definition.Records[index]
		require.Equal(t, record.Name != "IngestAck", fromBatch[index], "TelemetryBatch reach of %s", record.Name)
	}
}

func TestMultiRootGeneratedSurface(t *testing.T) {
	t.Parallel()
	definition := loadMultiRootFixture(t, multiRootTelemetryFixture)
	files, err := generate(definition, Options{EmitJSONInspect: true})
	require.NoError(t, err)
	code := string(files[0].Content)
	for _, once := range []string{
		"type pwkDocument struct {",
		"type pwkEncoder struct {",
		"type pwkDecodeContext struct {",
		"func pwkVerifyRecord_KV(",
		"func (e *pwkEncoder) pwkPlanRecord_KV(",
		"type TelemetryBatchSectionView struct {",
	} {
		require.Equal(t, 1, strings.Count(code, once), "schema-scoped %q must be emitted once", once)
	}
	for _, root := range []string{"TelemetryBatch", "IngestAck"} {
		for _, perRoot := range []string{
			"type " + root + "View struct {",
			"type " + root + "Encoder struct {",
			"type " + root + "Decoder struct {",
			"type " + root + "Builder struct {",
			"type " + root + "Identity struct {",
			"func Open" + root + "(",
			"func Verify" + root + "(",
			"func Encode" + root + "(",
			"func Open" + root + "Section(",
			"func Open" + root + "Directory(",
			"func pwkVerifyRootSections_" + root + "(",
		} {
			require.Contains(t, code, perRoot)
		}
		require.Contains(t, string(files[1].Content), "func Inspect"+root+"JSON(")
	}
	require.Contains(t, code, "type IngestAckSectionView = TelemetryBatchSectionView")
	require.Contains(t, code, "type IngestAckDirectory = TelemetryBatchDirectory")
	require.Equal(t, 1, strings.Count(code, "func (s *TelemetryBatchDirectory) Section("))
	require.Contains(t, code, "func PeekTelemetryRoot(buffer []byte) (uint16, error) {")
	require.Contains(t, code, "TelemetryRootKindIngestAck")
	require.Contains(t, code, "ExpectedTelemetryBatchSchemaCompatibilityID uint64 = ExpectedSchemaCompatibilityID")
	require.NotContains(t, code, "func (e *pwkEncoder) pwkPlanRecord_IngestAck(", "root passes belong to the root encoder")
}

func TestMultiRootGenerateRejectsReferencedRoot(t *testing.T) {
	t.Parallel()
	source := `package bad_pwk

schema bad

@root
type First record {
	Value uint32
}

@root
type Second record {
	Inner ?First
}
`
	definition, diagnostics := pwkparser.Parse("bad.pwk", []byte(source))
	require.Empty(t, diagnostics)
	vetDiagnostics := compatibility.Vet(definition)
	require.NotEmpty(t, vetDiagnostics)
	require.Equal(t, schema.CodeRootReferenced, vetDiagnostics[0].Code)
	_, err := generate(definition, Options{})
	require.ErrorIs(t, err, errMultiRootShape)
}

func TestMultiRootBuilderArenasFollowRootScope(t *testing.T) {
	t.Parallel()
	definition := loadSyntheticMultiRoot(t, 3)
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	code := string(files[0].Content)
	for root := range 3 {
		for other := range 3 {
			method := fmt.Sprintf("func (b *Root%dBuilder) NewLeaf%d() *Leaf%d {", root, other, other)
			if root == other {
				require.Contains(t, code, method, "a root keeps the arena of its own union payload")
			} else {
				require.NotContains(t, code, method, "a root gets no arena for another root's union payload")
			}
		}
	}
	moduleDirectory := createTempConsumerModule(t)
	writeGeneratedPackage(t, moduleDirectory, definition.Package, files)
	runGoCommand(t, moduleDirectory, "vet", "./...")
}

func TestMultiRootUncheckedScalarWithUnrelatedTables(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, `package mixed
schema mixed

@root
type Ack record {
	ID uint64
}

type Item record {
	Count uint64
}

@shared
type Label record {
	ID uint64
}

@tree
type Node record {
	Next ?Node
}

@root
type Batch record {
	Items []Item
	Label ?Label
	Head  ?Node
}
`)
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	moduleDirectory := createTempConsumerModule(t)
	writeGeneratedPackage(t, moduleDirectory, definition.Package, files)
	runGoCommand(t, moduleDirectory, "vet", "./...")
}

func TestMultiRootLineageRejected(t *testing.T) {
	t.Parallel()
	definition := loadMultiRootFixture(t, multiRootTelemetryFixture)
	_, err := generateLineage([]schema.LineageRevision{{Version: 1, Schema: definition}}, Options{})
	require.ErrorIs(t, err, errInvalidRevision)
}

func TestGeneratedMultiRootPackages(t *testing.T) {
	moduleDirectory := createTempConsumerModule(t)
	writeMultiRootPackages(t, moduleDirectory, Options{EmitTests: true, EmitJSONInspect: true})
	runGoCommand(t, moduleDirectory, "vet", "./...")
	if testing.Short() {
		return
	}
	runGoTest(t, moduleDirectory, "-count=1", "./...")
	runGoCommand(t, moduleDirectory, "test", "-tags", "safe", "-count=1", "./...")
}

func TestGeneratedArenaDecodeMultiRoot(t *testing.T) {
	t.Parallel()
	runTwinRootSuite(t, arenaDecodeSchema, arenaDecodeTests, "arena_test.go", "arena_pwk")
}

func TestGeneratedBuilderMultiRoot(t *testing.T) {
	t.Parallel()
	runTwinRootSuite(t, builderSchema, builderTests, "builder_test.go", "builder_pwk")
}

func runTwinRootSuite(t *testing.T, schemaSource, testSource, testFile, packageName string) {
	t.Helper()
	_, afterDoc, ok := strings.Cut(schemaSource, "type Doc record {")
	require.True(t, ok)
	docFields, _, ok := strings.Cut(afterDoc, "}")
	require.True(t, ok)
	twinSchema := schemaSource + strings.Replace(twinRoot, "%s", strings.TrimPrefix(docFields, "\n"), 1)
	definition := parseAndVetInline(t, twinSchema)
	require.Len(t, definition.RootRecords(), 2)

	directory := createTempConsumerModule(t)
	for _, root := range []string{"Doc", "Twin"} {
		target := strings.ToLower(root) + "_" + packageName
		files, err := generate(definition, Options{EmitTests: true, PackageOverride: target})
		require.NoError(t, err)
		generated := writeGeneratedPackage(t, directory, target, files)
		suite := strings.Replace(testSource, "package "+packageName+"\n", "package "+target+"\n", 1)
		suite = strings.ReplaceAll(suite, "Doc", root)
		require.NoError(t, os.WriteFile(filepath.Join(generated, testFile), []byte(suite), 0o600))
	}
	runGoTest(t, directory, "-count=1", "./...")
}

func TestSelectRootMatchesReachableRecords(t *testing.T) {
	t.Parallel()
	for _, filename := range []string{multiRootTelemetryFixture, multiRootTemplateFixture} {
		definition := loadMultiRootFixture(t, filename)
		roots := definition.RootRecords()
		require.Greater(t, len(roots), 1, filename)
		generator := newEmitter(definition, roots[0], "fixture", defaultSingleScope())
		for range 2 {
			for _, root := range roots {
				generator.selectRoot(root)
				want := recordsReachableFrom(t, definition, root)
				for index := range definition.Records {
					record := &definition.Records[index]
					require.Equal(t, want[index], generator.recordInScope(record), "%s root %s record %s", filename, root.Name, record.Name)
				}
			}
		}
		generator.forEachRoot(func() {})
		for index := range definition.Records {
			require.True(t, generator.recordInScope(&definition.Records[index]), "no root selected keeps every record in scope")
		}
	}
}

func TestGeneratedPeekRootIgnoresDefaultLimits(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, peekRootSchema)
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	require.Contains(t, string(files[0].Content), "wire.OpenHeaderInto(buffer, &wire.VerifyLimits{MaxBytes: wire.MaxWireBytesV1, MaxSections: 65535}, &header)")
	if testing.Short() {
		return
	}
	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, definition.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "peek_root_test.go"), []byte(peekRootTests), 0o600))
	runGoCommand(t, directory, "test", "-count=1", "./...")
}

const (
	scopedMultiRootSchema = `
package scopedroot_pwk

schema scopedroot

type Event record {
	Message string
	Payload []byte
}

@root
type Batch record {
	Events []Event
}

@root
type Reading record {
	Timestamp uint64
	Value     int64
}
`
	scopedMultiRootTests = `package scopedroot_pwk

import (
	"reflect"
	"testing"
	"unsafe"

	"piko.sh/periwinkle/wire"
)

func TestScopedMultiRootViewSizeAndMethods(t *testing.T) {
	wantSize := unsafe.Sizeof((*byte)(nil))
	if size := unsafe.Sizeof(ReadingView{}); size != wantSize {
		t.Fatalf("unsafe.Sizeof(ReadingView{}) = %d, want %d", size, wantSize)
	}
	readingViewType := reflect.TypeFor[*ReadingView]()
	for _, absent := range []string{"StringBytes", "BlobBytes", "EventCount", "CloneStringSlab"} {
		if _, found := readingViewType.MethodByName(absent); found {
			t.Fatalf("ReadingView must not expose unreachable method %s", absent)
		}
	}
	readingDecoderType := reflect.TypeFor[*ReadingDecoder]()
	if _, found := readingDecoderType.MethodByName("SetStrings"); found {
		t.Fatal("ReadingDecoder must not expose SetStrings when no strings are reachable")
	}

	batchViewType := reflect.TypeFor[*BatchView]()
	for _, present := range []string{"StringBytes", "BlobBytes", "EventCount", "CloneStringSlab"} {
		if _, found := batchViewType.MethodByName(present); !found {
			t.Fatalf("BatchView must expose reachable method %s", present)
		}
	}
	batchDecoderType := reflect.TypeFor[*BatchDecoder]()
	if _, found := batchDecoderType.MethodByName("SetStrings"); !found {
		t.Fatal("BatchDecoder must expose SetStrings")
	}

	reading := Reading{Timestamp: 1765334400, Value: -42}
	strict := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	frame, err := EncodeReading(nil, &reading)
	if err != nil {
		t.Fatalf("EncodeReading: %v", err)
	}
	view, err := OpenReading(frame, &strict)
	if err != nil {
		t.Fatalf("OpenReading: %v", err)
	}
	if view.Timestamp() != reading.Timestamp || view.Value() != reading.Value {
		t.Fatalf("ReadingView fields mismatch")
	}
	if decoded := view.Decode(); decoded != reading {
		t.Fatalf("ReadingView.Decode = %+v, want %+v", decoded, reading)
	}
	var decoder ReadingDecoder
	var into Reading
	view.DecodeInto(&into, &decoder)
	if into != reading {
		t.Fatalf("ReadingView.DecodeInto = %+v, want %+v", into, reading)
	}
}
`
)

func TestMultiRootScopedViewSizeAndMethods(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, scopedMultiRootSchema)
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	code := string(files[0].Content)
	require.NotContains(t, code, "ReadingView) StringBytes(")
	require.NotContains(t, code, "ReadingView) BlobBytes(")
	require.NotContains(t, code, "ReadingView) EventCount(")
	require.NotContains(t, code, "ReadingDecoder) SetStrings(")
	require.Contains(t, code, "(v *BatchView) StringBytes(")
	require.Contains(t, code, "(v *BatchView) BlobBytes(")
	require.Contains(t, code, "(v *BatchView) EventCount(")
	require.Contains(t, code, "(d *BatchDecoder) SetStrings(")

	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, definition.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "scoped_root_test.go"), []byte(scopedMultiRootTests), 0o600))
	runGoTest(t, directory, "-count=1", "./...")
	runGoTest(t, directory, "-tags", "safe", "-count=1", "./...")
}

func recordsReachableFrom(t *testing.T, definition *schema.Schema, root *schema.RecordDeclaration) []bool {
	t.Helper()
	reachable := make([]bool, len(definition.Records))
	var queue []int
	for index := range definition.Records {
		if &definition.Records[index] == root {
			reachable[index] = true
			queue = append(queue, index)
		}
	}
	require.Len(t, queue, 1, "root %s is not a record of the schema", root.Name)
	for head := 0; head < len(queue); head++ {
		record := &definition.Records[queue[head]]
		for fieldIndex := range record.Fields {
			for target := range definition.FieldTargetRecords(&record.Fields[fieldIndex]) {
				if !reachable[target] {
					reachable[target] = true
					queue = append(queue, target)
				}
			}
		}
	}
	return reachable
}
