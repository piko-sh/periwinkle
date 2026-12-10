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
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	"piko.sh/periwinkle/internal/schema"
)

func TestGenerateRejectsIncompatibleSurface(t *testing.T) {
	t.Parallel()

	definition := loadAndVetFixture(t, "collection.pwk")
	testCases := []struct {
		name    string
		options Options
	}{
		{"tests without encoder", Options{EmitTests: true, OmitEncoder: true}},
		{"tests without views", Options{EmitTests: true, OmitViews: true}},
		{"tests without decode", Options{EmitTests: true, OmitDecode: true}},
		{"json without views", Options{EmitJSONInspect: true, OmitViews: true}},
	}
	for _, testCase := range testCases {
		_, err := generate(definition, testCase.options)
		require.ErrorIs(t, err, ErrIncompatibleOptions, testCase.name)
	}

	revisions := loadChargeOrderLineage(t)
	for _, options := range []Options{{OmitDecode: true}, {OmitViews: true}, {OmitEncoder: true}} {
		_, err := generateLineage(revisions, options)
		require.ErrorIs(t, err, ErrIncompatibleOptions)
	}
	_, err := generateLineage(revisions, Options{OmitPartialViews: true, OmitAccessors: AccessorPinned | AccessorIter})
	require.NoError(t, err)
}

func TestGenerateSurfaceDefaultsAreUnchanged(t *testing.T) {
	t.Parallel()

	definition := loadAndVetFixture(t, "template_ast.pwk")
	implicit, err := generate(definition, Options{EmitJSONInspect: true})
	require.NoError(t, err)
	explicit, err := generate(definition, Options{EmitJSONInspect: true, OmitAccessors: 0})
	require.NoError(t, err)
	require.Len(t, explicit, len(implicit))
	for index := range implicit {
		require.True(t, bytes.Equal(implicit[index].Content, explicit[index].Content), implicit[index].Name)
	}
}

func TestGenerateSurfaceOmitsAndKeepsAccessors(t *testing.T) {
	t.Parallel()

	definition := loadAndVetFixture(t, "template_ast.pwk")
	full, err := generate(definition, Options{})
	require.NoError(t, err)
	minimal, err := generate(definition, Options{OmitDecode: true, OmitPartialViews: true, OmitAccessors: AccessorsAll})
	require.NoError(t, err)
	fullSource := string(full[0].Content)
	minimalSource := string(minimal[0].Content)
	assert.Less(t, len(minimalSource), len(fullSource))
	assert.Contains(t, fullSource, "Pinned()")
	for _, absent := range []string{"Pinned()", "PinnedAt(", ") DecodeInto(", "SectionView struct", "func OpenTemplateASTSection(", "iter.Seq["} {
		assert.NotContains(t, minimalSource, absent)
	}
	assert.Contains(t, minimalSource, "func OpenTemplateAST(")
	assert.Contains(t, minimalSource, "func EncodeTemplateAST(")

	decoding, err := generate(definition, Options{OmitAccessors: AccessorsAll})
	require.NoError(t, err)
	decodingSource := string(decoding[0].Content)
	assert.Contains(t, decodingSource, "ReferenceAt(index int) uint32", "the decoder keeps the exported Reference accessors")
	assert.NotRegexp(t, regexp.MustCompile(`func \(v [^)]*\) [A-Z][A-Za-z0-9_]*BytesAt\(`), decodingSource, "exported BytesAt accessors are omitted")
	assert.Regexp(t, regexp.MustCompile(`\) pwk[A-Za-z0-9_]*KeyBytesAt\(`), decodingSource, "map searches keep an unexported key accessor")

	readOnly, err := generate(definition, Options{OmitEncoder: true})
	require.NoError(t, err)
	readOnlySource := string(readOnly[0].Content)
	assert.NotContains(t, readOnlySource, "TemplateASTEncoder")
	assert.NotContains(t, readOnlySource, "TemplateASTBuilder")
	assert.Contains(t, readOnlySource, "DecodeInto(")

	writeOnly, err := generate(definition, Options{OmitViews: true})
	require.NoError(t, err)
	writeOnlySource := string(writeOnly[0].Content)
	assert.NotContains(t, writeOnlySource, "TemplateASTView")
	assert.NotContains(t, writeOnlySource, "func OpenTemplateAST(")
	assert.Contains(t, writeOnlySource, "func VerifyTemplateAST(")
	assert.Contains(t, writeOnlySource, "func OpenTemplateASTHeader(")
	assert.Contains(t, writeOnlySource, "TemplateASTBuilder")
}

func TestGeneratedSurfaceVariantsCompile(t *testing.T) {
	if testing.Short() {
		t.Skip("compiles every fixture once per surface variant")
	}
	t.Parallel()

	variants := []struct {
		name    string
		options Options
	}{
		{"readonly", Options{OmitEncoder: true}},
		{"writeonly", Options{OmitViews: true}},
		{"minimal", Options{OmitEncoder: true, OmitDecode: true, OmitPartialViews: true, OmitAccessors: AccessorsAll}},
		{"jsonnone", Options{EmitJSONInspect: true, OmitDecode: true, OmitAccessors: AccessorsAll}},
		{"norefs", Options{OmitDecode: true, OmitAccessors: AccessorReference | AccessorPinned}},
		{"testsnopartial", Options{EmitTests: true, EmitJSONInspect: true, OmitPartialViews: true, OmitAccessors: AccessorsAll}},
	}
	moduleDirectory := createTempConsumerModule(t)
	for _, variant := range variants {
		for _, name := range schemaFixtureNames(t) {
			definition := loadAndVetFixture(t, name)
			files, err := generate(definition, variant.options)
			require.NoError(t, err, "%s/%s", variant.name, name)
			for _, file := range files {
				assertValidGeneratedFile(t, file)
			}
			writeGeneratedPackage(t, moduleDirectory, variant.name+"/"+strings.TrimSuffix(name, ".pwk"), files)
		}
	}
	lineageFiles, err := generateLineage(loadChargeOrderLineage(t), Options{
		EmitTests: true, EmitJSONInspect: true, OmitPartialViews: true, OmitAccessors: AccessorsAll,
	})
	require.NoError(t, err)
	writeGeneratedPackage(t, moduleDirectory, "lineage/chargeorder_pwk", lineageFiles)
	runGoCommand(t, moduleDirectory, "vet", "./...")
	runGoCommand(t, moduleDirectory, "vet", "-tags", "safe", "./...")
	runGoTest(t, moduleDirectory, "-count=1", "-run", "^Test", "./testsnopartial/...", "./lineage/...")
}

func TestGenerateRecordCountAccessors(t *testing.T) {
	t.Parallel()

	definition := loadAndVetFixture(t, "type_data.pwk")
	full, err := generate(definition, Options{})
	require.NoError(t, err)
	fullSource := string(full[0].Content)
	assert.Contains(t, fullSource, "func (v *TypeDataView) FunctionCount() int {")
	assert.Contains(t, fullSource, "return int(v.sections[pwkSlot_Function].Count)")
	assert.NotContains(t, fullSource, "func (v *TypeDataView) TypeDataCount() int", "a direct root has no count accessor")
	assert.Contains(t, fullSource, "func (v *TypeDataView) FunctionSignatureParamsElementCount() int {")
	assert.Contains(t, fullSource, "return int(v.sections[pwkSlot__Vector_FunctionSignature_Params].Count)")

	withoutCounts, err := generate(definition, Options{OmitAccessors: AccessorCounts})
	require.NoError(t, err)
	withoutSource := string(withoutCounts[0].Content)
	assert.NotContains(t, withoutSource, "FunctionCount()")
	assert.NotContains(t, withoutSource, "ElementCount()")
}

func requireVetCollision(t *testing.T, source, name string) {
	t.Helper()
	diagnostics := compatibility.Vet(parseInline(t, source))
	collisions := slices.DeleteFunc(diagnostics, func(diagnostic schema.Diagnostic) bool {
		return diagnostic.Code != schema.CodeNameCollision || !strings.Contains(diagnostic.Message, name)
	})
	require.NotEmpty(t, collisions, "vet must reserve %s, got %v", name, diagnostics)
}

func TestGenerateRejectsCountAccessorClashes(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name             string
		source           string
		collision        string
		options          Options
		message          string
		omittingCountsOK bool
	}{
		{
			name: "root field and record count",
			source: `package clash_pwk

schema clash

type Item record {
	Name string
}

@root
type Root record {
	Items     []Item
	ItemCount uint32
}
`,
			collision:        `"ItemCount"`,
			message:          `field "ItemCount" of root "Root"`,
			omittingCountsOK: true,
		},
		{
			name: "root field and element count",
			source: `package clash_pwk

schema clash

type Item record {
	Tags []string
}

@root
type Root record {
	Items                []Item
	ItemTagsElementCount uint32
}
`,
			collision: `"ItemTagsElementCount"`,
			message:   `"Item.Tags"`,
		},
		{
			name: "record count and element count",
			source: `package clash_pwk

schema clash

type Item record {
	Tags []string
}

type ItemTagsElement record {
	Weight uint32
}

@root
type Root record {
	Items    []Item
	Elements []ItemTagsElement
}
`,
			collision:        `"ItemTagsElementCount"`,
			message:          `the count accessors of "ItemTagsElement" and "Item.Tags" are both named ItemTagsElementCount`,
			omittingCountsOK: true,
		},
		{
			name: "two element counts",
			source: `package clash_pwk

schema clash

type Item record {
	TagsList []string
}

type ItemTags record {
	List []string
}

@root
type Root record {
	Items []Item
	Tags  []ItemTags
}
`,
			collision: `"ItemTagsListElementCount"`,
			message:   `the count accessors of "Item.TagsList" and "ItemTags.List" are both named ItemTagsListElementCount`,
		},
		{
			name: "root field and DAG count without count accessors",
			source: `package clash_pwk

schema clash

@dag
type Node record {
	Weight uint32
	Next   ?Node
}

@root
type Root record {
	Nodes     []Node
	NodeCount uint32
}
`,
			collision: `"NodeCount"`,
			options:   Options{OmitAccessors: AccessorCounts},
			message:   `field "NodeCount" of root "Root"`,
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			requireVetCollision(t, testCase.source, testCase.collision)
			_, err := generate(parseInline(t, testCase.source), testCase.options)
			require.ErrorIs(t, err, ErrIncompatibleOptions)
			assert.ErrorContains(t, err, testCase.message)
			if testCase.omittingCountsOK {
				_, err = generate(parseInline(t, testCase.source), Options{OmitAccessors: AccessorCounts})
				require.NoError(t, err, "leaving counts out of the accessors removes the clash")
			}
		})
	}
}

func TestGenerateRejectsCountClashInALineageRevision(t *testing.T) {
	t.Parallel()

	first := parseInline(t, `
package clash_pwk

schema clash

@root
type Root record {
	ID uint32
}
`)
	second := parseInline(t, `
package clash_pwk

schema clash

type Item record {
	Name string
}

@root
type Root record {
	ID        uint32
	Items     []Item
	ItemCount uint32
}
`)
	_, err := generateLineage([]schema.LineageRevision{{Version: 1, Schema: first}, {Version: 2, Schema: second}}, Options{})
	require.ErrorIs(t, err, ErrIncompatibleOptions)
	assert.ErrorContains(t, err, `field "ItemCount" of root "Root"`)
}

func TestGenerateSkipsElementCountsOfMapEntries(t *testing.T) {
	t.Parallel()

	source := `
package maps_pwk

schema maps

@root
type Root record {
	Lookup map[string][]uint32
	Values []uint32
}
`
	definition := parseInline(t, source)
	require.Empty(t, compatibility.Vet(definition))
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	generated := string(files[0].Content)
	assert.Contains(t, generated, "func (v *RootView) RootValuesElementCount() int {")
	assert.NotContains(t, generated, "MapRootLookupValueElementCount", "a map entry record is not part of the API")
}

const (
	countsSchema = `
package counts_pwk

schema counts

type Item record {
	Name string
	Tags []string
}

@root
type Doc record {
	Items  []Item
	Scores []uint32
}

@root
type Ack record {
	OK bool
}
`
	countsTests = `package counts_pwk

import (
	"bytes"
	"testing"
)

func TestCountsMatchTheFrame(t *testing.T) {
	doc := Doc{
		Items:  []Item{{Name: "a", Tags: []string{"x", "y"}}, {Name: "b"}, {Name: "c", Tags: []string{"z"}}},
		Scores: []uint32{1, 2, 3, 4},
	}
	frame, err := EncodeDoc(nil, &doc)
	if err != nil {
		t.Fatalf("EncodeDoc: %v", err)
	}
	view, err := OpenDoc(frame, nil)
	if err != nil {
		t.Fatalf("OpenDoc: %v", err)
	}
	if view.ItemCount() != 3 || view.ItemTagsElementCount() != 3 || view.DocScoresElementCount() != 4 {
		t.Fatalf("counts are %d items, %d tags and %d scores", view.ItemCount(), view.ItemTagsElementCount(), view.DocScoresElementCount())
	}

	emptyFrame, err := EncodeDoc(nil, &Doc{})
	if err != nil {
		t.Fatalf("EncodeDoc: %v", err)
	}
	empty, err := OpenDoc(emptyFrame, nil)
	if err != nil {
		t.Fatalf("OpenDoc: %v", err)
	}
	if empty.ItemCount() != 0 || empty.ItemTagsElementCount() != 0 || empty.DocScoresElementCount() != 0 {
		t.Fatal("an empty document has non-zero counts")
	}

	ackFrame, err := EncodeAck(nil, &Ack{OK: true})
	if err != nil {
		t.Fatalf("EncodeAck: %v", err)
	}
	ack, err := OpenAck(ackFrame, nil)
	if err != nil {
		t.Fatalf("OpenAck: %v", err)
	}
	if !ack.OK() {
		t.Fatal("Ack view lost its field value")
	}
}

func TestEncoderStartsCleanAfterAPanic(t *testing.T) {
	first := Doc{Items: []Item{{Name: "stale", Tags: []string{"old"}}}, Scores: []uint32{9}}
	second := Doc{Items: []Item{{Name: "fresh"}}, Scores: []uint32{1, 2}}
	var fresh DocEncoder
	want, err := fresh.Encode(nil, &second)
	if err != nil {
		t.Fatalf("Encode: %v", err)
	}
	var encoder DocEncoder
	func() {
		defer func() {
			if recover() == nil {
				t.Fatal("the interrupted encode did not panic")
			}
		}()
		encoder.inUse = true
		if err := encoder.pwkPlan(&first); err != nil {
			t.Fatalf("pwkPlan: %v", err)
		}
		panic("interrupted encode")
	}()
	got, err := encoder.Encode(nil, &second)
	if err != nil {
		t.Fatalf("Encode after the panic: %v", err)
	}
	if !bytes.Equal(got, want) {
		t.Fatal("an encode after a recovered panic kept state from the interrupted value")
	}
}
`
)

func TestGeneratedCountAccessorsMatchTheFrame(t *testing.T) {
	t.Parallel()

	definition := parseAndVetInline(t, countsSchema)
	require.Len(t, definition.RootRecords(), 2)
	files, err := generate(definition, Options{})
	require.NoError(t, err)
	generated := string(files[0].Content)
	assert.Contains(t, generated, "ItemTagsElementCount() int {")
	assert.NotContains(t, generated, "DocCount()", "a direct root has no count accessor")
	assert.NotContains(t, generated, "AckCount()", "a direct root has no count accessor")

	directory := createTempConsumerModule(t)
	packageDirectory := writeGeneratedPackage(t, directory, definition.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(packageDirectory, "counts_test.go"), []byte(countsTests), 0o600))
	output := runGoTest(t, directory, "-count=1", "-v", "./...")
	assert.Contains(t, output, "--- PASS: TestCountsMatchTheFrame")
	assert.Contains(t, output, "--- PASS: TestEncoderStartsCleanAfterAPanic")
}

func TestGeneratedFilesContainNoProseComments(t *testing.T) {
	t.Parallel()

	checkNoProse := func(t *testing.T, files []GeneratedFile, allowRocq bool) {
		t.Helper()
		for _, file := range files {
			fileSet := token.NewFileSet()
			parsed, err := parser.ParseFile(fileSet, file.Name, file.Content, parser.ParseComments|parser.SkipObjectResolution)
			require.NoError(t, err, file.Name)
			for _, group := range parsed.Comments {
				for _, comment := range group.List {
					text := comment.Text
					isGenerated := strings.HasPrefix(text, "// Code generated by periwinkle")
					isGoDirective := strings.HasPrefix(text, "//go:")
					isRocqDirective := allowRocq && strings.HasPrefix(text, "//rocq:")
					require.True(t, isGenerated || isGoDirective || isRocqDirective,
						"%s contained unexpected comment: %q", file.Name, text)
				}
			}
		}
	}

	definition := loadAndVetFixture(t, "template_ast.pwk")
	for _, allowRocq := range []bool{false, true} {
		files, err := generate(definition, Options{
			EmitJSONInspect:    true,
			EmitDigest:         true,
			EmitTests:          true,
			EmitRocqDirectives: allowRocq,
		})
		require.NoError(t, err)
		checkNoProse(t, files, allowRocq)
	}

	lineageFiles, err := generateLineage(loadChargeOrderLineage(t), Options{
		EmitJSONInspect: true,
		EmitDigest:      true,
		EmitTests:       true,
	})
	require.NoError(t, err)
	checkNoProse(t, lineageFiles, false)
}

func TestGenerateNewSurfaceGatesAndIncompatibilities(t *testing.T) {
	t.Parallel()

	definition := loadAndVetFixture(t, "template_ast.pwk")

	for _, testCase := range []struct {
		name    string
		options Options
	}{
		{"tests without builder", Options{EmitTests: true, OmitBuilder: true}},
		{"tests without salted identity", Options{EmitTests: true, OmitSaltedIdentity: true}},
		{"json without salted identity", Options{EmitJSONInspect: true, OmitSaltedIdentity: true}},
		{"invalid decode mode", Options{DecodeMode: DecodeMode(99)}},
	} {
		_, err := generate(definition, testCase.options)
		require.ErrorIs(t, err, ErrIncompatibleOptions, testCase.name)
	}

	_, err := generateLineage(loadChargeOrderLineage(t), Options{OmitSaltedIdentity: true})
	require.ErrorIs(t, err, ErrIncompatibleOptions)

	noBuilder, err := generate(definition, Options{OmitBuilder: true})
	require.NoError(t, err)
	noBuilderSrc := string(noBuilder[0].Content)
	assert.Contains(t, noBuilderSrc, "TemplateASTEncoder struct")
	assert.NotContains(t, noBuilderSrc, "TemplateASTBuilder struct")

	trustedOnly, err := generate(definition, Options{
		OmitPartialViews: true,
		OmitTrustedView:  false,
		ExplicitSurface:  SurfacePartialViews | SurfaceTrustedView,
	})
	require.NoError(t, err)
	trustedOnlySrc := string(trustedOnly[0].Content)
	assert.NotContains(t, trustedOnlySrc, "SectionView struct")
	assert.NotContains(t, trustedOnlySrc, "TemplateASTDirectory struct")
	assert.Contains(t, trustedOnlySrc, "TemplateASTTrustedView struct")
	assert.Contains(t, trustedOnlySrc, "func OpenTemplateASTTrusted(")

	partialNoTrusted, err := generate(definition, Options{
		OmitTrustedView: true,
		ExplicitSurface: SurfaceTrustedView,
	})
	require.NoError(t, err)
	partialNoTrustedSrc := string(partialNoTrusted[0].Content)
	assert.Contains(t, partialNoTrustedSrc, "SectionView struct")
	assert.NotContains(t, partialNoTrustedSrc, "TemplateASTTrustedView struct")
	assert.NotContains(t, partialNoTrustedSrc, "func OpenTemplateASTTrusted(")

	noIdentity, err := generate(definition, Options{OmitSaltedIdentity: true})
	require.NoError(t, err)
	noIdentitySrc := string(noIdentity[0].Content)
	assert.NotContains(t, noIdentitySrc, "TemplateASTIdentity")
	assert.NotContains(t, noIdentitySrc, "NewTemplateASTIdentity")
	assert.NotContains(t, noIdentitySrc, "WithIdentity(")
	assert.NotContains(t, noIdentitySrc, "pwkCanonicalAST")
	assert.NotContains(t, noIdentitySrc, "pwkLineageAST")
	assert.NotContains(t, noIdentitySrc, "wire.SaltedHeaderIDs")

	noVerifyEncode, err := generate(definition, Options{OmitVerifyOnEncode: true})
	require.NoError(t, err)
	noVerifyEncodeSrc := string(noVerifyEncode[0].Content)
	assert.NotContains(t, noVerifyEncodeSrc, "pwkCheckEncoded")
	assert.Contains(t, noVerifyEncodeSrc, "func VerifyTemplateAST(")

	pureWriteOnly, err := generate(definition, Options{
		OmitViews:          true,
		OmitVerifyOnEncode: true,
		OmitBuilder:        true,
		OmitSaltedIdentity: true,
	})
	require.NoError(t, err)
	pureWriteSrc := string(pureWriteOnly[0].Content)
	assert.Contains(t, pureWriteSrc, "func EncodeTemplateAST(")
	assert.Contains(t, pureWriteSrc, "func OpenTemplateASTHeader(")
	assert.NotContains(t, pureWriteSrc, "func VerifyTemplateAST(")
	assert.NotContains(t, pureWriteSrc, "pwkVerifyTemplateAST")
	assert.NotContains(t, pureWriteSrc, "wire.VerifyDirectory")
	assert.NotContains(t, pureWriteSrc, "pwkSectionMeta")
	assert.NotContains(t, pureWriteSrc, "pwkIdentity")

	rootDecode, err := generate(definition, Options{DecodeMode: DecodeModeRoot})
	require.NoError(t, err)
	rootDecodeSrc := string(rootDecode[0].Content)
	assert.Contains(t, rootDecodeSrc, "func (v *TemplateASTView) Decode() TemplateAST {")
	assert.Contains(t, rootDecodeSrc, "func (v *TemplateASTView) DecodeInto(")
	assert.NotContains(t, rootDecodeSrc, "detached_")
	assert.NotContains(t, rootDecodeSrc, "PendingFill_")
	assert.NotContains(t, rootDecodeSrc, "func (c *pwkDecodeContext) drain(")

	minimalViews, err := generate(definition, Options{
		OmitDecode:       true,
		OmitPartialViews: true,
		OmitAccessors:    AccessorsAll,
	})
	require.NoError(t, err)
	minimalViewsSrc := string(minimalViews[0].Content)
	assert.NotRegexp(t, regexp.MustCompile(`func \(v [^)]*\) pwk[A-Z][A-Za-z0-9_]*Reference\(\) uint32`), minimalViewsSrc,
		"epoch-0 string and bytes fields should inline raw reads instead of emitting pwk*Reference twins")
}

func TestSchemaEmitBlockDefaultsAndOverrides(t *testing.T) {
	t.Parallel()

	source := `
package emit_pwk

schema emit_demo

emit {
	encoder          true
	builder          false
	views            true
	decode           root
	partial          false
	trusted          true
	accessors        pinned, bytes
	identity         false
	verify_on_encode false
}

type Child record {
	Label string
}

@root
type Doc record {
	Title    string
	Children []Child
}
`
	definition := parseAndVetInline(t, source)

	fromSchema, err := generate(definition, Options{})
	require.NoError(t, err)
	schemaSrc := string(fromSchema[0].Content)
	assert.Contains(t, schemaSrc, "DocEncoder struct")
	assert.NotContains(t, schemaSrc, "DocBuilder struct")
	assert.Contains(t, schemaSrc, "DocView struct")
	assert.Contains(t, schemaSrc, "func (v *DocView) DecodeInto(")
	assert.NotContains(t, schemaSrc, "func (v ChildView) Decode()")
	assert.NotContains(t, schemaSrc, "DocSectionView struct")
	assert.Contains(t, schemaSrc, "DocTrustedView struct")
	assert.Contains(t, schemaSrc, "TitlePinned()")
	assert.Contains(t, schemaSrc, "TitleBytes()")
	assert.NotContains(t, schemaSrc, "DocIdentity")
	assert.NotContains(t, schemaSrc, "pwkCheckEncoded")

	overridden, err := generate(definition, Options{
		OmitBuilder:        false,
		OmitSaltedIdentity: false,
		OmitVerifyOnEncode: false,
		DecodeMode:         DecodeModeFull,
		ExplicitSurface:    SurfaceBuilder | SurfaceSaltedIdentity | SurfaceVerifyOnEncode | SurfaceDecode,
	})
	require.NoError(t, err)
	overrideSrc := string(overridden[0].Content)
	assert.Contains(t, overrideSrc, "DocBuilder struct")
	assert.Contains(t, overrideSrc, "func (v ChildView) Decode()")
	assert.Contains(t, overrideSrc, "DocIdentity struct")
	assert.Contains(t, overrideSrc, "pwkCheckEncodedDoc")
}

func TestNewSurfaceProfilesCompileAndRun(t *testing.T) {
	t.Parallel()

	directory := createTempConsumerModule(t)

	kitchen := loadSchemaPath(t, "internal/codegen/testdata/digest/kitchen.pwk")
	profiles := []struct {
		name    string
		schema  *schema.Schema
		options Options
	}{
		{
			name:   "writeonly_pure",
			schema: kitchen,
			options: Options{
				OmitViews:          true,
				OmitVerifyOnEncode: true,
				OmitBuilder:        true,
				OmitSaltedIdentity: true,
			},
		},
		{
			name:   "writeonly_fixed",
			schema: parseAndVetInline(t, "package fixed_pwk\nschema fixed\n@root\ntype Fixed record { ID uint64 }\n"),
			options: Options{
				OmitViews:          true,
				OmitVerifyOnEncode: true,
				OmitBuilder:        true,
				OmitSaltedIdentity: true,
			},
		},
		{
			name:   "encode_views_minimal",
			schema: kitchen,
			options: Options{
				OmitPartialViews:   true,
				OmitDecode:         true,
				OmitBuilder:        true,
				OmitSaltedIdentity: true,
				OmitVerifyOnEncode: true,
				OmitAccessors:      AccessorsAll &^ (AccessorPinned | AccessorBytes),
			},
		},
		{
			name:   "readonly_minimal",
			schema: kitchen,
			options: Options{
				OmitEncoder:        true,
				OmitPartialViews:   true,
				OmitDecode:         true,
				OmitSaltedIdentity: true,
				OmitAccessors:      AccessorsAll,
			},
		},
		{
			name:   "trusted_without_partial",
			schema: kitchen,
			options: Options{
				OmitPartialViews:   true,
				OmitTrustedView:    false,
				OmitSaltedIdentity: true,
				ExplicitSurface:    SurfacePartialViews | SurfaceTrustedView | SurfaceSaltedIdentity,
			},
		},
		{
			name:   "partial_no_identity",
			schema: kitchen,
			options: Options{
				OmitSaltedIdentity: true,
			},
		},
		{
			name:   "root_decode_kitchen",
			schema: kitchen,
			options: Options{
				DecodeMode:         DecodeModeRoot,
				OmitPartialViews:   true,
				OmitBuilder:        true,
				OmitSaltedIdentity: true,
				OmitVerifyOnEncode: true,
			},
		},
		{
			name:   "multiroot_writeonly",
			schema: parseAndVetInline(t, countsSchema),
			options: Options{
				OmitViews:          true,
				OmitVerifyOnEncode: true,
				OmitBuilder:        true,
				OmitSaltedIdentity: true,
			},
		},
		{
			name:   "multiroot_root_decode",
			schema: parseAndVetInline(t, countsSchema),
			options: Options{
				DecodeMode:         DecodeModeRoot,
				OmitPartialViews:   true,
				OmitSaltedIdentity: true,
			},
		},
	}

	for _, profile := range profiles {
		files, err := generate(profile.schema, profile.options)
		require.NoError(t, err, profile.name)
		for _, file := range files {
			assertValidGeneratedFile(t, file)
		}
		pkgDir := writeGeneratedPackage(t, directory, profile.name, files)
		if profile.name == "root_decode_kitchen" {
			const runtimeTest = `package kitchen_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestRootDecodeAndUnsupportedFlags(t *testing.T) {
	sharedTag := &Tag{Label: "shared"}
	leaf := &DagNode{ID: 1, Tag: sharedTag}
	top := &DagNode{ID: 2, Deps: []*DagNode{leaf, leaf}, Tag: sharedTag}
	root := Kitchen{
		S:      "piko",
		C:      ColourRed,
		Choice: ChoiceText{Value: "hi"},
		Leaf:   &Leaf{Name: "req", Data: []byte("raw")},
		Leaves: []Leaf{{Name: "a", Data: []byte{1}}, {Name: "b", Data: []byte{2}}},
		ML:     map[string]Leaf{"k": {Name: "mv", Data: []byte{3}}},
		Ints:   []int32{10, 20, 30},
		Tree:   &TreeNode{Value: 7, Kids: []TreeNode{{Value: 8}}},
		Dag:    top,
	}
	if _, err := EncodeKitchen(nil, &root, wire.WithFingerprintSalt([]byte("salt"))); !errors.Is(err, wire.ErrUnsupportedFlags) {
		t.Fatalf("expected ErrUnsupportedFlags for salt when identity is omitted, got %v", err)
	}
	limits := wire.DefaultVerifyLimits()
	if _, err := EncodeKitchen(nil, &root, wire.WithEncodeLimits(limits)); !errors.Is(err, wire.ErrUnsupportedFlags) {
		t.Fatalf("expected ErrUnsupportedFlags for limits when verify_on_encode is omitted, got %v", err)
	}
	frame, err := EncodeKitchen(nil, &root)
	if err != nil {
		t.Fatalf("EncodeKitchen: %v", err)
	}
	view, err := OpenKitchen(frame, nil)
	if err != nil {
		t.Fatalf("OpenKitchen: %v", err)
	}
	decoded := view.Decode()
	if decoded.S != "piko" || len(decoded.Leaves) != 2 || decoded.ML["k"].Name != "mv" || len(decoded.Ints) != 3 || decoded.Tree == nil || len(decoded.Tree.Kids) != 1 || decoded.Dag == nil || len(decoded.Dag.Deps) != 2 {
		t.Fatalf("unexpected decoded root: %+v", decoded)
	}
	if decoded.Dag.Deps[0] != decoded.Dag.Deps[1] {
		t.Fatal("DAG sharing was not preserved by root Decode")
	}
	if decoded.Dag.Tag != decoded.Dag.Deps[0].Tag {
		t.Fatal("shared tag identity was not preserved by root Decode")
	}
	var decoder KitchenDecoder
	var into Kitchen
	view.DecodeInto(&into, &decoder)
	if into.S != "piko" || into.Dag.Deps[0] != into.Dag.Deps[1] || into.ML["k"].Name != "mv" {
		t.Fatalf("unexpected DecodeInto result: %+v", into)
	}
}
`
			require.NoError(t, os.WriteFile(filepath.Join(pkgDir, "runtime_test.go"), []byte(runtimeTest), 0o600))
		}
	}

	runGoCommand(t, directory, "vet", "./...")
	runGoCommand(t, directory, "vet", "-tags", "safe", "./...")
	runGoTest(t, directory, "-count=1", "./root_decode_kitchen/...")
}
