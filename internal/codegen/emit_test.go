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
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	pwkparser "piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

const (
	richRoundtripHarnessSource = `package harness

import (
	"bytes"
	"math"
	"runtime"
	"strconv"
	"testing"

	"piko.sh/periwinkle/wire"

	"pwktestconsumer/artefactmeta_pwk"
	"pwktestconsumer/ast_pwk"
	"pwktestconsumer/bytecode_pwk"
	"pwktestconsumer/collection_pwk"
	"pwktestconsumer/i18n_pwk"
	"pwktestconsumer/manifest_pwk"
	"pwktestconsumer/replay_pwk"
	"pwktestconsumer/searchindex_pwk"
	"pwktestconsumer/telemetry_pwk"
	"pwktestconsumer/typedata_pwk"
)

func TestBytecodeRoundTripAndAllocations(t *testing.T) {
	sharedLeaf := &bytecode_pwk.TypeDescriptor{
		Kind:        bytecode_pwk.TypeDescKindBasic,
		PackagePath: "builtin",
		Name:        "int",
		BasicKind:   2,
	}
	structTD := &bytecode_pwk.TypeDescriptor{
		Kind:        bytecode_pwk.TypeDescKindStruct,
		PackagePath: "example.com/app",
		Name:        "Pair",
		Fields: []bytecode_pwk.TypeDescField{
			{Name: "A", Tag: "json:\"a\"", PackagePath: "example.com/app", TypeDescriptor: sharedLeaf, Embedded: false},
			{Name: "B", Tag: "json:\"b\"", PackagePath: "example.com/app", TypeDescriptor: sharedLeaf},
		},
		Params:  []*bytecode_pwk.TypeDescriptor{sharedLeaf, sharedLeaf},
		Results: []*bytecode_pwk.TypeDescriptor{sharedLeaf},
		Element: sharedLeaf,
	}

	negZero := math.Copysign(0, -1)
	root := &bytecode_pwk.CompiledFileSet{
		Root: &bytecode_pwk.CompiledFunction{
			Name:       "main",
			SourceFile: "main.go",
			Body: []bytecode_pwk.Instruction{
				{Opcode: 1, A: 2, B: 3, C: 4},
				{Opcode: 9, A: 0, B: 1, C: 2},
			},
			FloatConstants: []float64{negZero, 3.14159},
			ComplexConstants: []bytecode_pwk.ComplexValue{
				{Real: negZero, Imaginary: 1.5},
			},
			StructLayoutTable: []bytecode_pwk.StructFieldLayout{
				{Offset: 8, TypeIndex: 1, FieldTypeIndex: 2, Path: [4]uint8{1, 2, 3, 4}, PathLength: 4},
			},
			ParameterKinds:       []bytecode_pwk.RegisterKind{bytecode_pwk.RegisterKindInt, bytecode_pwk.RegisterKindString},
			StringConstants:      []string{"hello", "world", "hello"},
			TypeTableDescriptors: []*bytecode_pwk.TypeDescriptor{structTD, sharedLeaf},
			MethodTable: map[string]bytecode_pwk.MethodTableValue{
				"String": {FunctionIndex: 1, SignatureShape: "()string"},
				"Error":  {FunctionIndex: 2, SignatureShape: "()string"},
			},
			Functions: []bytecode_pwk.CompiledFunction{
				{
					Name: "childA",
					Functions: []bytecode_pwk.CompiledFunction{
						{Name: "grandChild"},
					},
				},
				{Name: "childB"},
			},
			VariableInitFunction: &bytecode_pwk.CompiledFunction{Name: "initVars"},
			GeneralConstantDescriptors: []bytecode_pwk.GeneralConstantDescriptor{
				{
					Kind:           bytecode_pwk.GeneralConstantKindStaticComposite,
					SymbolName:     "cfg",
					TypeDescriptor: structTD,
					StaticData: &bytecode_pwk.StaticData{
						Scalars:     []byte{1, 2, 3, 4},
						StringBytes: []byte("abc"),
						StringEnds:  []uint32{3},
					},
				},
			},
		},
		Entrypoints: map[string]uint16{"main": 0, "init": 1},
		SlotAllocation: bytecode_pwk.SlotAllocation{
			IntCount: 4, StringCount: 2, GeneralCount: 1,
		},
		SourceMaps: []bytecode_pwk.FunctionSourceMap{
			{
				Positions: []bytecode_pwk.SourcePosition{{Line: 10, Column: 2, FileID: 1, Inlined: true}},
				InlineFrames: []bytecode_pwk.InlineFrameEntry{
					{Function: -1, Parent: -1, Call: bytecode_pwk.SourcePosition{Line: 5, Column: 1}},
				},
			},
		},
	}

	salt := []byte("test-salt-v1")
	var encoder bytecode_pwk.CompiledFileSetEncoder
	data, err := encoder.Encode(nil, root, wire.WithChecksum(true), wire.WithFingerprintSalt(salt))
	if err != nil {
		t.Fatalf("Encode failed: %v", err)
	}

	strictLimits := wire.DefaultVerifyLimits(wire.WithStrictCanonical(), wire.WithRequireChecksum(true))
	identity := bytecode_pwk.NewCompiledFileSetIdentity(salt)
	if err := bytecode_pwk.VerifyCompiledFileSetWithIdentity(data, &strictLimits, identity); err != nil {
		t.Fatalf("VerifyStrictCanonical failed: %v", err)
	}

	view, err := bytecode_pwk.OpenCompiledFileSetWithIdentity(data, &strictLimits, identity)
	if err != nil {
		t.Fatalf("Open failed: %v", err)
	}

	// The sign of zero matters for @raw_ieee754 fields.
	if math.Float64bits(view.Root().FloatConstantsAt(0)) != math.Float64bits(math.Copysign(0, -1)) {
		t.Fatalf("expected -0.0 preserved in float_constants")
	}
	if math.Float64bits(view.Root().ComplexConstantsAt(0).Real()) != math.Float64bits(math.Copysign(0, -1)) {
		t.Fatalf("expected -0.0 preserved in ComplexValue.Real")
	}
	if view.Root().StructLayoutTableAt(0).Path() != [4]uint8{1, 2, 3, 4} {
		t.Fatalf("fixed array [4]u8 mismatch")
	}

	// The walk visits each shared node once.
	var dagVisited int
	if err := view.WalkTypeDescriptor(func(index uint32, node bytecode_pwk.TypeDescriptorView) error {
		if node.RecordIndex() != index {
			t.Fatalf("RecordIndex mismatch: %d != %d", node.RecordIndex(), index)
		}
		dagVisited++
		return nil
	}); err != nil {
		t.Fatalf("WalkTypeDescriptor failed: %v", err)
	}
	if dagVisited != 2 {
		t.Fatalf("expected 2 deduplicated DAG nodes, got %d", dagVisited)
	}

	decoded := view.Decode()
	reencoded, err := bytecode_pwk.EncodeCompiledFileSet(nil, &decoded, wire.WithChecksum(true), wire.WithFingerprintSalt(salt))
	if err != nil {
		t.Fatalf("re-encode failed: %v", err)
	}
	if !bytes.Equal(data, reencoded) {
		t.Fatalf("bijectivity mismatch on bytecode: %d vs %d bytes", len(data), len(reencoded))
	}

	detached := view.CloneStringSlab()
	if detached.Count() == 0 || detached.String(view.Root().NameReference()) != "main" {
		t.Fatalf("CloneStringSlab lookup mismatch")
	}

	// An unsalted frame keeps hashing out of the allocation measurements.
	noSaltData, err := encoder.Encode(nil, root)
	if err != nil {
		t.Fatalf("Encode noSalt failed: %v", err)
	}
	compatibleLimits := wire.DefaultVerifyLimits()
	strictNoCRC := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	destination := make([]byte, 0, len(noSaltData)*2)
	_, err = encoder.Encode(destination[:0], root)
	if err != nil {
		t.Fatalf("warm encode failed: %v", err)
	}

	if a := testing.AllocsPerRun(5, func() { _ = bytecode_pwk.VerifyCompiledFileSet(noSaltData, &compatibleLimits) }); a != 0 {
		t.Fatalf("VerifyCompatible allocs = %v, want 0", a)
	}
	if a := testing.AllocsPerRun(5, func() { _ = bytecode_pwk.VerifyCompiledFileSet(noSaltData, &strictNoCRC) }); a != 0 {
		t.Fatalf("VerifyStrictCanonical allocs = %v, want 0", a)
	}
	if a := testing.AllocsPerRun(5, func() { _, _ = bytecode_pwk.OpenCompiledFileSet(noSaltData, &compatibleLimits) }); a != 0 {
		t.Fatalf("Open allocs = %v, want 0", a)
	}
	if a := testing.AllocsPerRun(5, func() { _, _ = bytecode_pwk.OpenCompiledFileSetHeader(noSaltData, &compatibleLimits) }); a != 0 {
		t.Fatalf("OpenHeader allocs = %v, want 0", a)
	}
	if a := testing.AllocsPerRun(5, func() { _, _ = bytecode_pwk.OpenCompiledFileSetSection(noSaltData, bytecode_pwk.RootCompiledFileSetSectionID, &compatibleLimits) }); a != 0 {
		t.Fatalf("OpenSection allocs = %v, want 0", a)
	}
	if a := testing.AllocsPerRun(5, func() { destination, _ = encoder.Encode(destination[:0], root) }); a != 0 {
		t.Fatalf("warm Encoder.Encode allocs = %v, want 0", a)
	}
	if a := testing.AllocsPerRun(5, func() { destination, _ = encoder.Encode(destination[:0], root, wire.WithChecksum(true)) }); a != 0 {
		t.Fatalf("warm Encoder.Encode(WithChecksum(true)) allocs = %v, want 0", a)
	}
	vNoSalt, err := bytecode_pwk.OpenCompiledFileSet(noSaltData, &compatibleLimits)
	if err != nil {
		t.Fatalf("open noSalt: %v", err)
	}
	var sinkBytes []byte
	var sinkU16 uint16
	var sinkBool bool
	var sinkInt int
	if a := testing.AllocsPerRun(5, func() {
		function := vNoSalt.Root()
		sinkBytes = function.NameBytes()
		_ = function.BodyAt(0).Opcode()
		sinkU16, sinkBool = vNoSalt.FindEntrypoints("main")
		sinkInt = vNoSalt.LowerBoundEntrypoints("in")
	}); a != 0 {
		t.Fatalf("hot read allocs = %v, want 0", a)
	}
	_, _, _, _ = sinkBytes, sinkU16, sinkBool, sinkInt
}

func TestTemplateASTMutualDAGAndUnionBijectivity(t *testing.T) {
	sharedAnn := &ast_pwk.GoGeneratorAnnotation{
		BaseCodeGenVarName: new("ctx"),
		IsStatic:           true,
		DynamicAttributeOrigins: map[string]string{
			"class": "static",
			"style": "expr",
		},
	}
	leafExpression := &ast_pwk.ExpressionNode{
		Payload:      ast_pwk.ExpressionPayloadIdentifier{Value: &ast_pwk.Identifier{Name: "user", GoAnnotations: sharedAnn}},
		SourceLength: 4,
		GoAnnotations: sharedAnn,
	}
	parentAnn := &ast_pwk.GoGeneratorAnnotation{
		BaseCodeGenVarName:     new("loopItem"),
		EffectiveKeyExpression: leafExpression,
		PartialInfo: &ast_pwk.PartialInvocationInfo{
			InvocationKey: "card#1",
			PassedProps: map[string]ast_pwk.PropValue{
				"title": {Expression: leafExpression, InvokerAnnotation: sharedAnn, GoFieldName: "Title"},
			},
			RequestOverrides: map[string]ast_pwk.PropValue{
				"lang": {Expression: leafExpression, GoFieldName: "Lang"},
			},
		},
	}
	rootExpr := &ast_pwk.ExpressionNode{
		Payload: ast_pwk.ExpressionPayloadObjectLiteral{
			Value: &ast_pwk.ObjectLiteral{
				Pairs: map[string]*ast_pwk.ExpressionNode{
					"z": leafExpression,
					"a": leafExpression,
				},
			},
		},
		GoAnnotations: parentAnn,
	}
	binaryExpression := &ast_pwk.ExpressionNode{
		Payload: ast_pwk.ExpressionPayloadBinaryExpr{
			Value: &ast_pwk.BinaryExpr{
				Left:     rootExpr,
				Operator: ast_pwk.BinaryOperatorPLUS,
				Right:    leafExpression,
				RelativeLocation: ast_pwk.Location{Line: 12, Column: 4},
			},
		},
	}

	doc := &ast_pwk.TemplateAST{
		SourcePath: new("index.html"),
		RootNodes: []ast_pwk.TemplateNode{
			{
				NodeType:        ast_pwk.NodeTypeELEMENT,
				TagName:         "div",
				Key:             binaryExpression,
				GoAnnotations:   parentAnn,
				PrerenderedHTML: []byte("<div>hi</div>"),
				Directives: &ast_pwk.NodeDirectives{
					DirectiveIf: &ast_pwk.Directive{
						Type:       ast_pwk.DirectiveTypeIF,
						Expression: binaryExpression,
					},
				},
				Children: []ast_pwk.TemplateNode{
					{NodeType: ast_pwk.NodeTypeTEXT, TextContent: "hello", PreferredFormat: ast_pwk.FormatHintINLINE},
				},
			},
		},
	}

	data, err := ast_pwk.EncodeTemplateAST(nil, doc)
	if err != nil {
		t.Fatalf("EncodeTemplateAST failed: %v", err)
	}
	strictLimits := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	if err := ast_pwk.VerifyTemplateAST(data, &strictLimits); err != nil {
		t.Fatalf("VerifyTemplateAST strict failed: %v", err)
	}
	view, err := ast_pwk.OpenTemplateAST(data, &strictLimits)
	if err != nil {
		t.Fatalf("OpenTemplateAST failed: %v", err)
	}
	dec := view.Decode()
	reenc, err := ast_pwk.EncodeTemplateAST(nil, &dec)
	if err != nil {
		t.Fatalf("re-encode TemplateAST failed: %v", err)
	}
	if !bytes.Equal(data, reenc) {
		t.Fatalf("TemplateAST bijectivity mismatch: %d vs %d", len(data), len(reenc))
	}
}

func TestOptionalValuesSortedLookupsAndLargeSlabsRoundTrip(t *testing.T) {
	// A nullable optional string distinguishes absence, an empty string and a
	// non-empty string.
	td := &typedata_pwk.TypeData{
		FileToPackage: map[string]string{"a.go": "pkg"},
		Packages: map[string]typedata_pwk.Package{
			"pkg": {
				Path: "pkg",
				NamedTypes: map[string]typedata_pwk.Type{
					"User": {
						Name:                          "User",
						CanonicalTypeString:           nil,
						CanonicalUnderlyingTypeString: new(""),
						Fields: []typedata_pwk.Field{
							{
								Name:                "ID",
								CanonicalTypeString: new("pkg.User"),
								CompositeParts: []typedata_pwk.CompositePart{
									{
										Type: "slice",
										CompositeParts: []typedata_pwk.CompositePart{
											{Type: "int", CanonicalTypeString: new("")},
										},
									},
								},
							},
						},
					},
				},
			},
		},
	}
	tdBytes, err := typedata_pwk.EncodeTypeData(nil, td)
	if err != nil {
		t.Fatalf("EncodeTypeData: %v", err)
	}
	strict := wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	tdView, err := typedata_pwk.OpenTypeData(tdBytes, &strict)
	if err != nil {
		t.Fatalf("OpenTypeData: %v", err)
	}
	packageView, ok := tdView.FindPackages("pkg")
	if !ok {
		t.Fatalf("FindPackages missed pkg")
	}
	userView, ok := packageView.FindNamedTypes("User")
	if !ok {
		t.Fatalf("FindNamedTypes missed User")
	}
	if userView.HasCanonicalTypeString() {
		t.Fatalf("expected nil @nullable string to report Has == false")
	}
	if s, ok := userView.CanonicalUnderlyingTypeString(); !ok || s != "" {
		t.Fatalf("expected empty @nullable string to report (\"\", true), got (%q, %v)", s, ok)
	}
	if s, ok := userView.FieldsAt(0).CanonicalTypeString(); !ok || s != "pkg.User" {
		t.Fatalf("expected non-empty @nullable string, got (%q, %v)", s, ok)
	}
	tdDec := tdView.Decode()
	typeDataRoundTrip, err := typedata_pwk.EncodeTypeData(nil, &tdDec)
	if err != nil || !bytes.Equal(tdBytes, typeDataRoundTrip) {
		t.Fatalf("TypeData bijectivity failed: err=%v", err)
	}

	zeroF := 0.0
	am := &artefactmeta_pwk.ArtefactMeta{
		ID: "art-1",
		Variants: []artefactmeta_pwk.Variant{
			{
				VariantID: "v1",
				Producer:  artefactmeta_pwk.VariantProducerBuild,
				Kind:      artefactmeta_pwk.VariantKindDerived,
				Chunks: []artefactmeta_pwk.VariantChunk{
					{ChunkID: "c0", DurationSeconds: nil},
					{ChunkID: "c1", DurationSeconds: &zeroF},
				},
			},
		},
	}
	amBytes, err := artefactmeta_pwk.EncodeArtefactMeta(nil, am)
	if err != nil {
		t.Fatalf("EncodeArtefactMeta: %v", err)
	}
	amView, err := artefactmeta_pwk.OpenArtefactMeta(amBytes, &strict)
	if err != nil {
		t.Fatalf("OpenArtefactMeta: %v", err)
	}
	if _, ok := amView.VariantsAt(0).ChunksAt(0).DurationSeconds(); ok {
		t.Fatalf("expected nil ?f64 to report absent")
	}
	if v, ok := amView.VariantsAt(0).ChunksAt(1).DurationSeconds(); !ok || v != 0.0 {
		t.Fatalf("expected 0.0 ?f64 to report present 0.0")
	}
	amDec := amView.Decode()
	manifestRoundTrip, _ := artefactmeta_pwk.EncodeArtefactMeta(nil, &amDec)
	if !bytes.Equal(amBytes, manifestRoundTrip) {
		t.Fatalf("ArtefactMeta bijectivity failed")
	}

	si := &searchindex_pwk.SearchIndex{
		Mode: searchindex_pwk.SearchModeSmart,
		Terms: []searchindex_pwk.Term{
			{Text: "zebra", Postings: []searchindex_pwk.Posting{{DocumentID: 2, TermFrequency: 1}}},
			{Text: "alpha", Postings: []searchindex_pwk.Posting{{DocumentID: 1, TermFrequency: 3}}},
			{Text: "alpine", Postings: []searchindex_pwk.Posting{{DocumentID: 4, TermFrequency: 2}}},
		},
		Params: &searchindex_pwk.IndexParams{BM25K1: 1.2, BM25B: 0.75, MinTokenLength: 2, MaxTokenLength: 50, StopWordsEnabled: true},
	}
	siBytes, err := searchindex_pwk.EncodeSearchIndex(nil, si)
	if err != nil {
		t.Fatalf("EncodeSearchIndex: %v", err)
	}
	siView, err := searchindex_pwk.OpenSearchIndex(siBytes, &strict)
	if err != nil {
		t.Fatalf("OpenSearchIndex: %v", err)
	}
	term, ok := siView.FindTerms("alpine")
	if !ok || term.PostingsAt(0).DocumentID() != 4 {
		t.Fatalf("FindTerms failed")
	}
	if lb := siView.LowerBoundTerms("alp"); lb != 0 || siView.TermsAt(lb).Text() != "alpha" {
		t.Fatalf("LowerBoundTerms failed: got %d", lb)
	}
	if a := testing.AllocsPerRun(5, func() {
		_, _ = siView.FindTerms("alpine")
		_ = siView.LowerBoundTerms("alp")
	}); a != 0 {
		t.Fatalf("Find/LowerBound allocs = %v, want 0", a)
	}

	i18nDoc := &i18n_pwk.I18nManifest{
		DefaultLocale: "en",
		Locales: []i18n_pwk.LocaleData{
			{Locale: "fr", Entries: []i18n_pwk.TranslationEntry{{Key: "salut"}, {Key: "bonjour"}}},
			{Locale: "en", Entries: []i18n_pwk.TranslationEntry{{Key: "hello"}, {Key: "bye"}}},
		},
	}
	i18nBytes, err := i18n_pwk.EncodeI18nManifest(nil, i18nDoc)
	if err != nil {
		t.Fatalf("EncodeI18nManifest: %v", err)
	}
	i18nView, err := i18n_pwk.OpenI18nManifest(i18nBytes, &strict)
	if err != nil {
		t.Fatalf("OpenI18nManifest: %v", err)
	}
	fr, ok := i18nView.FindLocales("fr")
	if !ok {
		t.Fatalf("FindLocales fr failed")
	}
	if _, ok := fr.FindEntries("bonjour"); !ok {
		t.Fatalf("FindEntries bonjour failed")
	}

	const bigStrings = 66000
	bigTerms := make([]searchindex_pwk.Term, bigStrings)
	for i := range bigTerms {
		bigTerms[i] = searchindex_pwk.Term{Text: "p" + strconv.Itoa(i)}
	}
	bigBytes, err := searchindex_pwk.EncodeSearchIndex(nil, &searchindex_pwk.SearchIndex{Terms: bigTerms})
	if err != nil {
		t.Fatalf("Encode big SearchIndex: %v", err)
	}
	var scratch wire.VerifyScratch
	bigStrict := wire.DefaultVerifyLimits(wire.WithStrictCanonical(), wire.WithVerifyScratch(&scratch))
	if err := searchindex_pwk.VerifySearchIndex(bigBytes, &bigStrict); err != nil {
		t.Fatalf("Verify big SearchIndex: %v", err)
	}
	if a := testing.AllocsPerRun(3, func() {
		_ = searchindex_pwk.VerifySearchIndex(bigBytes, &bigStrict)
	}); a != 0 {
		t.Fatalf("VerifyStrictCanonical >65536 strings with warm VerifyScratch allocs = %v, want 0", a)
	}

	mBytes, err := manifest_pwk.EncodeManifest(nil, &manifest_pwk.Manifest{
		PartialScripts: map[string]string{"b": "2", "a": "1"},
	})
	if err != nil || manifest_pwk.VerifyManifest(mBytes, &strict) != nil {
		t.Fatalf("Manifest roundtrip failed: %v", err)
	}
	cBytes, err := collection_pwk.EncodeStaticCollection(nil, &collection_pwk.StaticCollection{
		Items: []collection_pwk.ContentItem{{Slug: "b", MetadataJSON: []byte("{}")}, {Slug: "a", ContentAST: []byte{1, 2, 3}}},
	})
	if err != nil || collection_pwk.VerifyStaticCollection(cBytes, &strict) != nil {
		t.Fatalf("Collection roundtrip failed: %v", err)
	}
	rBytes, err := replay_pwk.EncodeRunSnapshot(nil, &replay_pwk.RunSnapshot{
		RunID: "run-1", FinishedAtNS: new(int64(12345)), Status: replay_pwk.WorkflowStatusCompleted,
		Events: []replay_pwk.Event{{Seq: 1, Payload: []byte{9, 8, 7}, EventType: replay_pwk.EventTypeWorkflowStarted}},
	})
	if err != nil || replay_pwk.VerifyRunSnapshot(rBytes, &strict) != nil {
		t.Fatalf("Replay roundtrip failed: %v", err)
	}
	telBytes, err := telemetry_pwk.EncodeTelemetryBatch(nil, &telemetry_pwk.TelemetryBatch{
		SiteID: "s1", InstanceID: "i1",
		Profiles: []telemetry_pwk.ProfileMeta{{BlobRef: "ref1", Blob: []byte{0xDE, 0xAD}, Fields: []telemetry_pwk.KV{{Key: "k", Value: "v"}}}},
	})
	if err != nil || telemetry_pwk.VerifyTelemetryBatch(telBytes, &strict) != nil {
		t.Fatalf("Telemetry roundtrip failed: %v", err)
	}
	telView, err := telemetry_pwk.OpenTelemetryBatch(telBytes, &strict)
	if err != nil || telView.ProfilesAt(0).BlobRef() != "ref1" || !bytes.Equal(telView.ProfilesAt(0).Blob(), []byte{0xDE, 0xAD}) {
		t.Fatalf("ProfileMeta BlobRef/Blob disambiguation failed")
	}
	runtime.KeepAlive(telView)
}
`
	pinnedDefaultHarnessSource = `//go:build !safe

package harness

import (
	"testing"

	"pwktestconsumer/searchindex_pwk"
)

var pinnedSink string

func TestPinnedFieldAvoidsAllocations(t *testing.T) {
	data, err := searchindex_pwk.EncodeSearchIndex(nil, &searchindex_pwk.SearchIndex{
		CollectionName: "collection-name-longer-than-thirty-two-bytes-for-escaping-check",
		Terms:          []searchindex_pwk.Term{{Text: "term-text-longer-than-thirty-two-bytes-to-verify-zero-alloc"}},
	})
	if err != nil {
		t.Fatalf("encode: %v", err)
	}
	view, err := searchindex_pwk.OpenSearchIndex(data, nil)
	if err != nil {
		t.Fatalf("open: %v", err)
	}
	if a := testing.AllocsPerRun(5, func() {
		pinnedSink = view.CollectionNamePinned()
		pinnedSink = view.TermsAt(0).TextPinned()
	}); a != 0 {
		t.Fatalf("FieldPinned allocs = %v, want 0", a)
	}
}
`
)

var (
	randomSchemaScalars  = []string{"bool", "uint8", "uint16", "uint32", "uint64", "int8", "int16", "int32", "int64", "float32", "float64"}
	randomSchemaBases    = []string{"A", "B", "L", "M", "U", "S", "K", "Key", "Root", "X", "Value", "Str", "Range", "any", "comparable", "v", "bytes", "max"}
	randomSchemaPrefixes = []string{"", "", "", "", "Has", "Find", "LowerBound", "As", "Walk", "New", "Make", "Open", "Encode", "Verify", "Decode", "Append"}
	randomSchemaSuffixes = []string{
		"", "", "", "", "Len", "At", "ReferenceAt", "BytesAt", "PinnedAt", "Range", "Payload", "Tag", "Reference", "Bytes", "Pinned",
		"KeyAt", "ValueAt", "ByBytes", "BytesByBytes", "Count", "View", "PartialView", "Into", "Directory", "Builder", "Decoder", "Encoder",
		"Section", "SectionView", "Identity", "JSON", "Valid", "Index", "None", "Present", "Header", "WithOptions", "Detailed", "s", "Slab",
	}
)

type randomSchemaWriter struct {
	random                          *rand.Rand
	unionLastRecord                 map[string]int
	output                          strings.Builder
	enums, structs, unions, records []string
	current                         int
}

type graphSchemaWriter struct {
	random      *rand.Rand
	unions      string
	records     []graphRecord
	variants    []string
	recordCount int
	unionCount  int
}

type graphRecord struct {
	name       string
	annotation string
	fields     []graphField
}

type graphField struct {
	name       string
	typeName   string
	since      int
	optional   bool
	deprecated bool
}

func (w *randomSchemaWriter) name() string {
	return w.pick(randomSchemaPrefixes) + w.pick(randomSchemaBases) + w.pick(randomSchemaSuffixes)
}

func (w *randomSchemaWriter) pick(list []string) string {
	return list[w.random.IntN(len(list))]
}

func (w *randomSchemaWriter) uniqueName(seen map[string]bool) string {
	for {
		candidate := w.name()
		if !seen[candidate] {
			seen[candidate] = true
			return candidate
		}
	}
}

func (w *randomSchemaWriter) structFieldType() string {
	switch w.random.IntN(5) {
	case 0:
		if len(w.enums) > 0 {
			return w.pick(w.enums)
		}
	case 1:
		if len(w.structs) > 0 {
			return w.pick(w.structs)
		}
	case 2:
		return fmt.Sprintf("[%d]%s", 1+w.random.IntN(4), w.pick(randomSchemaScalars))
	}
	return w.pick(randomSchemaScalars)
}

func (w *randomSchemaWriter) fieldType(depth int) string {
	switch w.random.IntN(14) {
	case 2:
		return "string"
	case 3:
		return "[]byte"
	case 4:
		if depth < 2 {
			return "[]" + w.fieldType(depth+1)
		}
	case 5:
		if depth < 2 {
			return "map[string]" + w.fieldType(depth+1)
		}
	case 6:
		if inner := w.fieldType(depth + 1); depth == 0 && !strings.HasPrefix(inner, "[]") && !strings.HasPrefix(inner, "map[") {
			return "?" + inner
		}
	case 7, 8:
		pool := w.records
		if depth == 0 {
			pool = w.records[:min(w.current, len(w.records))]
		}
		if len(pool) > 0 {
			return w.pick(pool)
		}
	case 9:
		var pool []string
		for _, union := range w.unions {
			if depth > 0 || w.unionLastRecord[union] < w.current {
				pool = append(pool, union)
			}
		}
		if len(pool) > 0 {
			return w.pick(pool)
		}
	case 10:
		if len(w.enums) > 0 {
			return w.pick(w.enums)
		}
	case 11:
		if len(w.structs) > 0 {
			return w.pick(w.structs)
		}
	case 12:
		return fmt.Sprintf("[%d]%s", 1+w.random.IntN(4), w.pick(randomSchemaScalars))
	case 13:
		if len(w.records) > 0 {
			return "[]" + w.pick(w.records)
		}
	}
	return w.pick(randomSchemaScalars)
}

func (w *randomSchemaWriter) writeEnums() {
	for _, enum := range w.enums {
		if w.random.IntN(2) == 0 {
			w.output.WriteString("@open\n")
		}
		fmt.Fprintf(&w.output, "type %s enum %s {\n", enum, w.pick([]string{"uint8", "uint16", "int32", "uint64"}))
		seen := map[string]bool{}
		for value := range 1 + w.random.IntN(3) {
			if member := w.name(); !seen[member] {
				seen[member] = true
				fmt.Fprintf(&w.output, "\t%s = %d\n", member, value)
			}
		}
		w.output.WriteString("}\n\n")
	}
}

func (w *randomSchemaWriter) writeStructs() {
	all := w.structs
	for index, name := range all {
		fmt.Fprintf(&w.output, "type %s struct {\n", name)
		w.structs = all[:index]
		seen := map[string]bool{}
		for range 1 + w.random.IntN(3) {
			if field := w.name(); !seen[field] {
				seen[field] = true
				fmt.Fprintf(&w.output, "\t%s %s\n", field, w.structFieldType())
			}
		}
		w.output.WriteString("}\n\n")
	}
	w.structs = all
}

func (w *randomSchemaWriter) writeUnions() {
	for _, union := range w.unions {
		fmt.Fprintf(&w.output, "type %s union {\n", union)
		seen := map[string]bool{}
		for tag := range 1 + w.random.IntN(3) {
			variant := w.name()
			if seen[variant] {
				continue
			}
			seen[variant] = true
			payload := "string"
			switch w.random.IntN(4) {
			case 1:
				payload = w.pick(randomSchemaScalars)
			case 2:
				payload = "[]byte"
			case 3:
				if len(w.records) > 0 {
					recordIndex := w.random.IntN(len(w.records))
					payload = w.records[recordIndex]
					w.unionLastRecord[union] = max(w.unionLastRecord[union], recordIndex)
				}
			}
			fmt.Fprintf(&w.output, "\t%s %s = %d\n", variant, payload, tag+1)
		}
		w.output.WriteString("}\n\n")
	}
}

func (w *randomSchemaWriter) recordLines(seen map[string]bool, primaryRoot bool) (lines, keys []string) {
	for range 1 + w.random.IntN(5) {
		field := w.name()
		if seen[field] {
			continue
		}
		seen[field] = true
		kind := w.fieldType(0)
		if kind == "string" || kind == "uint32" || kind == "int64" {
			keys = append(keys, field)
		}
		lines = append(lines, fmt.Sprintf("\t%s %s%s\n", field, kind, w.fieldAttributes(kind)))
	}
	if primaryRoot {
		lines = append(lines, "\tZzs string\n", "\tZzb []byte\n")
	}
	if w.random.IntN(3) == 0 {
		if field := w.name(); !seen[field] {
			seen[field] = true
			lines = append(lines, fmt.Sprintf("\t%s %s @since(1)\n", field, w.fieldType(0)))
		}
	}
	if len(lines) > 0 && w.random.IntN(5) == 0 {
		lines[0] = strings.TrimSuffix(lines[0], "\n") + " @deprecated\n"
	}
	return lines, keys
}

func (w *randomSchemaWriter) fieldAttributes(kind string) string {
	switch {
	case kind == "?string" && w.random.IntN(2) == 0:
		return " @nullable"
	case w.random.IntN(4) != 0:
	case kind == "bool":
		return " = true"
	case strings.HasPrefix(kind, "float"):
		return w.pick([]string{" = 1.5", " = -0.0", " = 1e30", " = -2"})
	case strings.HasPrefix(kind, "int"):
		return w.pick([]string{" = -1", " = 7", " = 0"})
	case strings.HasPrefix(kind, "uint"):
		return w.pick([]string{" = 1", " = 255", " = 0"})
	}
	if strings.HasPrefix(kind, "float") || strings.HasPrefix(kind, "[]float") {
		if w.random.IntN(4) == 0 {
			return " @raw_ieee754"
		}
	}
	return ""
}

func (w *randomSchemaWriter) writeRecords(seen map[string]bool) {
	primaryRoot := w.uniqueName(seen)
	all := append(slices.Clone(w.records), primaryRoot)
	roots := map[string]bool{primaryRoot: true}
	for range w.random.IntN(3) {
		if w.random.IntN(2) == 0 {
			secondary := w.uniqueName(seen)
			roots[secondary] = true
			all = append(all, secondary)
		}
	}
	for index, record := range all {
		w.current = min(index, len(w.records))
		if roots[record] {
			w.output.WriteString("@root\n")
			if record != primaryRoot && w.random.IntN(2) == 0 {
				fmt.Fprintf(&w.output, "@since(%d)\n", 1+w.random.IntN(2))
			}
		}
		if w.random.IntN(8) == 0 {
			fmt.Fprintf(&w.output, "@id(%d)\n", w.random.IntN(70))
		}
		if attribute := w.random.IntN(6); attribute < 3 && !roots[record] {
			w.output.WriteString([]string{"@tree\n", "@dag\n", "@shared\n"}[attribute])
		}
		lines, keys := w.recordLines(map[string]bool{}, record == primaryRoot)
		if len(keys) > 0 && w.random.IntN(2) == 0 {
			fmt.Fprintf(&w.output, "@sorted_by(%s)\n", w.pick(keys))
		}
		fmt.Fprintf(&w.output, "type %s record {\n%s}\n\n", record, strings.Join(lines, ""))
	}
}

func (w *randomSchemaWriter) build(packageName string) string {
	w.output.Reset()
	w.enums, w.structs, w.unions, w.records = nil, nil, nil, nil
	w.unionLastRecord = map[string]int{}
	fmt.Fprintf(&w.output, "package %s\n\nschema %s\n\n", packageName, packageName)
	seen := map[string]bool{}
	for range w.random.IntN(3) {
		w.enums = append(w.enums, w.uniqueName(seen))
	}
	for range w.random.IntN(3) {
		w.structs = append(w.structs, w.uniqueName(seen))
	}
	for range w.random.IntN(3) {
		w.unions = append(w.unions, w.uniqueName(seen))
	}
	for range 1 + w.random.IntN(4) {
		w.records = append(w.records, w.uniqueName(seen))
	}
	w.writeEnums()
	w.writeStructs()
	w.writeUnions()
	w.writeRecords(seen)
	return w.output.String()
}

func (w *graphSchemaWriter) fieldType(records, unions int) (typeName string, optional bool) {
	record := fmt.Sprintf("R%d", 1+w.random.IntN(records))
	choice := w.random.IntN(6)
	if unions == 0 {
		choice = w.random.IntN(3)
	}
	switch choice {
	case 0:
		return "?" + record, true
	case 1:
		return "[]" + record, false
	case 2:
		return "map[string]" + record, false
	case 3, 4:
		return fmt.Sprintf("?U%d", 1+w.random.IntN(unions)), true
	default:
		return fmt.Sprintf("[]U%d", 1+w.random.IntN(unions)), false
	}
}

func (w *graphSchemaWriter) newRecord(name, annotation string, records int) graphRecord {
	record := graphRecord{name: name, annotation: annotation}
	for field := range 1 + w.random.IntN(3) {
		typeName, optional := w.fieldType(records, w.unionCount)
		record.fields = append(record.fields, graphField{name: fmt.Sprintf("F%d", field+1), typeName: typeName, optional: optional})
	}
	return record
}

func (w *graphSchemaWriter) annotation() string {
	switch w.random.IntN(10) {
	case 0, 1, 2:
		return "@tree\n"
	case 3, 4:
		return "@dag\n"
	case 5:
		return "@shared\n"
	default:
		return ""
	}
}

func (w *graphSchemaWriter) build(packageName string) string {
	w.records, w.variants = nil, nil
	w.recordCount, w.unionCount = 2+w.random.IntN(4), w.random.IntN(3)
	var unions strings.Builder
	for union := 1; union <= w.unionCount; union++ {
		fmt.Fprintf(&unions, "type U%d union {\n", union)
		for variant := 1; variant <= 2+w.random.IntN(2); variant++ {
			if variant == 3 {
				fmt.Fprintf(&unions, "\tText string = %d\n", variant)
				w.variants = append(w.variants, fmt.Sprintf("U%dText", union))
				continue
			}
			fmt.Fprintf(&unions, "\tV%d R%d = %d\n", variant, 1+w.random.IntN(w.recordCount), variant)
			w.variants = append(w.variants, fmt.Sprintf("U%dV%d", union, variant))
		}
		unions.WriteString("}\n\n")
	}
	w.unions = unions.String()
	for record := 1; record <= w.recordCount; record++ {
		w.records = append(w.records, w.newRecord(fmt.Sprintf("R%d", record), w.annotation(), w.recordCount))
	}
	w.records = append(w.records, w.newRecord("Doc", "@root\n", w.recordCount))
	return w.render(packageName, w.records)
}

func (w *graphSchemaWriter) evolve() []graphRecord {
	records := make([]graphRecord, 0, len(w.records)+1)
	recordCount := w.recordCount
	if w.random.IntN(3) == 0 {
		recordCount++
	}
	for _, record := range w.records {
		record.fields = slices.Clone(record.fields)
		if w.random.IntN(6) == 0 {
			field := &record.fields[w.random.IntN(len(record.fields))]
			field.deprecated = field.deprecated || field.since == 0
		}
		for added := range w.random.IntN(3) {
			typeName, _ := w.fieldType(recordCount, w.unionCount)
			if strings.HasPrefix(typeName, "R") || strings.HasPrefix(typeName, "U") {
				typeName = "?" + typeName
			}
			record.fields = append(record.fields, graphField{
				name: fmt.Sprintf("G%d", added+1), typeName: typeName, since: 1, optional: strings.HasPrefix(typeName, "?"),
			})
		}
		records = append(records, record)
	}
	if recordCount > w.recordCount {
		records = append(records, w.newRecord(fmt.Sprintf("R%d", recordCount), w.annotation(), recordCount))
	}
	return records
}

func (w *graphSchemaWriter) render(packageName string, records []graphRecord) string {
	var output strings.Builder
	fmt.Fprintf(&output, "package %s\n\nschema %s\n\n%s", packageName, packageName, w.unions)
	for _, record := range records {
		fmt.Fprintf(&output, "%stype %s record {\n\tLabel string\n", record.annotation, record.name)
		for _, field := range record.fields {
			fmt.Fprintf(&output, "\t%s %s", field.name, field.typeName)
			if field.since > 0 {
				fmt.Fprintf(&output, " @since(%d)", field.since)
			}
			if field.deprecated {
				output.WriteString(" @deprecated")
			}
			output.WriteString("\n")
		}
		output.WriteString("}\n\n")
	}
	return output.String()
}

func (w *graphSchemaWriter) config(records []graphRecord, values int, prefix string) string {
	var optional, shareable, variants strings.Builder
	for _, record := range records {
		if strings.Contains(record.annotation, "@dag") || strings.Contains(record.annotation, "@shared") {
			fmt.Fprintf(&shareable, "%q: true, ", record.name)
		}
		for _, field := range record.fields {
			if field.optional {
				fmt.Fprintf(&optional, "%q: true, ", record.name+"."+field.name)
			}
		}
	}
	for _, variant := range w.variants {
		fmt.Fprintf(&variants, "%s%s{}, ", prefix, variant)
	}
	return fmt.Sprintf("roundtrip.Config{Variants: []any{%s}, Optional: map[string]bool{%s}, Shareable: map[string]bool{%s}, Values: %d}",
		variants.String(), optional.String(), shareable.String(), values)
}

func (w *graphSchemaWriter) testSource(packageName string, values int) string {
	return fmt.Sprintf(`package %s

import (
	"testing"

	"pwktestconsumer/roundtrip"
	"piko.sh/periwinkle/wire"
)

func TestRandomValuesRoundTrip(t *testing.T) {
	var encoder DocEncoder
	roundtrip.Run(t, %s, roundtrip.Codec[Doc]{
		Encode: EncodeDoc,
		Decode: func(frame []byte, limits *wire.VerifyLimits) (Doc, error) {
			view, err := OpenDoc(frame, limits)
			if err != nil {
				return Doc{}, err
			}
			return view.Decode(), nil
		},
		Reused: func(destination []byte, root *Doc) ([]byte, error) { return encoder.Encode(destination, root) },
	})
}
`, packageName, w.config(w.records, values, ""))
}

func (w *graphSchemaWriter) crossSource(packageName, previousPath string, evolved []graphRecord, values int) string {
	var forward, backward strings.Builder
	for _, record := range evolved {
		for _, field := range record.fields {
			name := fmt.Sprintf("%q: true, ", record.name+"."+field.name)
			if field.deprecated {
				forward.WriteString(name)
				backward.WriteString(name)
			} else if field.since > 0 || !slices.ContainsFunc(w.records, func(old graphRecord) bool { return old.name == record.name }) {
				backward.WriteString(name)
			}
		}
	}
	codec := func(prefix string) string {
		return fmt.Sprintf(`roundtrip.Codec[%[1]sDoc]{
		Encode: %[1]sEncodeDoc,
		Decode: func(frame []byte, limits *wire.VerifyLimits) (%[1]sDoc, error) {
			view, err := %[1]sOpenDoc(frame, limits)
			if err != nil {
				return %[1]sDoc{}, err
			}
			return view.Decode(), nil
		},
	}`, prefix)
	}
	return fmt.Sprintf(`package %s

import (
	"testing"

	"pwktestconsumer/roundtrip"
	"piko.sh/periwinkle/wire"
	previous %q
)

func TestRevisionsReadEachOther(t *testing.T) {
	roundtrip.Cross(t, %s, %s, %s, map[string]bool{%s})
	roundtrip.Cross(t, %s, %s, %s, map[string]bool{%s})
}
`, packageName, previousPath,
		w.config(w.records, values, "previous."),
		codec("previous."), codec(""), forward.String(),
		w.config(evolved, values, ""), codec(""), codec("previous."), backward.String())
}

func TestGenerateAcceptsEveryVettedSchema(t *testing.T) {
	t.Parallel()

	if testing.Short() {
		checkRandomVettedSchemasGenerate(t, 1, 20, 0)
		return
	}
	checkRandomVettedSchemasGenerate(t, 1, 200, 12)
}

func checkRandomVettedSchemasGenerate(t *testing.T, seed uint64, accepted, compiled int) {
	t.Helper()
	writer := &randomSchemaWriter{random: rand.New(rand.NewPCG(seed, 7))}
	moduleDirectory := ""
	everyOption := Options{EmitTests: true, EmitJSONInspect: true}
	attempts := 50 * accepted
	for attempt := 0; accepted > 0 && attempt < attempts; attempt++ {
		packageName := fmt.Sprintf("random%d_%d", seed, attempt)
		source := writer.build(packageName)
		definition, err := pwkparser.Parse(packageName+".pwk", []byte(source))
		if err != nil || slices.ContainsFunc(compatibility.Vet(definition), func(diagnostic schema.Diagnostic) bool {
			return diagnostic.Severity == schema.SeverityError
		}) {
			continue
		}
		accepted--
		_, err = generate(definition, Options{})
		require.NoError(t, err, "vet accepted the schema, so generation with default options must succeed:\n%s", source)
		files, err := generate(definition, everyOption)
		if err != nil {
			require.ErrorIs(t, err, errNameCollision, "generation may only fail on a name an option adds:\n%s", source)
			continue
		}
		if compiled > 0 {
			compiled--
			if moduleDirectory == "" {
				moduleDirectory = createTempConsumerModule(t)
			}
			writeGeneratedPackage(t, moduleDirectory, packageName, files)
		}
	}
	assert.Zero(t, accepted, "too few random schemas passed vet")
	if moduleDirectory != "" {
		runGoCommand(t, moduleDirectory, "vet", "./...")
	}
}

func TestGeneratedRandomGraphSchemasRoundTrip(t *testing.T) {
	t.Parallel()
	if testing.Short() {
		checkRandomGraphSchemasRoundTrip(t, 3, 6, 40)
		return
	}
	checkRandomGraphSchemasRoundTrip(t, 3, 60, 200)
}

func checkRandomGraphSchemasRoundTrip(t *testing.T, seed uint64, schemas, values int) {
	t.Helper()
	harness, err := os.ReadFile(filepath.Join(repositoryRoot(t), "internal", "codegen", "testdata", "roundtrip", "roundtrip.go.txt"))
	require.NoError(t, err)
	moduleDirectory := createTempConsumerModule(t)
	require.NoError(t, os.MkdirAll(filepath.Join(moduleDirectory, "roundtrip"), 0o750))
	require.NoError(t, os.WriteFile(filepath.Join(moduleDirectory, "roundtrip", "roundtrip.go"), harness, 0o600))
	writer := &graphSchemaWriter{random: rand.New(rand.NewPCG(seed, 11))}
	accepted, evolutions := 0, 0
	for attempt := 0; accepted < schemas && attempt < 200*schemas; attempt++ {
		packageName := fmt.Sprintf("graph%d_%d", seed, attempt)
		source := writer.build(packageName)
		definition, err := pwkparser.Parse(packageName+".pwk", []byte(source))
		if err != nil || slices.ContainsFunc(compatibility.Vet(definition), func(diagnostic schema.Diagnostic) bool {
			return diagnostic.Severity == schema.SeverityError
		}) {
			continue
		}
		files, err := generate(definition, Options{})
		require.NoError(t, err, "vet accepted the schema:\n%s", source)
		directory := writeGeneratedPackage(t, moduleDirectory, packageName, files)
		require.NoError(t, os.WriteFile(filepath.Join(directory, "schema.pwk.txt"), []byte(source), 0o600))
		require.NoError(t, os.WriteFile(filepath.Join(directory, "roundtrip_test.go"), []byte(writer.testSource(packageName, values)), 0o600))
		if writeRandomEvolution(t, writer, moduleDirectory, packageName, source, values) {
			evolutions++
		}
		accepted++
	}
	require.Equal(t, schemas, accepted, "too few random schemas passed vet")
	assert.Positive(t, evolutions, "no random later revision passed the compatibility check")
	runGoCommand(t, moduleDirectory, "test", "-count=1", "./...")
}

func writeRandomEvolution(t *testing.T, writer *graphSchemaWriter, moduleDirectory, packageName, source string, values int) bool {
	t.Helper()
	for range 8 {
		evolved := writer.evolve()
		evolvedSource := writer.render(packageName, evolved)
		previous, previousErr := pwkparser.Parse(packageName+".pwk", []byte(source))
		definition, err := pwkparser.Parse(packageName+".pwk", []byte(evolvedSource))
		if previousErr != nil || err != nil || slices.ContainsFunc(compatibility.Vet(definition), func(diagnostic schema.Diagnostic) bool {
			return diagnostic.Severity == schema.SeverityError
		}) || len(compatibility.Check(previous, definition)) > 0 {
			continue
		}
		files, err := generate(definition, Options{})
		require.NoError(t, err, "vet accepted the schema:\n%s", evolvedSource)
		directory := writeGeneratedPackage(t, moduleDirectory, packageName+"_next", files)
		require.NoError(t, os.WriteFile(filepath.Join(directory, "schema.pwk.txt"), []byte(evolvedSource), 0o600))
		test := writer.crossSource(packageName, "pwktestconsumer/"+packageName, evolved, values)
		require.NoError(t, os.WriteFile(filepath.Join(directory, "cross_test.go"), []byte(test), 0o600))
		return true
	}
	return false
}

func TestFixtureSchemasRoundTripWithinAllocationBudgets(t *testing.T) {
	moduleDirectory := createTempConsumerModule(t)
	for _, name := range schemaFixtureNames(t) {
		definition := loadAndVetFixture(t, name)
		files, err := generate(definition, Options{EmitTests: false})
		require.NoError(t, err)
		writeGeneratedPackage(t, moduleDirectory, definition.Package, files)
	}

	harnessDirectory := filepath.Join(moduleDirectory, "harness")
	require.NoError(t, os.MkdirAll(harnessDirectory, 0o750))
	require.NoError(t, os.WriteFile(filepath.Join(harnessDirectory, "rich_test.go"), []byte(richRoundtripHarnessSource), 0o600))
	require.NoError(t, os.WriteFile(filepath.Join(harnessDirectory, "pinned_default_test.go"), []byte(pinnedDefaultHarnessSource), 0o600))

	runGoTest(t, moduleDirectory, "-v", "-count=1", "./harness")
	runGoTest(t, moduleDirectory, "-v", "-tags", "safe", "-count=1", "./harness")
}

func TestGenerateErrorsAndOptions(t *testing.T) {
	_, err := generate(nil, Options{})
	require.ErrorIs(t, err, ErrNilSchema)

	_, err = generate(&schema.Schema{Name: "empty", Package: "empty"}, Options{})
	require.ErrorIs(t, err, errMissingRoot)

	definition := parseAndVetInline(t, `
package minimal_pwk

schema minimal

@root
type Root record {
	ID         uint32
	RunID      string
	HTTPStatus uint16
	HTML       string
	run_id     string
}
`)
	definition.Package = ""
	_, err = generate(definition, Options{})
	require.ErrorIs(t, err, ErrInvalidPackage)

	files, err := generate(definition, Options{
		PackageOverride: "custom_pkg",
		FilePrefix:      "custom_name",
		EmitTests:       true,
	})
	require.NoError(t, err)
	require.Len(t, files, 2)
	assert.Equal(t, "custom_name_pwk.go", files[0].Name)
	assert.Equal(t, "custom_name_pwk_test.go", files[1].Name)
	assert.Contains(t, string(files[0].Content), "package custom_pkg")
	assert.Contains(t, string(files[0].Content), "func (v *RootView) RunID()")
	assert.Contains(t, string(files[0].Content), "func (v *RootView) HTTPStatus()")
	assert.Contains(t, string(files[0].Content), "func (v *RootView) HTML()")
	assert.Contains(t, string(files[0].Content), "func (v *RootView) RunId()")
	assertValidGeneratedFile(t, files[0])
	assertValidGeneratedFile(t, files[1])
}

func TestGenerateRefusesUnvettedInput(t *testing.T) {
	t.Parallel()
	unresolved := parseInline(t, `
package unresolved

schema unresolved

@root
type Root record {
	Value Missing
}
`)
	_, err := generate(unresolved, Options{})
	require.ErrorIs(t, err, errUnresolvedSchema)

	injected := parseAndVetInline(t, `
package injected

schema injected

@root
type Root record {
	Value uint32
}
`)
	injected.Records[0].Fields[0].Name = "X struct{}; func init() {}; type Y"
	_, err = generate(injected, Options{})
	require.ErrorIs(t, err, errSyntax)
}
