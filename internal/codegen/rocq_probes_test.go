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
	"errors"
	goparser "go/parser"
	"go/token"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	pwkparser "piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

var (
	probeCodegenSchemas = []string{
		`package flat_pwk
schema flat

type Kind enum uint8 {
	Unknown = 0
	Alpha   = 1
	Beta    = 2
}

type Vec2 struct {
	X float32 @raw_ieee754
	Y float32
}

type Value union {
	Empty = 1
	Num   uint32 = 2
	Text  string = 3
}

@root
type Doc record {
	ID     uint64
	Kind   Kind = Alpha
	Pos    Vec2
	Val    Value
	Tags   []string
	Meta   map[string]uint32
	Note   ?string @nullable @since(1)
}
`,
		`package tree_pwk
schema tree_doc

@root
@tree
type Node record {
	Name     string
	Children []Node
}
`,
		`package dag_pwk
schema dag_doc

@dag
type Expr record {
	Tag   uint16
	Left  ?Expr
	Right ?Expr
}

@root
type Program record {
	Entry Expr
	Pool  []Expr
}
`,
		`package sorted_pwk
schema sorted_doc

@sorted_by(Key)
@id(10)
type Entry record {
	Key   string
	Raw   []byte
	Flags [4]uint16
}

@root
type Catalogue record {
	Items []Entry
}
`,
	}
)

func parseProbeCodegenSchema(source string) (*schema.Schema, bool) {
	parsed, err := pwkparser.Parse("probe.pwk", []byte(source))
	if err != nil || parsed == nil {
		return nil, false
	}
	if len(compatibility.Vet(parsed)) > 0 {
		return nil, false
	}
	return parsed, true
}

func generatedFileMatchesPolicy(file GeneratedFile) bool {
	text := string(file.Content)
	if !strings.HasPrefix(text, generatedNotePrefix) {
		return false
	}
	if strings.Contains(text, "//nolint") || strings.Contains(text, "//rocq:") {
		return false
	}
	fileSet := token.NewFileSet()
	parsed, err := goparser.ParseFile(fileSet, file.Name, file.Content, goparser.ImportsOnly)
	if err != nil {
		return false
	}
	for _, importSpecification := range parsed.Imports {
		importPath, unquoteErr := strconv.Unquote(importSpecification.Path.Value)
		if unquoteErr != nil {
			return false
		}
		if importPath == "unsafe" {
			return false
		}
		if importPath == schema.WireImportPath {
			continue
		}
		if strings.Contains(importPath, ".") {
			return false
		}
	}
	return true
}

//rocq:ensures result claim=P-CODEGEN-DET,P-SAFE-STDLIB
//rocq:cost meter(codegen_main) <= 2 claim=P-CODEGEN-DET
//rocq:cost meter(codegen_main) >= 2 claim=P-CODEGEN-DET
func rhProbeGenerateDeterministic(pick uint8, emitTests bool) bool {
	source := probeCodegenSchemas[int(pick)%len(probeCodegenSchemas)]
	firstSchema, ok := parseProbeCodegenSchema(source)
	if !ok {
		return false
	}
	secondSchema, ok := parseProbeCodegenSchema(source)
	if !ok {
		return false
	}

	options := Options{EmitTests: emitTests}
	firstFiles, firstErr := generate(firstSchema, options)
	secondFiles, secondErr := generate(secondSchema, options)
	if firstErr != nil || secondErr != nil {
		return false
	}
	expectedCount := 1
	if emitTests {
		expectedCount = 2
	}
	if len(firstFiles) != expectedCount || len(secondFiles) != expectedCount {
		return false
	}
	for index := range firstFiles {
		if firstFiles[index].Name != secondFiles[index].Name {
			return false
		}
		if !bytes.Equal(firstFiles[index].Content, secondFiles[index].Content) {
			return false
		}
		if !generatedFileMatchesPolicy(firstFiles[index]) {
			return false
		}
	}
	return true
}

//rocq:ensures result claim=P-CODEGEN-GRAPH,P-CODEGEN-DET
func rhProbeGeneratedVerifierBounds(graphPick uint8) bool {
	if _, err := generate(nil, Options{}); !errors.Is(err, ErrNilSchema) {
		return false
	}
	noRoot := &schema.Schema{Package: "empty", Name: "empty"}
	if _, err := generate(noRoot, Options{}); !errors.Is(err, errMissingRoot) {
		return false
	}
	emptyPackage := &schema.Schema{
		Name:    "nopkg",
		Records: []schema.RecordDeclaration{{Name: "Root", IsRoot: true}},
	}
	if _, err := generate(emptyPackage, Options{}); !errors.Is(err, ErrInvalidPackage) {
		return false
	}

	switch graphPick % 3 {
	case 0:
		treeSchema, ok := parseProbeCodegenSchema(probeCodegenSchemas[1])
		if !ok {
			return false
		}
		files, err := generate(treeSchema, Options{})
		if err != nil || len(files) != 1 {
			return false
		}
		code := string(files[0].Content)
		return strings.Contains(code, "pwkVerifyTree_Node") &&
			strings.Contains(code, "wire.VerifyTree(") &&
			strings.Contains(code, "wire.CheckOwnedSlice(") &&
			!functionCallsItself(code, "pwkVerifyTree_Node")
	case 1:
		dagSchema, ok := parseProbeCodegenSchema(probeCodegenSchemas[2])
		if !ok {
			return false
		}
		files, err := generate(dagSchema, Options{})
		if err != nil || len(files) != 1 {
			return false
		}
		code := string(files[0].Content)
		return strings.Contains(code, "pwkVerifyDAG_Expr") &&
			strings.Contains(code, "wire.VerifyDAG(") &&
			!functionCallsItself(code, "pwkVerifyDAG_Expr")
	default:
		flatSchema, ok := parseProbeCodegenSchema(probeCodegenSchemas[0])
		if !ok {
			return false
		}
		minimumName, maximumName, minimumValue, contiguous := contiguousEnumBounds(&flatSchema.Enums[0], flatSchema.Enums[0].Name)
		if !contiguous || minimumName != "KindUnknown" || maximumName != "KindBeta" || minimumValue != 0 {
			return false
		}
		minimumTag, maximumTag, contiguousTags := contiguousUnionTagBounds(&flatSchema.Unions[0], flatSchema.Unions[0].Name)
		if !contiguousTags || minimumTag != "ValueTagEmpty" || maximumTag != "ValueTagText" {
			return false
		}
		if !unionHasStringVariant(&flatSchema.Unions[0]) {
			return false
		}
		root, hasRoot := flatSchema.RootRecord()
		if !hasRoot {
			return false
		}
		generator := newEmitter(flatSchema, root, flatSchema.Package, defaultSingleScope())
		return generator.structNeedsCheck(&flatSchema.Structs[0])
	}
}

func functionCallsItself(code, name string) bool {
	_, body, found := strings.Cut(code, "func "+name+"(")
	if !found {
		return true
	}
	body, _, _ = strings.Cut(body, "\nfunc ")
	return strings.Contains(body, name+"(")
}

//rocq:ensures result claim=P-WIRE-LENGTHS
func rhProbeGeneratedLengthLimits(pick uint8) bool {
	parsed, ok := parseProbeCodegenSchema(probeCodegenSchemas[int(pick)%len(probeCodegenSchemas)])
	if !ok {
		return false
	}
	files, err := generate(parsed, Options{EmitTests: true})
	if err != nil || len(files) != 2 {
		return false
	}
	code := string(files[0].Content)
	tests := string(files[1].Content)
	if strings.Contains(code, "wire.VerifyStringSlabLimits(") || strings.Contains(code, "wire.VerifyBlobSlabLimits(") {
		return false
	}
	if strings.Contains(code, "e.stringTable.Intern") != strings.Contains(code, "wire.VerifyStringSlab(") {
		return false
	}
	return (strings.Contains(code, "wire.CheckOwnedSlice(") || strings.Contains(code, "wire.CheckOwnedSliceRange(")) &&
		strings.Contains(code, "maxSliceLength := limits.MaxSliceLength") &&
		strings.Contains(tests, "wire.WithMaxSliceLength(1)") &&
		strings.Contains(tests, "wire.WithMaxStringBytes(1)") &&
		strings.Contains(tests, "wire.ErrLimitExceeded")
}

//rocq:ensures result claim=P-CODEGEN-UTF8POLICY
func rhProbeGeneratedUTF8Policy(pick uint8) bool {
	parsed, ok := parseProbeCodegenSchema(probeCodegenSchemas[int(pick)%len(probeCodegenSchemas)])
	if !ok {
		return false
	}
	files, err := generate(parsed, Options{EmitTests: true})
	if err != nil || len(files) != 2 {
		return false
	}
	code := string(files[0].Content)
	tests := string(files[1].Content)
	if !strings.Contains(code, "wire.VerifyStringSlab(") {
		return !strings.Contains(code, "stringTable") && !strings.Contains(tests, "InvalidUTF8Replace(f *testing.F)")
	}
	if !strings.Contains(code, "e.stringTable.SetPolicy(options.InvalidUTF8)") {
		return false
	}
	wantKeyIntern := false
	for index := range parsed.Records {
		record := &parsed.Records[index]
		if record.SortedByFieldIndex >= 0 && record.SortedByFieldIndex < len(record.Fields) &&
			record.Fields[record.SortedByFieldIndex].Type.Kind == schema.TypeString {
			wantKeyIntern = true
			key := "item." + goName(record.SortedBy)
			if record.Synthetic {
				key = "item.key"
			}
			if strings.Contains(code, "e.stringTable.Intern("+key+")") {
				return false
			}
		}
	}
	if wantKeyIntern != strings.Contains(code, "e.stringTable.InternKey(") {
		return false
	}
	if strings.Contains(tests, "InvalidUTF8Replace(f *testing.F)") {
		return strings.Contains(tests, "wire.WithInvalidUTF8(wire.UTF8Replace)") &&
			strings.Contains(tests, "strings.ToValidUTF8(value, string(utf8.RuneError))")
	}
	return true
}

//rocq:ensures result claim=P-WIRE-IDENTITY
func rhProbeGeneratedSchemaIdentity(pick uint8) bool {
	parsed, ok := parseProbeCodegenSchema(probeCodegenSchemas[int(pick)%len(probeCodegenSchemas)])
	if !ok {
		return false
	}
	files, err := generate(parsed, Options{EmitTests: true})
	if err != nil || len(files) != 2 {
		return false
	}
	code := string(files[0].Content)
	tests := string(files[1].Content)
	return strings.Contains(code, "limits.Mode != wire.VerifyCompatible || limits.RequireFingerprint") &&
		strings.Contains(code, "Identity(salt []byte) ") &&
		strings.Contains(code, "WithIdentity(buffer []byte, limits *wire.VerifyLimits, identity ") &&
		strings.Contains(code, ") EncodeWithIdentity(destination []byte, ") &&
		strings.Contains(tests, "wire.WithRequireFingerprint()") &&
		strings.Contains(tests, "wire.ErrSchemaMismatch")
}

func methodBody(code, marker string) string {
	_, body, found := strings.Cut(code, marker)
	if !found {
		return ""
	}
	body, _, _ = strings.Cut(body, "\nfunc ")
	return body
}

//rocq:ensures result claim=P-CODEGEN-DECODE,P-PERF-ARENA
func rhProbeGeneratedArenaDecode(pick uint8) bool {
	parsed, ok := parseProbeCodegenSchema(probeCodegenSchemas[int(pick)%len(probeCodegenSchemas)])
	if !ok {
		return false
	}
	files, err := generate(parsed, Options{EmitTests: true})
	if err != nil || len(files) != 2 {
		return false
	}
	code := string(files[0].Content)
	tests := string(files[1].Content)
	decodeInto := methodBody(code, ") DecodeInto(destination *")
	if decodeInto == "" || strings.Contains(decodeInto, "DecodeInto(") || strings.Contains(decodeInto, "make(") || strings.Contains(decodeInto, ".Decode()") {
		return false
	}
	if strings.Contains(code, "decodeContext.stringArena") {
		if !strings.Contains(code, "Decoder) SetStrings(mode wire.StringMode) {") {
			return false
		}
		setStrings := methodBody(code, "Decoder) SetStrings(mode wire.StringMode) {")
		if !strings.Contains(decodeInto, "if decoder.strings == wire.PinStrings && !wire.SafeBuild {") ||
			!strings.Contains(decodeInto, "decodeContext.stringArena != string(") ||
			!strings.Contains(setStrings, "d.strings != mode") ||
			!strings.Contains(setStrings, `d.context.stringArena = ""`) {
			return false
		}
	} else if strings.Contains(code, "Decoder) SetStrings(mode wire.StringMode) {") {
		return false
	}
	if strings.Contains(code, "decodeContext.blobArena") &&
		(!strings.Contains(decodeInto, "if decoder.strings == wire.PinStrings {") ||
			!strings.Contains(decodeInto, "decoder.blobs.Copy(")) {
		return false
	}
	return strings.Contains(code, "Decoder) Reset() {") &&
		strings.Contains(code, "wire.DecodeArena[") &&
		(strings.Contains(decodeInto, ".Exact(int(") || strings.Contains(decodeInto, ".Overwrite(int(")) &&
		strings.Contains(code, "[start:end:end]") &&
		!strings.Contains(code, "doneStack_") &&
		strings.Contains(tests, "DecodeIntoReuse(f *testing.F)") &&
		strings.Contains(tests, "DecodeIntoSteadyState(t *testing.T)")
}

//rocq:ensures result claim=P-CODEGEN-PERF,P-PERF-ARENA
func rhProbeGeneratedBuilder(pick uint8) bool {
	parsed, ok := parseProbeCodegenSchema(probeCodegenSchemas[int(pick)%len(probeCodegenSchemas)])
	if !ok {
		return false
	}
	files, err := generate(parsed, Options{EmitTests: true})
	if err != nil || len(files) != 2 {
		return false
	}
	code := string(files[0].Content)
	tests := string(files[1].Content)
	root, found := parsed.RootRecord()
	if !found {
		return false
	}
	builder := root.Name + "Builder"
	reset := methodBody(code, "func (b *"+builder+") Reset() {")
	if !strings.Contains(reset, "b.encoder.Reset()") || strings.Count(reset, ".Reset()") != strings.Count(code, "wire.BuildArena[")+1 {
		return false
	}
	for _, method := range []string{") Encode(destination []byte, ", ") EncodeWithOptions(destination []byte, ", ") EncodeWithIdentity(destination []byte, "} {
		body := methodBody(code, "func (b *"+builder+method)
		if !strings.Contains(body, "b.encoder.") || !strings.Contains(body, "b.Reset()") || strings.Contains(body, "make(") {
			return false
		}
	}
	declaration, _, _ := strings.Cut(methodBody(code, "type "+builder+" struct {"), "\n}")
	_, lastLine, found := strings.CutLast(declaration, "\n")
	if !found {
		lastLine = declaration
	}
	return strings.Contains(code, "func (b *"+builder+") New"+goName(root.Name)+"() *") &&
		slices.Equal(strings.Fields(lastLine), []string{"encoder", root.Name + "Encoder"}) &&
		strings.Contains(tests, "BuilderReuse(f *testing.F)") &&
		strings.Contains(tests, "BuilderSteadyState(t *testing.T)")
}

//rocq:ensures result claim=P-CODEGEN-SURFACE
func rhProbeGeneratedSurface(pick uint8, omit uint8) bool {
	parsed, ok := parseProbeCodegenSchema(probeCodegenSchemas[int(pick)%len(probeCodegenSchemas)])
	if !ok {
		return false
	}
	options := Options{
		OmitAccessors:    AccessorSet(omit) & AccessorsAll,
		OmitPartialViews: omit&0x10 != 0,
		OmitEncoder:      omit&0x20 != 0,
		OmitViews:        omit&0x40 != 0,
		OmitDecode:       omit&0x80 != 0,
	}
	defaults, err := generate(parsed, Options{})
	if err != nil {
		return false
	}
	zero, err := generate(parsed, Options{OmitAccessors: 0})
	if err != nil || len(zero) != len(defaults) || !bytes.Equal(zero[0].Content, defaults[0].Content) {
		return false
	}
	files, err := generate(parsed, options)
	if err != nil || len(files) != 1 {
		return false
	}
	code := string(files[0].Content)
	if options.OmitEncoder == strings.Contains(code, "Encoder struct {") {
		return false
	}
	if options.OmitViews == strings.Contains(code, "View struct {") {
		return false
	}
	if (options.OmitViews || options.OmitDecode) == strings.Contains(code, ") DecodeInto(") {
		return false
	}
	if (options.OmitViews || options.OmitPartialViews) == strings.Contains(code, "SectionView struct {") {
		return false
	}
	if _, err := generate(parsed, Options{EmitTests: true, OmitEncoder: options.OmitEncoder, OmitViews: options.OmitViews, OmitDecode: options.OmitDecode}); (err != nil) != (options.OmitEncoder || options.OmitViews || options.OmitDecode) {
		return false
	}
	_, err = generate(parsed, Options{EmitJSONInspect: true, OmitViews: options.OmitViews})
	return (err != nil) == options.OmitViews && strings.Contains(code, "func Verify")
}

//rocq:ensures result claim=P-CODEGEN-MULTIROOT
func rhProbeGeneratedMultiRoot(pick uint8) bool {
	source := probeCodegenSchemas[int(pick)%len(probeCodegenSchemas)]
	single, ok := parseProbeCodegenSchema(source)
	if !ok {
		return false
	}
	primary, found := single.RootRecord()
	if !found {
		return false
	}
	multi, ok := parseProbeCodegenSchema(source + "\n@root\ntype ProbeSecondRoot record {\n\tValue uint32\n\tLabel string\n}\n")
	if primary.InCyclicSCC {
		return !ok
	}
	if !ok || len(multi.RootRecords()) != 2 || multi.RootSectionID != single.RootSectionID {
		return false
	}
	singleFiles, err := generate(single, Options{EmitJSONInspect: true})
	if err != nil {
		return false
	}
	files, err := generate(multi, Options{EmitJSONInspect: true})
	if err != nil || len(files) != len(singleFiles) {
		return false
	}
	singleCode := string(singleFiles[0].Content)
	code := string(files[0].Content)
	if strings.Contains(singleCode, "pwkDocument") || strings.Contains(singleCode, "pwkEncoder struct") {
		return false
	}
	for _, once := range []string{"type pwkDocument struct {", "type pwkEncoder struct {", "type pwkDecodeContext struct {"} {
		if strings.Count(code, once) != 1 {
			return false
		}
	}
	for _, root := range []string{primary.Name, "ProbeSecondRoot"} {
		for _, perRoot := range []string{
			"type " + root + "View struct {", "type " + root + "Encoder struct {", "type " + root + "Builder struct {",
			"func Open" + root + "(", "func Verify" + root + "(", "func Encode" + root + "(", "func pwkVerifyRootSections_" + root + "(",
		} {
			if !strings.Contains(code, perRoot) {
				return false
			}
		}
		if !strings.Contains(string(files[1].Content), "func Inspect"+root+"JSON(") {
			return false
		}
	}
	return strings.Contains(code, "Root(buffer []byte) (uint16, error) {") &&
		strings.Contains(code, "ExpectedSchemaFingerprint") &&
		strings.Contains(code, "wire.ErrNonCanonical")
}

//rocq:ensures result claim=P-CODEGEN-CANONICAL-ENCODE
func rhProbeGeneratedCanonicalEncode(pick uint8) bool {
	parsed, ok := parseProbeCodegenSchema(probeCodegenSchemas[int(pick)%len(probeCodegenSchemas)])
	if !ok {
		return false
	}
	files, err := generate(parsed, Options{EmitTests: true})
	if err != nil || len(files) != 2 {
		return false
	}
	code := string(files[0].Content)
	tests := string(files[1].Content)
	root, found := parsed.RootRecord()
	if !found {
		return false
	}
	if strings.Count(code, "for mapKey, mapValue := range ") != strings.Count(code, "slices.SortFunc(e.queue__Map_") {
		return false
	}
	if strings.Contains(code, "math/rand") || strings.Contains(code, "time.") {
		return false
	}
	target := methodBody(tests, "CanonicalEncode(f *testing.F) {")
	for _, field := range rootMapFields(root) {
		if !strings.Contains(target, "permuted."+goName(field.Name)+" = pwkTestReinsert(fresh."+goName(field.Name)+")") {
			return false
		}
	}
	return strings.Contains(target, "builder.Encode(nil, root)") &&
		strings.Contains(target, "encoder.Encode(nil, &fresh)") &&
		strings.Contains(target, "!bytes.Equal(want, again) || !bytes.Equal(want, reused) || !bytes.Equal(want, built)")
}

//rocq:ensures result claim=P-CODEGEN-VIEWSHARE
func rhProbeGeneratedViewSharing(pick uint8) bool {
	parsed, ok := parseProbeCodegenSchema(probeCodegenSchemas[int(pick)%len(probeCodegenSchemas)])
	if !ok {
		return false
	}
	files, err := generate(parsed, Options{EmitTests: true})
	if err != nil || len(files) != 2 {
		return false
	}
	code := string(files[0].Content)
	tests := string(files[1].Content)
	for index := range parsed.Records {
		record := &parsed.Records[index]
		if record.Synthetic || record.SortedByFieldIndex < 0 || record.SortedByFieldIndex >= len(record.Fields) {
			continue
		}
		stringKey := record.Fields[record.SortedByFieldIndex].Type.Kind == schema.TypeString
		if stringKey != strings.Contains(code, "ByBytes(key []byte) ("+record.Name+"View, bool) {") {
			return false
		}
	}
	for _, marker := range []string{"ByBytes(key []byte) (", "ByBytes(prefix []byte) int {"} {
		start := 0
		for {
			index := strings.Index(code[start:], marker)
			if index < 0 {
				break
			}
			body := methodBody(code[start+index:], marker)
			usesByteSearch := strings.Contains(body, "bytes.Compare(") ||
				strings.Contains(body, "wire.FindStringKeyBytes(") ||
				strings.Contains(body, "wire.LowerBoundStringKeyBytes(")
			if !usesByteSearch || strings.Contains(body, "string(") || strings.Contains(body, "make(") {
				return false
			}
			start += index + len(marker)
		}
	}
	shared := methodBody(tests, "SharedView(t *testing.T) {")
	return strings.Contains(shared, "var group sync.WaitGroup") &&
		strings.Contains(shared, "group.Go(func() {") &&
		strings.Contains(shared, ".Decode()")
}

func TestRocqProbesCodegen(t *testing.T) {
	for pick := range uint8(len(probeCodegenSchemas)) {
		require.True(t, rhProbeGenerateDeterministic(pick, false), "pick=%d emitTests=false", pick)
		require.True(t, rhProbeGenerateDeterministic(pick, true), "pick=%d emitTests=true", pick)
	}
	for graphPick := range uint8(3) {
		require.True(t, rhProbeGeneratedVerifierBounds(graphPick), "graphPick=%d", graphPick)
	}
	for pick := range uint8(len(probeCodegenSchemas)) {
		require.True(t, rhProbeGeneratedSchemaIdentity(pick), "pick=%d", pick)
		require.True(t, rhProbeGeneratedLengthLimits(pick), "pick=%d", pick)
		require.True(t, rhProbeGeneratedUTF8Policy(pick), "pick=%d", pick)
		require.True(t, rhProbeGeneratedArenaDecode(pick), "pick=%d", pick)
		require.True(t, rhProbeGeneratedBuilder(pick), "pick=%d", pick)
		require.True(t, rhProbeGeneratedMultiRoot(pick), "pick=%d", pick)
		require.True(t, rhProbeGeneratedCanonicalEncode(pick), "pick=%d", pick)
		require.True(t, rhProbeGeneratedViewSharing(pick), "pick=%d", pick)
		for _, omit := range []uint8{0, 0x0F, 0x10, 0x20, 0x40, 0x80, 0x9F, 0xFF} {
			require.True(t, rhProbeGeneratedSurface(pick, omit), "pick=%d omit=%#x", pick, omit)
		}
	}
}
