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

package parser_test

import (
	"context"
	"errors"
	"math"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

func TestParseAllGrammarProductions(t *testing.T) {
	t.Parallel()

	source := `// File header comment

package grammar_pwk

schema full_grammar

// Open signed enum with hex and negative values
@open
type Status enum int16 {
	Neg  = -1
	Zero = 0
	Hex  = 0x10
}

// Closed unsigned enum accepting byte alias
type Kind enum byte {
	A = 0
	B = 1
}

// Inline struct with fixed array and raw IEEE-754
type Sample struct {
	Vals   [4]byte
	F32Raw float32 @raw_ieee754
	F64Raw float64 @raw_ieee754
	Kind   Kind
}

// Tagged union with unit, scalar, enum, string, bytes, and record arms
type Payload union {
	Empty         = 1
	Flag   bool   = 2
	Small  uint32 = 3
	Mode   Kind   = 4
	Text   string = 5
	Blob   []byte = 6
	Node   Leaf   = 7
}

@id(20)
type Leaf record {
	Key   string
	Score float64
}

@sorted_by(Name)
@id(21)
type Entry record {
	Name  string
	Value uint32
}

@shared
@id(22)
type SharedNode record {
	Label string
}

@tree
@id(23)
type TreeNode record {
	Children []TreeNode
}

@dag
@id(24)
type DagNode record {
	Edges []DagNode
}

@root @id(25)
type Root record {
	Root         ?Leaf
	Legacy       int32   @deprecated
	Deprecated   bool
	Sample       ?Sample
	OptArr       ?[4]uint8
	OptStr       ?string @nullable
	RawFloats    []float64 @raw_ieee754
	Payload      ?Payload
	ByName       map[string]uint32
	Entries      []Entry
	Shared       ?SharedNode
	Tree         ?TreeNode
	Dag          ?DagNode
	RawBlob      ?[]byte
	RequiredBlob []byte
	ScalarByte   byte
	ByteSliceVec []uint8
	BlobList     [][]byte
	DefI8        int8    = -12
	DefMinI64    int64   = -9223372036854775808
	DefMaxU64    uint64  = 18446744073709551615
	DefHex       uint32  = 0xFF
	DefF32       float32 = 1.5
	DefF64Neg0   float64 = -0.0
	DefF64Sci    float64 = 2.5e-3
	DefF64Whole  float64 = 1.0
	DefBoolT     bool    = true
	DefBoolF     bool    = false
	DefEnum      Status  = Hex
	AddedFlag    ?bool   @since(1)
	AddedStr     string  @since(1)
	MixedOrder   int32   @since(1) @deprecated = 7
}
`

	definition, err := parser.Parse("full.pwk", []byte(source))
	require.NoError(t, err)
	require.NotNil(t, definition)

	assert.Equal(t, "full_grammar", definition.Name)
	assert.Equal(t, "grammar_pwk", definition.Package)
	assert.Equal(t, "File header comment", definition.FileComment)
	assert.Len(t, definition.Enums, 2)
	assert.Len(t, definition.Structs, 1)
	assert.Len(t, definition.Unions, 1)
	assert.Len(t, definition.Records, 6)

	statusEnum, ok := definition.EnumByName("Status")
	require.True(t, ok)
	assert.True(t, statusEnum.Open)
	assert.Equal(t, schema.ScalarI16, statusEnum.Underlying)
	require.Len(t, statusEnum.Values, 3)
	assert.Equal(t, int64(-1), statusEnum.Values[0].Value)
	assert.Equal(t, int64(16), statusEnum.Values[2].Value)

	kindEnum, ok := definition.EnumByName("Kind")
	require.True(t, ok)
	assert.Equal(t, schema.ScalarU8, kindEnum.Underlying)

	sampleStruct, ok := definition.StructByName("Sample")
	require.True(t, ok)
	require.Len(t, sampleStruct.Fields, 4)
	assert.Equal(t, uint32(4), sampleStruct.Fields[0].Type.ArrayLength)
	assert.Equal(t, schema.ScalarU8, sampleStruct.Fields[0].Type.Element.Scalar)
	assert.True(t, sampleStruct.Fields[1].RawIEEE754)
	assert.True(t, sampleStruct.Fields[2].RawIEEE754)

	payloadUnion, ok := definition.UnionByName("Payload")
	require.True(t, ok)
	require.Len(t, payloadUnion.Variants, 7)
	assert.Nil(t, payloadUnion.Variants[0].Payload)
	assert.Equal(t, uint8(1), payloadUnion.Variants[0].Tag)
	require.NotNil(t, payloadUnion.Variants[5].Payload)
	assert.Equal(t, schema.TypeBytes, payloadUnion.Variants[5].Payload.Kind)
	require.NotNil(t, payloadUnion.Variants[6].Payload)
	assert.Equal(t, "Leaf", payloadUnion.Variants[6].Payload.Name)

	rootRecord, ok := definition.RootRecord()
	require.True(t, ok)
	assert.Equal(t, "Root", rootRecord.Name)
	assert.True(t, rootRecord.IsRoot)
	assert.True(t, rootRecord.HasExplicitID)
	assert.Equal(t, uint16(25), rootRecord.ExplicitID)

	fieldsByName := make(map[string]schema.FieldDeclaration, len(rootRecord.Fields))
	for _, field := range rootRecord.Fields {
		fieldsByName[field.Name] = field
	}
	assert.True(t, fieldsByName["Legacy"].Deprecated)
	assert.False(t, fieldsByName["Deprecated"].Deprecated)
	assert.True(t, fieldsByName["OptStr"].Nullable)
	assert.True(t, fieldsByName["OptStr"].Type.Optional)
	assert.True(t, fieldsByName["RawFloats"].RawIEEE754)
	assert.Equal(t, schema.TypeBytes, fieldsByName["RawBlob"].Type.Kind)
	assert.True(t, fieldsByName["RawBlob"].Type.Optional)
	assert.Equal(t, schema.TypeBytes, fieldsByName["RequiredBlob"].Type.Kind)
	assert.False(t, fieldsByName["RequiredBlob"].Type.Optional)
	assert.Equal(t, schema.TypeScalar, fieldsByName["ScalarByte"].Type.Kind)
	assert.Equal(t, schema.ScalarU8, fieldsByName["ScalarByte"].Type.Scalar)
	assert.Equal(t, schema.TypeSlice, fieldsByName["ByteSliceVec"].Type.Kind)
	assert.Equal(t, schema.ScalarU8, fieldsByName["ByteSliceVec"].Type.Element.Scalar)
	assert.Equal(t, schema.TypeSlice, fieldsByName["BlobList"].Type.Kind)
	assert.Equal(t, schema.TypeBytes, fieldsByName["BlobList"].Type.Element.Kind)
	assert.Equal(t, schema.DefaultInt, fieldsByName["DefMinI64"].Default.Kind)
	assert.Equal(t, int64(math.MinInt64), fieldsByName["DefMinI64"].Default.IntValue)
	assert.Equal(t, schema.DefaultUint, fieldsByName["DefMaxU64"].Default.Kind)
	assert.Equal(t, uint64(math.MaxUint64), fieldsByName["DefMaxU64"].Default.UintValue)
	assert.Equal(t, int64(0xFF), fieldsByName["DefHex"].Default.IntValue)
	assert.Equal(t, schema.DefaultFloat, fieldsByName["DefF64Neg0"].Default.Kind)
	assert.True(t, math.Signbit(fieldsByName["DefF64Neg0"].Default.FloatValue))
	assert.Equal(t, schema.DefaultBool, fieldsByName["DefBoolT"].Default.Kind)
	assert.True(t, fieldsByName["DefBoolT"].Default.BoolValue)
	assert.Equal(t, schema.DefaultEnum, fieldsByName["DefEnum"].Default.Kind)
	assert.Equal(t, "Hex", fieldsByName["DefEnum"].Default.EnumValue)
	assert.Equal(t, uint32(1), fieldsByName["AddedFlag"].Since)
	assert.Equal(t, uint32(1), fieldsByName["MixedOrder"].Since)
	assert.True(t, fieldsByName["MixedOrder"].Deprecated)
	assert.Equal(t, int64(7), fieldsByName["MixedOrder"].Default.IntValue)

	diagnostics := resolveSchema(t, definition)
	assert.Empty(t, diagnostics)

	formatted, err := parser.FormatContext(t.Context(), []byte(source), parser.ParseOptions{})
	require.NoError(t, err)
	assert.Contains(t, string(formatted), "type Kind enum uint8 {")
	assert.Contains(t, string(formatted), "\tVals   [4]uint8\n")
	assert.Contains(t, string(formatted), "MixedOrder   int32             = 7 @since(1) @deprecated\n")
	assert.Contains(t, string(formatted), "ScalarByte   uint8\n")
	assert.Contains(t, string(formatted), "RawBlob      ?[]byte\n")
	formattedTwice, err := parser.FormatContext(t.Context(), formatted, parser.ParseOptions{})
	require.NoError(t, err)
	assert.Equal(t, string(formatted), string(formattedTwice))
}

func TestFormatCommentPreservationAlignmentGroupsAndIdempotency(t *testing.T) {
	t.Parallel()

	messy := "// Header line 1   \r\n" +
		"// Header line 2\r\n" +
		"\r\n" +
		"// Anti-fascism notice\r\n" +
		"package   demo_pwk // pkg inline\r\n" +
		"// between header\r\n" +
		"schema demo // schema inline\r\n" +
		"\r\n\r\n" +
		"// Enum doc\r\n" +
		"@open\r\n" +
		"type E enum uint8 { // enum open\r\n" +
		"  // first\r\n" +
		"  A=0x10 // hex normalised\r\n" +
		"  LongName = 1\r\n" +
		"\r\n" +
		"  X = 2\r\n" +
		"  // trailing inside enum\r\n" +
		"} // enum close\r\n" +
		"\r\n" +
		"type S struct { // struct open\r\n" +
		"  X float64 @raw_ieee754 // raw x\r\n" +
		"  LongField uint8\r\n" +
		"  // trailing struct\r\n" +
		"}\r\n" +
		"type UnitOnly union {\r\n" +
		"  A = 1\r\n" +
		"  Long = 2\r\n" +
		"  // trailing union\r\n" +
		"}\r\n" +
		"type Mixed union {\r\n" +
		"  Ident Identifier = 1\r\n" +
		"  Binary BinaryExpr = 2\r\n" +
		"  Empty = 3\r\n" +
		"}\r\n" +
		"@id(7) @sorted_by(K) @root\r\n" +
		"type R record { // rec open\r\n" +
		"  K string @since(0) // epoch zero normalised\r\n" +
		"  F float64 = 1.0\r\n" +
		"  S string = \"hi\\n\\t\\\"\\\\\\r\"\r\n" +
		"\r\n" +
		"  VeryLongName ?string @nullable @since(1) @deprecated\r\n" +
		"  // trailing rec\r\n" +
		"}\r\n" +
		"// eof 1\r\n" +
		"\r\n" +
		"// eof 2\r\n"

	formatted, err := parser.FormatContext(t.Context(), []byte(messy), parser.ParseOptions{})
	require.NoError(t, err)

	reformatted, err := parser.FormatContext(t.Context(), formatted, parser.ParseOptions{})
	require.NoError(t, err)
	assert.Equal(t, string(formatted), string(reformatted))

	output := string(formatted)
	assert.Contains(t, output, "// Header line 1\n// Header line 2\n\n// Anti-fascism notice\n\npackage demo_pwk // pkg inline\n\n// between header\nschema demo // schema inline\n")
	assert.Contains(t, output, "@open\ntype E enum uint8 { // enum open\n")
	assert.Contains(t, output, "\t// first\n\tA        = 16 // hex normalised\n\tLongName = 1\n\n\tX = 2\n")
	assert.Contains(t, output, "} // enum close\n")
	assert.Contains(t, output, "\tX         float64 @raw_ieee754 // raw x\n\tLongField uint8\n")
	assert.Contains(t, output, "\tA    = 1\n\tLong = 2\n")
	assert.Contains(t, output, "\tIdent  Identifier = 1\n\tBinary BinaryExpr = 2\n\tEmpty             = 3\n")
	assert.Contains(t, output, "@root\n@sorted_by(K)\n@id(7)\ntype R record { // rec open\n")
	assert.Contains(t, output, "\tK string // epoch zero normalised\n\tF float64 = 1.0\n")
	assert.Contains(t, output, "\n\tVeryLongName ?string @since(1) @deprecated @nullable\n")
	assert.Contains(t, output, "// eof 1\n\n// eof 2\n")
	assert.NotContains(t, output, "\r")
}

func TestFormatHoistedMidStatementCommentsAndDuplicateRecordAttributes(t *testing.T) {
	t.Parallel()

	source := `package // c1
hoist_pwk // c2

schema // c3
hoist_demo

@tree @dag @id(5) @id(6) @sorted_by(A) @sorted_by(B)
type Conflicting record {
	A // mid field comment
	string
	B string
}

@root
type Root record {
	C ?Conflicting
}
`
	definition, err := parser.Parse("hoist.pwk", []byte(source))
	require.NoError(t, err)

	record, ok := definition.RecordByName("Conflicting")
	require.True(t, ok)
	assert.Equal(t, 2, record.GraphAttributeCount)
	assert.Contains(t, record.DuplicateAttributes, "@id")
	assert.Contains(t, record.DuplicateAttributes, "@sorted_by")

	formatted, err := parser.FormatContext(t.Context(), []byte(source), parser.ParseOptions{})
	require.NoError(t, err)
	reformatted, err := parser.FormatContext(t.Context(), formatted, parser.ParseOptions{})
	require.NoError(t, err)
	assert.Equal(t, string(formatted), string(reformatted))
	assert.Contains(t, string(formatted), "@tree\n@dag\n@id(5)\n@id(6)\n@sorted_by(A)\n@sorted_by(B)\ntype Conflicting record {\n")
}

func TestParseAndFormatSecondaryRoots(t *testing.T) {
	t.Parallel()

	source := `package roots_pwk

schema roots

@root
type Request record {
	ID uint32
}

@root @since(2)
type Reply record {
	OK bool
}

@since(1) @since(3) @root
type Repeated record {
	OK bool
}
`
	definition, err := parser.Parse("roots.pwk", []byte(source))
	require.NoError(t, err)
	roots := definition.RootRecords()
	require.Len(t, roots, 3)
	assert.Equal(t, "Request", roots[0].Name)
	assert.Equal(t, uint32(0), roots[0].Since)
	assert.Equal(t, uint32(2), roots[1].Since)
	assert.Equal(t, uint32(1), roots[2].Since)
	assert.Contains(t, roots[2].DuplicateAttributes, "@since")

	formatted, err := parser.FormatContext(t.Context(), []byte(source), parser.ParseOptions{})
	require.NoError(t, err)
	assert.Contains(t, string(formatted), "@root\n@since(2)\ntype Reply record {\n")
	reformatted, err := parser.FormatContext(t.Context(), formatted, parser.ParseOptions{})
	require.NoError(t, err)
	assert.Equal(t, string(formatted), string(reformatted))
}

func TestRecordLevelSinceZeroIsTheDefaultEpoch(t *testing.T) {
	t.Parallel()

	source := `package roots_pwk

schema roots

@root @since(0)
type Request record {
	ID    uint32 @since(0)
	Inner Loose
}

@since(0)
type Loose record {
	ID uint32
}

@root @since(0)
type Reply record {
	OK bool
}
`
	definition, err := parser.Parse("roots.pwk", []byte(source))
	require.NoError(t, err)
	require.Len(t, definition.Records, 3)
	for index := range definition.Records {
		record := &definition.Records[index]
		assert.Zero(t, record.Since, record.Name)
		assert.Empty(t, record.DuplicateAttributes, record.Name)
	}

	formatted, err := parser.FormatContext(t.Context(), []byte(source), parser.ParseOptions{})
	require.NoError(t, err)
	assert.NotContains(t, string(formatted), "@since")
	withoutSince, err := parser.FormatContext(t.Context(), []byte(strings.NewReplacer(" @since(0)", "", "@since(0)\n", "").Replace(source)), parser.ParseOptions{})
	require.NoError(t, err)
	assert.Equal(t, string(withoutSince), string(formatted))
}

func schemaFixturePaths(t testing.TB) []string {
	t.Helper()
	directory := filepath.Join("testdata", "schemas")
	paths, err := filepath.Glob(filepath.Join(directory, "*.pwk"))
	require.NoError(t, err)
	for _, name := range []string{
		"artefact_meta.pwk",
		"bytecode.pwk",
		"collection.pwk",
		"i18n.pwk",
		"manifest.pwk",
		"workflow_replay.pwk",
		"search_index.pwk",
		"telemetry.pwk",
		"template_ast.pwk",
		"type_data.pwk",
	} {
		require.Contains(t, paths, filepath.Join(directory, name))
	}
	return paths
}

func TestSchemaFixtures(t *testing.T) {
	t.Parallel()

	for _, path := range schemaFixturePaths(t) {
		t.Run(filepath.Base(path), func(t *testing.T) {
			t.Parallel()

			source, err := os.ReadFile(path)
			require.NoError(t, err)
			parsed, err := parser.Parse(path, source)
			require.NoError(t, err)
			require.NotNil(t, parsed)
			assert.NotEmpty(t, parsed.Name)
			assert.NotEmpty(t, parsed.Package)

			rootRecord, hasRoot := parsed.RootRecord()
			require.True(t, hasRoot)
			assert.NotEmpty(t, rootRecord.Name)

			formatted, err := parser.FormatContext(t.Context(), source, parser.ParseOptions{})
			require.NoError(t, err)
			assert.Equal(t, string(source), string(formatted))
			reformatted, err := parser.FormatContext(t.Context(), formatted, parser.ParseOptions{})
			require.NoError(t, err)
			assert.Equal(t, string(formatted), string(reformatted))

			require.Empty(t, resolveSchema(t, parsed))
			assert.NotZero(t, parsed.CompatibilityID)
			assert.NotZero(t, parsed.Fingerprint)
		})
	}
}

func resolveSchemaFixture(t *testing.T, filename string) *schema.Schema {
	t.Helper()
	source, err := os.ReadFile(filepath.Join("testdata", "schemas", filename))
	require.NoError(t, err)
	parsed, err := parser.Parse(filename, source)
	require.NoError(t, err)
	require.Empty(t, resolveSchema(t, parsed))
	return parsed
}

func TestBytecodeStructLayouts(t *testing.T) {
	t.Parallel()

	bytecodeSchema := resolveSchemaFixture(t, "bytecode.pwk")
	expectedStructs := map[string]struct{ size, alignment uint32 }{
		"Instruction":       {size: 4, alignment: 1},
		"ComplexValue":      {size: 16, alignment: 8},
		"UpvalueDescriptor": {size: 5, alignment: 1},
		"StructFieldLayout": {size: 16, alignment: 4},
		"SlotAllocation":    {size: 14, alignment: 2},
		"SourcePosition":    {size: 12, alignment: 4},
	}
	for name, want := range expectedStructs {
		state, ok := bytecodeSchema.StructByName(name)
		require.True(t, ok, "missing struct %s", name)
		assert.Equal(t, want.size, state.Size, "struct %s size", name)
		assert.Equal(t, want.alignment, state.Alignment, "struct %s align", name)
	}
}

func TestTemplateExpressionVariants(t *testing.T) {
	t.Parallel()

	templateSchema := resolveSchemaFixture(t, "template_ast.pwk")
	expressionUnion, ok := templateSchema.UnionByName("ExpressionPayload")
	require.True(t, ok)
	assert.Len(t, expressionUnion.Variants, 23)
}

func TestReplayOpenEnums(t *testing.T) {
	t.Parallel()

	replaySchema := resolveSchemaFixture(t, "workflow_replay.pwk")
	eventTypeEnum, ok := replaySchema.EnumByName("EventType")
	require.True(t, ok)
	assert.True(t, eventTypeEnum.Open)
	assert.Len(t, eventTypeEnum.Values, 11)

	statusEnum, ok := replaySchema.EnumByName("WorkflowStatus")
	require.True(t, ok)
	assert.True(t, statusEnum.Open)
	assert.Len(t, statusEnum.Values, 9)
}

func TestSearchPostingLayout(t *testing.T) {
	t.Parallel()

	searchSchema := resolveSchemaFixture(t, "search_index.pwk")
	postingStruct, ok := searchSchema.StructByName("Posting")
	require.True(t, ok)
	assert.Equal(t, uint32(8), postingStruct.Size)
	assert.Equal(t, uint32(4), postingStruct.Alignment)
}

func TestDoSLimitsAndInvalidUTF8(t *testing.T) {
	t.Parallel()

	t.Run("invalid UTF-8", func(t *testing.T) {
		t.Parallel()
		_, err := parser.Parse("bad_utf8.pwk", []byte{0xFF, 0xFE, 0xFD})
		require.Error(t, err)
		assert.ErrorIs(t, err, parser.ErrInvalidUTF8)
		assert.NotErrorIs(t, err, parser.ErrLimitExceeded)
		var parseErr *parser.ParseError
		require.ErrorAs(t, err, &parseErr)
		assert.Contains(t, parseErr.Error(), "bad_utf8.pwk:1:1")
	})

	t.Run("max schema bytes", func(t *testing.T) {
		t.Parallel()
		source := []byte("package b\n\nschema a\n\n@root\ntype R record {\n\tX uint8\n}\n")
		_, err := parser.ParseContext(t.Context(), "big.pwk", source, parser.ParseOptions{MaxSchemaBytes: 16})
		require.Error(t, err)
		assert.ErrorIs(t, err, parser.ErrLimitExceeded)
	})

	t.Run("max tokens", func(t *testing.T) {
		t.Parallel()
		source := []byte("package b\n\nschema a\n\n@root\ntype R record {\n\tX uint8\n\tY uint8\n}\n")
		_, err := parser.ParseContext(t.Context(), "toks.pwk", source, parser.ParseOptions{MaxTokens: 5})
		require.Error(t, err)
		assert.ErrorIs(t, err, parser.ErrLimitExceeded)
	})

	t.Run("max tokens comment flood", func(t *testing.T) {
		t.Parallel()
		var builder strings.Builder
		for range 30 {
			builder.WriteString("// comment\n")
		}
		builder.WriteString("package b\n\nschema a\n")
		_, err := parser.ParseContext(t.Context(), "comments.pwk", []byte(builder.String()), parser.ParseOptions{MaxTokens: 10})
		require.Error(t, err)
		assert.ErrorIs(t, err, parser.ErrLimitExceeded)
	})

	t.Run("max type depth arrays", func(t *testing.T) {
		t.Parallel()
		nested := strings.Repeat("[2]", 40) + "uint8"
		source := "package b\n\nschema a\n\n@root\ntype R record {\n\tX " + nested + "\n}\n"
		_, err := parser.ParseContext(t.Context(), "depth_arr.pwk", []byte(source), parser.ParseOptions{MaxTypeDepth: 8})
		require.Error(t, err)
		assert.ErrorIs(t, err, parser.ErrLimitExceeded)
	})

	t.Run("max type depth maps", func(t *testing.T) {
		t.Parallel()
		nested := strings.Repeat("map[string]", 20) + "uint8"
		source := "package b\n\nschema a\n\n@root\ntype R record {\n\tX " + nested + "\n}\n"
		_, err := parser.ParseContext(t.Context(), "depth_map.pwk", []byte(source), parser.ParseOptions{MaxTypeDepth: 8})
		require.Error(t, err)
		assert.ErrorIs(t, err, parser.ErrLimitExceeded)
	})

	t.Run("maximum declarations", func(t *testing.T) {
		t.Parallel()
		source := "package b\n\nschema a\n\ntype A record {\n\tX uint8\n}\ntype B record {\n\tX uint8\n}\n@root\ntype C record {\n\tX uint8\n}\n"
		_, err := parser.ParseContext(t.Context(), "declarations.pwk", []byte(source), parser.ParseOptions{MaxDeclarations: 2})
		require.Error(t, err)
		assert.ErrorIs(t, err, parser.ErrLimitExceeded)
	})

	t.Run("maximum roots", func(t *testing.T) {
		t.Parallel()
		source := "package b\n\nschema a\n\n@root\ntype A record {\n\tX uint8\n}\n@root @since(1)\ntype B record {\n\tX uint8\n}\n@root @since(2)\ntype C record {\n\tX uint8\n}\n"
		definition, err := parser.ParseContext(t.Context(), "roots.pwk", []byte(source), parser.ParseOptions{MaxRoots: 3})
		require.NoError(t, err)
		require.Len(t, definition.RootRecordIndices, 3)

		_, err = parser.ParseContext(t.Context(), "roots.pwk", []byte(source), parser.ParseOptions{MaxRoots: 2})
		require.Error(t, err)
		assert.ErrorIs(t, err, parser.ErrLimitExceeded)
		var parseError *parser.ParseError
		require.ErrorAs(t, err, &parseError)
		require.Len(t, parseError.Diagnostics, 1)
		assert.Equal(t, schema.CodeLimit, parseError.Diagnostics[0].Code)
		assert.Equal(t, 13, parseError.Diagnostics[0].Position.Line)
		assert.Contains(t, parseError.Diagnostics[0].Message, "root record count exceeds limit 2")

		_, err = parser.FormatContext(t.Context(), []byte(source), parser.ParseOptions{MaxRoots: 1})
		assert.ErrorIs(t, err, parser.ErrLimitExceeded)
	})

	t.Run("max fields", func(t *testing.T) {
		t.Parallel()
		source := "package b\n\nschema a\n\n@root\ntype R record {\n\tA uint8\n\tB uint8\n\tC uint8\n\tD uint8\n}\n"
		_, err := parser.ParseContext(t.Context(), "fields.pwk", []byte(source), parser.ParseOptions{MaxFields: 3})
		require.Error(t, err)
		assert.ErrorIs(t, err, parser.ErrLimitExceeded)
	})
}

func TestSyntaxErrorsAndRecovery(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name              string
		source            string
		expectedSubstring string
	}{
		{
			name:              "missing header",
			source:            "@root\ntype R record {\n\tX uint8\n}\n",
			expectedSubstring: `expected "package"`,
		},
		{
			name:              "semicolon on header forbidden",
			source:            "package b;\nschema a\n",
			expectedSubstring: "expected newline, got ';'",
		},
		{
			name:              "header directives on same line forbidden",
			source:            "package b schema a\n",
			expectedSubstring: `expected newline, got "schema"`,
		},
		{
			name:              "unknown top-level keyword",
			source:            "package b\nschema a\ntable Foo {\n\tX uint8\n}\n",
			expectedSubstring: `expected declaration, got "table"`,
		},
		{
			name:              "unknown type kind",
			source:            "package b\nschema a\ntype Foo table {\n\tX uint8\n}\n",
			expectedSubstring: `expected enum, struct, union, or record, got "table"`,
		},
		{
			name:              "invalid enum underlying type",
			source:            "package b\nschema a\ntype E enum float64 {\n\tA = 0\n}\n",
			expectedSubstring: "expected integer underlying type",
		},
		{
			name:              "duplicate enum @open",
			source:            "package b\nschema a\n@open\n@open\ntype E enum uint8 {\n\tA = 0\n}\n",
			expectedSubstring: "duplicate @open",
		},
		{
			name:              "unknown enum attr",
			source:            "package b\nschema a\n@bogus\ntype E enum uint8 {\n\tA = 0\n}\n",
			expectedSubstring: "unknown or invalid enum attribute",
		},
		{
			name:              "leading attr on struct forbidden",
			source:            "package b\nschema a\n@open\ntype S struct {\n\tX float64\n}\n",
			expectedSubstring: "unknown or invalid struct attribute",
		},
		{
			name:              "leading attr on union forbidden",
			source:            "package b\nschema a\n@root\ntype U union {\n\tA = 1\n}\n",
			expectedSubstring: "unknown or invalid union attribute",
		},
		{
			name:              "invalid struct field attr",
			source:            "package b\nschema a\ntype S struct {\n\tX float64 @nullable\n}\n",
			expectedSubstring: "unknown or invalid struct field attribute",
		},
		{
			name:              "duplicate struct @raw_ieee754",
			source:            "package b\nschema a\ntype S struct {\n\tX float64 @raw_ieee754 @raw_ieee754\n}\n",
			expectedSubstring: "duplicate @raw_ieee754",
		},
		{
			name:              "optional union payload",
			source:            "package b\nschema a\ntype U union {\n\tA ?uint32 = 1\n}\n",
			expectedSubstring: "optional modifier '?' is not permitted on union variant payload",
		},
		{
			name:              "optional bytes union payload",
			source:            "package b\nschema a\ntype U union {\n\tA ?[]byte = 1\n}\n",
			expectedSubstring: "optional modifier '?' is not permitted on union variant payload",
		},
		{
			name:              "union tag out of range",
			source:            "package b\nschema a\ntype U union {\n\tA = 300\n}\n",
			expectedSubstring: "must be in range 0..255",
		},
		{
			name:              "duplicate @root attr",
			source:            "package b\nschema a\n@root\n@root\ntype R record {\n\tX uint8\n}\n",
			expectedSubstring: "duplicate @root",
		},
		{
			name:              "unknown record attr",
			source:            "package b\nschema a\n@root\n@unknown\ntype R record {\n\tX uint8\n}\n",
			expectedSubstring: "unknown or invalid record attribute",
		},
		{
			name:              "record @id overflow",
			source:            "package b\nschema a\n@root\n@id(70000)\ntype R record {\n\tX uint8\n}\n",
			expectedSubstring: "overflows uint16",
		},
		{
			name:              "negative @since",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX uint8 @since(-1)\n}\n",
			expectedSubstring: "must be a non-negative 32-bit integer",
		},
		{
			name:              "duplicate @since",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX uint8 @since(1) @since(2)\n}\n",
			expectedSubstring: "duplicate @since",
		},
		{
			name:              "duplicate @deprecated",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX uint8 @deprecated @deprecated\n}\n",
			expectedSubstring: "duplicate @deprecated",
		},
		{
			name:              "duplicate default value",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX uint8 = 1 = 2\n}\n",
			expectedSubstring: "duplicate default value",
		},
		{
			name:              "duplicate and unknown field attributes",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX ?string @nullable @nullable @raw_ieee754 @raw_ieee754 @foo\n}\n",
			expectedSubstring: "duplicate @nullable",
		},
		{
			name:              "optional non-byte slice forbidden",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX ?[]uint8\n}\n",
			expectedSubstring: "optional modifier '?' is not permitted on slice types",
		},
		{
			name:              "optional map forbidden",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX ?map[string]uint8\n}\n",
			expectedSubstring: "optional modifier '?' is not permitted on map types",
		},
		{
			name:              "double optional forbidden",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX ??uint8\n}\n",
			expectedSubstring: "duplicate optional modifier '?'",
		},
		{
			name:              "negative array length",
			source:            "package b\nschema a\ntype S struct {\n\tX [-4]uint8\n}\n",
			expectedSubstring: "fixed array length",
		},
		{
			name:              "bad hex literal",
			source:            "package b\nschema a\ntype E enum uint8 {\n\tA = 0x\n}\n",
			expectedSubstring: "invalid hexadecimal literal",
		},
		{
			name:              "bad hex suffix",
			source:            "package b\nschema a\ntype E enum uint8 {\n\tA = 0x10g\n}\n",
			expectedSubstring: "invalid numeric literal",
		},
		{
			name:              "bad float fraction",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX float64 = 1.foo\n}\n",
			expectedSubstring: "invalid floating-point literal",
		},
		{
			name:              "bad float exponent",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX float64 = 1e+\n}\n",
			expectedSubstring: "invalid floating-point exponent",
		},
		{
			name:              "float overflow",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX float64 = 1e999\n}\n",
			expectedSubstring: "is outside the float64 range",
		},
		{
			name:              "integer overflow default",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX uint64 = 99999999999999999999999999\n}\n",
			expectedSubstring: "outside the 64-bit range",
		},
		{
			name:              "negative int overflow default",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX int64 = -99999999999999999999999999\n}\n",
			expectedSubstring: "outside the 64-bit range",
		},
		{
			name:              "minus before non-number",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX int64 = -foo\n}\n",
			expectedSubstring: "expected number after '-'",
		},
		{
			name:              "unterminated string",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX string = \"abc\n\"\n}\n",
			expectedSubstring: "unterminated string literal",
		},
		{
			name:              "unterminated string at eof",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX string = \"abc",
			expectedSubstring: "unterminated string literal",
		},
		{
			name:              "invalid string escape",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX string = \"\\z\"\n}\n",
			expectedSubstring: "unsupported string escape",
		},
		{
			name:              "unterminated escape at eof",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX string = \"\\",
			expectedSubstring: "unterminated escape sequence",
		},
		{
			name:              "bare at sign",
			source:            "package b\nschema a\n@\ntype R record {\n\tX uint8\n}\n",
			expectedSubstring: "expected attribute name after '@'",
		},
		{
			name:              "unexpected rune",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX uint8\n\t$\n}\n",
			expectedSubstring: "unexpected character '$'",
		},
		{
			name:              "two enum items on same line forbidden",
			source:            "package b\nschema a\ntype E enum uint8 {\n\tA = 0 B = 1\n}\n",
			expectedSubstring: "expected newline or '}'",
		},
		{
			name:              "trailing comma in enum forbidden",
			source:            "package b\nschema a\ntype E enum uint8 {\n\tA = 0,\n}\n",
			expectedSubstring: "expected newline or '}', got ','",
		},
		{
			name:              "trailing semicolon in record forbidden",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX uint8;\n}\n",
			expectedSubstring: "expected newline or '}', got ';'",
		},
		{
			name:              "missing closing brace",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX uint8\n",
			expectedSubstring: "expected '}'",
		},
		{
			name:              "numeric suffix",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX int32 = 123abc\n}\n",
			expectedSubstring: "invalid numeric literal",
		},
		{
			name:              "non-literal default",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX int32 = ;\n}\n",
			expectedSubstring: "expected default literal",
		},
		{
			name:              "default missing on same line",
			source:            "package b\nschema a\n@root\ntype R record {\n\tX int32 =\n\tY int32\n}\n",
			expectedSubstring: "expected default literal",
		},
		{
			name:              "multiple syntax errors recovered",
			source:            "package b\nschema a\ntype S struct {\n\t123\n\tA [\n}\ntype U union {\n\t123\n}\ntype E enum uint8 {\n\t123\n}\n@root\ntype R record {\n\t123\n\tOK uint8\n}\n",
			expectedSubstring: "expected",
		},
	}

	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			_, err := parser.Parse(testCase.name+".pwk", []byte(testCase.source))
			require.Error(t, err)
			assert.ErrorIs(t, err, parser.ErrSyntax)
			assert.Contains(t, err.Error(), testCase.expectedSubstring)

			_, formatErr := parser.FormatContext(t.Context(), []byte(testCase.source), parser.ParseOptions{})
			require.Error(t, formatErr)
		})
	}
}

func TestParseErrorNilAndEmptyCause(t *testing.T) {
	t.Parallel()

	var nilErr *parser.ParseError
	assert.Empty(t, nilErr.Error())
	assert.NoError(t, nilErr.Unwrap())

	causeOnly := &parser.ParseError{Cause: parser.ErrSyntax, Diagnostics: nil}
	assert.Equal(t, parser.ErrSyntax.Error(), causeOnly.Error())
	assert.True(t, errors.Is(causeOnly, parser.ErrSyntax))

	empty := &parser.ParseError{Cause: nil, Diagnostics: nil}
	assert.Equal(t, parser.ErrSyntax.Error(), empty.Error())
}

func TestIntegerLiteralsUseOneSpellingPerValue(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name   string
		source string
	}{
		{name: "default", source: "@root\ntype R record {\n\tX int32 = 010\n}\n"},
		{name: "double zero", source: "@root\ntype R record {\n\tX int32 = 00\n}\n"},
		{name: "negative default", source: "@root\ntype R record {\n\tX int32 = -010\n}\n"},
		{name: "not octal", source: "@root\ntype R record {\n\tX int32 = 09\n}\n"},
		{name: "enum value", source: "type E enum uint8 {\n\tA = 01\n}\n@root\ntype R record {\n\tX E\n}\n"},
		{name: "array length", source: "@root\ntype R record {\n\tX [010]byte\n}\n"},
		{name: "section ID", source: "@root\n@id(010)\ntype R record {\n\tX uint8\n}\n"},
		{name: "since", source: "@root\ntype R record {\n\tX uint8 @since(01)\n}\n"},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			_, err := parser.Parse("zero.pwk", []byte("package p\nschema s\n"+testCase.source))
			require.ErrorIs(t, err, parser.ErrSyntax)
			var parseError *parser.ParseError
			require.ErrorAs(t, err, &parseError)
			require.Len(t, parseError.Diagnostics, 1, "%v", parseError.Diagnostics)
			assert.Equal(t, schema.CodeInvalidNumericLiteral, parseError.Diagnostics[0].Code)
			assert.Contains(t, parseError.Diagnostics[0].Message, "leading zero")
		})
	}
}

func TestIntegerLiteralValuesAndRanges(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		literal  string
		scalar   string
		problem  string
		signed   int64
		unsigned uint64
		kind     schema.DefaultKind
	}{
		{literal: "0", scalar: "int64", kind: schema.DefaultInt, signed: 0},
		{literal: "10", scalar: "int64", kind: schema.DefaultInt, signed: 10},
		{literal: "0x010", scalar: "int64", kind: schema.DefaultInt, signed: 16},
		{literal: "0X1f", scalar: "int64", kind: schema.DefaultInt, signed: 31},
		{literal: "-0x8000000000000000", scalar: "int64", kind: schema.DefaultInt, signed: math.MinInt64},
		{literal: "-9223372036854775808", scalar: "int64", kind: schema.DefaultInt, signed: math.MinInt64},
		{literal: "-9223372036854775809", scalar: "int64", problem: "outside the 64-bit range"},
		{literal: "9223372036854775807", scalar: "int64", kind: schema.DefaultInt, signed: math.MaxInt64},
		{literal: "9223372036854775808", scalar: "uint64", kind: schema.DefaultUint, unsigned: 1 << 63},
		{literal: "18446744073709551615", scalar: "uint64", kind: schema.DefaultUint, unsigned: math.MaxUint64},
		{literal: "0xFFFFFFFFFFFFFFFF", scalar: "uint64", kind: schema.DefaultUint, unsigned: math.MaxUint64},
		{literal: "18446744073709551616", scalar: "uint64", problem: "outside the 64-bit range"},
		{literal: "0x10000000000000000", scalar: "uint64", problem: "outside the 64-bit range"},
	}
	for _, testCase := range testCases {
		t.Run(testCase.literal, func(t *testing.T) {
			t.Parallel()
			source := "package p\nschema s\n@root\ntype R record {\n\tX " + testCase.scalar + " = " + testCase.literal + "\n}\n"
			definition, err := parser.Parse("integer.pwk", []byte(source))
			if testCase.problem != "" {
				require.ErrorIs(t, err, parser.ErrSyntax)
				var parseError *parser.ParseError
				require.ErrorAs(t, err, &parseError)
				require.Len(t, parseError.Diagnostics, 1)
				assert.Equal(t, schema.CodeInvalidNumericLiteral, parseError.Diagnostics[0].Code)
				assert.Contains(t, parseError.Diagnostics[0].Message, testCase.problem)
				return
			}
			require.NoError(t, err)
			literal := definition.Records[0].Fields[0].Default
			assert.Equal(t, testCase.kind, literal.Kind)
			assert.Equal(t, testCase.signed, literal.IntValue)
			assert.Equal(t, testCase.unsigned, literal.UintValue)
		})
	}

	definition, err := parser.Parse("array.pwk", []byte("package p\nschema s\n@root\n@id(0x10)\ntype R record {\n\tX [0x4]byte @since(0x0)\n}\n"))
	require.NoError(t, err)
	assert.Equal(t, uint16(16), definition.Records[0].ExplicitID)
	assert.Equal(t, uint32(4), definition.Records[0].Fields[0].Type.ArrayLength)
	formatted, err := parser.FormatContext(t.Context(), []byte("package p\nschema s\n@root\ntype R record {\n\tX [0x4]byte\n\tY uint32 = 0x10\n}\n"), parser.ParseOptions{})
	require.NoError(t, err)
	assert.Contains(t, string(formatted), "[4]uint8")
	assert.Contains(t, string(formatted), "= 16")
}

func TestParseDiagnosticCodesNameEachProblem(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name    string
		cause   error
		code    string
		source  []byte
		options parser.ParseOptions
	}{
		{name: "syntax error", source: []byte("schema ???"), cause: parser.ErrSyntax, code: schema.CodeSyntax},
		{name: "invalid UTF-8", source: []byte{'p', 0xFF}, cause: parser.ErrInvalidUTF8, code: schema.CodeInvalidUTF8},
		{name: "source above the byte limit", source: []byte("package p\nschema s\n"), options: parser.ParseOptions{MaxSchemaBytes: 4}, cause: parser.ErrLimitExceeded, code: schema.CodeLimit},
		{name: "source above the token limit", source: []byte("package p\nschema s\n"), options: parser.ParseOptions{MaxTokens: 2}, cause: parser.ErrLimitExceeded, code: schema.CodeLimit},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			_, err := parser.ParseContext(t.Context(), "codes.pwk", testCase.source, testCase.options)
			require.ErrorIs(t, err, testCase.cause)
			var parseError *parser.ParseError
			require.ErrorAs(t, err, &parseError)
			require.NotEmpty(t, parseError.Diagnostics)
			assert.Equal(t, testCase.code, parseError.Diagnostics[0].Code, "%v", parseError.Diagnostics)
		})
	}
}

func TestDiagnosticLimitKeepsTheSyntaxCause(t *testing.T) {
	t.Parallel()
	const limit = 4
	testCases := []struct {
		name    string
		errors  int
		omitted bool
	}{
		{name: "fewer errors than the limit", errors: limit - 1},
		{name: "errors equal to the limit", errors: limit},
		{name: "one error above the limit", errors: limit + 1, omitted: true},
		{name: "many errors above the limit", errors: limit * 10, omitted: true},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			source := []byte(strings.Repeat("!\n", testCase.errors))
			_, err := parser.ParseContext(t.Context(), "broken.pwk", source, parser.ParseOptions{MaxDiagnostics: limit})
			require.ErrorIs(t, err, parser.ErrSyntax)
			require.NotErrorIs(t, err, parser.ErrLimitExceeded)
			var parseError *parser.ParseError
			require.ErrorAs(t, err, &parseError)
			require.LessOrEqual(t, len(parseError.Diagnostics), limit)
			last := parseError.Diagnostics[len(parseError.Diagnostics)-1]
			assert.Equal(t, testCase.omitted, strings.Contains(last.Message, "further diagnostics omitted"), "%v", parseError.Diagnostics)
		})
	}
}

func TestDiagnosticColumnsCountCodePoints(t *testing.T) {
	t.Parallel()
	_, err := parser.Parse("column.pwk", []byte("package p\nschema s\n// \u00e9\u00e9\n@root\ntype R record {\n\tX string = \"\u65e5\u672c\" !\n}\n"))
	var parseError *parser.ParseError
	require.ErrorAs(t, err, &parseError)
	require.NotEmpty(t, parseError.Diagnostics)
	position := parseError.Diagnostics[0].Position
	assert.Equal(t, 6, position.Line)
	assert.Equal(t, len([]rune("\tX string = \"\u65e5\u672c\" "))+1, position.Column)
}

func TestParseStopsAtEveryCancellationPoint(t *testing.T) {
	t.Parallel()
	source := []byte("package p\nschema s\n@root\ntype R record {\n" + strings.Repeat("\tX uint8 // padding comment\n", 400) + "}\n")
	cause := errors.New("parse abandoned")
	var err error
	for _, format := range []bool{false, true} {
		calls := countCancellationChecks(t, func(ctx *countingContext) error {
			if format {
				_, err := parser.FormatContext(ctx, source, parser.ParseOptions{})
				return err
			}
			_, err := parser.ParseContext(ctx, "cancel.pwk", source, parser.ParseOptions{})
			return err
		})
		require.Greater(t, calls, 2, "lexing should check for cancellation several times")
		for budget := range calls {
			ctx := &countingContext{Context: context.Background(), remaining: budget, cause: cause}
			if format {
				_, err = parser.FormatContext(ctx, source, parser.ParseOptions{})
			} else {
				_, err = parser.ParseContext(ctx, "cancel.pwk", source, parser.ParseOptions{})
			}
			require.ErrorIs(t, err, cause, "format %t, cancelled after %d checks", format, budget)
		}
	}
}

type countingContext struct {
	context.Context
	cause     error
	remaining int
	calls     int
}

func (c *countingContext) Err() error {
	c.calls++
	if c.remaining <= 0 {
		return c.cause
	}
	c.remaining--
	return nil
}

func countCancellationChecks(t *testing.T, operation func(*countingContext) error) int {
	t.Helper()
	ctx := &countingContext{Context: context.Background(), remaining: math.MaxInt, cause: nil}
	require.NoError(t, operation(ctx))
	return ctx.calls
}

func FuzzParseSchema(f *testing.F) {
	for _, path := range schemaFixturePaths(f) {
		source, err := os.ReadFile(path)
		require.NoError(f, err)
		f.Add(source)
	}
	f.Add([]byte("package b\n\nschema a\n\n@root\ntype R record {\n\tX uint8\n}\n"))
	f.Add([]byte("package b\n\nschema a\n\n@open\ntype E enum int8 {\n\tA = -1\n}\n"))
	f.Add([]byte("package b\n\nschema a\n\ntype U union {\n\tA        = 1\n\tB string = 2\n}\n"))
	f.Add([]byte("package p\nschema s\ntype R record {\nText string = \"🌷\u00a0\u2028\x00\"\n}\n"))
	f.Add([]byte{0xFF, 0xFE})
	f.Add([]byte("package b\n\nschema a\n\n@root\ntype R record {\n\tX " + strings.Repeat("[1]", 40) + "uint8\n}\n"))
	f.Add([]byte("package b\n\nschema a\n\ntype E enum int8 {\n\tA = - // keep\n\t\t1\n}\n"))
	f.Add([]byte("package b // p\n// s\nschema a // t\n\n@root // u\ntype R record { // v\n\t// w\n\tX int8 = -5 // x \"y\"\n\tY string = \"// z\" // q\n\t// r\n} // o\n// e\n"))

	options := parser.ParseOptions{
		MaxSchemaBytes:  64 << 10,
		MaxTokens:       16_384,
		MaxTypeDepth:    16,
		MaxDeclarations: 512,
		MaxFields:       2048,
	}

	f.Fuzz(func(t *testing.T, data []byte) {
		parsed, err := parser.ParseContext(t.Context(), "fuzz.pwk", data, options)
		if err != nil {
			return
		}
		require.NotNil(t, parsed, "Parse returned nil schema without error")

		formatted, err := parser.FormatContext(t.Context(), data, options)
		require.NoError(t, err, "Format failed on Parse-accepted input")
		reformatted, err := parser.FormatContext(t.Context(), formatted, options)
		require.NoError(t, err, "second Format failed")
		require.Equal(t, string(formatted), string(reformatted), "Format not idempotent")
		require.ElementsMatch(t, lineComments(data), lineComments(formatted), "Format changed the comments:\n%s\n---\n%s", data, formatted)
		_, err = parser.ParseContext(t.Context(), "fuzz_fmt.pwk", formatted, options)
		require.NoError(t, err, "Parse failed on formatted output:\n%s", formatted)
	})
}

func lineComments(source []byte) []string {
	var comments []string
	for line := range strings.Lines(string(source)) {
		inString := false
		for index := 0; index < len(line); index++ {
			switch {
			case inString && line[index] == '\\':
				index++
			case line[index] == '"':
				inString = !inString
			case !inString && strings.HasPrefix(line[index:], "//"):
				comments = append(comments, strings.TrimRight(line[index:], " \t\r\n"))
				index = len(line)
			}
		}
	}
	return comments
}

func resolveSchema(tb testing.TB, definition *schema.Schema) []schema.Diagnostic {
	tb.Helper()
	diagnostics, err := schema.ResolveContext(tb.Context(), definition)
	require.NoError(tb, err)
	return diagnostics
}

func TestByteOrderMarkAndLoneCarriageReturnAreNamed(t *testing.T) {
	t.Parallel()
	valid := "package p\nschema s\n@root\ntype R record {\n\tX uint8\n}\n"
	testCases := []struct {
		name    string
		source  string
		message string
		line    int
		column  int
		offset  int
	}{
		{name: "byte order mark", source: "\uFEFF" + valid, message: "byte order mark", line: 1, column: 1},
		{name: "classic line endings", source: strings.ReplaceAll(valid, "\n", "\r"), message: "carriage return", line: 1, column: 10, offset: 9},
		{name: "lone carriage return", source: "package p\r\nschema s\n// é\rx\n", message: "carriage return", line: 3, column: 5, offset: 25},
		{name: "trailing carriage return", source: valid + "\r", message: "carriage return", line: 7, column: 1, offset: len(valid)},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			_, err := parser.Parse("endings.pwk", []byte(testCase.source))
			var parseError *parser.ParseError
			require.ErrorAs(t, err, &parseError)
			require.ErrorIs(t, err, parser.ErrSyntax)
			require.Len(t, parseError.Diagnostics, 1)
			diagnostic := parseError.Diagnostics[0]
			assert.Equal(t, schema.CodeSyntax, diagnostic.Code)
			assert.Contains(t, diagnostic.Message, testCase.message)
			assert.Equal(t, schema.Position{File: "endings.pwk", Line: testCase.line, Column: testCase.column, Offset: testCase.offset}, diagnostic.Position)
		})
	}
	_, err := parser.Parse("crlf.pwk", []byte(strings.ReplaceAll(valid, "\n", "\r\n")))
	require.NoError(t, err, "CRLF line endings stay valid")
}

func TestDiagnosticsFollowSourceOrder(t *testing.T) {
	t.Parallel()
	source := "package p\nschema s\n@root\ntype R record {\n\tA uint8\n\tB uint8\n\tX \"bad\" $ ~\n}\n"
	_, err := parser.Parse("order.pwk", []byte(source))
	var parseError *parser.ParseError
	require.ErrorAs(t, err, &parseError)
	require.Greater(t, len(parseError.Diagnostics), 1)
	require.True(t, slices.IsSortedFunc(parseError.Diagnostics, func(left, right schema.Diagnostic) int {
		return left.Position.Offset - right.Position.Offset
	}), "%v", parseError.Diagnostics)
	assert.Equal(t, 4, parseError.Diagnostics[0].Position.Column)
}
