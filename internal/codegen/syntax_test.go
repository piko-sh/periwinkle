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
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
	"piko.sh/periwinkle/internal/compatibility"
	"piko.sh/periwinkle/internal/schema"
)

func TestSyntaxStopsOnCancellation(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(t.Context())
	tree := newSyntax(outputFor(ctx, Options{}), false)
	tree.beginFunction("First", nil, signature(nil, nil))
	cancel()
	tree.add(giveBack())
	assertStoppedSyntax(t, tree, context.Canceled)
}

func TestSyntaxStopsOnBudgetFailure(t *testing.T) {
	t.Parallel()
	first := &ast.FuncDecl{Name: identifier("First"), Type: signature(nil, nil), Body: blockOf()}
	tree := newSyntax(outputFor(t.Context(), Options{MaxFileBytes: printedByteFloor(first)}), false)
	tree.beginFunction(first.Name.Name, nil, first.Type)
	tree.cases()
	assertStoppedSyntax(t, tree, ErrOutputLimit)
}

func assertStoppedSyntax(t *testing.T, tree *syntax, expected error) {
	t.Helper()
	require.ErrorIs(t, tree.err, expected)
	require.Len(t, tree.stack, 1)
	for range 100 {
		tree.beginCheck()
		tree.group(token.CONST)
		tree.beginType("Item", &ast.StructType{Fields: &ast.FieldList{}}, false)
		tree.beginFunction("Another", nil, signature(nil, nil))
		tree.cases()
		tree.directive(noInlineDirective)
		tree.end()
	}
	require.Len(t, tree.stack, 1)
	require.Len(t, tree.declarations, 1)
	require.Empty(t, tree.pending)
	output, err := tree.render("sample", false, false)
	require.ErrorIs(t, err, expected)
	require.Nil(t, output)
}

func TestSyntaxNestingLimit(t *testing.T) {
	t.Parallel()
	tree := newSyntax(nil, false)
	for range maxOpenBlocks {
		tree.beginCheck()
	}
	require.NoError(t, tree.err)
	tree.beginCheck()
	require.ErrorIs(t, tree.err, errSyntax)
	require.Len(t, tree.stack, maxOpenBlocks)
}

func TestSyntaxIncompleteFile(t *testing.T) {
	t.Parallel()
	for _, update := range []func(*syntax){
		func(tree *syntax) { tree.directive(noInlineDirective) },
		func(tree *syntax) { tree.group(token.CONST) },
		func(tree *syntax) { tree.beginType("T", identifier("int"), false) },
		func(tree *syntax) { tree.add(giveBack()) },
		func(tree *syntax) { tree.element(integer(1)) },
		func(tree *syntax) { tree.end() },
		func(tree *syntax) { tree.endCheck(when(identifier("true"))) },
	} {
		tree := newSyntax(nil, false)
		update(tree)
		output, err := tree.render("sample", false, false)
		require.ErrorIs(t, err, errSyntax)
		require.Nil(t, output)
	}
}

func TestSyntaxCommentPositions(t *testing.T) {
	t.Parallel()
	tree := newSyntax(nil, true)
	tree.rocqLine("nopanic claim=P-SAMPLE")
	tree.beginFunction("NestedLoops", nil, signature(nil, nil))
	tree.rocqLine("decreases outer claim=P-SAMPLE")
	tree.begin(rangeLoop(nil, nil, integer(0), blockOf()))
	tree.rocqLine("decreases inner claim=P-SAMPLE")
	tree.add(rangeLoop(nil, nil, integer(0), blockOf()))
	tree.end()
	tree.beginCheck()
	tree.add(giveBack(nilID))
	tree.endCheck(when(binaryExpression(identifier("err"), token.NEQ, nilID)))
	tree.end()

	source, err := tree.render("sample", false, false)
	require.NoError(t, err)
	formatted, err := format.Source(source)
	require.NoError(t, err)
	require.Equal(t, formatted, source)
	require.Contains(t, string(source), "//rocq:nopanic claim=P-SAMPLE\nfunc NestedLoops() {\n\t//rocq:decreases outer claim=P-SAMPLE\n\tfor range 0 {\n\t\t//rocq:decreases inner claim=P-SAMPLE\n\t\tfor range 0 {\n\t\t}\n\t}\n")
}

func TestSyntaxLiteralBudget(t *testing.T) {
	t.Parallel()
	tree := newSyntax(outputFor(t.Context(), Options{MaxFileBytes: 64}), false)
	tree.group(token.CONST)
	tree.valueSpecification("Long", nil, quoted(strings.Repeat("漢", 64)))
	tree.end()
	source, err := tree.render("sample", false, false)
	require.ErrorIs(t, err, ErrOutputLimit)
	require.Nil(t, source)
}

func TestSyntaxRocqLineFollowsTheDirectiveSetting(t *testing.T) {
	t.Parallel()
	for _, enabled := range []bool{false, true} {
		tree := newSyntax(nil, enabled)
		tree.rocqLine("allocates %d claim=%s", 0, "P-CODEGEN-PERF")
		tree.function("Sample", nil, signature(nil, nil), blockOf())
		source, err := tree.render("sample", false, false)
		require.NoError(t, err)
		require.Equal(t, enabled, strings.Contains(string(source), "//rocq:allocates 0 claim=P-CODEGEN-PERF\nfunc Sample()"))
	}
}

func TestSyntaxPrunesBlankAssignmentsWhenRendering(t *testing.T) {
	t.Parallel()
	tree := newSyntax(nil, false)
	tree.beginFunction("Sample", nil, signature(parameters(parameter(identifier("int"), "count")), nil))
	tree.add(multiSet(expressions(blankID), token.ASSIGN, identifier("count")))
	tree.end()
	tree.function("Prebuilt", nil, signature(parameters(parameter(identifier("int"), "size")), nil),
		blockOf(multiSet(expressions(blankID), token.ASSIGN, identifier("size"))))
	source, err := tree.render("sample", false, false)
	require.NoError(t, err)
	require.NotContains(t, string(source), "_ = count")
	require.NotContains(t, string(source), "_ = size")
	require.Len(t, tree.blankAssignments, 0, "finish forgets the functions of the rendered file")
}

func TestSyntaxParsesRepeatedExpressionsOnce(t *testing.T) {
	t.Parallel()
	tree := newSyntax(nil, false)
	first := tree.expression("value.items[index]")
	second := tree.expression("value.items[index]")
	require.Same(t, first, second)
	require.NotSame(t, first, tree.expression("value.items[index+1]"))
	require.NoError(t, tree.err)

	tree.function("Sample", nil, signature(parameters(parameter(identifier("int"), "index")), nil),
		blockOf(set(blankID, token.ASSIGN, first), set(blankID, token.ASSIGN, second)))
	source, err := tree.render("sample", false, false)
	require.NoError(t, err)
	require.Equal(t, 2, strings.Count(string(source), "_ = value.items[index]"))

	broken := newSyntax(nil, false)
	require.Same(t, blankID, broken.expression("value.("))
	require.Error(t, broken.err)
}

func TestSyntaxRejectsExpressionAsIdentifier(t *testing.T) {
	t.Parallel()
	tree := newSyntax(nil, false)
	tree.beginType("Container", structOf(nil), false)
	tree.member(parameter(identifier("[]string"), "Names"))
	tree.end()

	source, err := tree.render("sample", false, false)
	require.ErrorIs(t, err, errSyntax)
	require.Nil(t, source)
}

func TestSyntaxOutputNames(t *testing.T) {
	t.Parallel()
	parsed := parseAndVetInline(t, seedSchema)
	for _, prefix := range []string{"..", ".", "/abs", "a//b", "../parent", "a/../b", "a/", "a\\b", "a\x00b", "a\rb", "a\nb"} {
		_, _, err := resolveOutputNames(parsed, Options{FilePrefix: prefix})
		require.ErrorIs(t, err, ErrInvalidPrefix)
	}
	for _, name := range []string{"_", "func", "9lives", "not-valid"} {
		_, _, err := resolveOutputNames(parsed, Options{PackageOverride: name})
		require.ErrorIs(t, err, ErrInvalidPackage)
	}
	packageName, prefix, err := resolveOutputNames(parsed, Options{PackageOverride: "été", FilePrefix: "sous/été"})
	require.NoError(t, err)
	require.Equal(t, "été", packageName)
	require.Equal(t, "sous/été", prefix)
}

func TestSyntaxRendersSortedImportsAndDirectives(t *testing.T) {
	t.Parallel()
	tree := newSyntax(nil, false)
	tree.directive(noInlineDirective)
	tree.beginFunction("Inspect", nil, signature(nil, nil))
	tree.add(evaluate(invoke(selector(identifier("fmt"), "Print"), selector(identifier("math"), "MaxInt"))))
	tree.add(evaluate(invoke(selector(identifier("fmt"), "Print"), selector(identifier("utf8"), "RuneSelf"))))
	tree.end()
	source, err := tree.render("sample", true, true)
	require.NoError(t, err)
	formatted, err := format.Source(source)
	require.NoError(t, err)
	require.Equal(t, source, formatted)
	file, err := parser.ParseFile(token.NewFileSet(), "sample.go", source, parser.ParseComments|parser.SkipObjectResolution)
	require.NoError(t, err)
	require.Len(t, file.Imports, 3)
	require.Equal(t, `"fmt"`, file.Imports[0].Path.Value)
	require.Equal(t, `"math"`, file.Imports[1].Path.Value)
	require.Equal(t, `"unicode/utf8"`, file.Imports[2].Path.Value)
	require.Len(t, file.Decls, 2)
	declaration, ok := file.Decls[1].(*ast.FuncDecl)
	require.True(t, ok)
	require.NotNil(t, declaration.Doc)
	require.Len(t, declaration.Doc.List, 1)
	require.Equal(t, noInlineDirective, declaration.Doc.List[0].Text)
	require.Contains(t, string(source), "//rocq:noimport")
	require.Contains(t, string(source), "//rocq:no-narrowing")
	require.Empty(t, tree.declarations)
	require.Empty(t, tree.loopDirectives)
	require.Zero(t, tree.minimumBytes)
}

func TestSyntaxRendersGroupedDeclarationsAndDirectives(t *testing.T) {
	t.Parallel()
	tree := newSyntax(nil, true)
	tree.group(token.CONST)
	tree.valueSpecification("ExpectedDocSchemaCompatibilityID", identifier("uint64"), integer(1))
	tree.valueSpecification("RootDocSectionID", identifier("uint16"), integer(2))
	tree.valueSpecification("private", nil, integer(3))
	tree.end()
	tree.group(token.VAR)
	tree.valueSpecification("ExpectedDocSchemaFingerprint", nil, composite(arrayOf(integer(16), byteID)))
	tree.valueSpecification("ExpectedSchemaFingerprint", nil, identifier("ExpectedDocSchemaFingerprint"))
	tree.end()
	tree.declare(&ast.GenDecl{
		Tok:    token.TYPE,
		Lparen: 1,
		Specs: []ast.Spec{
			&ast.TypeSpec{Name: identifier("Doc"), Type: structOf(nil)},
			&ast.TypeSpec{Name: identifier("Leaf"), Type: structOf(nil), Doc: &ast.CommentGroup{
				List: []*ast.Comment{{Text: "//rocq:invariant true claim=P-SAMPLE"}},
			}},
		},
	})
	tree.directive(noInlineDirective)
	tree.rocqLine("nopanic claim=P-SAMPLE")
	tree.beginFunction("Inspect", nil, signature(nil, nil))
	tree.rocqLine("decreases n claim=P-SAMPLE")
	tree.add(rangeLoop(nil, nil, integer(0), blockOf()))
	tree.end()

	source, err := tree.render("docs_pwk", true, true)
	require.NoError(t, err)
	formatted, err := format.Source(source)
	require.NoError(t, err)
	require.Equal(t, formatted, source)
	require.Contains(t, string(source), "//go:noinline\n//rocq:nopanic claim=P-SAMPLE\nfunc Inspect()")
	require.Contains(t, string(source), "\t//rocq:decreases n claim=P-SAMPLE\n\tfor")
	require.Contains(t, string(source), "\t//rocq:invariant true claim=P-SAMPLE\n\tLeaf")
}

func TestSyntaxBranchOrder(t *testing.T) {
	t.Parallel()
	tree := newSyntax(nil, false)
	tree.beginFunction("Classify", nil, signature(nil, nil))
	tree.begin(when(identifier("first")))
	tree.otherwise(when(identifier("second")))
	tree.begin(when(identifier("nested")))
	tree.otherwise(when(identifier("nestedAgain")))
	tree.end()
	tree.otherwise(when(identifier("third")))
	tree.otherwise(nil)
	tree.add(giveBack())
	tree.end()
	tree.end()
	source, err := tree.render("sample", false, false)
	require.NoError(t, err)
	require.Empty(t, tree.branchTails)
	require.Contains(t, string(source), "if first {\n\t} else if second {\n\t\tif nested {\n\t\t} else if nestedAgain {\n\t\t}\n\t} else if third {\n\t} else {\n\t\treturn\n\t}")
}

func TestSyntaxFormattingBudget(t *testing.T) {
	t.Parallel()
	build := func(limit int) ([]byte, error) {
		tree := newSyntax(outputFor(t.Context(), Options{MaxFileBytes: limit}), false)
		tree.group(token.CONST)
		tree.valueSpecification("A", nil, integer(1))
		tree.valueSpecification("MuchLongerName", nil, integer(2))
		tree.end()
		return tree.render("sample", false, false)
	}
	full, err := build(DefaultMaxFileBytes)
	require.NoError(t, err)
	source, err := build(len(full) - 1)
	require.ErrorIs(t, err, ErrOutputLimit)
	require.Nil(t, source)
}

func TestSyntaxStopsBeforeTheTreeOutgrowsTheFileLimit(t *testing.T) {
	t.Parallel()
	const limit = 1024
	tree := newSyntax(outputFor(t.Context(), Options{MaxFileBytes: limit}), false)
	tree.beginFunction("Grow", nil, signature(nil, nil))
	name := strings.Repeat("value", 10)
	accepted := 0
	for range limit {
		tree.add(set(identifier(name), token.DEFINE, identifier(name)))
		if tree.err != nil {
			break
		}
		accepted++
	}
	require.ErrorIs(t, tree.err, ErrOutputLimit)
	require.Less(t, accepted, limit/(2*len(name)), "each statement prints both names, so the tree must stop near the limit")
}

func TestPrintedByteFloorNeverExceedsFormattedSource(t *testing.T) {
	t.Parallel()
	for _, optionSet := range []Options{{}, {EmitTests: true, EmitJSONInspect: true, EmitDigest: true}} {
		for index, source := range probeCodegenSchemas {
			parsed := parseAndVetInline(t, source)
			files, err := GenerateContext(t.Context(), parsed, optionSet)
			require.NoError(t, err, "schema=%d", index)
			for _, file := range files {
				syntaxTree, parseErr := parser.ParseFile(token.NewFileSet(), file.Name, file.Content, parser.SkipObjectResolution)
				require.NoError(t, parseErr, "%s", file.Name)
				floor := 0
				for _, declaration := range syntaxTree.Decls {
					floor += printedByteFloor(declaration)
				}
				require.LessOrEqual(t, floor, len(file.Content), "%s", file.Name)
				require.Greater(t, floor, len(file.Content)/2, "%s: the floor should track the printed size", file.Name)
			}
		}
	}
}

func TestSyntaxReleaseReturnsTheChargedBytes(t *testing.T) {
	t.Parallel()
	tree := newSyntax(nil, false)
	declaration := &ast.GenDecl{Tok: token.CONST, Specs: []ast.Spec{&ast.ValueSpec{Names: []*ast.Ident{identifier("Name")}, Values: expressions(integer(7))}}}
	tree.declare(declaration)
	require.Equal(t, printedByteFloor(declaration), tree.minimumBytes)
	tree.release(declaration)
	require.Zero(t, tree.minimumBytes)
	tree.release(declaration)
	require.Zero(t, tree.minimumBytes)
}

func TestSyntaxMatchesFormatSourceOnGeneratedSchemas(t *testing.T) {
	t.Parallel()
	for _, optionSet := range []Options{
		{},
		{EmitTests: true, EmitJSONInspect: true},
		{EmitRocqDirectives: true, EmitJSONInspect: true},
	} {
		for index, source := range probeCodegenSchemas {
			parsed := parseAndVetInline(t, source)
			files, err := GenerateContext(t.Context(), parsed, optionSet)
			require.NoError(t, err, "schema=%d", index)
			for _, file := range files {
				formatted, fmtErr := format.Source(file.Content)
				require.NoError(t, fmtErr, "%s", file.Name)
				require.True(t, bytes.Equal(formatted, file.Content), "file %s differs from format.Source", file.Name)
			}
		}
	}
}

func TestGenerateCompanionNameCollisions(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name    string
		member  string
		options Options
	}{
		{"AppendJSON", "AppendJSON", Options{EmitJSONInspect: true}},
		{"MarshalJSON", "MarshalJSON", Options{EmitJSONInspect: true}},
		{"InspectDocumentJSON", "", Options{EmitJSONInspect: true}},
		{"math", "", Options{EmitJSONInspect: true}},
		{"min", "", Options{EmitJSONInspect: true}},
		{"max", "", Options{EmitJSONInspect: true}},
		{"testing", "", Options{EmitTests: true}},
		{"comparable", "", Options{EmitTests: true}},
		{"any", "", Options{EmitTests: true}},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			source := "package sample\nschema sample\n"
			field := testCase.member
			if field == "" {
				source += "type " + testCase.name + " struct { Number uint16 }\n"
				field = "Number"
			}
			source += "@root\ntype Document record { " + field + " uint32\nTags map[string]string }\n"
			parsed := parseInline(t, source)
			files, err := GenerateContext(t.Context(), parsed, Options{})
			require.NoError(t, err)
			require.Len(t, files, 1)
			files, err = GenerateContext(t.Context(), parsed, testCase.options)
			require.ErrorIs(t, err, errNameCollision)
			require.ErrorContains(t, err, testCase.name)
			require.Nil(t, files)
		})
	}
}

func TestGenerateRejectsDuplicateMethods(t *testing.T) {
	t.Parallel()

	for _, field := range []string{"DecodeInto", "StringBytes", "PayloadTag"} {
		parsed := parseInline(t, "package sample\nschema sample\ntype Choice union { Number uint32 = 1 }\n@root\ntype Document record { Payload Choice\nText string\n"+field+" uint32 }\n")
		files, err := GenerateContext(t.Context(), parsed, Options{})
		require.ErrorIs(t, err, errNameCollision, field)
		require.ErrorContains(t, err, field)
		require.Nil(t, files)
	}
}

func TestGenerateNewShadowing(t *testing.T) {
	t.Parallel()

	const source = "package sample\nschema sample\ntype new struct { Number uint16 }\n@root\ntype Document record { Value "
	plain := parseInline(t, source+"uint16 }\n")
	require.True(t, slices.ContainsFunc(compatibility.Vet(plain), func(diagnostic schema.Diagnostic) bool {
		return diagnostic.Code == schema.CodeNameCollision
	}), "vet reserves the name of every predeclared identifier")
	optional := parseInline(t, source+"?uint16 }\n")
	for _, parsed := range []*schema.Schema{plain, optional} {
		files, err := GenerateContext(t.Context(), parsed, Options{})
		require.ErrorIs(t, err, errNameCollision, "generated code calls the predeclared new")
		require.ErrorContains(t, err, "new")
		require.Nil(t, files)
	}
}

func TestRenderHeaderUsesResolvedVersionWithoutOutput(t *testing.T) {
	t.Parallel()
	tree := newSyntax(nil, false)
	output, err := tree.render("sample", false, false)
	require.NoError(t, err)
	require.True(t, strings.HasPrefix(string(output), generatedNotePrefix+resolveGeneratorVersion("")+generatedNoteSuffix))
}
