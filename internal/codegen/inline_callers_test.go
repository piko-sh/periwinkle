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
	"go/ast"
	"go/parser"
	"go/token"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func parseInlineCallerFile(t *testing.T, source string) *ast.File {
	t.Helper()
	file, err := parser.ParseFile(token.NewFileSet(), "file.go", source, parser.ParseComments)
	require.NoError(t, err)
	return file
}

func directiveTexts(function *ast.FuncDecl) []string {
	if function.Doc == nil {
		return nil
	}
	texts := make([]string, 0, len(function.Doc.List))
	for _, comment := range function.Doc.List {
		texts = append(texts, comment.Text)
	}
	return texts
}

func findFunction(t *testing.T, file *ast.File, name string) *ast.FuncDecl {
	t.Helper()
	for _, declaration := range file.Decls {
		if function, ok := declaration.(*ast.FuncDecl); ok && function.Name.Name == name {
			return function
		}
	}
	require.FailNow(t, "function not found", name)
	return nil
}

func TestInlineCallerMarksNamesEveryDirectCaller(t *testing.T) {
	t.Parallel()
	file := parseInlineCallerFile(t, `package p

type D struct{}
type V struct{ d *D }

//rocq:inline claim=P-CODEGEN-PERF
//rocq:borrows arena claim=P-CODEGEN-PERF
func (d *D) helper() int { return 1 }

func (v V) fill() int { return v.d.helper() + v.d.helper() }

func (d *D) decode() int { return d.helper() }

func plain(d *D) int { return d.helper() }

func closure(d *D) func() int { return func() int { return d.helper() } }

func guarded(d *D) {
	if wire.SafeBuild {
		d.helper()
	}
}

func unrelated() int { return 0 }
`)
	var marks inlineCallerMarks
	marks.mark("helper")
	marks.annotate(file.Decls)

	assert.Equal(t, []string{
		"//rocq:inline callers=V.fill,(*D).decode,plain claim=P-CODEGEN-PERF",
		"//rocq:borrows arena claim=P-CODEGEN-PERF",
	}, directiveTexts(findFunction(t, file, "helper")))
	assert.Empty(t, marks.names)
}

func TestInlineCallerMarksSplitsLongCallerLists(t *testing.T) {
	t.Parallel()
	file := parseInlineCallerFile(t, `package p

//rocq:inline claim=P-CODEGEN-PERF
func helper() int { return 1 }

func a() int { return helper() }
func b() int { return helper() }
func c() int { return helper() }
func d() int { return helper() }
func e() int { return helper() }
`)
	var marks inlineCallerMarks
	marks.mark("helper")
	marks.annotate(file.Decls)

	assert.Equal(t, []string{
		"//rocq:inline callers=a,b,c,d claim=P-CODEGEN-PERF",
		"//rocq:inline callers=e claim=P-CODEGEN-PERF",
	}, directiveTexts(findFunction(t, file, "helper")))
}

func TestInlineCallerMarksDisambiguatesOverloadedReceiverMethods(t *testing.T) {
	t.Parallel()
	file := parseInlineCallerFile(t, `package p

type A struct{}
type B struct{}
type Holder struct{ a *A; b B }

//rocq:inline claim=P-CODEGEN-PERF
func (A) Len() int { return 1 }

//rocq:inline claim=P-CODEGEN-PERF
func (B) Len() int { return 2 }

func makeB() B { return B{} }

func useA(a A) int { return a.Len() }

func useHolder(h *Holder) int {
	b := makeB()
	return h.a.Len() + b.Len()
}
`)
	var marks inlineCallerMarks
	marks.mark("Len")
	marks.mark("Len")
	marks.annotate(file.Decls)

	var aMethod, bMethod *ast.FuncDecl
	for _, declaration := range file.Decls {
		function, ok := declaration.(*ast.FuncDecl)
		if !ok || function.Name.Name != "Len" {
			continue
		}
		if receiverBaseType(function) == "A" {
			aMethod = function
		} else if receiverBaseType(function) == "B" {
			bMethod = function
		}
	}
	require.NotNil(t, aMethod)
	require.NotNil(t, bMethod)
	assert.Equal(t, []string{"//rocq:inline callers=useA,useHolder claim=P-CODEGEN-PERF"}, directiveTexts(aMethod))
	assert.Equal(t, []string{"//rocq:inline callers=useHolder claim=P-CODEGEN-PERF"}, directiveTexts(bMethod))
}

func TestInlineCallerMarksKeepsPlainClaimWhenOverloadReceiverIsUnknown(t *testing.T) {
	t.Parallel()
	file := parseInlineCallerFile(t, `package p

type A struct{}
type B struct{}

//rocq:inline claim=P-CODEGEN-PERF
func (A) Len() int { return 1 }

//rocq:inline claim=P-CODEGEN-PERF
func (B) Len() int { return 2 }

func useUnknown(items []A) int { return items[0].Len() }
`)
	var marks inlineCallerMarks
	marks.mark("Len")
	marks.mark("Len")
	marks.annotate(file.Decls)

	for _, declaration := range file.Decls {
		function, ok := declaration.(*ast.FuncDecl)
		if ok && function.Name.Name == "Len" {
			assert.Equal(t, []string{inlineClaim}, directiveTexts(function))
		}
	}
}

func TestInlineCallerMarksKeepsPlainClaimWithoutCallers(t *testing.T) {
	t.Parallel()
	file := parseInlineCallerFile(t, `package p

//rocq:inline claim=P-CODEGEN-PERF
func helper() int { return 1 }

func recursive() int { return recursive() }
`)
	var marks inlineCallerMarks
	marks.mark("helper")
	marks.annotate(file.Decls)

	assert.Equal(t, []string{inlineClaim}, directiveTexts(findFunction(t, file, "helper")))
}

func TestCallerNameFormatsReceivers(t *testing.T) {
	t.Parallel()
	file := parseInlineCallerFile(t, `package p

type T struct{}
type G[X any] struct{}

func F() {}
func (T) Value() {}
func (*T) Pointer() {}
func (G[X]) Generic() {}
`)
	testCases := []struct {
		name   string
		caller string
		named  bool
	}{
		{name: "F", caller: "F", named: true},
		{name: "Value", caller: "T.Value", named: true},
		{name: "Pointer", caller: "(*T).Pointer", named: true},
		{name: "Generic", caller: "", named: false},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			caller, named := callerName(findFunction(t, file, testCase.name))
			assert.Equal(t, testCase.caller, caller)
			assert.Equal(t, testCase.named, named)
		})
	}
}
