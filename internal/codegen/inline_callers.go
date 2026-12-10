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
	"go/token"
	"strings"
)

const (
	// inlineClaim sets the inlining requirement for a generated helper.
	inlineClaim = "//rocq:inline claim=P-CODEGEN-PERF"

	// inlineCallersPerLine bounds the callers that one inline directive names.
	inlineCallersPerLine = 4
)

// inlineTargetKey identifies a package function or method by receiver base type and name.
type inlineTargetKey struct {
	// receiver names the base receiver type and is empty for a function.
	receiver string

	// name holds the function or method name.
	name string
}

// inlineTypeIndex stores the types used to distinguish methods with the same name.
type inlineTypeIndex struct {
	// structFields indexes base types by struct name and field name.
	structFields map[string]map[string]string

	// funcResults maps each function or method to the base type of its first result.
	funcResults map[inlineTargetKey]string
}

// resolveExpr infers the base type of a local expression.
//
// Takes expression (ast.Expr) which supplies the expression to inspect.
// Takes locals (map[string]string) which maps local names to base types.
//
// Returns string which names the base type or is empty if the type is unknown.
func (t inlineTypeIndex) resolveExpr(expression ast.Expr, locals map[string]string) string {
	switch typed := expression.(type) {
	case *ast.ParenExpr:
		return t.resolveExpr(typed.X, locals)
	case *ast.StarExpr:
		return t.resolveExpr(typed.X, locals)
	case *ast.UnaryExpr:
		if typed.Op == token.AND {
			return t.resolveExpr(typed.X, locals)
		}
	case *ast.Ident:
		return locals[typed.Name]
	case *ast.CompositeLit:
		return baseTypeName(typed.Type)
	case *ast.SelectorExpr:
		owner := t.resolveExpr(typed.X, locals)
		if owner == "" {
			return ""
		}
		return t.structFields[owner][typed.Sel.Name]
	case *ast.CallExpr:
		return t.resolveCallResult(typed, locals)
	}
	return ""
}

// resolveCallResult looks up the first result of a function or method in the file.
//
// Takes call (*ast.CallExpr) which identifies the called function or method.
// Takes locals (map[string]string) which maps local names to base types.
//
// Returns string which names the result's base type or is empty if unavailable.
func (t inlineTypeIndex) resolveCallResult(call *ast.CallExpr, locals map[string]string) string {
	switch callee := call.Fun.(type) {
	case *ast.Ident:
		return t.funcResults[inlineTargetKey{receiver: "", name: callee.Name}]
	case *ast.SelectorExpr:
		owner := t.resolveExpr(callee.X, locals)
		if owner == "" {
			return ""
		}
		return t.funcResults[inlineTargetKey{receiver: owner, name: callee.Sel.Name}]
	}
	return ""
}

// inlineCallerMarks lists the generated helpers whose inline claim names their callers.
//
// The callers are only known once the whole file is built, so the claim is completed when
// the file is rendered.
type inlineCallerMarks struct {
	// names holds the helper names in the order they were marked.
	names []string
}

// mark asks for the inline claim of the named helper to list its callers.
//
// Takes name (string) which names the helper function or method.
func (m *inlineCallerMarks) mark(name string) {
	m.names = append(m.names, name)
}

// annotate adds caller names to the inline directives of marked helpers.
//
// When a call could refer to several methods and the receiver type is unknown, all
// methods with that name keep their original directives. The analysis skips function
// literals and calls guarded by wire.SafeBuild.
//
// Takes declarations ([]ast.Decl) which holds the declarations of the file.
func (m *inlineCallerMarks) annotate(declarations []ast.Decl) {
	if len(m.names) == 0 {
		return
	}
	targets, byName := m.declaredTargets(declarations)
	types := buildInlineTypeIndex(declarations)
	callers, unresolved := callersOf(declarations, targets, byName, types)
	for _, key := range targetOrder(declarations, targets) {
		function := targets[key]
		if function == nil || unresolved[key.name] || len(callers[key]) == 0 || function.Doc == nil {
			continue
		}
		function.Doc.List = withInlineCallers(function.Doc.List, callers[key])
	}
	m.names = nil
}

// declaredTargets finds every declaration whose name was marked.
//
// Takes declarations ([]ast.Decl) which holds the declarations of the file.
//
// Returns map[inlineTargetKey]*ast.FuncDecl which maps each key to its declaration.
// Returns map[string][]inlineTargetKey which groups declared targets by bare name.
func (m *inlineCallerMarks) declaredTargets(declarations []ast.Decl) (map[inlineTargetKey]*ast.FuncDecl, map[string][]inlineTargetKey) {
	marked := make(map[string]bool, len(m.names))
	for _, name := range m.names {
		marked[name] = true
	}
	targets := make(map[inlineTargetKey]*ast.FuncDecl, len(m.names))
	byName := make(map[string][]inlineTargetKey, len(marked))
	for _, declaration := range declarations {
		function, ok := declaration.(*ast.FuncDecl)
		if !ok || !marked[function.Name.Name] {
			continue
		}
		key := inlineTargetKey{receiver: receiverBaseType(function), name: function.Name.Name}
		if _, exists := targets[key]; !exists {
			byName[key.name] = append(byName[key.name], key)
		}
		targets[key] = function
	}
	return targets, byName
}

// buildInlineTypeIndex collects type information for resolving method calls.
//
// Takes declarations ([]ast.Decl) which lists the declarations in the generated file.
//
// Returns inlineTypeIndex which stores the known types of fields and first results.
func buildInlineTypeIndex(declarations []ast.Decl) inlineTypeIndex {
	index := inlineTypeIndex{
		structFields: make(map[string]map[string]string),
		funcResults:  make(map[inlineTargetKey]string),
	}
	for _, declaration := range declarations {
		switch typed := declaration.(type) {
		case *ast.GenDecl:
			indexStructFields(typed, index.structFields)
		case *ast.FuncDecl:
			if typed.Type.Results != nil && len(typed.Type.Results.List) > 0 {
				if result := baseTypeName(typed.Type.Results.List[0].Type); result != "" {
					index.funcResults[inlineTargetKey{receiver: receiverBaseType(typed), name: typed.Name.Name}] = result
				}
			}
		}
	}
	return index
}

// indexStructFields collects base types for named struct fields.
//
// Takes group (*ast.GenDecl) which supplies the declarations to inspect.
// Takes fields (map[string]map[string]string) which receives the types by struct and
// field name.
func indexStructFields(group *ast.GenDecl, fields map[string]map[string]string) {
	if group.Tok != token.TYPE {
		return
	}
	for _, spec := range group.Specs {
		typeSpec, ok := spec.(*ast.TypeSpec)
		if !ok {
			continue
		}
		structure, ok := typeSpec.Type.(*ast.StructType)
		if !ok || structure.Fields == nil {
			continue
		}
		table := make(map[string]string, len(structure.Fields.List))
		for _, field := range structure.Fields.List {
			fieldType := baseTypeName(field.Type)
			if fieldType == "" {
				continue
			}
			for _, fieldName := range field.Names {
				table[fieldName.Name] = fieldType
			}
		}
		fields[typeSpec.Name.Name] = table
	}
}

// targetOrder orders marked helpers by their position in the file.
//
// Takes declarations ([]ast.Decl) which lists the declarations in the generated file.
// Takes targets (map[inlineTargetKey]*ast.FuncDecl) which identifies the marked helpers.
//
// Returns []inlineTargetKey which lists the matching keys in declaration order.
func targetOrder(declarations []ast.Decl, targets map[inlineTargetKey]*ast.FuncDecl) []inlineTargetKey {
	order := make([]inlineTargetKey, 0, len(targets))
	for _, declaration := range declarations {
		function, ok := declaration.(*ast.FuncDecl)
		if !ok {
			continue
		}
		key := inlineTargetKey{receiver: receiverBaseType(function), name: function.Name.Name}
		if targets[key] == function {
			order = append(order, key)
		}
	}
	return order
}

// callersOf finds the callers of each marked helper in the generated file.
//
// Takes declarations ([]ast.Decl) which lists the declarations in the generated file.
// Takes targets (map[inlineTargetKey]*ast.FuncDecl) which identifies the marked helpers.
// Takes byName (map[string][]inlineTargetKey) which groups helpers by unqualified name.
// Takes types (inlineTypeIndex) which supplies field and result types.
//
// Returns map[inlineTargetKey][]string which lists callers by helper.
// Returns map[string]bool which marks names with at least one ambiguous call.
func callersOf(
	declarations []ast.Decl,
	targets map[inlineTargetKey]*ast.FuncDecl,
	byName map[string][]inlineTargetKey,
	types inlineTypeIndex,
) (map[inlineTargetKey][]string, map[string]bool) {
	callers := make(map[inlineTargetKey][]string, len(targets))
	unresolved := make(map[string]bool)
	for _, declaration := range declarations {
		function, ok := declaration.(*ast.FuncDecl)
		if !ok || function.Body == nil {
			continue
		}
		caller, named := callerName(function)
		if !named {
			continue
		}
		called, missed := calledTargets(function, targets, byName, types)
		for _, callee := range called {
			callers[callee] = append(callers[callee], caller)
		}
		for _, name := range missed {
			unresolved[name] = true
		}
	}
	return callers, unresolved
}

// calledTargets finds calls to other marked helpers outside function literals and
// safe-build checks.
//
// Takes function (*ast.FuncDecl) which supplies the function to inspect.
// Takes targets (map[inlineTargetKey]*ast.FuncDecl) which identifies the marked helpers.
// Takes byName (map[string][]inlineTargetKey) which groups helpers by unqualified name.
// Takes types (inlineTypeIndex) which supplies field and result types.
//
// Returns []inlineTargetKey which lists each resolved helper once.
// Returns []string which lists each ambiguous method name once.
func calledTargets(
	function *ast.FuncDecl,
	targets map[inlineTargetKey]*ast.FuncDecl,
	byName map[string][]inlineTargetKey,
	types inlineTypeIndex,
) ([]inlineTargetKey, []string) {
	self := inlineTargetKey{receiver: receiverBaseType(function), name: function.Name.Name}
	locals := collectFunctionLocals(function, types)
	var called []inlineTargetKey
	var missed []string
	seenCalled := make(map[inlineTargetKey]struct{})
	seenMissed := make(map[string]struct{})
	ast.Inspect(function.Body, func(node ast.Node) bool {
		switch typed := node.(type) {
		case *ast.FuncLit:
			return false
		case *ast.IfStmt:
			if isSafeBuildCondition(typed.Cond) {
				return false
			}
		case *ast.CallExpr:
			key, ok, ambiguous := resolveCallee(typed, targets, byName, types, locals)
			if _, seen := seenMissed[key.name]; ambiguous && !seen {
				seenMissed[key.name] = struct{}{}
				missed = append(missed, key.name)
			}
			if _, seen := seenCalled[key]; ok && key != self && !seen {
				seenCalled[key] = struct{}{}
				called = append(called, key)
			}
		}
		return true
	})
	return called, missed
}

// resolveCallee matches a call to a marked helper.
//
// A unique selector name is enough to match a method. Multiple candidates require a known
// receiver type.
//
// Takes call (*ast.CallExpr) which supplies the callee expression.
// Takes targets (map[inlineTargetKey]*ast.FuncDecl) which identifies the marked helpers.
// Takes byName (map[string][]inlineTargetKey) which groups helpers by unqualified name.
// Takes types (inlineTypeIndex) which supplies field and result types.
// Takes locals (map[string]string) which maps local names to base types.
//
// Returns target (inlineTargetKey) which identifies the helper or carries only its name
// for an ambiguous call.
// Returns matched (bool) which reports whether the call resolved to a marked helper.
// Returns ambiguous (bool) which reports whether an unknown receiver left several
// candidates.
func resolveCallee(
	call *ast.CallExpr,
	targets map[inlineTargetKey]*ast.FuncDecl,
	byName map[string][]inlineTargetKey,
	types inlineTypeIndex,
	locals map[string]string,
) (target inlineTargetKey, matched, ambiguous bool) {
	switch callee := call.Fun.(type) {
	case *ast.Ident:
		candidates := byName[callee.Name]
		if len(candidates) == 0 {
			return inlineTargetKey{}, false, false
		}
		key := inlineTargetKey{receiver: "", name: callee.Name}
		if targets[key] != nil {
			return key, true, false
		}
		return inlineTargetKey{}, false, false
	case *ast.SelectorExpr:
		name := callee.Sel.Name
		candidates := byName[name]
		if len(candidates) == 0 {
			return inlineTargetKey{}, false, false
		}
		if len(candidates) == 1 {
			return candidates[0], true, false
		}
		owner := types.resolveExpr(callee.X, locals)
		if owner != "" {
			key := inlineTargetKey{receiver: owner, name: name}
			if targets[key] != nil {
				return key, true, false
			}
			return inlineTargetKey{}, false, false
		}
		return inlineTargetKey{receiver: "", name: name}, false, true
	}
	return inlineTargetKey{}, false, false
}

// collectFunctionLocals finds base types for receivers, parameters, named results and
// local variables.
//
// The last known type for a name applies throughout the function, including across nested
// blocks.
//
// Takes function (*ast.FuncDecl) which supplies the function to inspect.
// Takes types (inlineTypeIndex) which supplies field and result types.
//
// Returns map[string]string which maps local names to known base types.
func collectFunctionLocals(function *ast.FuncDecl, types inlineTypeIndex) map[string]string {
	locals := make(map[string]string)
	recordFieldListTypes(function.Recv, locals)
	recordFieldListTypes(function.Type.Params, locals)
	recordFieldListTypes(function.Type.Results, locals)
	ast.Inspect(function.Body, func(node ast.Node) bool {
		return recordLocalTypeNode(node, types, locals)
	})
	return locals
}

// recordLocalTypeNode records local types found in a declaration or short assignment.
//
// Takes node (ast.Node) which identifies the current syntax node.
// Takes types (inlineTypeIndex) which supplies field and result types.
// Takes locals (map[string]string) which receives the inferred types by name.
//
// Returns bool which is false for function literals so the walk skips their locals.
func recordLocalTypeNode(node ast.Node, types inlineTypeIndex, locals map[string]string) bool {
	switch typed := node.(type) {
	case *ast.FuncLit:
		return false
	case *ast.ValueSpec:
		if valueType := baseTypeName(typed.Type); valueType != "" {
			for _, name := range typed.Names {
				locals[name.Name] = valueType
			}
		}
	case *ast.AssignStmt:
		recordDefineLocalType(typed, types, locals)
	}
	return true
}

// recordDefineLocalType infers the first variable's type in a short declaration with one
// expression on the right.
//
// Takes statement (*ast.AssignStmt) which supplies the assignment to inspect.
// Takes types (inlineTypeIndex) which supplies field and result types.
// Takes locals (map[string]string) which receives the inferred types by name.
func recordDefineLocalType(statement *ast.AssignStmt, types inlineTypeIndex, locals map[string]string) {
	if statement.Tok != token.DEFINE || len(statement.Rhs) != 1 || len(statement.Lhs) == 0 {
		return
	}
	left, ok := statement.Lhs[0].(*ast.Ident)
	if !ok {
		return
	}
	if resolved := types.resolveExpr(statement.Rhs[0], locals); resolved != "" {
		locals[left.Name] = resolved
	}
}

// recordFieldListTypes records the types of named receivers, parameters and results.
//
// Takes fields (*ast.FieldList) which supplies the declarations or is nil.
// Takes locals (map[string]string) which receives known base types by name.
func recordFieldListTypes(fields *ast.FieldList, locals map[string]string) {
	if fields == nil {
		return
	}
	for _, field := range fields.List {
		fieldType := baseTypeName(field.Type)
		if fieldType == "" {
			continue
		}
		for _, name := range field.Names {
			locals[name.Name] = fieldType
		}
	}
}

// receiverBaseType finds the named type of a method receiver.
//
// Takes function (*ast.FuncDecl) which supplies the declaration to inspect.
//
// Returns string which is empty for functions or unrecognised receiver types.
func receiverBaseType(function *ast.FuncDecl) string {
	if function.Recv == nil || len(function.Recv.List) == 0 {
		return ""
	}
	return baseTypeName(function.Recv.List[0].Type)
}

// baseTypeName extracts T from an unqualified type T or pointer *T.
//
// Takes expression (ast.Expr) which represents the type.
//
// Returns string which holds the identifier or is empty for any other expression.
func baseTypeName(expression ast.Expr) string {
	switch typed := expression.(type) {
	case *ast.Ident:
		return typed.Name
	case *ast.StarExpr:
		if inner, ok := typed.X.(*ast.Ident); ok {
			return inner.Name
		}
	}
	return ""
}

// callerName formats a function as the inline directive names a caller.
//
// Takes function (*ast.FuncDecl) which supplies the name and receiver.
//
// Returns string which holds F, T.M or (*T).M.
// Returns bool which reports whether the receiver has a form the directive can name.
func callerName(function *ast.FuncDecl) (string, bool) {
	if function.Recv == nil || len(function.Recv.List) == 0 {
		return function.Name.Name, true
	}
	switch receiver := function.Recv.List[0].Type.(type) {
	case *ast.Ident:
		return receiver.Name + "." + function.Name.Name, true
	case *ast.StarExpr:
		if base, ok := receiver.X.(*ast.Ident); ok {
			return "(*" + base.Name + ")." + function.Name.Name, true
		}
	}
	return "", false
}

// withInlineCallers replaces the plain inline claim with claims that name the callers.
//
// Takes comments ([]*ast.Comment) which holds the directives of the helper.
// Takes callers ([]string) which lists the callers in declaration order.
//
// Returns []*ast.Comment which holds the directives with the callers named.
func withInlineCallers(comments []*ast.Comment, callers []string) []*ast.Comment {
	result := make([]*ast.Comment, 0, len(comments)+len(callers)/inlineCallersPerLine+1)
	for _, comment := range comments {
		if comment.Text != inlineClaim {
			result = append(result, comment)
			continue
		}
		for start := 0; start < len(callers); start += inlineCallersPerLine {
			group := callers[start:min(start+inlineCallersPerLine, len(callers))]
			result = append(result, &ast.Comment{Text: "//rocq:inline callers=" + strings.Join(group, ",") + " claim=P-CODEGEN-PERF"})
		}
	}
	return result
}

// isSafeBuildCondition reports whether a condition is exactly the wire.SafeBuild
// constant.
//
// Takes condition (ast.Expr) which supplies the if condition.
//
// Returns bool which reports whether the branch runs only in safe builds.
func isSafeBuildCondition(condition ast.Expr) bool {
	selection, ok := condition.(*ast.SelectorExpr)
	if !ok {
		return false
	}
	owner, ok := selection.X.(*ast.Ident)
	return ok && owner.Name == wireID.Name && selection.Sel.Name == "SafeBuild"
}
