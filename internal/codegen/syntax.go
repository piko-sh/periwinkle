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
	"fmt"
	"go/ast"
	"go/parser"
	"go/printer"
	"go/token"
	"reflect"
	"slices"
	"strings"
	"sync"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// maxOpenBlocks bounds nesting before the Go printer walks the syntax tree.
	maxOpenBlocks = 1 << 12

	// printerTabWidth matches the tab width used by gofmt.
	printerTabWidth = 8

	// maxParseFileSetBase retires a pooled FileSet before its base grows too large.
	maxParseFileSetBase = 1 << 28

	// syntheticDeclWidth reserves space for a keyword and opening delimiter.
	syntheticDeclWidth = 8

	// syntheticDelimiterOffset places an opening parenthesis or brace on the same synthetic
	// line as its declaration keyword.
	syntheticDelimiterOffset = 5

	// syntheticLoopWidth reserves columns for a synthetic for keyword line.
	syntheticLoopWidth = 3

	// syntheticNodeOverhead bounds the punctuation and whitespace go/printer may emit for
	// one AST node when computing comment-safe offset gaps.
	syntheticNodeOverhead = 32

	// renderedGrowthFactor estimates formatted source bytes from verbatim tokens.
	renderedGrowthFactor = 3

	// syntheticLinesPerDecl estimates the number of lines per declaration.
	syntheticLinesPerDecl = 4
)

// syntax builds one Go file and retains the first error until rendering.
type syntax struct {
	// err retains the first failure so later operations cannot hide its cause.
	err error

	// output shares the names and limits of the generated package.
	output *packageOutput

	// loopDirectives maps syntax tree loops to verification directives.
	loopDirectives map[ast.Node][]string

	// branchTails maps each if statement to the last else-if in its chain.
	branchTails map[*ast.IfStmt]*ast.IfStmt

	// parsedExpressions caches read-only expression nodes by source text.
	parsedExpressions map[string]ast.Expr

	// inlineCallers lists the helpers whose inline claims name their callers.
	inlineCallers inlineCallerMarks

	// stack holds open blocks from the outermost to the innermost.
	stack []ast.Node

	// declarations stores top-level declarations in source order.
	declarations []ast.Decl

	// blankAssignments lists functions whose assignments to the blank identifier may be
	// redundant.
	blankAssignments []*ast.FuncDecl

	// pending holds directives for the next function or loop.
	pending []string

	// minimumBytes tracks a lower bound on the formatted size of accepted syntax.
	minimumBytes int

	// rocqDirectives enables the RocqHopper directives that rocqLine adds.
	rocqDirectives bool
}

// newSyntax prepares an empty Go file with a shared output budget.
//
// Takes output (*packageOutput) which supplies shared state or is nil for the default
// file limit.
//
// Takes rocqDirectives (bool) which enables RocqHopper directives in the file.
//
// Returns *syntax which collects the declarations for one file.
func newSyntax(output *packageOutput, rocqDirectives bool) *syntax {
	tree := new(syntax)
	tree.output = output
	tree.rocqDirectives = rocqDirectives
	return tree
}

// fail records the first syntax error.
//
// Takes reason (string) which describes the invalid operation.
func (s *syntax) fail(reason string) {
	if s.err == nil {
		s.err = fmt.Errorf("%w: %s", errSyntax, reason)
	}
}

// ready stops generation after the first error or cancellation.
//
// Returns bool which reports whether the tree can accept more work.
func (s *syntax) ready() bool {
	if s.err == nil {
		s.err = s.interrupted()
	}
	return s.err == nil
}

// reserve accounts for the minimum space an additional syntax item needs.
//
// Takes size (int) which is a lower bound on the formatted bytes of the item.
//
// Returns bool which reports whether another item fits within the budget.
func (s *syntax) reserve(size int) bool {
	if !s.ready() {
		return false
	}
	if !fitsOutput(s.minimumBytes, size, s.limit()) {
		s.err = outputLimitError(neededBytes(s.minimumBytes, size), s.limit())
		return false
	}
	s.minimumBytes += size
	return true
}

// release returns the bytes charged for a declaration removed from the file.
//
// Takes declaration (ast.Decl) which was accepted earlier and is no longer printed.
func (s *syntax) release(declaration ast.Decl) {
	s.minimumBytes = max(0, s.minimumBytes-printedByteFloor(declaration))
}

// accept attaches pending directives to a function or a loop.
//
// Takes node (ast.Node) which receives the directives.
//
// Returns bool which reports whether the caller may add the node to the tree.
func (s *syntax) accept(node ast.Node) bool {
	if !s.reserve(printedByteFloor(node)) {
		return false
	}
	if len(s.pending) == 0 {
		return true
	}
	switch target := node.(type) {
	case *ast.FuncDecl:
		target.Doc = &ast.CommentGroup{List: make([]*ast.Comment, len(s.pending))}
		for index, line := range s.pending {
			target.Doc.List[index] = &ast.Comment{Text: line}
		}
	case *ast.ForStmt, *ast.RangeStmt:
		if s.loopDirectives == nil {
			s.loopDirectives = make(map[ast.Node][]string)
		}
		s.loopDirectives[node] = s.pending
	default:
		s.fail("directive without a function or loop")
		return false
	}
	s.pending = nil
	return true
}

// directive queues one compiler or RocqHopper directive.
//
// Takes line (string) which contains the complete directive.
func (s *syntax) directive(line string) {
	if !s.ready() {
		return
	}
	if (!strings.HasPrefix(line, "//rocq:") && line != noInlineDirective) || strings.ContainsAny(line, "\r\n") {
		s.fail("invalid directive")
		return
	}
	s.pending = append(s.pending, line)
}

// rocqLine queues a //rocq: directive when RocqHopper directives are enabled.
//
// Takes format (string) which supplies the directive format.
// Takes arguments (...any) which supplies the formatting arguments.
func (s *syntax) rocqLine(format string, arguments ...any) {
	if !s.rocqDirectives {
		return
	}
	s.directive("//rocq:" + fmt.Sprintf(format, arguments...))
}

// push opens a nested block unless generation failed or reached the nesting limit.
//
// Takes node (ast.Node) which receives the contents of the block.
func (s *syntax) push(node ast.Node) {
	if s.err != nil {
		return
	}
	if len(s.stack) >= maxOpenBlocks {
		s.fail("too many open blocks")
		return
	}
	s.stack = append(s.stack, node)
}

// top finds the innermost open block.
//
// Returns ast.Node which holds the current block or is nil at file scope.
func (s *syntax) top() ast.Node {
	if len(s.stack) == 0 {
		return nil
	}
	return s.stack[len(s.stack)-1]
}

// end closes the current block and any final switch case inside it.
func (s *syntax) end() {
	if s.err != nil {
		return
	}
	if _, ok := s.top().(*ast.CaseClause); ok {
		s.stack = s.stack[:len(s.stack)-1]
	}
	if len(s.stack) == 0 {
		s.fail("unexpected end of block")
		return
	}
	s.stack = s.stack[:len(s.stack)-1]
}

// registerName rejects conflicting package-level names.
//
// Several files can import the same package. A package declaration cannot share its name
// with an import, even when they appear in different files.
//
// Takes name (string) which identifies a package-level declaration.
// Takes kind (token.Token) which gives the declaration keyword or token.IDENT for a
// predeclared identifier that generated code uses.
func (s *syntax) registerName(name string, kind token.Token) {
	if s.output == nil || s.err != nil {
		return
	}
	if previous, found := s.output.names[name]; found {
		switch {
		case previous == kind && (kind == token.IMPORT || kind == token.IDENT):
			return
		case previous == token.IDENT || kind == token.IDENT:
			s.err = fmt.Errorf("%w: %q shadows a predeclared identifier", errNameCollision, name)
		default:
			s.err = fmt.Errorf("%w: %q (%s and %s)", errNameCollision, name, previous, kind)
		}
		return
	}
	s.output.names[name] = kind
}

// registerMethod rejects a second method with the same name on one type.
//
// Takes receiver (string) which names the receiver type without a pointer.
// Takes name (string) which names the method.
func (s *syntax) registerMethod(receiver, name string) {
	if s.output == nil || s.err != nil {
		return
	}
	key := methodName{receiver: receiver, name: name}
	if _, found := s.output.methods[key]; found {
		s.err = fmt.Errorf("%w: method %s.%s declared twice", errNameCollision, receiver, name)
		return
	}
	s.output.methods[key] = struct{}{}
}

// declare adds a declaration at file scope.
//
// Takes declaration (ast.Decl) which supplies the complete top-level declaration.
func (s *syntax) declare(declaration ast.Decl) {
	if !s.accept(declaration) {
		return
	}
	if len(s.stack) != 0 {
		s.fail("declaration inside a block")
		return
	}
	s.declarations = append(s.declarations, declaration)
}

// group opens a parenthesised declaration group.
//
// Takes kind (token.Token) which selects the declaration keyword.
func (s *syntax) group(kind token.Token) {
	group := &ast.GenDecl{Tok: kind, Lparen: 1}
	s.declare(group)
	s.push(group)
}

// emitVersionLock references [generatedCodeConstant] so compilation fails if the wire
// runtime lacks the required API.
func (s *syntax) emitVersionLock() {
	specification := &ast.ValueSpec{Names: []*ast.Ident{blankID}, Values: expressions(selector(wireID, generatedCodeConstant))}
	s.registerName(blankID.Name, token.CONST)
	s.declare(&ast.GenDecl{Tok: token.CONST, Specs: []ast.Spec{specification}})
}

// valueSpecification adds a named value to the current declaration group.
//
// Takes name (string) which names the constant or variable.
// Takes kind (ast.Expr) which supplies the explicit type or is nil for an inferred type.
// Takes value (ast.Expr) which supplies the initialiser.
func (s *syntax) valueSpecification(name string, kind, value ast.Expr) {
	specification := &ast.ValueSpec{Names: []*ast.Ident{identifier(name)}, Type: kind, Values: expressions(value)}
	if !s.accept(specification) {
		return
	}
	group, ok := s.top().(*ast.GenDecl)
	if !ok {
		s.fail("value outside a declaration group: " + name)
		return
	}
	s.registerName(name, group.Tok)
	group.Specs = append(group.Specs, specification)
}

// typeSpecification declares a Go type or an alias.
//
// Takes name (string) which names the declared type.
// Takes kind (ast.Expr) which supplies the type expression.
// Takes alias (bool) which selects an alias when true.
func (s *syntax) typeSpecification(name string, kind ast.Expr, alias bool) {
	s.registerName(name, token.TYPE)
	specification := &ast.TypeSpec{Name: identifier(name), Type: kind}
	if alias {
		specification.Assign = 1
	}
	s.declare(&ast.GenDecl{Tok: token.TYPE, Specs: []ast.Spec{specification}})
}

// beginType opens a struct or interface declaration for additional members.
//
// Takes name (string) which names the declared type.
// Takes kind (ast.Expr) which supplies the struct or interface to populate.
// Takes alias (bool) which selects an alias when true.
func (s *syntax) beginType(name string, kind ast.Expr, alias bool) {
	s.typeSpecification(name, kind, alias)
	switch node := kind.(type) {
	case *ast.StructType:
		s.push(node.Fields)
	case *ast.InterfaceType:
		s.push(node.Methods)
	default:
		s.fail("expected struct or interface")
	}
}

// member adds a struct field or interface method to the current type.
//
// Takes field (*ast.Field) which supplies the member declaration.
func (s *syntax) member(field *ast.Field) {
	if !s.accept(field) {
		return
	}
	list, ok := s.top().(*ast.FieldList)
	if !ok {
		s.fail("field outside a type")
		return
	}
	list.List = append(list.List, field)
}

// function declares a function or method with a complete body.
//
// Duplicate method names on the same type cause errNameCollision.
//
// Takes name (string) which names the function or method.
// Takes receiver ([]*ast.Field) which declares the receiver or is empty for a function.
// Takes kind (*ast.FuncType) which specifies the parameters and results.
// Takes body (*ast.BlockStmt) which supplies the implementation.
func (s *syntax) function(name string, receiver []*ast.Field, kind *ast.FuncType, body *ast.BlockStmt) {
	declaration := &ast.FuncDecl{Name: identifier(name), Type: kind, Body: body}
	if len(receiver) == 0 {
		s.registerName(name, token.FUNC)
	} else {
		declaration.Recv = &ast.FieldList{List: receiver}
		base := receiver[0].Type
		if pointer, ok := base.(*ast.StarExpr); ok {
			base = pointer.X
		}
		owner, ok := base.(*ast.Ident)
		if !ok {
			s.fail("invalid method receiver for " + name)
			return
		}
		s.registerMethod(owner.Name, name)
	}
	s.declare(declaration)
	if slices.ContainsFunc(body.List, isBlankAssignment) {
		s.blankAssignments = append(s.blankAssignments, declaration)
	}
}

// beginFunction opens the body of a new function or method.
//
// Takes name (string) which names the function or method.
// Takes receiver ([]*ast.Field) which declares the receiver or is empty for a function.
// Takes kind (*ast.FuncType) which specifies the parameters and results.
func (s *syntax) beginFunction(name string, receiver []*ast.Field, kind *ast.FuncType) {
	body := blockOf()
	s.function(name, receiver, kind, body)
	s.push(body)
}

// add appends a statement to the open block or switch case.
//
// Takes statement (ast.Stmt) which supplies the statement to append.
func (s *syntax) add(statement ast.Stmt) {
	if !s.accept(statement) {
		return
	}
	if isBlankAssignment(statement) {
		s.markBlankAssignment()
	}
	switch parent := s.top().(type) {
	case *ast.BlockStmt:
		parent.List = append(parent.List, statement)
	case *ast.CaseClause:
		parent.Body = append(parent.Body, statement)
	default:
		s.fail(fmt.Sprintf("unexpected %T in %T", statement, parent))
	}
}

// markBlankAssignment records that the open function holds an assignment to the blank
// identifier.
func (s *syntax) markBlankAssignment() {
	if len(s.stack) == 0 || len(s.declarations) == 0 {
		return
	}
	function, ok := s.declarations[len(s.declarations)-1].(*ast.FuncDecl)
	if !ok {
		return
	}
	if count := len(s.blankAssignments); count == 0 || s.blankAssignments[count-1] != function {
		s.blankAssignments = append(s.blankAssignments, function)
	}
}

// begin adds a statement and opens its last block or composite literal.
//
// Takes statement (ast.Stmt) which contains the block or literal to populate.
func (s *syntax) begin(statement ast.Stmt) {
	s.add(statement)
	if s.err != nil {
		return
	}
	finder := blockTargetFinder{target: nil}
	ast.Walk(&finder, statement)
	if finder.target == nil {
		s.fail("missing block")
		return
	}
	s.push(finder.target)
}

// cases opens a switch case and closes any previous case.
//
// Takes values (...ast.Expr) which lists the case expressions or is empty for the default
// branch.
func (s *syntax) cases(values ...ast.Expr) {
	if s.err != nil {
		return
	}
	if _, ok := s.top().(*ast.CaseClause); ok {
		s.stack = s.stack[:len(s.stack)-1]
	}
	clause := &ast.CaseClause{List: values}
	s.add(clause)
	s.push(clause)
}

// element appends an element to the current composite literal.
//
// Takes value (ast.Expr) which supplies the element expression.
func (s *syntax) element(value ast.Expr) {
	if !s.reserve(printedByteFloor(value)) {
		return
	}
	parent, ok := s.top().(*ast.CompositeLit)
	if !ok {
		s.fail("element outside a literal")
		return
	}
	parent.Elts = append(parent.Elts, value)
}

// otherwise closes the current branch and opens the next branch in the same chain.
//
// Takes alternative (*ast.IfStmt) which supplies an else-if branch or is nil for an
// unconditional else.
func (s *syntax) otherwise(alternative *ast.IfStmt) {
	s.end()
	size := len("else{}")
	if alternative != nil {
		size = len("else") + printedByteFloor(alternative)
	}
	if !s.reserve(size) {
		return
	}
	var list []ast.Stmt
	switch parent := s.top().(type) {
	case *ast.BlockStmt:
		list = parent.List
	case *ast.CaseClause:
		list = parent.Body
	}
	if len(list) == 0 {
		s.fail("missing branch")
		return
	}
	first, ok := list[len(list)-1].(*ast.IfStmt)
	if !ok {
		s.fail("unexpected else")
		return
	}
	previous := first
	if tail := s.branchTails[first]; tail != nil {
		previous = tail
	}
	if previous.Else != nil {
		s.fail("duplicate else")
		return
	}
	if alternative == nil {
		body := blockOf()
		previous.Else = body
		s.push(body)
		return
	}
	if s.branchTails == nil {
		s.branchTails = make(map[*ast.IfStmt]*ast.IfStmt)
	}
	s.branchTails[first] = alternative
	previous.Else = alternative
	s.push(alternative.Body)
}

// beginCheck opens a temporary block for a validation function.
func (s *syntax) beginCheck() {
	if s.reserve(len("func()error{}")) {
		s.push(blockOf())
	}
}

// endCheck runs the validation block in the initialiser of an if statement.
//
// Takes check (*ast.IfStmt) which tests the error returned by the validation function.
func (s *syntax) endCheck(check *ast.IfStmt) {
	if s.err != nil {
		return
	}
	body, ok := s.top().(*ast.BlockStmt)
	if !ok {
		s.fail("missing validation body")
		return
	}
	s.end()
	s.add(check)
	function := closure(signature(nil, parameters(parameter(identifier("error")))), body)
	check.Init = set(identifier("err"), token.DEFINE, invoke(function))
}

// expression parses a Go expression and records a syntax error on failure.
//
// Takes source (string) which contains the expression text.
//
// Returns ast.Expr which holds the parsed expression or a blank identifier on failure.
func (s *syntax) expression(source string) ast.Expr {
	if token.IsIdentifier(source) {
		return identifier(source)
	}
	if !s.ready() {
		return blankID
	}
	if parsed, ok := s.parsedExpressions[source]; ok {
		return parsed
	}
	result, err := parsePositionlessExpression(source)
	if err != nil {
		s.err = fmt.Errorf("%w: parse expression %q: %w", errSyntax, source, err)
		return blankID
	}
	if s.parsedExpressions == nil {
		s.parsedExpressions = make(map[string]ast.Expr)
	}
	s.parsedExpressions[source] = result
	return result
}

// render prints a complete file with sorted imports and the requested directives.
//
// Takes packageName (string) which names the generated package.
// Takes directives (bool) which enables package verification directives.
// Takes narrowing (bool) which adds the narrowing check when directives are enabled.
//
// Returns []byte which contains the formatted source or is nil on failure.
// Returns error which reports a syntax error, cancellation or an exhausted budget.
func (s *syntax) render(packageName string, directives, narrowing bool) ([]byte, error) {
	if !s.ready() {
		return nil, s.err
	}
	if len(s.stack) != 0 || len(s.pending) != 0 {
		return nil, fmt.Errorf("%w: incomplete file", errSyntax)
	}
	if len(s.blankAssignments) > 0 {
		var counter nameCounter
		for _, function := range s.blankAssignments {
			counter.prune(function)
		}
	}
	s.inlineCallers.annotate(s.declarations)
	file := &ast.File{Name: identifier(packageName), Decls: s.declarations}
	imports, verbatimBytes, hasClosures := s.importsFor(file)
	if len(imports) != 0 {
		file.Decls = append([]ast.Decl{&ast.GenDecl{Tok: token.IMPORT, Specs: imports, Lparen: 1}}, file.Decls...)
	}
	source := sourceBuffer{tree: s, content: bytes.Buffer{}, writes: 0}
	source.content.Grow(min(verbatimBytes*renderedGrowthFactor, s.limit()))
	headerVersion := ""
	if s.output != nil {
		headerVersion = s.output.generatorVersion
	}
	if headerVersion == "" {
		headerVersion = resolveGeneratorVersion("")
	}
	source.text(generatedNotePrefix + headerVersion + generatedNoteSuffix)
	if directives {
		source.text("//rocq:noimport encoding/json,reflect,unsafe scope=direct claim=P-CODEGEN-PERF\n")
		if narrowing {
			source.text("//rocq:no-narrowing package claim=P-CODEGEN-PERF\n")
		}
	}
	if s.err != nil {
		return nil, s.err
	}
	if err := source.print(file, hasClosures); err != nil {
		return nil, err
	}
	return s.finish(&source)
}

// checkNode validates identifiers and counts bytes printed verbatim.
//
// A schema may reuse the name of a built-in function unless the generated package calls
// that function.
//
// Takes node (ast.Node) which supplies the token to inspect.
//
// Returns int which counts the bytes of a literal or identifier, or zero otherwise.
func (s *syntax) checkNode(node ast.Node) int {
	switch literal := node.(type) {
	case *ast.BasicLit:
		return len(literal.Value)
	case *ast.Ident:
		if !token.IsIdentifier(literal.Name) {
			s.err = fmt.Errorf("%w: invalid identifier %q", errSyntax, literal.Name)
			return 0
		}
		return len(literal.Name)
	case *ast.CallExpr:
		if function, ok := literal.Fun.(*ast.Ident); ok {
			switch function.Name {
			case "append", "cap", "clear", "close", "complex", "copy", "delete",
				"imag", "len", "make", "max", "min", "new", "panic", "print",
				"println", "real", "recover":
				s.registerName(function.Name, token.IDENT)
			}
		}
	}
	return 0
}

// importsFor collects sorted imports and checks identifier spelling and source size.
//
// Takes file (*ast.File) which supplies the syntax tree to scan.
//
// Returns []ast.Spec which contains each referenced package once or is nil on failure.
// Returns int which counts the bytes of the identifiers and literals, which the printed
// file holds verbatim.
// Returns bool which reports whether the file contains any function literal.
func (s *syntax) importsFor(file *ast.File) ([]ast.Spec, int, bool) {
	collector := importCollector{
		tree:        s,
		imports:     nil,
		remaining:   s.limit(),
		nodes:       0,
		seen:        [schema.GeneratedGoImportCount]bool{},
		hasClosures: false,
		stopped:     false,
	}
	ast.Walk(&collector, file)
	if collector.stopped || !s.ready() {
		return nil, 0, false
	}
	slices.Sort(collector.imports)
	specifications := make([]ast.Spec, len(collector.imports))
	for index, path := range collector.imports {
		specifications[index] = &ast.ImportSpec{Path: quoted(path)}
	}
	return specifications, s.limit() - collector.remaining, collector.hasClosures
}

// filePositioner assigns monotonic synthetic line positions so go/printer formats a
// generated file in a single pass.
type filePositioner struct {
	// loopDirectives maps loop statements to verification directives.
	loopDirectives map[ast.Node][]string

	// comments collects comment groups in source order for files with loop directives.
	comments []*ast.CommentGroup

	// lines records the byte offset where each synthetic line begins.
	lines []int

	// offset tracks the next free byte offset in the synthetic token.File.
	offset int

	// collectComments enables file.Comments collection and offset gap reservation.
	collectComments bool

	// hasClosures reports whether the file contains any function literals.
	hasClosures bool
}

var (
	// errSyntax identifies an inconsistent generated syntax tree.
	errSyntax = errors.New("invalid generated Go syntax")

	// errNameCollision reports two incompatible declarations in a generated package.
	errNameCollision = errors.New("conflicting generated Go declarations")

	// parseFileSetPool reuses FileSet instances across expression parses.
	parseFileSetPool = sync.Pool{
		New: func() any {
			return token.NewFileSet()
		},
	}

	// nodePositionClearers maps expression node types to functions that clear token
	// positions.
	nodePositionClearers = map[reflect.Type]func(ast.Node){
		reflect.TypeFor[*ast.Ident]():         positionClearer(func(node *ast.Ident) { node.NamePos = token.NoPos }),
		reflect.TypeFor[*ast.BasicLit]():      positionClearer(func(node *ast.BasicLit) { node.ValuePos = token.NoPos }),
		reflect.TypeFor[*ast.BinaryExpr]():    positionClearer(func(node *ast.BinaryExpr) { node.OpPos = token.NoPos }),
		reflect.TypeFor[*ast.UnaryExpr]():     positionClearer(func(node *ast.UnaryExpr) { node.OpPos = token.NoPos }),
		reflect.TypeFor[*ast.StarExpr]():      positionClearer(func(node *ast.StarExpr) { node.Star = token.NoPos }),
		reflect.TypeFor[*ast.ParenExpr]():     positionClearer(func(node *ast.ParenExpr) { node.Lparen, node.Rparen = token.NoPos, token.NoPos }),
		reflect.TypeFor[*ast.IndexExpr]():     positionClearer(func(node *ast.IndexExpr) { node.Lbrack, node.Rbrack = token.NoPos, token.NoPos }),
		reflect.TypeFor[*ast.IndexListExpr](): positionClearer(func(node *ast.IndexListExpr) { node.Lbrack, node.Rbrack = token.NoPos, token.NoPos }),
		reflect.TypeFor[*ast.SliceExpr]():     positionClearer(func(node *ast.SliceExpr) { node.Lbrack, node.Rbrack = token.NoPos, token.NoPos }),
		reflect.TypeFor[*ast.CallExpr](): positionClearer(func(node *ast.CallExpr) {
			node.Lparen, node.Ellipsis, node.Rparen = token.NoPos, token.NoPos, token.NoPos
		}),
		reflect.TypeFor[*ast.CompositeLit]():   positionClearer(func(node *ast.CompositeLit) { node.Lbrace, node.Rbrace = token.NoPos, token.NoPos }),
		reflect.TypeFor[*ast.KeyValueExpr]():   positionClearer(func(node *ast.KeyValueExpr) { node.Colon = token.NoPos }),
		reflect.TypeFor[*ast.TypeAssertExpr](): positionClearer(func(node *ast.TypeAssertExpr) { node.Lparen, node.Rparen = token.NoPos, token.NoPos }),
		reflect.TypeFor[*ast.ArrayType]():      positionClearer(func(node *ast.ArrayType) { node.Lbrack = token.NoPos }),
		reflect.TypeFor[*ast.MapType]():        positionClearer(func(node *ast.MapType) { node.Map = token.NoPos }),
		reflect.TypeFor[*ast.Ellipsis]():       positionClearer(func(node *ast.Ellipsis) { node.Ellipsis = token.NoPos }),
		reflect.TypeFor[*ast.FuncType]():       positionClearer(func(node *ast.FuncType) { node.Func = token.NoPos }),
		reflect.TypeFor[*ast.StructType]():     positionClearer(func(node *ast.StructType) { node.Struct = token.NoPos }),
		reflect.TypeFor[*ast.InterfaceType]():  positionClearer(func(node *ast.InterfaceType) { node.Interface = token.NoPos }),
		reflect.TypeFor[*ast.ChanType]():       positionClearer(func(node *ast.ChanType) { node.Begin, node.Arrow = token.NoPos, token.NoPos }),
		reflect.TypeFor[*ast.FieldList]():      positionClearer(func(node *ast.FieldList) { node.Opening, node.Closing = token.NoPos, token.NoPos }),
	}

	// statementPositioners locates loop directives and nested closure blocks in each
	// container or expression-bearing statement type.
	statementPositioners map[reflect.Type]func(*filePositioner, ast.Stmt)
)

// nextLine allocates one synthetic line with at least width columns.
//
// Takes width (int) which gives the character length placed on the line.
//
// Returns token.Pos which starts the allocated synthetic line.
func (p *filePositioner) nextLine(width int) token.Pos {
	position := token.Pos(1 + p.offset)
	p.lines = append(p.lines, p.offset)
	p.offset += max(width, 1) + 1
	return position
}

// addCommentGroup assigns consecutive synthetic lines to every comment in group.
//
// Takes group (*ast.CommentGroup) which supplies the comment lines, or is nil.
func (p *filePositioner) addCommentGroup(group *ast.CommentGroup) {
	if group == nil || len(group.List) == 0 {
		return
	}
	for _, comment := range group.List {
		comment.Slash = p.nextLine(len(comment.Text))
	}
	if p.collectComments {
		p.comments = append(p.comments, group)
	}
}

// addCommentLines creates a positioned comment group from raw directive lines.
//
// Takes lines ([]string) which supplies the comment lines without trailing newlines.
func (p *filePositioner) addCommentLines(lines []string) {
	if len(lines) == 0 {
		return
	}
	list := make([]*ast.Comment, len(lines))
	for index, text := range lines {
		list[index] = &ast.Comment{Slash: p.nextLine(len(text)), Text: text}
	}
	p.comments = append(p.comments, &ast.CommentGroup{List: list})
}

// reserveNodeBytes leaves room to print a node before the next file-level comment.
//
// Takes node (ast.Node) which supplies the syntax subtree to bound.
func (p *filePositioner) reserveNodeBytes(node ast.Node) {
	if p.collectComments && node != nil {
		p.offset += printedByteBound(node)
	}
}

// positionGenDecl assigns synthetic lines to a generic declaration and its specs.
//
// Takes declaration (*ast.GenDecl) which supplies the declaration to position.
func (p *filePositioner) positionGenDecl(declaration *ast.GenDecl) {
	if declaration.Doc != nil && len(declaration.Doc.List) > 0 {
		p.addCommentGroup(declaration.Doc)
	} else if !declaration.Lparen.IsValid() && len(declaration.Specs) == 1 {
		p.addCommentGroup(specDoc(declaration.Specs[0]))
	}
	declaration.TokPos = p.nextLine(syntheticDeclWidth)
	if !declaration.Lparen.IsValid() && len(declaration.Specs) == 1 {
		switch typed := declaration.Specs[0].(type) {
		case *ast.TypeSpec:
			if typed.Assign.IsValid() {
				typed.Assign = declaration.TokPos
			}
			p.positionTypeExpression(typed.Type, declaration.TokPos)
		case *ast.ValueSpec:
			p.reserveNodeBytes(typed)
		}
		return
	}
	declaration.Lparen = declaration.TokPos + syntheticDelimiterOffset
	for _, specification := range declaration.Specs {
		p.positionSpec(specification)
	}
	declaration.Rparen = p.nextLine(1)
}

// positionSpec assigns synthetic lines to one specification in a grouped declaration.
//
// Takes specification (ast.Spec) which supplies the specification to position.
func (p *filePositioner) positionSpec(specification ast.Spec) {
	switch typed := specification.(type) {
	case *ast.ImportSpec:
		p.addCommentGroup(typed.Doc)
		typed.Path.ValuePos = p.nextLine(len(typed.Path.Value))
		p.reserveNodeBytes(typed)
	case *ast.ValueSpec:
		p.addCommentGroup(typed.Doc)
		if len(typed.Names) > 0 {
			namePos := p.nextLine(len(typed.Names[0].Name))
			typed.Names[0] = &ast.Ident{NamePos: namePos, Name: typed.Names[0].Name}
		}
		p.reserveNodeBytes(typed)
	case *ast.TypeSpec:
		p.addCommentGroup(typed.Doc)
		namePos := p.nextLine(max(len(typed.Name.Name), syntheticDeclWidth))
		typed.Name = &ast.Ident{NamePos: namePos, Name: typed.Name.Name}
		if typed.Assign.IsValid() {
			typed.Assign = namePos
		}
		p.positionTypeExpression(typed.Type, namePos)
	}
}

// positionTypeExpression positions struct and interface braces so empty types stay on one
// line and non-empty types reset the printer's line tracking at their closing brace.
//
// Takes expression (ast.Expr) which supplies the declared type expression.
// Takes basePos (token.Pos) which locates the declaration line.
func (p *filePositioner) positionTypeExpression(expression ast.Expr, basePos token.Pos) {
	switch typed := expression.(type) {
	case *ast.StructType:
		p.positionFieldListBraces(typed.Fields, basePos)
	case *ast.InterfaceType:
		p.positionFieldListBraces(typed.Methods, basePos)
	default:
		p.reserveNodeBytes(expression)
	}
}

// positionFieldListBraces assigns opening and closing brace positions to a struct or
// interface field list.
//
// Takes fields (*ast.FieldList) which holds the fields or methods.
// Takes basePos (token.Pos) which locates the declaration line.
func (p *filePositioner) positionFieldListBraces(fields *ast.FieldList, basePos token.Pos) {
	if fields == nil {
		return
	}
	if len(fields.List) == 0 {
		fields.Opening = basePos + 1
		fields.Closing = basePos + 2
		p.reserveNodeBytes(fields)
		return
	}
	fields.Opening = basePos + 1
	p.reserveNodeBytes(fields)
	fields.Closing = p.nextLine(1)
}

// positionFuncDecl assigns synthetic lines to a function declaration and its body.
//
// Takes declaration (*ast.FuncDecl) which supplies the function to position.
func (p *filePositioner) positionFuncDecl(declaration *ast.FuncDecl) {
	p.addCommentGroup(declaration.Doc)
	funcPos := p.nextLine(syntheticDeclWidth)
	declaration.Type.Func = funcPos
	braceOffset := syntheticDelimiterOffset
	if p.collectComments {
		extra := printedHeaderBound(declaration)
		p.offset += extra
		braceOffset += extra
	}
	if declaration.Body != nil {
		p.positionBlock(declaration.Body, funcPos+token.Pos(braceOffset))
	}
}

// positionBlock positions a function or closure body so its braces sit on distinct lines.
//
// Takes body (*ast.BlockStmt) which supplies the block to position.
// Takes openPos (token.Pos) which locates the opening brace.
func (p *filePositioner) positionBlock(body *ast.BlockStmt, openPos token.Pos) {
	body.Lbrace = openPos
	if p.collectComments || p.hasClosures {
		p.positionStatements(body.List)
	}
	body.Rbrace = p.nextLine(1)
}

// positionStatements walks statements to position loop directives and closure blocks.
//
// Takes list ([]ast.Stmt) which supplies the statements in source order.
func (p *filePositioner) positionStatements(list []ast.Stmt) {
	for _, statement := range list {
		p.positionStatement(statement)
	}
}

// positionStatement positions directives on loops and blocks on nested closures.
//
// Takes statement (ast.Stmt) which supplies the statement to inspect.
func (p *filePositioner) positionStatement(statement ast.Stmt) {
	if apply := statementPositioners[reflect.TypeOf(statement)]; apply != nil {
		apply(p, statement)
		return
	}
	p.reserveNodeBytes(statement)
}

// positionForStmt places loop directives, the for header and the loop body.
//
// Takes statement (*ast.ForStmt) which supplies the loop to inspect.
func (p *filePositioner) positionForStmt(statement *ast.ForStmt) {
	if lines := p.loopDirectives[statement]; len(lines) > 0 {
		p.addCommentLines(lines)
		statement.For = p.nextLine(syntheticLoopWidth)
	}
	p.reserveNodeBytes(statement.Init)
	p.reserveNodeBytes(statement.Cond)
	p.reserveNodeBytes(statement.Post)
	p.positionStatements(statement.Body.List)
}

// positionRangeStmt positions directives, header bytes and body statements of a range
// loop.
//
// Takes statement (*ast.RangeStmt) which supplies the loop to inspect.
func (p *filePositioner) positionRangeStmt(statement *ast.RangeStmt) {
	if lines := p.loopDirectives[statement]; len(lines) > 0 {
		p.addCommentLines(lines)
		statement.For = p.nextLine(syntheticLoopWidth)
	}
	p.reserveNodeBytes(statement.Key)
	p.reserveNodeBytes(statement.Value)
	p.reserveNodeBytes(statement.X)
	p.positionStatements(statement.Body.List)
}

// positionIfStmt positions initialiser, condition and branches of an if statement.
//
// Takes statement (*ast.IfStmt) which supplies the branch statement to inspect.
func (p *filePositioner) positionIfStmt(statement *ast.IfStmt) {
	if statement.Init != nil {
		p.positionStatement(statement.Init)
	}
	p.reserveNodeBytes(statement.Cond)
	p.positionStatements(statement.Body.List)
	if statement.Else != nil {
		p.positionStatement(statement.Else)
	}
}

// positionCaseClause positions case expressions and body statements of a switch clause.
//
// Takes clause (*ast.CaseClause) which supplies the switch case to inspect.
func (p *filePositioner) positionCaseClause(clause *ast.CaseClause) {
	for _, item := range clause.List {
		p.reserveNodeBytes(item)
	}
	p.positionStatements(clause.Body)
}

// positionExpressionListClosures positions braces for closures in an expression list.
//
// Takes expressions ([]ast.Expr) which supplies the expressions to inspect.
func (p *filePositioner) positionExpressionListClosures(expressions []ast.Expr) {
	for _, value := range expressions {
		p.positionExpressionClosures(value)
	}
}

// positionExpressionClosures positions block braces for closures embedded in calls,
// returns and composite literals.
//
// Takes expression (ast.Expr) which may be or contain a function literal.
func (p *filePositioner) positionExpressionClosures(expression ast.Expr) {
	switch typed := expression.(type) {
	case *ast.FuncLit:
		p.positionBlock(typed.Body, p.nextLine(1))
	case *ast.CallExpr:
		if typed.Ellipsis.IsValid() && len(p.lines) > 0 {
			typed.Ellipsis = token.Pos(p.lines[len(p.lines)-1] + 1)
		}
		p.positionExpressionClosures(typed.Fun)
		for _, argument := range typed.Args {
			p.positionExpressionClosures(argument)
		}
	case *ast.CompositeLit:
		for _, element := range typed.Elts {
			p.positionExpressionClosures(element)
		}
	case *ast.KeyValueExpr:
		p.positionExpressionClosures(typed.Value)
	}
}

// blockTargetFinder locates the last block or composite literal inside a statement.
type blockTargetFinder struct {
	// target stores the most recently visited block or composite literal.
	target ast.Node
}

// Visit records the last block or composite literal in traversal order.
//
// Takes node (ast.Node) which is the syntax node being inspected.
//
// Returns ast.Visitor which continues traversal into child nodes.
func (f *blockTargetFinder) Visit(node ast.Node) ast.Visitor {
	switch node.(type) {
	case *ast.BlockStmt, *ast.CompositeLit:
		f.target = node
	}
	return f
}

// importCollector checks identifiers and tracks imports, verbatim bytes and function
// literals.
type importCollector struct {
	// tree validates identifiers and registers referenced package names.
	tree *syntax

	// imports collects each referenced import path once.
	imports []string

	// remaining tracks the remaining verbatim byte budget.
	remaining int

	// nodes counts visited AST nodes for periodic cancellation checks.
	nodes uint

	// seen records which entries of schema.GeneratedGoImportIndex were added.
	seen [schema.GeneratedGoImportCount]bool

	// hasClosures records whether any *ast.FuncLit appears in the file.
	hasClosures bool

	// stopped halts traversal after an error, cancellation or budget overrun.
	stopped bool
}

// Visit validates one node, updates the verbatim byte count and records any import.
//
// Takes node (ast.Node) which is the syntax node being inspected.
//
// Returns ast.Visitor which continues traversal until an error or budget overrun occurs.
func (c *importCollector) Visit(node ast.Node) ast.Visitor {
	if node == nil || c.stopped {
		return nil
	}
	if c.nodes&cancelCheckMask == 0 && !c.tree.ready() {
		c.stopped = true
		return nil
	}
	c.nodes++
	c.remaining -= c.tree.checkNode(node)
	if c.tree.err != nil {
		c.stopped = true
		return nil
	}
	if c.remaining < 0 {
		c.tree.err = outputLimitError(neededBytes(c.tree.limit(), -c.remaining), c.tree.limit())
		c.stopped = true
		return nil
	}
	switch typed := node.(type) {
	case *ast.SelectorExpr:
		base, ok := typed.X.(*ast.Ident)
		if !ok {
			return c
		}
		if index, found := schema.GeneratedGoImportIndex(base.Name); found && !c.seen[index] {
			c.seen[index] = true
			c.tree.registerName(base.Name, token.IMPORT)
			c.imports = append(c.imports, schema.GeneratedGoImportByIndex(index).Path)
		}
	case *ast.FuncLit:
		c.hasClosures = true
	case *ast.CallExpr:
		if typed.Ellipsis.IsValid() {
			c.hasClosures = true
		}
	}
	return c
}

// print formats the generated Go syntax tree in a single printer pass.
//
// Takes file (*ast.File) which supplies the generated syntax tree.
// Takes hasClosures (bool) which reports whether function bodies contain closures.
//
// Returns error which reports a printing or budget failure.
func (b *sourceBuffer) print(file *ast.File, hasClosures bool) error {
	positions := positionFile(file, b.tree.loopDirectives, hasClosures)
	configuration := printer.Config{Mode: printer.UseSpaces | printer.TabIndent, Tabwidth: printerTabWidth, Indent: 0}
	if err := configuration.Fprint(b, positions, file); err != nil {
		return fmt.Errorf("print Go file: %w", err)
	}
	return nil
}

// positionFile assigns monotonic synthetic positions to file and builds its FileSet.
//
// Takes file (*ast.File) which supplies the generated syntax tree.
// Takes loopDirectives (map[ast.Node][]string) which maps loops to directive lines.
// Takes hasClosures (bool) which reports whether function bodies contain closures.
//
// Returns *token.FileSet which holds the single synthetic token.File for file.
func positionFile(file *ast.File, loopDirectives map[ast.Node][]string, hasClosures bool) *token.FileSet {
	positioner := filePositioner{
		loopDirectives:  loopDirectives,
		comments:        nil,
		lines:           make([]int, 0, len(file.Decls)*syntheticLinesPerDecl+syntheticLinesPerDecl),
		offset:          0,
		collectComments: len(loopDirectives) > 0,
		hasClosures:     hasClosures,
	}
	file.Package = positioner.nextLine(max(len(file.Name.Name)+syntheticDeclWidth, syntheticDeclWidth))
	for _, declaration := range file.Decls {
		switch typed := declaration.(type) {
		case *ast.GenDecl:
			positioner.positionGenDecl(typed)
		case *ast.FuncDecl:
			positioner.positionFuncDecl(typed)
		}
	}
	if positioner.collectComments {
		file.Comments = positioner.comments
	} else {
		file.Comments = nil
	}
	fileSet := token.NewFileSet()
	tokenFile := fileSet.AddFile("", 1, positioner.offset)
	tokenFile.SetLines(positioner.lines)
	return fileSet
}

// printedHeaderBound returns an upper bound in bytes for a function's signature header.
//
// Takes declaration (*ast.FuncDecl) which supplies the function signature.
//
// Returns int which strictly exceeds the formatted header byte length.
func printedHeaderBound(declaration *ast.FuncDecl) int {
	total := syntheticNodeOverhead + len(declaration.Name.Name)
	if declaration.Recv != nil {
		total += printedByteBound(declaration.Recv)
	}
	if declaration.Type != nil {
		total += printedByteBound(declaration.Type)
	}
	return total
}

// printedByteBound estimates an upper bound on the formatted size of a node.
//
// Takes node (ast.Node) which supplies the syntax subtree to bound.
//
// Returns int which strictly exceeds the formatted byte length of node.
func printedByteBound(node ast.Node) int {
	total := syntheticNodeOverhead
	for current := range ast.Preorder(node) {
		total += syntheticNodeOverhead
		switch typed := current.(type) {
		case *ast.Ident:
			total += len(typed.Name)
		case *ast.BasicLit:
			total += len(typed.Value)
		}
	}
	return total
}

// printedByteFloor estimates the minimum formatted size of a syntax subtree.
//
// The estimate excludes optional whitespace and blank assignments that may disappear
// before printing.
//
// Takes node (ast.Node) which supplies the syntax subtree to measure.
//
// Returns int which does not exceed the formatted byte length of node.
func printedByteFloor(node ast.Node) int {
	total := 0
	ast.Inspect(node, func(current ast.Node) bool {
		if statement, ok := current.(ast.Stmt); ok && isBlankAssignment(statement) {
			return false
		}
		total += nodeByteFloor(current)
		return true
	})
	return total
}

// nodeByteFloor counts the minimum bytes a node contributes beyond its children.
//
// Takes node (ast.Node) which is one node of a syntax tree, or nil.
//
// Returns int which gives the byte count, or zero for nil or an uncounted node.
//
//revive:disable:cyclomatic
//rocq:nopanic claim=P-CODEGEN-BUDGET
//rocq:ensures result >= 0 claim=P-CODEGEN-BUDGET
func nodeByteFloor(node ast.Node) int {
	switch typed := node.(type) {
	case *ast.Ident:
		return len(typed.Name)
	case *ast.BasicLit:
		return len(typed.Value)
	case *ast.CallExpr:
		return len("()") + max(0, len(typed.Args)-1)
	case *ast.BinaryExpr:
		return len(typed.Op.String())
	case *ast.UnaryExpr:
		return len(typed.Op.String())
	case *ast.AssignStmt:
		return len(typed.Tok.String())
	case *ast.GenDecl:
		return len(typed.Tok.String())
	case *ast.BranchStmt:
		return len(typed.Tok.String())
	case *ast.SelectorExpr, *ast.StarExpr, *ast.KeyValueExpr:
		return 1
	case *ast.ParenExpr, *ast.IndexExpr, *ast.CompositeLit, *ast.BlockStmt, *ast.FuncType, *ast.ArrayType, *ast.IfStmt, *ast.IncDecStmt:
		return len("{}")
	case *ast.SliceExpr, *ast.ForStmt, *ast.TypeAssertExpr:
		return len("for")
	case *ast.FuncDecl, *ast.FuncLit:
		return len("func")
	case *ast.CaseClause:
		return len("case:")
	case *ast.ReturnStmt, *ast.SwitchStmt:
		return len("return")
	case *ast.RangeStmt:
		return len("for range")
	case *ast.StructType:
		return len("struct{}")
	case *ast.MapType:
		return len("map[]")
	case *ast.InterfaceType:
		return len("interface{}")
	}
	return 0
}

// specDoc returns the doc comment group attached to a single specification, if any.
//
// Takes specification (ast.Spec) which may carry a doc comment.
//
// Returns *ast.CommentGroup which holds the specification's doc comment or is nil.
func specDoc(specification ast.Spec) *ast.CommentGroup {
	switch typed := specification.(type) {
	case *ast.ValueSpec:
		return typed.Doc
	case *ast.TypeSpec:
		return typed.Doc
	case *ast.ImportSpec:
		return typed.Doc
	default:
		return nil
	}
}

// parsePositionlessExpression parses a Go expression and clears its token positions so
// cached nodes can use synthetic file positions.
//
// Takes source (string) which contains the Go expression.
//
// Returns ast.Expr which holds the parsed expression with zeroed token positions.
// Returns error which reports a syntax error in source.
func parsePositionlessExpression(source string) (ast.Expr, error) {
	fileSet, ok := parseFileSetPool.Get().(*token.FileSet)
	if !ok {
		fileSet = token.NewFileSet()
	}
	baseBefore := fileSet.Base()
	result, err := parser.ParseExprFrom(fileSet, "", source, parser.SkipObjectResolution)
	if file := fileSet.File(token.Pos(baseBefore)); file != nil {
		fileSet.RemoveFile(file)
	}
	if fileSet.Base() < maxParseFileSetBase {
		parseFileSetPool.Put(fileSet)
	}
	if err != nil {
		return nil, err
	}
	clearExpressionPositions(result)
	return result, nil
}

// positionClearer adapts a typed position-clearing callback for nodePositionClearers.
//
// Takes reset (func(T)) which zeroes token positions on a concrete ast.Node.
//
// Returns func(ast.Node) which applies reset when node matches T.
func positionClearer[T ast.Node](reset func(T)) func(ast.Node) {
	return func(node ast.Node) {
		if typed, ok := node.(T); ok {
			reset(typed)
		}
	}
}

// statementPositioner adapts a handler for one statement type to accept ast.Stmt.
//
// Takes apply (func(*filePositioner, T)) which positions a concrete ast.Stmt.
//
// Returns func(*filePositioner, ast.Stmt) which calls apply when statement matches T.
func statementPositioner[T ast.Stmt](apply func(*filePositioner, T)) func(*filePositioner, ast.Stmt) {
	return func(positioner *filePositioner, statement ast.Stmt) {
		if typed, ok := statement.(T); ok {
			apply(positioner, typed)
		}
	}
}

func init() {
	statementPositioners = map[reflect.Type]func(*filePositioner, ast.Stmt){
		reflect.TypeFor[*ast.ForStmt]():   statementPositioner((*filePositioner).positionForStmt),
		reflect.TypeFor[*ast.RangeStmt](): statementPositioner((*filePositioner).positionRangeStmt),
		reflect.TypeFor[*ast.IfStmt]():    statementPositioner((*filePositioner).positionIfStmt),
		reflect.TypeFor[*ast.BlockStmt](): statementPositioner(func(p *filePositioner, s *ast.BlockStmt) { p.positionStatements(s.List) }),
		reflect.TypeFor[*ast.SwitchStmt](): statementPositioner(func(p *filePositioner, s *ast.SwitchStmt) {
			p.reserveNodeBytes(s.Init)
			p.reserveNodeBytes(s.Tag)
			p.positionStatements(s.Body.List)
		}),
		reflect.TypeFor[*ast.TypeSwitchStmt](): statementPositioner(func(p *filePositioner, s *ast.TypeSwitchStmt) {
			p.reserveNodeBytes(s.Init)
			p.reserveNodeBytes(s.Assign)
			p.positionStatements(s.Body.List)
		}),
		reflect.TypeFor[*ast.SelectStmt]():  statementPositioner(func(p *filePositioner, s *ast.SelectStmt) { p.positionStatements(s.Body.List) }),
		reflect.TypeFor[*ast.CaseClause]():  statementPositioner((*filePositioner).positionCaseClause),
		reflect.TypeFor[*ast.CommClause]():  statementPositioner(func(p *filePositioner, s *ast.CommClause) { p.reserveNodeBytes(s.Comm); p.positionStatements(s.Body) }),
		reflect.TypeFor[*ast.LabeledStmt](): statementPositioner(func(p *filePositioner, s *ast.LabeledStmt) { p.reserveNodeBytes(s.Label); p.positionStatement(s.Stmt) }),
		reflect.TypeFor[*ast.AssignStmt](): statementPositioner(func(p *filePositioner, s *ast.AssignStmt) {
			p.reserveNodeBytes(s)
			p.positionExpressionListClosures(s.Rhs)
		}),
		reflect.TypeFor[*ast.ReturnStmt](): statementPositioner(func(p *filePositioner, s *ast.ReturnStmt) {
			p.reserveNodeBytes(s)
			p.positionExpressionListClosures(s.Results)
		}),
		reflect.TypeFor[*ast.ExprStmt]():  statementPositioner(func(p *filePositioner, s *ast.ExprStmt) { p.reserveNodeBytes(s); p.positionExpressionClosures(s.X) }),
		reflect.TypeFor[*ast.DeferStmt](): statementPositioner(func(p *filePositioner, s *ast.DeferStmt) { p.reserveNodeBytes(s); p.positionExpressionClosures(s.Call) }),
		reflect.TypeFor[*ast.GoStmt]():    statementPositioner(func(p *filePositioner, s *ast.GoStmt) { p.reserveNodeBytes(s); p.positionExpressionClosures(s.Call) }),
	}
}

// clearExpressionPositions resets every token.Pos inside expression to token.NoPos.
//
// Takes expression (ast.Expr) which supplies the freshly parsed expression tree.
func clearExpressionPositions(expression ast.Expr) {
	ast.Inspect(expression, func(node ast.Node) bool {
		if reset := nodePositionClearers[reflect.TypeOf(node)]; reset != nil {
			reset(node)
		}
		return true
	})
}
