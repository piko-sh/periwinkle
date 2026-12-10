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
)

// nameCounter counts declarations and reads outside assignments to the blank identifier.
//
// Shared identifier nodes can serve different roles at each use. Ignoring ambiguous reads
// may retain a redundant assignment but keeps generated locals in use.
type nameCounter struct {
	// parameters lists receiver, parameter and named result names.
	parameters map[string]bool

	// declared counts the declarations of each name.
	declared map[string]int

	// used counts the reads of each name.
	used map[string]int
}

// Visit counts declarations and uses of names in a syntax node.
//
// Takes node (ast.Node) which is the node to count.
//
// Returns ast.Visitor which is c when children should be visited, or nil otherwise.
func (c *nameCounter) Visit(node ast.Node) ast.Visitor {
	switch typed := node.(type) {
	case *ast.AssignStmt:
		c.visitAssignment(typed)
	case *ast.IncDecStmt:
		c.target(typed.X, false)
	case *ast.ValueSpec:
		c.declare(typed.Names)
		c.walkExpression(typed.Type)
		for _, value := range typed.Values {
			c.walkExpression(value)
		}
	case *ast.RangeStmt:
		define := typed.Tok == token.DEFINE
		c.target(typed.Key, define)
		c.target(typed.Value, define)
		c.walkExpression(typed.X)
		c.walk(typed.Body)
	case *ast.Field:
		c.declare(typed.Names)
		c.walkExpression(typed.Type)
	case *ast.SelectorExpr:
		c.walkExpression(typed.X)
	case *ast.KeyValueExpr:
		c.visitKeyValue(typed)
	case *ast.LabeledStmt:
		c.walk(typed.Stmt)
	case *ast.BranchStmt:
	case *ast.Ident:
		c.used[typed.Name]++
		return c
	default:
		return c
	}
	return nil
}

// reset clears the name counts for the next function.
func (c *nameCounter) reset() {
	if c.parameters == nil {
		c.parameters = make(map[string]bool)
		c.declared = make(map[string]int)
		c.used = make(map[string]int)
		return
	}
	clear(c.parameters)
	clear(c.declared)
	clear(c.used)
}

// prune removes redundant assignments to the blank identifier from one function.
//
// An unshadowed parameter, receiver or named result needs no assignment. A local name
// must have exactly one declaration and a separate read so the read cannot refer to a
// different variable.
//
// Takes function (*ast.FuncDecl) which holds the assignments to prune.
func (c *nameCounter) prune(function *ast.FuncDecl) {
	if function.Body == nil {
		return
	}
	c.reset()
	c.addFieldParameters(function.Recv)
	c.addFieldParameters(function.Type.Params)
	c.addFieldParameters(function.Type.Results)
	c.walk(function.Body)
	pruner := blankPruner{counter: c}
	ast.Walk(&pruner, function.Body)
}

// addFieldParameters records every named field from list as a function parameter.
//
// Takes list (*ast.FieldList) which declares receiver, parameter or result names, or nil.
func (c *nameCounter) addFieldParameters(list *ast.FieldList) {
	if list == nil {
		return
	}
	for _, field := range list.List {
		for _, name := range field.Names {
			c.parameters[name.Name] = true
		}
	}
}

// keep reports whether a name still needs an assignment to the blank identifier.
//
// Takes name (string) which identifies the referenced variable.
//
// Returns bool which is true when removing the blank assignment could make name unused.
func (c *nameCounter) keep(name string) bool {
	if c.parameters[name] {
		return c.declared[name] != 0
	}
	return c.declared[name] != 1 || c.used[name] == 0
}

// walk counts the names under node.
//
// Takes node (ast.Node) which is the subtree to scan, or nil.
func (c *nameCounter) walk(node ast.Node) {
	if node != nil {
		ast.Walk(c, node)
	}
}

// walkExpression counts the names under expression.
//
// Takes expression (ast.Expr) which is the subtree to scan, or nil.
func (c *nameCounter) walkExpression(expression ast.Expr) {
	if expression != nil {
		ast.Walk(c, expression)
	}
}

// target counts one left-hand target expression of an assignment or range statement.
//
// Takes expression (ast.Expr) which is the assigned target, or nil.
// Takes define (bool) which reports whether the assignment declares plain names.
func (c *nameCounter) target(expression ast.Expr, define bool) {
	if expression == nil {
		return
	}
	name, ok := expression.(*ast.Ident)
	switch {
	case ok && define:
		c.declared[name.Name]++
	case !ok:
		c.walkExpression(expression)
	}
}

// targets counts the left-hand side of an assignment.
//
// Takes expressions ([]ast.Expr) which lists the assigned expressions.
// Takes define (bool) which reports whether the assignment declares plain names.
func (c *nameCounter) targets(expressions []ast.Expr, define bool) {
	for _, target := range expressions {
		c.target(target, define)
	}
}

// declare counts the names that a specification or field declares.
//
// Takes names ([]*ast.Ident) which lists the declared names.
func (c *nameCounter) declare(names []*ast.Ident) {
	for _, name := range names {
		c.declared[name.Name]++
	}
}

// visitAssignment counts an assignment, other than one to the blank identifier only.
//
// Takes assignment (*ast.AssignStmt) which is the assignment to count.
func (c *nameCounter) visitAssignment(assignment *ast.AssignStmt) {
	if isBlankAssignment(assignment) {
		return
	}
	c.targets(assignment.Lhs, assignment.Tok == token.DEFINE)
	for _, value := range assignment.Rhs {
		c.walkExpression(value)
	}
}

// visitKeyValue counts a literal element and skips bare keys that may name struct fields.
//
// Takes element (*ast.KeyValueExpr) which is the element to count.
func (c *nameCounter) visitKeyValue(element *ast.KeyValueExpr) {
	if _, ok := element.Key.(*ast.Ident); !ok {
		c.walkExpression(element.Key)
	}
	c.walkExpression(element.Value)
}

// blankPruner removes redundant assignments to the blank identifier.
type blankPruner struct {
	// counter supplies the keep predicate for the current function.
	counter *nameCounter
}

// Visit removes redundant blank assignments from statement blocks.
//
// Takes node (ast.Node) which is the syntax node being visited.
//
// Returns ast.Visitor which is p so nested blocks are visited.
func (p *blankPruner) Visit(node ast.Node) ast.Visitor {
	switch block := node.(type) {
	case *ast.BlockStmt:
		block.List = pruneStatementList(block.List, p.counter)
	case *ast.CaseClause:
		block.Body = pruneStatementList(block.Body, p.counter)
	case *ast.CommClause:
		block.Body = pruneStatementList(block.Body, p.counter)
	}
	return p
}

// isBlankAssignment reports whether a statement assigns only identifiers to blanks.
//
// Takes statement (ast.Stmt) which is the statement to inspect.
//
// Returns bool which reports whether the statement is such an assignment.
//
//rocq:nopanic claim=P-CODEGEN-BLANK
//rocq:allocates 0 claim=P-CODEGEN-BLANK
func isBlankAssignment(statement ast.Stmt) bool {
	assignment, ok := statement.(*ast.AssignStmt)
	if !ok || assignment.Tok != token.ASSIGN || len(assignment.Lhs) != len(assignment.Rhs) {
		return false
	}
	for index, target := range assignment.Lhs {
		if name, isName := target.(*ast.Ident); !isName || name.Name != blankID.Name {
			return false
		}
		if _, isName := assignment.Rhs[index].(*ast.Ident); !isName {
			return false
		}
	}
	return true
}

// pruneStatementList rewrites the blank assignments of one statement list.
//
// Takes statements ([]ast.Stmt) which is the list to rewrite in place.
// Takes counter (*nameCounter) which reports whether a name still needs its blank
// assignment.
//
// Returns []ast.Stmt which holds the statements left.
func pruneStatementList(statements []ast.Stmt, counter *nameCounter) []ast.Stmt {
	output := statements[:0]
	for _, statement := range statements {
		assignment, ok := statement.(*ast.AssignStmt)
		if !ok || !isBlankAssignment(assignment) {
			output = append(output, statement)
			continue
		}
		var left, right []ast.Expr
		for index, value := range assignment.Rhs {
			if name, isName := value.(*ast.Ident); isName && counter.keep(name.Name) {
				left = append(left, assignment.Lhs[index])
				right = append(right, value)
			}
		}
		if len(right) != 0 {
			output = append(output, &ast.AssignStmt{Lhs: left, Tok: token.ASSIGN, Rhs: right})
		}
	}
	clear(statements[len(output):])
	return output
}
