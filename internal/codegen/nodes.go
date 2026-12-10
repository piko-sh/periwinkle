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
	"go/ast"
	"go/token"
	"strconv"
)

// identifier builds an unbound Go identifier.
//
// Files may share positionless identifiers. Treat them as immutable.
//
// Takes name (string) which supplies the identifier spelling.
//
// Returns *ast.Ident which holds the identifier without a source position.
func identifier(name string) *ast.Ident { return ast.NewIdent(name) }

// selector selects a field or a package member.
//
// Takes base (ast.Expr) which supplies the base expression.
// Takes name (string) which supplies the unqualified name.
//
// Returns *ast.SelectorExpr which selects the named member.
func selector(base ast.Expr, name string) *ast.SelectorExpr {
	return &ast.SelectorExpr{X: base, Sel: identifier(name)}
}

// expressions collects operands in source order.
//
// Takes values (...ast.Expr) which lists the expressions in source order.
//
// Returns []ast.Expr which shares the input slice's backing array.
func expressions(values ...ast.Expr) []ast.Expr { return values }

// literalOf builds a literal from its Go spelling.
//
// Takes kind (token.Token) which selects the Go token.
// Takes text (string) which supplies the literal text.
//
// Returns *ast.BasicLit which pairs the token kind with its spelling.
func literalOf(kind token.Token, text string) *ast.BasicLit {
	return &ast.BasicLit{Kind: kind, Value: text}
}

// quoted quotes text as a Go string literal.
//
// Takes text (string) which supplies the literal text.
//
// Returns *ast.BasicLit which contains the escaped string.
func quoted(text string) *ast.BasicLit { return literalOf(token.STRING, strconv.Quote(text)) }

// integer writes a decimal integer literal.
//
// Takes value (T) which supplies the number to represent.
//
// Returns *ast.BasicLit which contains the decimal spelling.
func integer[T ~int | ~uint | ~int8 | ~uint8 | ~int16 | ~uint16 | ~int32 | ~uint32 | ~int64 | ~uint64](value T) *ast.BasicLit {
	if value < 0 {
		return literalOf(token.INT, strconv.FormatInt(int64(value), 10))
	}
	return literalOf(token.INT, strconv.FormatUint(uint64(value), 10))
}

// hexInteger writes a hexadecimal integer with sixteen digits.
//
// Takes value (uint64) which supplies the unsigned number to represent.
//
// Returns *ast.BasicLit which contains the hexadecimal spelling.
func hexInteger(value uint64) *ast.BasicLit {
	return literalOf(token.INT, fmt.Sprintf("0x%016x", value))
}

// parenthesised groups an expression explicitly.
//
// Takes value (ast.Expr) which supplies the operand.
//
// Returns *ast.ParenExpr which retains the explicit grouping.
func parenthesised(value ast.Expr) *ast.ParenExpr { return &ast.ParenExpr{X: value} }

// pointerTo builds a pointer type or a dereference.
//
// Takes value (ast.Expr) which supplies the operand.
//
// Returns *ast.StarExpr which applies the star operator.
func pointerTo(value ast.Expr) *ast.StarExpr { return &ast.StarExpr{X: value} }

// invoke calls a function with the supplied arguments.
//
// Takes function (ast.Expr) which identifies the function to call.
// Takes arguments (...ast.Expr) which supplies arguments in call order.
//
// Returns *ast.CallExpr which passes the arguments in order.
func invoke(function ast.Expr, arguments ...ast.Expr) *ast.CallExpr {
	return &ast.CallExpr{Fun: function, Args: arguments}
}

// spreadCall expands the final slice into variadic arguments.
//
// Takes function (ast.Expr) which identifies the function to call.
// Takes arguments (...ast.Expr) which supplies arguments in call order.
//
// Returns *ast.CallExpr which expands the last argument.
func spreadCall(function ast.Expr, arguments ...ast.Expr) *ast.CallExpr {
	return &ast.CallExpr{Fun: function, Args: arguments, Ellipsis: 1}
}

// indexed selects an element at an index.
//
// Takes base (ast.Expr) which supplies the base expression.
// Takes index (ast.Expr) which selects an element.
//
// Returns *ast.IndexExpr which selects the indexed element.
func indexed(base, index ast.Expr) *ast.IndexExpr { return &ast.IndexExpr{X: base, Index: index} }

// specialise instantiates a generic type or function.
//
// Takes base (ast.Expr) which supplies the base expression.
// Takes indices (...ast.Expr) which lists the type arguments.
//
// Returns *ast.IndexListExpr which applies the type arguments in order.
func specialise(base ast.Expr, indices ...ast.Expr) *ast.IndexListExpr {
	return &ast.IndexListExpr{X: base, Indices: indices}
}

// sliceOf builds a slice expression with an optional capacity bound.
//
// Takes base (ast.Expr) which supplies the base expression.
// Takes low (ast.Expr) which gives the inclusive lower bound or nil to omit it.
// Takes high (ast.Expr) which gives the exclusive upper bound or nil to omit it.
// Takes maximum (...ast.Expr) which supplies the optional capacity bound.
//
// Returns *ast.SliceExpr which includes a capacity bound when supplied.
func sliceOf(base, low, high ast.Expr, maximum ...ast.Expr) *ast.SliceExpr {
	result := &ast.SliceExpr{X: base, Low: low, High: high}
	if len(maximum) > 0 {
		result.Slice3 = true
		result.Max = maximum[0]
	}
	return result
}

// unary applies a prefix operator.
//
// Takes operator (token.Token) which selects the Go operation.
// Takes value (ast.Expr) which supplies the operand.
//
// Returns *ast.UnaryExpr which applies the operator to its operand.
func unary(operator token.Token, value ast.Expr) *ast.UnaryExpr {
	return &ast.UnaryExpr{Op: operator, X: value}
}

// binaryExpression combines two operands with a Go operator.
//
// Takes left (ast.Expr) which supplies the left operand.
// Takes operator (token.Token) which selects the Go operation.
// Takes right (ast.Expr) which supplies the right operand.
//
// Returns *ast.BinaryExpr which applies the operator to both operands.
func binaryExpression(left ast.Expr, operator token.Token, right ast.Expr) *ast.BinaryExpr {
	return &ast.BinaryExpr{X: left, Op: operator, Y: right}
}

// arrayOf builds an array or slice type.
//
// Takes length (ast.Expr) which gives the array length or nil for a slice.
// Takes element (ast.Expr) which describes the element type.
//
// Returns *ast.ArrayType which describes a slice when the length is nil.
func arrayOf(length, element ast.Expr) *ast.ArrayType {
	return &ast.ArrayType{Len: length, Elt: element}
}

// mapOf builds a map type.
//
// Takes key (ast.Expr) which supplies the key expression.
// Takes value (ast.Expr) which specifies the map value type.
//
// Returns *ast.MapType which pairs the key and value types.
func mapOf(key, value ast.Expr) *ast.MapType { return &ast.MapType{Key: key, Value: value} }

// structOf declares an anonymous struct.
//
// Takes fields ([]*ast.Field) which lists the fields in declaration order.
//
// Returns *ast.StructType which contains the supplied fields.
func structOf(fields []*ast.Field) *ast.StructType {
	return &ast.StructType{Fields: &ast.FieldList{List: fields}}
}

// interfaceOf declares an interface.
//
// Takes methods ([]*ast.Field) which lists the interface methods.
//
// Returns *ast.InterfaceType which contains the supplied methods.
func interfaceOf(methods []*ast.Field) *ast.InterfaceType {
	return &ast.InterfaceType{Methods: &ast.FieldList{List: methods}}
}

// variadic marks the final parameter as variadic.
//
// Takes element (ast.Expr) which specifies the argument type.
//
// Returns *ast.Ellipsis which marks the element type for expansion.
func variadic(element ast.Expr) *ast.Ellipsis { return &ast.Ellipsis{Elt: element} }

// composite constructs a composite literal.
//
// Takes kind (ast.Expr) which specifies the Go type.
// Takes elements (...ast.Expr) which supplies the literal entries.
//
// Returns *ast.CompositeLit which initialises the type with the supplied entries.
func composite(kind ast.Expr, elements ...ast.Expr) *ast.CompositeLit {
	return &ast.CompositeLit{Type: kind, Elts: elements}
}

// keyed associates a key with a literal element.
//
// Takes key (ast.Expr) which supplies the key expression.
// Takes value (ast.Expr) which supplies the operand.
//
// Returns *ast.KeyValueExpr which binds the expression to its key.
func keyed(key, value ast.Expr) *ast.KeyValueExpr { return &ast.KeyValueExpr{Key: key, Value: value} }

// parameter declares a named or unnamed field.
//
// Takes kind (ast.Expr) which specifies the Go type.
// Takes names (...string) which lists the declared names in order.
//
// Returns *ast.Field which groups names of the same type.
func parameter(kind ast.Expr, names ...string) *ast.Field {
	field := &ast.Field{Type: kind}
	for _, name := range names {
		field.Names = append(field.Names, identifier(name))
	}
	return field
}

// parameters collects fields in signature order.
//
// Takes fields (...*ast.Field) which lists the fields in declaration order.
//
// Returns []*ast.Field which lists the fields in order.
func parameters(fields ...*ast.Field) []*ast.Field { return fields }

// encoderReceiver declares the pointer receiver of a generated encoder method.
//
// Takes encoderType (string) which names the generated encoder type.
//
// Returns []*ast.Field which holds the receiver field.
func encoderReceiver(encoderType string) []*ast.Field {
	return parameters(parameter(pointerTo(identifier(encoderType)), encoderReceiverID.Name))
}

// signature describes a function type.
//
// Takes inputs ([]*ast.Field) which lists the formal parameters.
// Takes outputs ([]*ast.Field) which lists the result fields.
//
// Returns *ast.FuncType which describes the inputs and outputs.
func signature(inputs, outputs []*ast.Field) *ast.FuncType {
	result := &ast.FuncType{Params: &ast.FieldList{List: inputs}}
	if len(outputs) > 0 {
		result.Results = &ast.FieldList{List: outputs}
	}
	return result
}

// closure builds a function literal.
//
// Takes kind (*ast.FuncType) which specifies the function signature.
// Takes body (*ast.BlockStmt) which contains the statements to execute.
//
// Returns *ast.FuncLit which pairs the signature with the function body.
func closure(kind *ast.FuncType, body *ast.BlockStmt) *ast.FuncLit {
	return &ast.FuncLit{Type: kind, Body: body}
}

// evaluate turns an expression into a statement.
//
// Takes value (ast.Expr) which supplies the operand.
//
// Returns *ast.ExprStmt which executes the expression as a statement.
func evaluate(value ast.Expr) *ast.ExprStmt { return &ast.ExprStmt{X: value} }

// blockOf groups statements in a lexical block.
//
// Takes statements (...ast.Stmt) which supplies the block contents in order.
//
// Returns *ast.BlockStmt which contains the statements in execution order.
func blockOf(statements ...ast.Stmt) *ast.BlockStmt { return &ast.BlockStmt{List: statements} }

// local declares a local variable or constant.
//
// Takes kind (token.Token) which selects the Go token.
// Takes name (string) which supplies the unqualified name.
// Takes typeExpression (ast.Expr) which gives the declared type or nil for inference.
// Takes values (...ast.Expr) which lists the expressions in source order.
//
// Returns *ast.DeclStmt which declares the name in the current scope.
func local(kind token.Token, name string, typeExpression ast.Expr, values ...ast.Expr) *ast.DeclStmt {
	specification := &ast.ValueSpec{Names: []*ast.Ident{identifier(name)}, Type: typeExpression, Values: values}
	return &ast.DeclStmt{Decl: &ast.GenDecl{Tok: kind, Specs: []ast.Spec{specification}}}
}

// ifStatement builds a conditional with optional initialisation and else branch.
//
// Takes initial (ast.Stmt) which runs before the condition.
// Takes test (ast.Expr) which controls entry into the block.
// Takes body (*ast.BlockStmt) which contains the statements to execute.
// Takes alternative (ast.Stmt) which supplies the optional else branch.
//
// Returns *ast.IfStmt which selects the block to execute.
func ifStatement(initial ast.Stmt, test ast.Expr, body *ast.BlockStmt, alternative ast.Stmt) *ast.IfStmt {
	return &ast.IfStmt{Init: initial, Cond: test, Body: body, Else: alternative}
}

// loop builds a three-clause or condition-only loop.
//
// Takes initial (ast.Stmt) which runs before the condition.
// Takes test (ast.Expr) which controls entry into the block.
// Takes post (ast.Stmt) which runs after each iteration.
// Takes body (*ast.BlockStmt) which contains the statements to execute.
//
// Returns *ast.ForStmt which repeats the body while the condition holds.
func loop(initial ast.Stmt, test ast.Expr, post ast.Stmt, body *ast.BlockStmt) *ast.ForStmt {
	return &ast.ForStmt{Init: initial, Cond: test, Post: post, Body: body}
}

// rangeLoop iterates over a range expression.
//
// Takes key (ast.Expr) which supplies the key expression.
// Takes value (ast.Expr) which receives each element or is nil when omitted.
// Takes source (ast.Expr) which supplies the expression to read.
// Takes body (*ast.BlockStmt) which contains the statements to execute.
//
// Returns *ast.RangeStmt which binds the iteration variables.
func rangeLoop(key, value, source ast.Expr, body *ast.BlockStmt) *ast.RangeStmt {
	result := &ast.RangeStmt{Key: key, Value: value, X: source, Body: body}
	if key != nil {
		result.Tok = token.DEFINE
	}
	return result
}

// switchOn selects a case by expression.
//
// Takes initial (ast.Stmt) which runs before the condition.
// Takes tag (ast.Expr) which selects the switch case.
//
// Returns *ast.SwitchStmt which dispatches on the tag expression.
func switchOn(initial ast.Stmt, tag ast.Expr) *ast.SwitchStmt {
	return &ast.SwitchStmt{Init: initial, Tag: tag, Body: blockOf()}
}

// switchType selects a case by dynamic type.
//
// Takes assignment (ast.Stmt) which binds the type switch operand.
//
// Returns *ast.TypeSwitchStmt which dispatches on the dynamic type.
func switchType(assignment ast.Stmt) *ast.TypeSwitchStmt {
	return &ast.TypeSwitchStmt{Assign: assignment, Body: blockOf()}
}

// assertType builds a type assertion.
//
// Takes value (ast.Expr) which supplies the operand.
// Takes kind (ast.Expr) which specifies the Go type.
//
// Returns *ast.TypeAssertExpr which tests the dynamic type.
func assertType(value, kind ast.Expr) *ast.TypeAssertExpr {
	return &ast.TypeAssertExpr{X: value, Type: kind}
}

// set assigns one expression to one destination.
//
// Takes left (ast.Expr) which supplies the left operand.
// Takes operator (token.Token) which selects the Go operation.
// Takes right (ast.Expr) which supplies the right operand.
//
// Returns *ast.AssignStmt which writes to the destination.
func set(left ast.Expr, operator token.Token, right ast.Expr) *ast.AssignStmt {
	return multiSet(expressions(left), operator, right)
}

// multiSet assigns results to multiple destinations.
//
// Takes left ([]ast.Expr) which supplies the left operand.
// Takes operator (token.Token) which selects the Go operation.
// Takes right (...ast.Expr) which supplies the right operand.
//
// Returns *ast.AssignStmt which writes the results in order.
func multiSet(left []ast.Expr, operator token.Token, right ...ast.Expr) *ast.AssignStmt {
	return &ast.AssignStmt{Lhs: left, Tok: operator, Rhs: right}
}

// increment applies an increment or decrement.
//
// Takes value (ast.Expr) which names the variable to update.
// Takes operator (token.Token) which selects the Go operation.
//
// Returns *ast.IncDecStmt which updates the operand in place.
func increment(value ast.Expr, operator token.Token) *ast.IncDecStmt {
	return &ast.IncDecStmt{X: value, Tok: operator}
}

// giveBack returns expressions to the caller.
//
// Takes results (...ast.Expr) which lists the expressions to return.
//
// Returns *ast.ReturnStmt which ends the function with the supplied results.
func giveBack(results ...ast.Expr) *ast.ReturnStmt { return &ast.ReturnStmt{Results: results} }

// branchTo transfers control with a branch statement.
//
// Takes kind (token.Token) which selects the Go token.
//
// Returns *ast.BranchStmt which transfers control to the enclosing construct.
func branchTo(kind token.Token) *ast.BranchStmt { return &ast.BranchStmt{Tok: kind} }

// formatByteSliceLiteral embeds arbitrary schema bytes in a quoted string conversion.
//
// Takes data ([]byte) which contains the bytes to embed.
//
// Returns ast.Expr which constructs an independent byte slice.
func formatByteSliceLiteral(data []byte) ast.Expr {
	return invoke(arrayOf(nil, byteID), quoted(string(data)))
}

// formatFingerprintLiteral embeds the fingerprint as a fixed byte array.
//
// Takes fingerprint ([size16]byte) which supplies the expected schema fingerprint.
//
// Returns ast.Expr which initialises all sixteen bytes in order.
func formatFingerprintLiteral(fingerprint [size16]byte) ast.Expr {
	values := make([]ast.Expr, len(fingerprint))
	for index, value := range fingerprint {
		values[index] = literalOf(token.INT, fmt.Sprintf("0x%02x", value))
	}
	return composite(arrayOf(integer(size16), byteID), values...)
}
