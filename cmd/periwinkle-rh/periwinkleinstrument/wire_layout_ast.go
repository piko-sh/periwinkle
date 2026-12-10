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

package periwinkleinstrument

import (
	"go/ast"
	"go/constant"
	"go/token"
	"strconv"
)

const (
	// maxConstantShift caps constant shift counts evaluated in wire headers.
	maxConstantShift uint64 = 64

	// goleakImportPath names the goroutine leak checker package.
	goleakImportPath = "go.uber.org/goleak"
)

// collectWireDeclarations evaluates constant declarations including iota inheritance.
//
// Takes file (*ast.File) which contains the parsed Go declarations.
// Takes evaluatedConstants (map[string]constant.Value) which caches evaluated constants
// for later expressions.
// Takes integerConstants (map[string]uint64) which holds the integer constants declared
// in the wire package.
// Takes magic (*string) which receives the wire signature when found.
func collectWireDeclarations(
	file *ast.File,
	evaluatedConstants map[string]constant.Value,
	integerConstants map[string]uint64,
	magic *string,
) {
	for _, declaration := range file.Decls {
		generalDeclaration, ok := declaration.(*ast.GenDecl)
		if !ok || generalDeclaration.Tok != token.CONST {
			continue
		}
		collectConstGroup(generalDeclaration.Specs, evaluatedConstants, integerConstants, magic)
	}
}

// collectConstGroup evaluates one const declaration block with Go iota inheritance.
//
// Takes specifications ([]ast.Spec) which lists the specifications in one const block.
// Takes evaluatedConstants (map[string]constant.Value) which caches evaluated constants.
// Takes integerConstants (map[string]uint64) which holds evaluated uint64 constants.
// Takes magic (*string) which receives the wire signature when found.
func collectConstGroup(
	specifications []ast.Spec,
	evaluatedConstants map[string]constant.Value,
	integerConstants map[string]uint64,
	magic *string,
) {
	var (
		iotaValue      int64
		previousValues []ast.Expr
	)
	for _, specification := range specifications {
		valueSpecification, ok := specification.(*ast.ValueSpec)
		if !ok {
			continue
		}
		if len(valueSpecification.Values) > 0 {
			previousValues = valueSpecification.Values
		}
		evaluateValueSpecification(valueSpecification.Names, previousValues, iotaValue, evaluatedConstants, integerConstants, magic)
		iotaValue++
	}
}

// evaluateValueSpecification evaluates one ValueSpec inside a const block.
//
// Takes names ([]*ast.Ident) which lists declared constant identifiers.
// Takes values ([]ast.Expr) which supplies explicit or inherited expressions.
// Takes iotaValue (int64) which gives the current iota index in the const block.
// Takes evaluatedConstants (map[string]constant.Value) which caches evaluated constants.
// Takes integerConstants (map[string]uint64) which holds evaluated uint64 constants.
// Takes magic (*string) which receives the wire signature when found.
func evaluateValueSpecification(
	names []*ast.Ident,
	values []ast.Expr,
	iotaValue int64,
	evaluatedConstants map[string]constant.Value,
	integerConstants map[string]uint64,
	magic *string,
) {
	for index, identifier := range names {
		if index >= len(values) {
			continue
		}
		evaluated, ok := evalConstantExpression(values[index], iotaValue, evaluatedConstants)
		if !ok {
			continue
		}
		evaluatedConstants[identifier.Name] = evaluated
		recordEvaluatedConstant(identifier.Name, evaluated, integerConstants, magic)
	}
}

// recordEvaluatedConstant stores a parsed integer or magic string constant.
//
// Takes name (string) which names the constant identifier.
// Takes evaluated (constant.Value) which holds the evaluated Go constant.
// Takes integerConstants (map[string]uint64) which holds evaluated uint64 constants.
// Takes magic (*string) which receives the wire signature when found.
func recordEvaluatedConstant(
	name string,
	evaluated constant.Value,
	integerConstants map[string]uint64,
	magic *string,
) {
	if evaluated.Kind() == constant.Int {
		if parsed, exact := constant.Uint64Val(evaluated); exact {
			integerConstants[name] = parsed
		}
	}
	if name == "magic" && evaluated.Kind() == constant.String {
		if value := constant.StringVal(evaluated); len(value) == magicByteCount {
			*magic = value
		}
	}
}

// evalConstantExpression evaluates a Go constant expression using go/constant.
//
// Takes expression (ast.Expr) which holds the constant expression to evaluate.
// Takes iotaValue (int64) which supplies the active iota value.
// Takes known (map[string]constant.Value) which maps earlier constants to their values.
//
// Returns constant.Value which holds the evaluated constant.
// Returns bool which reports whether evaluation succeeded.
func evalConstantExpression(
	expression ast.Expr,
	iotaValue int64,
	known map[string]constant.Value,
) (constant.Value, bool) {
	switch typed := expression.(type) {
	case *ast.BasicLit:
		value := constant.MakeFromLiteral(typed.Value, typed.Kind, 0)
		return value, value.Kind() != constant.Unknown
	case *ast.Ident:
		if typed.Name == "iota" {
			return constant.MakeInt64(iotaValue), true
		}
		value, ok := known[typed.Name]
		return value, ok
	case *ast.ParenExpr:
		return evalConstantExpression(typed.X, iotaValue, known)
	case *ast.UnaryExpr:
		return evalUnaryConstant(typed, iotaValue, known)
	case *ast.BinaryExpr:
		return evalBinaryConstant(typed, iotaValue, known)
	default:
		return constant.MakeUnknown(), false
	}
}

// evalUnaryConstant evaluates a unary Go constant expression.
//
// Takes expression (*ast.UnaryExpr) which holds the unary operator and operand.
// Takes iotaValue (int64) which supplies the active iota value.
// Takes known (map[string]constant.Value) which maps earlier constants to their values.
//
// Returns constant.Value which holds the evaluated constant.
// Returns bool which reports whether evaluation succeeded.
func evalUnaryConstant(
	expression *ast.UnaryExpr,
	iotaValue int64,
	known map[string]constant.Value,
) (constant.Value, bool) {
	operand, ok := evalConstantExpression(expression.X, iotaValue, known)
	if !ok {
		return constant.MakeUnknown(), false
	}
	switch expression.Op {
	case token.ADD, token.SUB, token.XOR:
		value := constant.UnaryOp(expression.Op, operand, uint(maxConstantShift))
		return value, value.Kind() != constant.Unknown
	default:
		return constant.MakeUnknown(), false
	}
}

// evalBinaryConstant evaluates a binary Go constant expression.
//
// Takes expression (*ast.BinaryExpr) which holds the binary operator and operands.
// Takes iotaValue (int64) which supplies the active iota value.
// Takes known (map[string]constant.Value) which maps earlier constants to their values.
//
// Returns constant.Value which holds the evaluated constant.
// Returns bool which reports whether evaluation succeeded.
func evalBinaryConstant(
	expression *ast.BinaryExpr,
	iotaValue int64,
	known map[string]constant.Value,
) (constant.Value, bool) {
	left, ok := evalConstantExpression(expression.X, iotaValue, known)
	if !ok {
		return constant.MakeUnknown(), false
	}
	right, ok := evalConstantExpression(expression.Y, iotaValue, known)
	if !ok {
		return constant.MakeUnknown(), false
	}
	if expression.Op == token.SHL || expression.Op == token.SHR {
		shift, exact := constant.Uint64Val(right)
		if !exact || shift > maxConstantShift {
			return constant.MakeUnknown(), false
		}
		value := constant.Shift(left, expression.Op, uint(shift))
		return value, value.Kind() != constant.Unknown
	}
	return evalArithmeticConstant(expression.Op, left, right)
}

// evalArithmeticConstant applies a non-shift binary operator to evaluated constants.
//
// Takes operator (token.Token) which selects the constant operation.
// Takes left (constant.Value) which holds the left operand.
// Takes right (constant.Value) which holds the right operand.
//
// Returns constant.Value which holds the evaluated constant.
// Returns bool which reports whether evaluation succeeded.
func evalArithmeticConstant(operator token.Token, left, right constant.Value) (constant.Value, bool) {
	switch operator {
	case token.ADD, token.SUB, token.MUL, token.AND, token.OR, token.XOR, token.AND_NOT:
		value := constant.BinaryOp(left, operator, right)
		return value, value.Kind() != constant.Unknown
	case token.QUO, token.REM:
		if constant.Sign(right) == 0 {
			return constant.MakeUnknown(), false
		}
		value := constant.BinaryOp(left, operator, right)
		return value, value.Kind() != constant.Unknown
	default:
		return constant.MakeUnknown(), false
	}
}

// fileCallsGoleakVerifyTestMain reports whether file defines TestMain calling
// goleak.VerifyTestMain(m, ...).
//
// Takes file (*ast.File) which holds the parsed goleak_test.go syntax tree.
//
// Returns bool which is true when TestMain invokes goleak.VerifyTestMain on its
// *testing.M parameter.
func fileCallsGoleakVerifyTestMain(file *ast.File) bool {
	goleakAlias, hasGoleak := findPackageImportAlias(file, goleakImportPath, "goleak")
	testingAlias, hasTesting := findPackageImportAlias(file, "testing", "testing")
	if !hasGoleak || !hasTesting {
		return false
	}
	for _, declaration := range file.Decls {
		function, ok := declaration.(*ast.FuncDecl)
		if !ok || function.Recv != nil || function.Name.Name != "TestMain" || function.Body == nil {
			continue
		}
		parameterName, validSignature := testMainParameterName(function, testingAlias)
		if !validSignature {
			continue
		}
		if bodyCallsVerifyTestMain(function.Body, goleakAlias, parameterName) {
			return true
		}
	}
	return false
}

// findPackageImportAlias resolves the local identifier for importPath in file.
//
// Takes file (*ast.File) which supplies the file imports.
// Takes importPath (string) which names the required import path.
// Takes defaultName (string) which names the package identifier when unaliased.
//
// Returns string which gives the local identifier used to reference the package.
// Returns bool which reports whether the import is present and callable by name.
func findPackageImportAlias(file *ast.File, importPath, defaultName string) (string, bool) {
	for _, specification := range file.Imports {
		unquoted, err := strconv.Unquote(specification.Path.Value)
		if err != nil || unquoted != importPath {
			continue
		}
		if specification.Name == nil {
			return defaultName, true
		}
		if specification.Name.Name == "_" || specification.Name.Name == "." {
			return "", false
		}
		return specification.Name.Name, true
	}
	return "", false
}

// testMainParameterName validates func TestMain(m *testing.M) and returns m's name.
//
// Takes function (*ast.FuncDecl) which holds the TestMain declaration.
// Takes testingAlias (string) which names the local identifier for package testing.
//
// Returns string which holds the *testing.M parameter name.
// Returns bool which is true when the signature matches func TestMain(*testing.M).
func testMainParameterName(function *ast.FuncDecl, testingAlias string) (string, bool) {
	if function.Type == nil || function.Type.Params == nil {
		return "", false
	}
	if function.Type.Results != nil && len(function.Type.Results.List) > 0 {
		return "", false
	}
	if len(function.Type.Params.List) != 1 || len(function.Type.Params.List[0].Names) != 1 {
		return "", false
	}
	star, ok := function.Type.Params.List[0].Type.(*ast.StarExpr)
	if !ok {
		return "", false
	}
	selector, ok := star.X.(*ast.SelectorExpr)
	if !ok || selector.Sel.Name != "M" {
		return "", false
	}
	pkg, ok := selector.X.(*ast.Ident)
	if !ok || pkg.Name != testingAlias {
		return "", false
	}
	return function.Type.Params.List[0].Names[0].Name, true
}

// bodyCallsVerifyTestMain reports whether body invokes goleakAlias.VerifyTestMain with
// parameterName as its first argument.
//
// Takes body (*ast.BlockStmt) which holds the body of TestMain.
// Takes goleakAlias (string) which names the local goleak package identifier.
// Takes parameterName (string) which names the *testing.M parameter.
//
// Returns bool which is true when a matching VerifyTestMain call is found.
func bodyCallsVerifyTestMain(body *ast.BlockStmt, goleakAlias, parameterName string) bool {
	found := false
	ast.Inspect(body, func(node ast.Node) bool {
		if found {
			return false
		}
		call, ok := node.(*ast.CallExpr)
		if !ok || len(call.Args) == 0 {
			return true
		}
		selector, ok := call.Fun.(*ast.SelectorExpr)
		if !ok || selector.Sel.Name != "VerifyTestMain" {
			return true
		}
		pkg, ok := selector.X.(*ast.Ident)
		if !ok || pkg.Name != goleakAlias {
			return true
		}
		argument, ok := call.Args[0].(*ast.Ident)
		if ok && argument.Name == parameterName {
			found = true
			return false
		}
		return true
	})
	return found
}
