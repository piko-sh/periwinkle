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
	"fmt"
	"go/ast"
	"go/token"
	"slices"
	"strconv"
	"strings"

	"rocqhopper.sh/rocqhopper/kit/instrument"
)

const (
	// matchLineageArgCount is the fixed parameter count of wire.MatchLineageRevision.
	matchLineageArgCount = 8

	// matchLineageArgFullHeader indexes the fullHeader argument.
	matchLineageArgFullHeader = 0

	// matchLineageArgExactRequired indexes the exactRequired argument.
	matchLineageArgExactRequired = 1

	// matchLineageArgHeaderFPLo indexes the header low fingerprint argument.
	matchLineageArgHeaderFPLo = 2

	// matchLineageArgHeaderFPHi indexes the header high fingerprint argument.
	matchLineageArgHeaderFPHi = 3

	// matchLineageArgCompatID indexes the header compatibility ID argument.
	matchLineageArgCompatID = 4

	// matchLineageArgFPLo indexes the expected low fingerprint slice argument.
	matchLineageArgFPLo = 5

	// matchLineageArgFPHi indexes the expected high fingerprint slice argument.
	matchLineageArgFPHi = 6

	// matchLineageArgCompatIDs indexes the expected compatibility ID slice argument.
	matchLineageArgCompatIDs = 7
)

// delegationSummary captures the declarative properties of a generated MatchRevision
// wrapper that delegates to wire.MatchLineageRevision.
type delegationSummary struct {
	// saltedFingerprints lists revision numbers hashed with wire.SaltedFingerprint in source
	// order.
	saltedFingerprints []uint32

	// saltedCompatIDs lists revision numbers hashed with wire.SaltedCompatibilityID in
	// source order.
	saltedCompatIDs []uint32

	// hasFullHeader records whether fullHeader checks header.Flags&wire.FlagShortHeader ==
	// 0.
	hasFullHeader bool

	// hasExactRequired records whether exactRequired checks VerifyCompatible /
	// RequireFingerprint.
	hasExactRequired bool

	// hasHeaderFPLo records whether headerFPLo decodes header.SchemaFingerprint[:8].
	hasHeaderFPLo bool

	// hasHeaderFPHi records whether headerFPHi decodes header.SchemaFingerprint[8:].
	hasHeaderFPHi bool

	// unsaltedCall records a valid unsalted call to wire.MatchLineageRevision.
	unsaltedCall bool

	// saltedCall records a valid salted call to wire.MatchLineageRevision.
	saltedCall bool
}

// recordAssignment recognises canonical bindings for fullHeader, exactRequired,
// headerFPLo, and headerFPHi.
//
// Takes statement (*ast.AssignStmt) which holds one assignment statement.
func (s *delegationSummary) recordAssignment(statement *ast.AssignStmt) {
	if len(statement.Lhs) != 1 || len(statement.Rhs) != 1 {
		return
	}
	left, ok := statement.Lhs[0].(*ast.Ident)
	if !ok {
		return
	}
	switch left.Name {
	case "fullHeader":
		s.hasFullHeader = isFullHeaderGuardCondition(statement.Rhs[0])
	case "exactRequired":
		s.hasExactRequired = isModeGuardCondition(statement.Rhs[0])
	case "headerFPLo":
		s.hasHeaderFPLo = isHeaderFingerprintWordCall(statement.Rhs[0], "lo")
	case "headerFPHi":
		s.hasHeaderFPHi = isHeaderFingerprintWordCall(statement.Rhs[0], "hi")
	}
}

// recordCall records wire.MatchLineageRevision, wire.SaltedFingerprint, and
// wire.SaltedCompatibilityID calls.
//
// Takes call (*ast.CallExpr) which holds one call expression.
func (s *delegationSummary) recordCall(call *ast.CallExpr) {
	selection, ok := call.Fun.(*ast.SelectorExpr)
	if !ok {
		return
	}
	pkg, ok := selection.X.(*ast.Ident)
	if !ok || pkg.Name != "wire" {
		return
	}
	switch selection.Sel.Name {
	case "MatchLineageRevision":
		s.recordMatchLineageCall(call.Args)
	case "SaltedFingerprint":
		if len(call.Args) == 2 {
			if version, found := extractRevisionFromExpression(call.Args[0]); found {
				s.saltedFingerprints = append(s.saltedFingerprints, version)
			}
		}
	case "SaltedCompatibilityID":
		if len(call.Args) == 2 {
			if version, found := extractRevisionFromExpression(call.Args[0]); found {
				s.saltedCompatIDs = append(s.saltedCompatIDs, version)
			}
		}
	}
}

// recordMatchLineageCall validates the argument list of one wire.MatchLineageRevision
// call and classifies it as unsalted or salted.
//
// Takes arguments ([]ast.Expr) which lists the call arguments in parameter order.
func (s *delegationSummary) recordMatchLineageCall(arguments []ast.Expr) {
	if len(arguments) != matchLineageArgCount {
		return
	}
	if !isIdentifierNamed(arguments[matchLineageArgFullHeader], "fullHeader") ||
		!isIdentifierNamed(arguments[matchLineageArgExactRequired], "exactRequired") ||
		!isIdentifierNamed(arguments[matchLineageArgHeaderFPLo], "headerFPLo") ||
		!isIdentifierNamed(arguments[matchLineageArgHeaderFPHi], "headerFPHi") ||
		!isHeaderFieldExpression(arguments[matchLineageArgCompatID], "SchemaCompatibilityID") {
		return
	}
	if isIdentifierWithSuffix(arguments[matchLineageArgFPLo], "_FingerprintLo") &&
		isIdentifierWithSuffix(arguments[matchLineageArgFPHi], "_FingerprintHi") &&
		isIdentifierWithSuffix(arguments[matchLineageArgCompatIDs], "_CompatibilityIDs") {
		s.unsaltedCall = true
	}
	if isFullSliceOf(arguments[matchLineageArgFPLo], "fpLo") &&
		isFullSliceOf(arguments[matchLineageArgFPHi], "fpHi") &&
		isFullSliceOf(arguments[matchLineageArgCompatIDs], "compatIDs") {
		s.saltedCall = true
	}
}

// checkMatchRevisionDelegation verifies that the generated coordinator passes strictly
// descending revision identities into wire.MatchLineageRevision on both unsalted and
// salted paths.
//
// Takes filename (string) which names the generated lineage source file.
// Takes parsed (*ast.File) which contains the parsed Go declarations.
// Takes matchFunction (*ast.FuncDecl) which holds pwk<Root>_MatchRevision.
// Takes wantDescending ([]uint32) which lists the expected revisions newest-first.
//
// Returns []instrument.Finding which lists any dispatch delegation or ordering errors.
func checkMatchRevisionDelegation(
	filename string,
	parsed *ast.File,
	matchFunction *ast.FuncDecl,
	wantDescending []uint32,
) []instrument.Finding {
	findings := checkMatchRevisionTables(filename, parsed, wantDescending)
	summary := scanMatchRevisionBody(matchFunction.Body)

	if !summary.hasFullHeader || !summary.hasExactRequired || !summary.hasHeaderFPLo || !summary.hasHeaderFPHi {
		findings = append(findings, lineageFinding(
			codeDispatchTierViolation,
			filename,
			"MatchRevision is missing canonical fullHeader, exactRequired, or header fingerprint word bindings",
			"bind fullHeader, exactRequired, headerFPLo, and headerFPHi from header and limits before calling wire.MatchLineageRevision",
			filename,
		))
	}
	if !summary.unsaltedCall {
		findings = append(findings, lineageFinding(
			codeDispatchTierViolation,
			"unsalted",
			"unsalted MatchRevision path does not delegate static descending tables to wire.MatchLineageRevision",
			"call wire.MatchLineageRevision with the static descending fingerprint and compatibility ID slices",
			filename,
		))
	}
	if !summary.saltedCall {
		findings = append(findings, lineageFinding(
			codeDispatchTierViolation,
			"salted",
			"salted MatchRevision path does not delegate stack-allocated descending arrays to wire.MatchLineageRevision",
			"call wire.MatchLineageRevision with sliced descending salted fingerprint and compatibility ID arrays",
			filename,
		))
	}
	if !slices.Equal(summary.saltedFingerprints, wantDescending) {
		findings = append(findings, lineageFinding(
			codeDispatchTierViolation,
			"salted",
			fmt.Sprintf("salted MatchRevision fingerprint order is %v, want %v", summary.saltedFingerprints, wantDescending),
			"compute wire.SaltedFingerprint entries in strictly descending revision order",
			filename,
		))
	}
	if !slices.Equal(summary.saltedCompatIDs, wantDescending) {
		findings = append(findings, lineageFinding(
			codeDispatchTierViolation,
			"salted",
			fmt.Sprintf("salted MatchRevision compatibility ID order is %v, want %v", summary.saltedCompatIDs, wantDescending),
			"compute wire.SaltedCompatibilityID entries in strictly descending revision order",
			filename,
		))
	}
	return findings
}

// checkMatchRevisionTables verifies that the four static descending dispatch tables exist
// and list every revision in wantDescending order.
//
// Takes filename (string) which names the generated lineage source file.
// Takes parsed (*ast.File) which contains the package-level declarations.
// Takes wantDescending ([]uint32) which lists the expected revisions newest-first.
//
// Returns []instrument.Finding which lists missing or misordered static tables.
func checkMatchRevisionTables(
	filename string,
	parsed *ast.File,
	wantDescending []uint32,
) []instrument.Finding {
	type tableSpec struct {
		suffix    string
		sliceKind string
	}
	specs := []tableSpec{
		{suffix: "_RevisionOrder", sliceKind: ""},
		{suffix: "_FingerprintLo", sliceKind: "lo"},
		{suffix: "_FingerprintHi", sliceKind: "hi"},
		{suffix: "_CompatibilityIDs", sliceKind: ""},
	}
	var findings []instrument.Finding
	for _, spec := range specs {
		literal := findPackageVarCompositeBySuffix(parsed, spec.suffix)
		if literal == nil {
			findings = append(findings, lineageFinding(
				codeDispatchTierViolation,
				"unsalted",
				fmt.Sprintf("MatchRevision is missing static table *%s", spec.suffix),
				"emit static descending revision and identity tables for wire.MatchLineageRevision",
				filename,
			))
			continue
		}
		versions := extractTableVersions(literal.Elts, spec.sliceKind)
		if !slices.Equal(versions, wantDescending) {
			findings = append(findings, lineageFinding(
				codeDispatchTierViolation,
				"unsalted",
				fmt.Sprintf("static table *%s order is %v, want %v", spec.suffix, versions, wantDescending),
				"populate static dispatch tables in strictly descending revision order",
				filename,
			))
		}
	}
	return findings
}

// scanMatchRevisionBody inspects statements inside pwk<Root>_MatchRevision for canonical
// bindings, salted identity ordering, and calls to wire.MatchLineageRevision.
//
// Takes body (*ast.BlockStmt) which holds the function body.
//
// Returns delegationSummary which summarises the observed AST facts.
func scanMatchRevisionBody(body *ast.BlockStmt) delegationSummary {
	var summary delegationSummary
	ast.Inspect(body, func(node ast.Node) bool {
		switch typed := node.(type) {
		case *ast.AssignStmt:
			summary.recordAssignment(typed)
		case *ast.CallExpr:
			summary.recordCall(typed)
		}
		return true
	})
	return summary
}

// findFunctionBySuffix finds the first function declaration whose name ends with suffix.
//
// Takes file (*ast.File) which contains the parsed Go declarations.
// Takes suffix (string) which identifies the required end of the function name.
//
// Returns *ast.FuncDecl which identifies the matching function or is nil when none
// exists.
func findFunctionBySuffix(file *ast.File, suffix string) *ast.FuncDecl {
	for _, declaration := range file.Decls {
		function, ok := declaration.(*ast.FuncDecl)
		if ok && strings.HasSuffix(function.Name.Name, suffix) {
			return function
		}
	}
	return nil
}

// findPackageVarCompositeBySuffix finds the composite literal initialising a
// package-level variable whose name ends with suffix.
//
// Takes file (*ast.File) which contains the parsed Go declarations.
// Takes suffix (string) which identifies the expected variable name suffix.
//
// Returns *ast.CompositeLit which holds the literal initialiser or is nil when absent.
func findPackageVarCompositeBySuffix(file *ast.File, suffix string) *ast.CompositeLit {
	for _, declaration := range file.Decls {
		general, ok := declaration.(*ast.GenDecl)
		if !ok || general.Tok != token.VAR {
			continue
		}
		if literal := findValueSpecCompositeBySuffix(general.Specs, suffix); literal != nil {
			return literal
		}
	}
	return nil
}

// findValueSpecCompositeBySuffix finds the first composite literal initialiser in specs
// whose variable name ends with suffix.
//
// Takes specs ([]ast.Spec) which lists the specifications of one var declaration.
// Takes suffix (string) which identifies the expected variable name suffix.
//
// Returns *ast.CompositeLit which holds the literal initialiser or is nil when absent.
func findValueSpecCompositeBySuffix(specs []ast.Spec, suffix string) *ast.CompositeLit {
	for _, spec := range specs {
		valueSpec, ok := spec.(*ast.ValueSpec)
		if !ok || len(valueSpec.Names) != 1 || len(valueSpec.Values) != 1 {
			continue
		}
		if !strings.HasSuffix(valueSpec.Names[0].Name, suffix) {
			continue
		}
		if literal, ok := valueSpec.Values[0].(*ast.CompositeLit); ok {
			return literal
		}
	}
	return nil
}

// extractTableVersions extracts revision numbers from composite literal elements.
//
// Takes elements ([]ast.Expr) which lists the literal entries in index order.
// Takes sliceKind (string) which requires "lo" ([:8]), "hi" ([8:]), or "" (direct).
//
// Returns []uint32 which holds the extracted revision numbers.
func extractTableVersions(elements []ast.Expr, sliceKind string) []uint32 {
	versions := make([]uint32, 0, len(elements))
	for _, element := range elements {
		var (
			version uint32
			ok      bool
		)
		if sliceKind == "" {
			version, ok = extractRevisionFromExpression(element)
		} else {
			version, ok = extractFingerprintWordVersion(element, sliceKind)
		}
		if ok {
			versions = append(versions, version)
		}
	}
	return versions
}

// extractFingerprintWordVersion recognises binary.LittleEndian.Uint64(<ident>[:8]|[8:])
// and returns the revision number embedded in <ident>.
//
// Takes expression (ast.Expr) which holds one table element.
// Takes sliceKind (string) which is "lo" for [:8] or "hi" for [8:].
//
// Returns uint32 which holds the revision number.
// Returns bool which is true when the call matches the expected half-word decode.
func extractFingerprintWordVersion(expression ast.Expr, sliceKind string) (uint32, bool) {
	sliced, ok := unwrapLittleEndianUint64Slice(expression, sliceKind)
	if !ok {
		return 0, false
	}
	return extractRevisionFromExpression(sliced.X)
}

// isHeaderFingerprintWordCall checks whether expression decodes
// header.SchemaFingerprint's low or high 64-bit little-endian word.
//
// Takes expression (ast.Expr) which holds the RHS of headerFPLo or headerFPHi.
// Takes sliceKind (string) which is "lo" for [:8] or "hi" for [8:].
//
// Returns bool which is true when expression matches the expected word decode.
func isHeaderFingerprintWordCall(expression ast.Expr, sliceKind string) bool {
	sliced, ok := unwrapLittleEndianUint64Slice(expression, sliceKind)
	return ok && isHeaderFieldExpression(sliced.X, "SchemaFingerprint")
}

// unwrapLittleEndianUint64Slice matches binary.LittleEndian.Uint64(x[:8]) or
// binary.LittleEndian.Uint64(x[8:]) and returns the inner slice expression.
//
// Takes expression (ast.Expr) which holds the candidate call expression.
// Takes sliceKind (string) which is "lo" for [:8] or "hi" for [8:].
//
// Returns *ast.SliceExpr which holds the validated slice argument.
// Returns bool which is true when the expression matches.
func unwrapLittleEndianUint64Slice(expression ast.Expr, sliceKind string) (*ast.SliceExpr, bool) {
	call, ok := expression.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return nil, false
	}
	method, ok := call.Fun.(*ast.SelectorExpr)
	if !ok || method.Sel.Name != "Uint64" {
		return nil, false
	}
	order, ok := method.X.(*ast.SelectorExpr)
	if !ok || order.Sel.Name != "LittleEndian" || !isIdentifierNamed(order.X, "binary") {
		return nil, false
	}
	sliced, ok := call.Args[0].(*ast.SliceExpr)
	if !ok || sliced.Slice3 {
		return nil, false
	}
	if sliceKind == "lo" {
		return sliced, sliced.Low == nil && isIntLiteral(sliced.High, "8")
	}
	return sliced, isIntLiteral(sliced.Low, "8") && sliced.High == nil
}

// isFullHeaderGuardCondition recognises header.Flags&wire.FlagShortHeader == 0.
//
// Takes condition (ast.Expr) which contains the condition to recognise.
//
// Returns bool which reports whether the condition checks for a full header.
func isFullHeaderGuardCondition(condition ast.Expr) bool {
	equality, ok := condition.(*ast.BinaryExpr)
	if !ok || equality.Op != token.EQL || !isIntLiteral(equality.Y, "0") {
		return false
	}
	masked, ok := equality.X.(*ast.BinaryExpr)
	if !ok || masked.Op != token.AND || !isHeaderFieldExpression(masked.X, "Flags") {
		return false
	}
	flag, ok := masked.Y.(*ast.SelectorExpr)
	return ok && flag.Sel.Name == "FlagShortHeader"
}

// isModeGuardCondition recognises limits.Mode != wire.VerifyCompatible ||
// limits.RequireFingerprint.
//
// Takes condition (ast.Expr) which contains the condition to recognise.
//
// Returns bool which reports whether the condition checks compatibility mode.
func isModeGuardCondition(condition ast.Expr) bool {
	binaryExpression, ok := condition.(*ast.BinaryExpr)
	if !ok {
		return false
	}
	if binaryExpression.Op == token.LOR {
		return isModeGuardCondition(binaryExpression.X) && isRequireFingerprintSelector(binaryExpression.Y)
	}
	if binaryExpression.Op != token.NEQ || !isModeOperand(binaryExpression.X) {
		return false
	}
	selection, ok := binaryExpression.Y.(*ast.SelectorExpr)
	return ok && selection.Sel.Name == "VerifyCompatible"
}

// isModeOperand reports whether expression names the verification mode.
//
// Takes expression (ast.Expr) which holds the left operand of the mode comparison.
//
// Returns bool which is true for the identifier mode or a selector of Mode.
func isModeOperand(expression ast.Expr) bool {
	switch typed := expression.(type) {
	case *ast.Ident:
		return typed.Name == "mode"
	case *ast.SelectorExpr:
		return typed.Sel.Name == "Mode"
	default:
		return false
	}
}

// isRequireFingerprintSelector reports whether expression selects RequireFingerprint.
//
// Takes expression (ast.Expr) which holds the right operand of the gate.
//
// Returns bool which is true for a selector of RequireFingerprint.
func isRequireFingerprintSelector(expression ast.Expr) bool {
	selection, ok := expression.(*ast.SelectorExpr)
	return ok && selection.Sel.Name == "RequireFingerprint"
}

// isHeaderFieldExpression reports whether expression selects fieldName from header.
//
// Takes expression (ast.Expr) which holds the expression to inspect.
// Takes fieldName (string) which names the expected header field.
//
// Returns bool which reports whether the selector names the requested header field.
func isHeaderFieldExpression(expression ast.Expr, fieldName string) bool {
	selection, ok := expression.(*ast.SelectorExpr)
	return ok && selection.Sel.Name == fieldName && isIdentifierNamed(selection.X, "header")
}

// isIdentifierNamed reports whether expression is an identifier equal to name.
//
// Takes expression (ast.Expr) which holds the expression to test.
// Takes name (string) which gives the required identifier name.
//
// Returns bool which is true when expression is an *ast.Ident matching name.
func isIdentifierNamed(expression ast.Expr, name string) bool {
	identifier, ok := expression.(*ast.Ident)
	return ok && identifier.Name == name
}

// isIdentifierWithSuffix reports whether expression is an identifier ending with suffix.
//
// Takes expression (ast.Expr) which holds the expression to test.
// Takes suffix (string) which gives the required suffix.
//
// Returns bool which is true when expression is an *ast.Ident ending with suffix.
func isIdentifierWithSuffix(expression ast.Expr, suffix string) bool {
	identifier, ok := expression.(*ast.Ident)
	return ok && strings.HasSuffix(identifier.Name, suffix)
}

// isFullSliceOf reports whether expression is <name>[:].
//
// Takes expression (ast.Expr) which holds the expression to test.
// Takes name (string) which gives the expected sliced array identifier.
//
// Returns bool which is true when expression is a full slice of name.
func isFullSliceOf(expression ast.Expr, name string) bool {
	sliced, ok := expression.(*ast.SliceExpr)
	return ok && !sliced.Slice3 && sliced.Low == nil && sliced.High == nil && isIdentifierNamed(sliced.X, name)
}

// isIntLiteral reports whether expression is an integer basic literal with value text.
//
// Takes expression (ast.Expr) which holds the expression to test.
// Takes text (string) which gives the exact decimal spelling.
//
// Returns bool which is true when expression matches.
func isIntLiteral(expression ast.Expr, text string) bool {
	literal, ok := expression.(*ast.BasicLit)
	return ok && literal.Kind == token.INT && literal.Value == text
}

// extractRevisionFromExpression extracts <N> from generated V<N> identifiers.
//
// Takes expression (ast.Expr) which holds the expression to inspect.
//
// Returns uint32 which identifies the revision or is zero when no revision matches.
// Returns bool which reports whether the expression matched.
func extractRevisionFromExpression(expression ast.Expr) (uint32, bool) {
	switch typed := expression.(type) {
	case *ast.Ident:
		return parseVersionMarkerInIdentifier(typed.Name)
	case *ast.CallExpr:
		for _, argument := range typed.Args {
			if version, ok := extractRevisionFromExpression(argument); ok {
				return version, true
			}
		}
	}
	return 0, false
}

// parseVersionMarkerInIdentifier parses the revision integer following "V" in name.
//
// Takes name (string) which contains a generated identifier.
//
// Returns uint32 which identifies the revision or is zero when no revision matches.
// Returns bool which reports whether the expression matched.
func parseVersionMarkerInIdentifier(name string) (uint32, bool) {
	for index := range len(name) - 1 {
		if name[index] != 'V' || name[index+1] < '1' || name[index+1] > '9' {
			continue
		}
		cursor := index + 1
		for cursor < len(name) && name[cursor] >= '0' && name[cursor] <= '9' {
			cursor++
		}
		parsed, err := strconv.ParseUint(name[index+1:cursor], 10, 32)
		if err == nil && parsed > 0 {
			return uint32(parsed), true
		}
	}
	return 0, false
}
