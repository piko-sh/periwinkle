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

// writeTestDirectoryMatchesSections checks that directory and section lookups agree on
// section contents and errors for unknown IDs.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes root (string) which names the root record in generated Go.
func (e *emitter) writeTestDirectoryMatchesSections(buffer *syntax, root string) {
	directory := identifier("directory")
	withIdentity := identifier("withIdentity")
	expected, expectedErr := identifier("expected"), identifier("expectedErr")
	actual, actualErr := identifier("actual"), identifier("actualErr")
	specification := identifier("specification")
	limits := identifier("limits")
	openSection := identifier(lineageAPIOpen + root + "Section")

	buffer.beginFunction(testUnitPrefix+testRootName(root)+"DirectoryMatchesSections", nil, signature(parameters(testFunctionArgument), nil))
	buffer.add(set(validID, token.DEFINE, invoke(identifier(e.testSeedName()), testID)))
	buffer.add(set(limits, token.DEFINE, invoke(testLimits)))
	buffer.add(multiSet(expressions(directory, errID), token.DEFINE, invoke(identifier(lineageAPIOpen+root+directorySuffix), validID, unary(token.AND, limits))))
	buffer.begin(when(errNotNil()))
	buffer.add(evaluate(invoke(testFatalf, quoted(lineageAPIOpen+root+directorySuffix+" failed: %v"), errID)))
	buffer.end()
	buffer.add(multiSet(
		expressions(withIdentity, errID), token.DEFINE,
		invoke(identifier(lineageAPIOpen+root+directorySuffix+testIdentitySuffix), validID, unary(token.AND, limits), invoke(identifier(testConstructorPrefix+e.identityTypeName()), nilID)),
	))
	buffer.begin(when(binaryExpression(errNotNil(), token.LOR, binaryExpression(selector(withIdentity, sectionsID.Name), token.NEQ, selector(directory, sectionsID.Name)))))
	buffer.add(evaluate(invoke(testFatalf, quoted(lineageAPIOpen+root+directorySuffix+testIdentitySuffix+" differs: %v"), errID)))
	buffer.end()
	buffer.begin(rangeLoop(blankID, specification, invoke(appendID, sliceOf(identifier(e.internalSymbol("SectionSpecs")), nil, nil), composite(selector(wireID, "SectionSpec"))), blockOf()))
	buffer.add(multiSet(expressions(expected, expectedErr), token.DEFINE, invoke(openSection, validID, selector(specification, "ID"), unary(token.AND, limits))))
	buffer.add(multiSet(expressions(actual, actualErr), token.DEFINE, invoke(selector(directory, "Section"), selector(specification, "ID"))))
	differs := binaryExpression(expectedErr, token.NEQ, actualErr)
	differs = binaryExpression(differs, token.LOR, binaryExpression(selector(expected, sectionsID.Name), token.NEQ, selector(actual, sectionsID.Name)))
	for _, method := range []string{"SectionID", "Kind", "Count", "Stride"} {
		differs = binaryExpression(differs, token.LOR, binaryExpression(invoke(selector(expected, method)), token.NEQ, invoke(selector(actual, method))))
	}
	differs = binaryExpression(differs, token.LOR, unary(token.NOT, invoke(selector(identifier("bytes"), "Equal"), invoke(selector(expected, "Bytes")), invoke(selector(actual, "Bytes")))))
	buffer.begin(when(differs))
	buffer.add(evaluate(invoke(testFatalf, quoted("section %d: Section = %v, "+openSection.Name+" = %v"), selector(specification, "ID"), actualErr, expectedErr)))
	buffer.end()
	buffer.end()
	buffer.end()
}

// writePartialIdentityChecks tests that section and directory openers enforce the same
// salt and fingerprint requirements as full verification.
//
// Takes buffer (*syntax) which receives the generated statements.
// Takes root (string) which names the root record in generated Go.
// Takes mismatched (ast.Expr) which names the seed with one fingerprint byte flipped.
// Takes salted (ast.Expr) which names the frame encoded with the salt.
// Takes exactLimits (ast.Expr) which names the limits that require the fingerprint.
// Takes unsaltedIdentity (ast.Expr) which builds the identity without a salt.
func writePartialIdentityChecks(buffer *syntax, root string, mismatched, salted, exactLimits, unsaltedIdentity ast.Expr) {
	section := lineageAPIOpen + root + "Section"
	directory := lineageAPIOpen + root + directorySuffix
	sectionID := identifier(rootSectionIDConstant(root))
	writeTestExpectSecondError(buffer, invoke(identifier(section), mismatched, sectionID, exactLimits), wireErrSchemaMismatch, section+" accepted a fingerprint mismatch")
	writeTestExpectSecondError(buffer, invoke(identifier(section), salted, sectionID, exactLimits), wireErrSchemaMismatch, section+" accepted a salted frame")
	writeTestExpectSecondError(buffer, invoke(identifier(directory), salted, exactLimits), wireErrSchemaMismatch, directory+" accepted a salted frame")
	writeTestExpectSecondSuccess(buffer, invoke(identifier(section+testIdentitySuffix), salted, sectionID, exactLimits, identityID), section+testIdentitySuffix+" rejected a salted frame")
	writeTestExpectSecondSuccess(buffer, invoke(identifier(directory+testIdentitySuffix), salted, exactLimits, identityID), directory+testIdentitySuffix+" rejected a salted frame")
	writeTestExpectSecondError(
		buffer, invoke(identifier(section+testIdentitySuffix), salted, sectionID, exactLimits, unsaltedIdentity), wireErrSchemaMismatch,
		section+testIdentitySuffix+" accepted a salted frame with the unsalted identity",
	)
	writeTestExpectSecondError(
		buffer, invoke(identifier(directory+testIdentitySuffix), salted, exactLimits, unsaltedIdentity), wireErrSchemaMismatch,
		directory+testIdentitySuffix+" accepted a salted frame with the unsalted identity",
	)
}

// writeTestExpectSecondSuccess fails the generated test when the error of a call that
// returns a value and an error is not nil.
//
// Takes buffer (*syntax) which receives the generated statements.
// Takes call (ast.Expr) which returns a value and the error to check.
// Takes message (string) which starts the failure message.
func writeTestExpectSecondSuccess(buffer *syntax, call ast.Expr, message string) {
	buffer.begin(ifStatement(multiSet(expressions(blankID, errID), token.DEFINE, call), errNotNil(), blockOf(), nil))
	buffer.add(evaluate(invoke(testFatalf, quoted(message+": %v"), errID)))
	buffer.end()
}

// writeTestExpectSecondError fails the generated test unless a call that returns a value
// and an error returns the wanted error.
//
// Takes buffer (*syntax) which receives the generated statements.
// Takes call (ast.Expr) which returns a value and the error to check.
// Takes want (ast.Expr) which selects the wanted error.
// Takes message (string) which starts the failure message.
func writeTestExpectSecondError(buffer *syntax, call, want ast.Expr, message string) {
	buffer.begin(ifStatement(
		multiSet(expressions(blankID, errID), token.DEFINE, call),
		unary(token.NOT, invoke(testErrorsIs, errID, want)), blockOf(), nil,
	))
	buffer.add(evaluate(invoke(testFatalf, quoted(message+": got %v"), errID)))
	buffer.end()
}
