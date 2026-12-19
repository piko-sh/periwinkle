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
	"go/token"
)

var (
	// testPrevious identifies the revision already associated with an identifier.
	testPrevious = identifier("previous")

	// testDuplicate records whether two revisions share an identifier.
	testDuplicate = identifier("duplicate")

	// testMatched records whether the revision handler ran.
	testMatched = identifier("matched")

	// testErrorsIs compares errors with the expected wire sentinel.
	testErrorsIs = selector(identifier("errors"), "Is")
)

// emitLineageTestFile generates revision checks and a fuzz target for the lineage.
//
// Takes l (*lineageEmitter) which supplies the revisions and their Go names.
// Takes emitJSONInspect (bool) which includes JSON inspection tests.
//
// Returns []byte which contains the formatted Go test source.
// Returns error which reports invalid revisions, seed failures or invalid Go.
func emitLineageTestFile(l *lineageEmitter, emitJSONInspect bool) ([]byte, error) {
	if l == nil || l.syntax == nil || len(l.revisions) == 0 || len(l.emitters) != len(l.revisions) {
		return nil, fmt.Errorf("%w: incomplete lineage test revisions", errSyntax)
	}
	buffer := newSyntax(l.output, false)

	for _, target := range l.rootTargets() {
		if err := writeLineageRootTestSuite(buffer, l, target.name, target.revisionIndices, emitJSONInspect); err != nil {
			return nil, err
		}
	}
	return buffer.render(l.packageName, false, false)
}

// writeLineageRootTestSuite emits seeds, identity, detect/match, upcaster, JSON and fuzz
// tests for one root across revisionIndices.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes l (*lineageEmitter) which supplies the revisions and their Go names.
// Takes root (string) which names the target root record.
// Takes revisionIndices ([]int) which selects revisions declaring root.
// Takes emitJSONInspect (bool) which includes JSON inspection tests.
//
// Returns error which identifies the first revision whose seed cannot be generated.
func writeLineageRootTestSuite(buffer *syntax, l *lineageEmitter, root string, revisionIndices []int, emitJSONInspect bool) error {
	if err := writeLineageTestSeeds(buffer, l, root, revisionIndices); err != nil {
		return err
	}
	writeLineageIdentityTest(buffer, l, root, revisionIndices)
	writeLineageDetectAndMatchTest(buffer, l, root, revisionIndices)
	if len(revisionIndices) >= minimumUpcastRevisions {
		writeLineageUpcasterGuardTest(buffer, l, root, revisionIndices)
	}
	if emitJSONInspect {
		writeLineageInspectJSONTest(buffer, l, root, revisionIndices)
	}
	writeLineageFuzzVerify(buffer, l, root, revisionIndices)
	return nil
}

// writeLineageTestSeeds generates a wire seed helper for every revision in
// revisionIndices.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes l (*lineageEmitter) which supplies the revisions and their Go names.
// Takes root (string) which names the target root record.
// Takes revisionIndices ([]int) which selects revisions declaring root.
//
// Returns error which identifies the first revision whose seed cannot be generated.
func writeLineageTestSeeds(buffer *syntax, l *lineageEmitter, root string, revisionIndices []int) error {
	for _, index := range revisionIndices {
		name := testSeedFunction + root + l.revisionSuffix(index)
		var seedErr error
		l.withRevisionRoot(index, root, func(source *emitter) {
			seedErr = source.writeTestSeedHelper(buffer, name)
		})
		if seedErr != nil {
			return fmt.Errorf("seed revision %d: %w", l.revisions[index].Version, seedErr)
		}
	}
	return nil
}

// writeLineageIdentityTest checks the latest aliases and distinct revision identifiers.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes l (*lineageEmitter) which supplies the revisions and their Go names.
// Takes root (string) which names the target root record.
// Takes revisionIndices ([]int) which selects revisions declaring root.
func writeLineageIdentityTest(buffer *syntax, l *lineageEmitter, root string, revisionIndices []int) {
	latestSuffix := l.revisionSuffix(revisionIndices[len(revisionIndices)-1])
	buffer.beginFunction(testUnitPrefix+testRootName(root)+"LineageIdentities", nil, signature(parameters(testFunctionArgument), nil))
	buffer.begin(when(

		binaryExpression(identifier(expectedCompatibilityConstant(root)), token.NEQ, identifier(expectedCompatibilityConstant(root+latestSuffix)))))
	buffer.add(evaluate(invoke(selector(testID, "Fatal"), quoted("latest compatibility ID alias mismatch"))))
	buffer.end()
	buffer.begin(when(

		binaryExpression(identifier(expectedFingerprintVariable(root)), token.NEQ, identifier(expectedFingerprintVariable(root+latestSuffix)))))
	buffer.add(evaluate(invoke(selector(testID, "Fatal"), quoted("latest fingerprint alias mismatch"))))
	buffer.end()
	buffer.add(set(identifier("seenIDs"), token.DEFINE, invoke(makeID, mapOf(uint64ID, stringID))))
	buffer.add(set(identifier("seenFingerprints"), token.DEFINE, invoke(makeID, mapOf(arrayOf(integer(size16), byteID), stringID))))
	for _, index := range revisionIndices {
		suffix := l.revisionSuffix(index)
		buffer.begin(ifStatement(
			multiSet(expressions(testPrevious, testDuplicate), token.DEFINE, indexed(identifier("seenIDs"), identifier(expectedCompatibilityConstant(root+suffix)))),
			testDuplicate,
			blockOf(),
			nil,
		))
		buffer.add(evaluate(invoke(testFatalf, quoted("duplicate compatibility ID between %s and "+suffix), testPrevious)))
		buffer.end()
		buffer.add(set(indexed(identifier("seenIDs"), identifier(expectedCompatibilityConstant(root+suffix))), token.ASSIGN, quoted(suffix)))
		buffer.begin(ifStatement(
			multiSet(expressions(testPrevious, testDuplicate), token.DEFINE, indexed(identifier("seenFingerprints"), identifier(expectedFingerprintVariable(root+suffix)))),
			testDuplicate,
			blockOf(),
			nil,
		))
		buffer.add(evaluate(invoke(testFatalf, quoted("duplicate fingerprint between %s and "+suffix), testPrevious)))
		buffer.end()
		buffer.add(set(indexed(identifier("seenFingerprints"), identifier(expectedFingerprintVariable(root+suffix))), token.ASSIGN, quoted(suffix)))
	}
	buffer.end()
}

// writeLineageDetectAndMatchTest generates revision dispatch and round-trip checks.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes l (*lineageEmitter) which supplies the revisions and their Go names.
// Takes root (string) which names the target root record.
// Takes revisionIndices ([]int) which selects revisions declaring root.
func writeLineageDetectAndMatchTest(buffer *syntax, l *lineageEmitter, root string, revisionIndices []int) {
	detectFunction := rootDetectFunctionName(root)
	buffer.beginFunction(testUnitPrefix+testRootName(root)+"LineageDetectVerifyAndMatch", nil, signature(parameters(testFunctionArgument), nil))
	buffer.add(set(limitsID, token.DEFINE, invoke(testLimits)))
	for _, index := range revisionIndices {
		suffix := l.revisionSuffix(index)
		buffer.begin(blockOf())
		buffer.add(set(seedID, token.DEFINE, invoke(identifier(testSeedFunction+root+suffix), testID)))
		buffer.add(multiSet(expressions(identifier("revision"), blankID, errID), token.DEFINE, invoke(identifier(detectFunction), seedID, unary(token.AND, limitsID))))
		buffer.begin(when(errNotNil()))
		buffer.add(evaluate(invoke(testFatalf, quoted(lineageRevisionCallLabel(detectFunction, suffix)+" failed: %v"), errID)))
		buffer.end()
		buffer.begin(when(binaryExpression(identifier("revision"), token.NEQ, identifier(l.revisionConstant(suffix)))))
		buffer.add(evaluate(invoke(testFatalf, quoted(lineageRevisionCallLabel(detectFunction, suffix)+" = %v"), identifier("revision"))))
		buffer.end()
		buffer.begin(ifStatement(set(errID, token.DEFINE, invoke(identifier(lineageAPIVerify+root), seedID, unary(token.AND, limitsID))), errNotNil(), blockOf(), nil))
		buffer.add(evaluate(invoke(testFatalf, quoted(lineageRevisionCallLabel(lineageAPIVerify+root, suffix)+" failed: %v"), errID)))
		buffer.end()
		buffer.begin(ifStatement(
			set(errID, token.DEFINE, invoke(identifier(lineageAPIMatch+root), seedID, unary(token.AND, limitsID), composite(identifier(root+"Matcher")))),
			unary(token.NOT, invoke(testErrorsIs, errID, selector(wireID, "ErrUnhandledRevision"))),
			blockOf(),
			nil,
		))
		buffer.add(evaluate(invoke(testFatalf, quoted(lineageAPIMatch+root+" empty matcher = %v, want ErrUnhandledRevision"), errID)))
		buffer.end()
		buffer.add(set(testMatched, token.DEFINE, falseID))
		buffer.begin(set(matcherID, token.DEFINE, composite(identifier(root+"Matcher"), keyed(
			identifier("On"+suffix),
			closure(signature(parameters(parameter(identifier(root+suffix+viewSuffix), "view")), parameters(parameter(errorID))), blockOf()),
		))))
		buffer.add(set(testMatched, token.ASSIGN, trueID))
		buffer.add(set(identifier("decoded"), token.DEFINE, invoke(selector(viewID, "Decode"))))
		buffer.add(multiSet(expressions(identifier("roundTrip"), identifier("encodeErr")), token.DEFINE, invoke(identifier(lineageAPIEncode+root+suffix), nilID, unary(token.AND,
			identifier("decoded")))))
		buffer.begin(when(binaryExpression(identifier("encodeErr"), token.NEQ, nilID)))
		buffer.add(giveBack(identifier("encodeErr")))
		buffer.end()
		buffer.begin(when(unary(token.NOT, invoke(selector(identifier("bytes"), "Equal"), seedID, identifier("roundTrip")))))
		buffer.add(evaluate(invoke(testFatalf, quoted(suffix+" encode-decode-encode diverged"))))
		buffer.end()
		buffer.add(giveBack(nilID))
		buffer.end()
		buffer.begin(ifStatement(
			set(errID, token.DEFINE, invoke(identifier(lineageAPIMatch+root), seedID, unary(token.AND, limitsID), matcherID)),
			binaryExpression(errNotNil(), token.LOR, unary(token.NOT, testMatched)),
			blockOf(),
			nil,
		))
		buffer.add(evaluate(invoke(testFatalf, quoted(lineageRevisionCallLabel(lineageAPIMatch+root, suffix)+" err=%v matched=%v"), errID, testMatched)))
		buffer.end()
		buffer.end()
	}
	buffer.end()
}

// writeLineageUpcasterGuardTest checks rejection of missing revision upcasters.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes l (*lineageEmitter) which supplies the revisions and their Go names.
// Takes root (string) which names the target root record.
// Takes revisionIndices ([]int) which selects revisions declaring root.
func writeLineageUpcasterGuardTest(buffer *syntax, l *lineageEmitter, root string, revisionIndices []int) {
	latestSuffix := l.revisionSuffix(revisionIndices[len(revisionIndices)-1])
	buffer.beginFunction(testUnitPrefix+testRootName(root)+"LineageUpcasterGuards", nil, signature(parameters(testFunctionArgument), nil))
	buffer.add(set(seedID, token.DEFINE, invoke(identifier(testSeedFunction+root+latestSuffix), testID)))
	buffer.add(set(limitsID, token.DEFINE, invoke(testLimits)))
	buffer.begin(ifStatement(
		multiSet(expressions(blankID, errID), token.DEFINE, invoke(identifier("Decode"+root+"WithUpcaster"), seedID, unary(token.AND, limitsID), nilID)),
		unary(token.NOT, invoke(testErrorsIs, errID, selector(wireID, "ErrNilUpcaster"))),
		blockOf(),
		nil,
	))
	buffer.add(evaluate(invoke(testFatalf, quoted("Decode"+root+"WithUpcaster(nil) = %v, want ErrNilUpcaster"), errID)))
	buffer.end()
	buffer.begin(ifStatement(
		multiSet(expressions(blankID, errID), token.DEFINE, invoke(identifier(lineageAPIOpen+root+"WithUpcaster"), seedID, unary(token.AND, limitsID), nilID)),
		unary(token.NOT, invoke(testErrorsIs, errID, selector(wireID, "ErrNilUpcaster"))),
		blockOf(),
		nil,
	))
	buffer.add(evaluate(invoke(testFatalf, quoted(lineageAPIOpen+root+"WithUpcaster(nil) = %v, want ErrNilUpcaster"), errID)))
	buffer.end()
	buffer.end()
}

// writeLineageInspectJSONTest checks JSON output and its exact byte limit.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes l (*lineageEmitter) which supplies the revisions and their Go names.
// Takes root (string) which names the target root record.
// Takes revisionIndices ([]int) which selects revisions declaring root.
func writeLineageInspectJSONTest(buffer *syntax, l *lineageEmitter, root string, revisionIndices []int) {
	buffer.beginFunction(testUnitPrefix+testRootName(root)+"LineageInspectJSON", nil, signature(parameters(testFunctionArgument), nil))
	buffer.add(set(limitsID, token.DEFINE, invoke(testLimits)))
	for _, index := range revisionIndices {
		suffix := l.revisionSuffix(index)
		buffer.begin(blockOf())
		buffer.add(set(seedID, token.DEFINE, invoke(identifier(testSeedFunction+root+suffix), testID)))
		buffer.add(multiSet(expressions(outputID, errID), token.DEFINE, invoke(identifier(jsonInspectFunction(root)), seedID, unary(token.AND, limitsID))))
		buffer.begin(when(binaryExpression(errNotNil(), token.LOR, binaryExpression(lengthOf(outputID), token.EQL, integer(0)))))
		buffer.add(evaluate(invoke(testFatalf, quoted(lineageRevisionCallLabel(jsonInspectFunction(root), suffix)+" err=%v len=%d"), errID, lengthOf(outputID))))
		buffer.end()
		buffer.begin(ifStatement(
			multiSet(
				expressions(blankID, errID), token.DEFINE,
				invoke(identifier(jsonInspectFunction(root)+"WithLimit"), seedID, unary(token.AND, limitsID), binaryExpression(lengthOf(outputID), token.SUB, integer(1))),
			),
			unary(token.NOT, invoke(testErrorsIs, errID, wireErrLimitExceeded)),
			blockOf(),
			nil,
		))
		buffer.add(evaluate(invoke(testFatalf, quoted(jsonInspectFunction(root)+"WithLimit("+suffix+", len(output)-1) = %v, want ErrLimitExceeded"), errID)))
		buffer.end()
		buffer.end()
	}
	buffer.end()
}

// writeLineageFuzzVerify checks verification allocations and revision detection.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes l (*lineageEmitter) which supplies the revisions and their Go names.
// Takes root (string) which names the target root record.
// Takes revisionIndices ([]int) which selects revisions declaring root.
func writeLineageFuzzVerify(buffer *syntax, l *lineageEmitter, root string, revisionIndices []int) {
	detectFunction := rootDetectFunctionName(root)
	buffer.beginFunction(testFuzzPrefix+testRootName(root)+"LineageVerifyNoPanicAndZeroAlloc", nil, signature(parameters(parameter(pointerTo(selector(testingID, "F")), "f")), nil))
	for _, index := range revisionIndices {
		suffix := l.revisionSuffix(index)
		buffer.add(evaluate(invoke(fuzzAdd, invoke(identifier(testSeedFunction+root+suffix), fuzzID))))
	}
	buffer.add(evaluate(invoke(fuzzAdd, composite(byteSliceType()))))
	buffer.add(set(limitsID, token.DEFINE, invoke(testLimits)))
	buffer.begin(evaluate(invoke(
		testFuzzRun,
		closure(signature(parameters(testFunctionArgument, parameter(byteSliceType(), "data")), nil), blockOf()),
	)))
	writeFuzzAllocationCheck(buffer, root, limitsID)
	buffer.add(set(blankID, token.ASSIGN, invoke(identifier(lineageAPIVerify+root), dataID, unary(token.AND, limitsID))))
	buffer.add(multiSet(expressions(blankID, blankID, blankID), token.ASSIGN, invoke(identifier(detectFunction), dataID, unary(token.AND, limitsID))))
	buffer.end()
	buffer.end()
}

// lineageRevisionCallLabel describes a call for one revision in a test failure message.
//
// Takes function (string) which names the called function.
// Takes suffix (string) which distinguishes the revision.
//
// Returns string which reads like function(V2).
func lineageRevisionCallLabel(function, suffix string) string {
	return function + "(" + suffix + ")"
}
