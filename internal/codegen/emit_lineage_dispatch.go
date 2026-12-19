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
	"strings"
)

const (
	// lineageRootSeparator separates a helper stem from its root qualifier.
	lineageRootSeparator = "_"

	// lineageMatcherSymbol ends the generated matcher struct name.
	lineageMatcherSymbol = "Matcher"

	// lineageMatcherParameter names the matcher parameter of Match<Root>.
	lineageMatcherParameter = "matcher"

	// lineageMatcherFieldPrefix starts each per-revision matcher callback field.
	lineageMatcherFieldPrefix = "On"

	// lineageHelperVerifyDispatched names the per-root revision verify switch.
	lineageHelperVerifyDispatched = "VerifyDispatched"

	// lineageHelperVerifyOne names the per-revision verify shim.
	lineageHelperVerifyOne = "VerifyOne"

	// lineageHelperDecodeHistorical names the cold decode path for older revisions.
	lineageHelperDecodeHistorical = "DecodeHistorical"

	// lineageHelperOpenHistorical names the cold open path for older revisions.
	lineageHelperOpenHistorical = "OpenHistorical"

	// lineageHelperDecodeRevision names the revision switch of the upcast path.
	lineageHelperDecodeRevision = "DecodeRevision"

	// lineageHelperChainFrom names the helper that upcasts from one revision to latest.
	lineageHelperChainFrom = "ChainFrom"

	// lineageHelperPromoteFrom names the helper that promotes a decoded value to latest.
	lineageHelperPromoteFrom = "PromoteFrom"

	// lineageHelperActiveSalt names the helper that picks the active fingerprint salt.
	lineageHelperActiveSalt = "ActiveSalt"

	// lineageHelperMatchRevision names the helper that matches a header to a revision.
	lineageHelperMatchRevision = "MatchRevision"

	// lineageHeaderFailureMessage describes a header that fails to open.
	lineageHeaderFailureMessage = "header validation failed"
)

// lineageRootTarget describes one root that the lineage file dispatches.
type lineageRootTarget struct {
	// name gives the root record name.
	name string

	// qualifier separates the helpers of this root from those of other roots, and is empty
	// in single-root lineages.
	qualifier string

	// revisionIndices lists, in ascending order, the revisions that declare the root.
	revisionIndices []int

	// checkRootSection guards each revision with a header.RootSectionID check.
	checkRootSection bool
}

// latestIndex returns the newest revision that declares the root.
//
// Returns int which indexes lineageEmitter.revisions.
func (t lineageRootTarget) latestIndex() int {
	return t.revisionIndices[len(t.revisionIndices)-1]
}

// upcasterType names the generated upcaster interface of the root.
//
// Returns string which names the interface.
func (t lineageRootTarget) upcasterType() string {
	return t.name + lineageUpcasterSymbol
}

// rootTargets lists the roots the lineage file dispatches, in latest declaration order.
//
// Returns []lineageRootTarget which holds one entry per latest root.
func (l *lineageEmitter) rootTargets() []lineageRootTarget {
	if !l.multiRoot {
		indices := make([]int, len(l.revisions))
		for index := range indices {
			indices[index] = index
		}
		return []lineageRootTarget{{name: l.rootName, qualifier: "", revisionIndices: indices, checkRootSection: false}}
	}
	roots := l.latestRevision().Schema.RootRecords()
	targets := make([]lineageRootTarget, 0, len(roots))
	for _, root := range roots {
		targets = append(targets, lineageRootTarget{
			name:             root.Name,
			qualifier:        lineageRootSeparator + root.Name,
			revisionIndices:  l.rootRevisionIndices(root.Name),
			checkRootSection: true,
		})
	}
	return targets
}

// rootSymbol returns the lineage-shared helper name for target.
//
// Takes target (lineageRootTarget) which selects the root qualifier.
// Takes stem (string) which names the helper.
// Takes tail (string) which ends the name, such as a revision suffix.
//
// Returns string which names the generated helper.
func (l *lineageEmitter) rootSymbol(target lineageRootTarget, stem, tail string) string {
	return l.sharedSymbol(stem + target.qualifier + tail)
}

// rootStepName names the helper that upcasts target from one revision to the next.
//
// Takes target (lineageRootTarget) which selects the root qualifier.
// Takes fromSuffix (string) which distinguishes the source revision.
// Takes toSuffix (string) which distinguishes the target revision.
//
// Returns string which names the generated helper.
func (l *lineageEmitter) rootStepName(target lineageRootTarget, fromSuffix, toSuffix string) string {
	return l.rootSymbol(target, lineageUpcastStep, fromSuffix+lineageUpcastHop+toSuffix)
}

// emitHeaderPreamble generates header and checksum checks for lineage functions.
//
// Takes limits (ast.Expr) which supplies verification limits for the header.
// Takes failure (func(err ast.Expr) []ast.Expr) which builds the return expressions for a
// failed check.
func (l *lineageEmitter) emitHeaderPreamble(limits ast.Expr, failure func(err ast.Expr) []ast.Expr) {
	fallbackLimits := identifier(symbolFallbackLimits)
	activeLimits := identifier(symbolActiveLimits)
	l.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	l.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, limits, unary(token.AND, fallbackLimits))))
	l.add(local(token.VAR, headerID.Name, wireHeader))
	l.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	l.add(returnIf(errNotNil(), failure(errID)...))
}

// emitRootSectionGuard rejects a header whose root section does not belong to target in
// the revision with suffix.
//
// Takes target (lineageRootTarget) which selects the root and whether to check.
// Takes suffix (string) which distinguishes the matched revision.
// Takes results ([]ast.Expr) which are returned when the root section differs.
func (l *lineageEmitter) emitRootSectionGuard(target lineageRootTarget, suffix string, results ...ast.Expr) {
	if !target.checkRootSection {
		return
	}
	l.add(returnIf(
		binaryExpression(selector(headerID, symbolRootSectionID), token.NEQ, identifier(rootSectionIDConstant(target.name+suffix))),
		results...,
	))
}

// emitRootMatcherType emits <Root>Matcher with one callback per revision of target.
//
// Takes target (lineageRootTarget) which selects the root and its revisions.
func (l *lineageEmitter) emitRootMatcherType(target lineageRootTarget) {
	l.beginType(target.name+lineageMatcherSymbol, structOf(nil), false)
	for _, index := range target.revisionIndices {
		suffix := l.revisionSuffix(index)
		l.member(parameter(
			signature(parameters(parameter(identifier(target.name+suffix+viewSuffix), "view")), parameters(parameter(errorID))),
			lineageMatcherFieldPrefix+suffix,
		))
	}
	l.end()
}

// emitRootUpcasterInterface emits <Root>Upcaster across the consecutive revisions of
// target.
//
// Takes target (lineageRootTarget) which selects the root and its revisions.
func (l *lineageEmitter) emitRootUpcasterInterface(target lineageRootTarget) {
	l.beginType(target.upcasterType(), interfaceOf(nil), false)
	for position := range len(target.revisionIndices) - 1 {
		previousSuffix := l.revisionSuffix(target.revisionIndices[position])
		nextSuffix := l.revisionSuffix(target.revisionIndices[position+1])
		l.member(parameter(
			signature(
				parameters(parameter(identifier(target.name+previousSuffix), "previous")),
				parameters(parameter(identifier(target.name+nextSuffix)), parameter(errorID)),
			),
			lineageUpcastMethod(previousSuffix, nextSuffix),
		))
	}
	l.end()
}

// emitRootLatestWrappers emits the Encode, Open and Verify wrappers for root in the
// newest revision.
//
// Takes root (string) which names the root Go type.
func (l *lineageEmitter) emitRootLatestWrappers(root string) {
	latestIndex := len(l.revisions) - 1
	latestSuffix := l.revisionSuffix(latestIndex)

	if l.emitRocqDirectives {
		l.rocqLine("inline claim=P-CODEGEN-PERF")
		l.rocqLine("borrows root claim=P-CODEGEN-PERF")
		l.rocqLine("ensures root == nil ==> result.1 != nil claim=P-CODEGEN-PERF")
	}
	l.beginFunction(
		lineageAPIEncode+root+"WithOptions", nil,
		signature(
			parameters(parameterDestination(), parameter(pointerTo(identifier(root)), "root"), parameter(wireEncodeOptions, "options")),
			parameters(parameter(byteSliceType()), parameter(errorID)),
		),
	)
	l.add(local(token.VAR, encoderID.Name, identifier(root+lineageEncoderSymbol)))
	encodeMethod := "EncodeWithOptions"
	if !l.rootIsFixed(latestIndex, root) {
		encodeMethod = "pwkEncodeOnce"
	}
	l.add(giveBack(invoke(selector(encoderID, encodeMethod), destinationID, rootID, optionsID)))
	l.end()

	l.beginFunction(
		lineageAPIEncode+root, nil,
		signature(
			parameters(parameterDestination(), parameter(pointerTo(identifier(root)), "root"), parameter(variadic(selector(wireID, "EncodeOption")), "options")),
			parameters(parameter(byteSliceType()), parameter(errorID)),
		),
	)
	l.add(local(token.VAR, encoderID.Name, identifier(root+lineageEncoderSymbol)))
	l.add(giveBack(spreadCall(selector(encoderID, lineageAPIEncode), destinationID, rootID, optionsID)))
	l.end()

	if l.latestEmitter().scope.surface.verifyOnEncode() {
		l.emitLatestLimitsWrappers(root, latestSuffix)
	}

	viewResults := parameters(parameter(identifier(root+viewSuffix)), parameter(errorID))
	l.emitLatestForwardPair(lineageAPIOpen+root+"Latest", lineageAPIOpen+root+latestSuffix, root, viewResults)
	l.emitLatestForwardPair(lineageAPIOpen+root+"LatestClone", lineageAPIOpen+root+latestSuffix+symbolClone, root, viewResults)
	l.emitLatestForwardPair(lineageAPIVerify+root+"Latest", lineageAPIVerify+root+latestSuffix, root, parameters(parameter(errorID)))
}

// emitLatestLimitsWrappers emits latest-revision encoder limit constructors and option
// helpers for root.
//
// Takes root (string) which names the root Go type.
// Takes latestSuffix (string) which identifies the latest revision suffix.
func (l *lineageEmitter) emitLatestLimitsWrappers(root, latestSuffix string) {
	l.beginFunction(
		lineageNewPrefix+root+lineageEncoderSymbol+lineageWithLimitsSuffix, nil,
		signature(parameters(parameterLimits()), parameters(parameter(pointerTo(identifier(root+lineageEncoderSymbol))))),
	)
	l.add(giveBack(invoke(identifier(lineageNewPrefix+root+latestSuffix+lineageEncoderSymbol+lineageWithLimitsSuffix), limitsID)))
	l.end()

	if l.latestEmitter().scope.surface.builder() {
		l.beginFunction(
			lineageNewPrefix+root+lineageBuilderSymbol+lineageWithLimitsSuffix, nil,
			signature(parameters(parameterLimits()), parameters(parameter(pointerTo(identifier(root+lineageBuilderSymbol))))),
		)
		l.add(giveBack(invoke(identifier(lineageNewPrefix+root+latestSuffix+lineageBuilderSymbol+lineageWithLimitsSuffix), limitsID)))
		l.end()
	}

	l.beginFunction(
		root+"EncodeOptions", nil,
		signature(parameters(parameter(wireVerifyLimits, limitsID.Name)), parameters(parameter(wireEncodeOptions))),
	)
	l.add(giveBack(invoke(selector(wireID, "EncodeOptionsWithLimits"), limitsID)))
	l.end()
}

// emitDispatchEntryPoints emits the schema-level revision detector and the Detect, Verify
// and Match dispatchers of every root.
func (l *lineageEmitter) emitDispatchEntryPoints() {
	l.emitDetectSchemaRevision()
	for _, target := range l.rootTargets() {
		if target.checkRootSection {
			l.emitRootDetectFunction(target)
		}
		l.emitRootVerifyFunctions(target)
		l.emitRootMatchFunction(target)
	}
}

// emitDetectSchemaRevision emits the detector that returns the matched schema revision
// and the parsed header, including header.RootSectionID.
func (l *lineageEmitter) emitDetectSchemaRevision() {
	l.beginFunction(
		l.detectFunctionName(), nil,
		signature(parameters(parameterBuffer(), parameterLimits(), parameterSalt()), parameters(parameter(identifier(l.revisionType())), parameter(wireHeader), parameter(errorID))),
	)
	l.emitHeaderPreamble(limitsID, func(err ast.Expr) []ast.Expr {
		return []ast.Expr{identifier(l.unknownRevision()), composite(wireHeader), err}
	})
	l.add(set(revisionID, token.DEFINE, l.matchRevisionCall(unary(token.AND, headerID), invoke(identifier(l.sharedSymbol(lineageHelperActiveSalt)), saltID))))
	l.add(returnIf(binaryExpression(revisionID, token.EQL, identifier(l.unknownRevision())), identifier(l.unknownRevision()), headerID, wireErrSchemaMismatch))
	l.add(giveBack(revisionID, headerID, nilID))
	l.end()
}

// matchRevisionCall builds the call that matches header against the lineage revisions.
//
// Takes header (ast.Expr) which is a *wire.Header expression.
// Takes salt (ast.Expr) which is the active salt expression.
//
// Returns ast.Expr which evaluates to the matched revision.
func (l *lineageEmitter) matchRevisionCall(header, salt ast.Expr) ast.Expr {
	return invoke(identifier(l.sharedSymbol(lineageHelperMatchRevision)), header, identifier(symbolActiveLimits), salt)
}

// emitRootDetectFunction emits Detect<Root>Revision, which checks both the revision
// identity and that header.RootSectionID matches the root in that revision.
//
// Takes target (lineageRootTarget) which selects the root and its revisions.
func (l *lineageEmitter) emitRootDetectFunction(target lineageRootTarget) {
	l.beginFunction(
		rootDetectFunctionName(target.name), nil,
		signature(parameters(parameterBuffer(), parameterLimits(), parameterSalt()), parameters(parameter(identifier(l.revisionType())), parameter(wireHeader), parameter(errorID))),
	)
	l.emitHeaderPreamble(l.limitsArgument(target.name), func(err ast.Expr) []ast.Expr {
		return []ast.Expr{identifier(l.unknownRevision()), composite(wireHeader), err}
	})
	l.add(set(revisionID, token.DEFINE, l.matchRevisionCall(unary(token.AND, headerID), invoke(identifier(l.sharedSymbol(lineageHelperActiveSalt)), saltID))))
	l.begin(switchOn(nil, revisionID))
	for _, index := range target.revisionIndices {
		suffix := l.revisionSuffix(index)
		l.cases(l.expression(l.revisionConstant(suffix)))
		l.emitRootSectionGuard(target, suffix, identifier(l.unknownRevision()), headerID, wireErrInvalidDirectory)
		l.add(giveBack(revisionID, headerID, nilID))
	}
	l.cases()
	l.add(giveBack(identifier(l.unknownRevision()), headerID, wireErrSchemaMismatch))
	l.end()
	l.end()
}

// emitRootVerifyFunctions emits Verify<Root>, Verify<Root>Detailed and the dispatch
// helpers they share.
//
// Takes target (lineageRootTarget) which selects the root and its revisions.
func (l *lineageEmitter) emitRootVerifyFunctions(target lineageRootTarget) {
	dispatched := l.rootSymbol(target, lineageHelperVerifyDispatched, "")
	activeLimits := identifier(symbolActiveLimits)
	activeSalt := invoke(identifier(l.sharedSymbol(lineageHelperActiveSalt)), saltID)

	l.beginFunction(lineageAPIVerify+target.name, nil, signature(parameters(parameterBuffer(), parameterLimits(), parameterSalt()), parameters(parameter(errorID))))
	l.emitHeaderPreamble(l.limitsArgument(target.name), func(err ast.Expr) []ast.Expr { return []ast.Expr{err} })
	l.add(set(activeSaltID, token.DEFINE, activeSalt))
	l.add(giveBack(invoke(identifier(dispatched), bufferID, unary(token.AND, headerID), activeLimits, activeSaltID, nilID)))
	l.end()

	l.beginFunction(
		lineageAPIVerify+target.name+"Detailed", nil,
		signature(parameters(parameterBuffer(), parameterLimits(), parameterSalt()), parameters(parameter(wireVerifyDiagnostic), parameter(errorID))),
	)
	l.add(local(token.VAR, diagnosticID.Name, wireVerifyDiagnostic))
	l.emitDetailedHeaderPreamble(l.limitsArgument(target.name))
	l.add(set(activeSaltID, token.DEFINE, activeSalt))
	l.add(set(errID, token.ASSIGN, invoke(identifier(dispatched), bufferID, unary(token.AND, headerID), activeLimits, activeSaltID, unary(token.AND, diagnosticID))))
	l.add(giveBack(diagnosticID, errID))
	l.end()

	l.emitRootVerifyDispatched(target, dispatched)
}

// emitDetailedHeaderPreamble generates header and checksum diagnostics for
// Verify<Root>Detailed.
//
// Takes limits (ast.Expr) which uses the root's default when the caller passes nil.
func (l *lineageEmitter) emitDetailedHeaderPreamble(limits ast.Expr) {
	fallbackLimits := identifier(symbolFallbackLimits)
	activeLimits := identifier(symbolActiveLimits)
	l.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	l.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, limits, unary(token.AND, fallbackLimits))))
	l.add(local(token.VAR, headerID.Name, wireHeader))
	l.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	l.begin(when(errNotNil()))
	l.add(returnIf(
		invoke(selector(identifier("errors"), "Is"), errID, selector(wireID, "ErrChecksumMismatch")),
		diagnosticID,
		invoke(
			selector(wireID, "FailVerify"), unary(token.AND, diagnosticID), selector(wireID, "PhaseChecksum"), integer(0), integer(headerChecksumOffset), integer(0),
			quoted("checksum validation failed"), errID,
		),
	))
	l.add(giveBack(
		diagnosticID,
		invoke(selector(wireID, "FailVerify"), unary(token.AND, diagnosticID), wirePhaseHeader, integer(0), integer(0), integer(0), quoted(lineageHeaderFailureMessage), errID),
	))
	l.end()
}

// emitRootVerifyDispatched emits the per-root revision switch and the per-revision verify
// shims it calls.
//
// Takes target (lineageRootTarget) which selects the root and its revisions.
// Takes dispatched (string) which names the switch helper.
func (l *lineageEmitter) emitRootVerifyDispatched(target lineageRootTarget, dispatched string) {
	l.beginFunction(
		dispatched, nil,
		signature(parameters(parameterBuffer(), parameterHeader(), parameterLimitsPointer(), parameter(byteSliceType(), activeSaltID.Name), parameterDiagnostic()), parameters(parameter(errorID))),
	)
	l.begin(switchOn(nil, invoke(identifier(l.sharedSymbol(lineageHelperMatchRevision)), headerID, limitsID, activeSaltID)))
	for _, index := range target.revisionIndices {
		suffix := l.revisionSuffix(index)
		l.cases(l.expression(l.revisionConstant(suffix)))
		l.emitRootSectionGuard(target, suffix, verificationFailure(
			wirePhaseHeader, integer(0), integer(headerRootOffset), integer(0), quoted("root section ID mismatch"), wireErrInvalidDirectory,
		))
		l.add(giveBack(invoke(identifier(l.rootSymbol(target, lineageHelperVerifyOne, suffix)), bufferID, headerID, limitsID, diagnosticID)))
	}
	l.cases()
	l.add(giveBack(verificationFailure(
		wirePhaseHeader, integer(0), integer(verifyHeaderCompatibilityOffset), integer(0), quoted("schema compatibility ID mismatch"),
		wireErrSchemaMismatch,
	)))
	l.end()
	l.end()

	for _, index := range target.revisionIndices {
		suffix := l.revisionSuffix(index)
		prefix := l.revisionInternalPrefix(index)
		l.beginFunction(
			l.rootSymbol(target, lineageHelperVerifyOne, suffix), nil,
			signature(parameters(parameterBuffer(), parameterHeader(), parameterLimitsPointer(), parameterDiagnostic()), parameters(parameter(errorID))),
		)
		l.add(local(token.VAR, sectionsID.Name, arrayOf(identifier(prefix+symbolSlotCount), identifier(l.sharedSymbol(symbolSectionMetadata)))))
		l.add(giveBack(invoke(identifier(l.rootVerifyBodyName(index, target.name)), bufferID, headerID, limitsID, unary(token.AND, sectionsID), diagnosticID)))
		l.end()
	}
}

// emitRootMatchFunction emits Match<Root> for zero-copy view dispatch by revision.
//
// Takes target (lineageRootTarget) which selects the root and its revisions.
func (l *lineageEmitter) emitRootMatchFunction(target lineageRootTarget) {
	matcher := identifier(lineageMatcherParameter)
	l.beginFunction(
		lineageAPIMatch+target.name, nil,
		signature(
			parameters(parameterBuffer(), parameterLimits(), parameter(identifier(target.name+lineageMatcherSymbol), matcher.Name), parameterSalt()),
			parameters(parameter(errorID)),
		),
	)
	l.emitHeaderPreamble(l.limitsArgument(target.name), func(err ast.Expr) []ast.Expr { return []ast.Expr{err} })
	l.add(set(activeSaltID, token.DEFINE, invoke(identifier(l.sharedSymbol(lineageHelperActiveSalt)), saltID)))
	l.begin(switchOn(nil, l.matchRevisionCall(unary(token.AND, headerID), activeSaltID)))
	for _, index := range target.revisionIndices {
		suffix := l.revisionSuffix(index)
		callback := selector(matcher, lineageMatcherFieldPrefix+suffix)
		l.cases(l.expression(l.revisionConstant(suffix)))
		l.emitRootSectionGuard(target, suffix, wireErrInvalidDirectory)
		l.add(returnIf(binaryExpression(callback, token.EQL, nilID), selector(wireID, "ErrUnhandledRevision")))
		l.add(multiSet(
			expressions(viewID, openErrID), token.DEFINE,
			invoke(identifier(l.rootOpenBodyName(index, target.name)), bufferID, unary(token.AND, headerID), identifier(symbolActiveLimits)),
		))
		l.add(returnIf(binaryExpression(openErrID, token.NEQ, nilID), openErrID))
		l.add(giveBack(invoke(callback, viewID)))
	}
	l.cases()
	l.add(giveBack(wireErrSchemaMismatch))
	l.end()
	l.end()
}

// emitUpcasterEntryPoints emits the upcasting decoders and openers of every root that two
// or more revisions declare.
func (l *lineageEmitter) emitUpcasterEntryPoints() {
	for _, target := range l.rootTargets() {
		if len(target.revisionIndices) < minimumUpcastRevisions {
			continue
		}
		l.emitDecodeWithUpcaster(target)
		l.emitOpenWithUpcaster(target)
		l.emitHistoricalUpcastHelpers(target)
		l.emitDecodeRevisionSwitch(target)
		l.emitUpcastDecodeAndSteps(target)
		l.emitUpcastChains(target)
	}
}

// emitDecodeWithUpcaster emits Decode<Root>WithUpcaster, which decodes the latest
// revision directly and upgrades earlier ones.
//
// Takes target (lineageRootTarget) which selects the root and its revisions.
func (l *lineageEmitter) emitDecodeWithUpcaster(target lineageRootTarget) {
	root := identifier(target.name)
	latestIndex := target.latestIndex()
	l.beginFunction(
		symbolDecode+target.name+"WithUpcaster", nil,
		signature(parameters(parameterBuffer(), parameterLimits(), parameter(identifier(target.upcasterType()), upcasterID.Name), parameterSalt()),
			parameters(parameter(root), parameter(errorID))),
	)
	l.add(returnIf(binaryExpression(upcasterID, token.EQL, nilID), composite(root), selector(wireID, "ErrNilUpcaster")))
	l.emitHeaderPreamble(l.limitsArgument(target.name), func(err ast.Expr) []ast.Expr { return []ast.Expr{composite(root), err} })
	l.add(set(activeSaltID, token.DEFINE, invoke(identifier(l.sharedSymbol(lineageHelperActiveSalt)), saltID)))
	l.begin(when(latestFastMatch(target, l.revisionSuffix(latestIndex))))
	l.add(multiSet(
		expressions(viewID, openErrID), token.DEFINE,
		invoke(identifier(l.rootOpenBodyName(latestIndex, target.name)), bufferID, unary(token.AND, headerID), identifier(symbolActiveLimits)),
	))
	l.add(returnIf(binaryExpression(openErrID, token.NEQ, nilID), composite(root), openErrID))
	l.add(giveBack(invoke(selector(viewID, symbolDecode)), nilID))
	l.end()
	l.add(giveBack(invoke(
		identifier(l.rootSymbol(target, lineageHelperDecodeHistorical, "")),
		bufferID, unary(token.AND, headerID), identifier(symbolActiveLimits), activeSaltID, upcasterID,
	)))
	l.end()
}

// emitOpenWithUpcaster emits Open<Root>WithUpcaster, which opens the latest revision
// directly and re-encodes upgraded earlier ones.
//
// Takes target (lineageRootTarget) which selects the root and its revisions.
func (l *lineageEmitter) emitOpenWithUpcaster(target lineageRootTarget) {
	latestIndex := target.latestIndex()
	viewType := identifier(target.name + viewSuffix)
	openHistorical := l.rootSymbol(target, lineageHelperOpenHistorical, "")
	if l.emitRocqDirectives {
		var coldHelpers []string
		hasDAG := false
		l.withRevisionRoot(latestIndex, target.name, func(generator *emitter) {
			coldHelpers = generator.verifyBodyColdHelpers()
			hasDAG = len(generator.verifyDAGColdHelpers()) > 0
		})
		exceptClause := "except=indirect"
		if hasDAG {
			exceptClause = "except=growth,indirect"
		}
		l.rocqLine("allocates 0 %s via=%s claim=P-CODEGEN-PERF", exceptClause, strings.Join(append([]string{openHistorical}, coldHelpers...), ","))
		l.rocqLine("no-narrowing claim=P-CODEGEN-PERF")
		l.rocqLine("borrows result.0 from=buffer claim=P-CODEGEN-PERF")
		l.rocqLine("ensures upcaster == nil ==> result.1 != nil claim=P-LINEAGE-DISPATCH")
	}
	l.beginFunction(
		lineageAPIOpen+target.name+"WithUpcaster", nil,
		signature(parameters(parameterBuffer(), parameterLimits(), parameter(identifier(target.upcasterType()), upcasterID.Name), parameterSalt()),
			parameters(parameter(viewType), parameter(errorID))),
	)
	l.add(returnIf(binaryExpression(upcasterID, token.EQL, nilID), composite(viewType), selector(wireID, "ErrNilUpcaster")))
	l.emitHeaderPreamble(l.limitsArgument(target.name), func(err ast.Expr) []ast.Expr { return []ast.Expr{composite(viewType), err} })
	l.add(set(activeSaltID, token.DEFINE, invoke(identifier(l.sharedSymbol(lineageHelperActiveSalt)), saltID)))
	l.add(returnIf(
		latestFastMatch(target, l.revisionSuffix(latestIndex)),
		invoke(identifier(l.rootOpenBodyName(latestIndex, target.name)), bufferID, unary(token.AND, headerID), identifier(symbolActiveLimits)),
	))
	l.add(giveBack(invoke(identifier(openHistorical), bufferID, unary(token.AND, headerID), identifier(symbolActiveLimits), activeSaltID, upcasterID)))
	l.end()
}

// emitHistoricalUpcastHelpers emits the cold decode and open paths that read and promote
// older revisions of target.
//
// Takes target (lineageRootTarget) which selects the root and its revisions.
func (l *lineageEmitter) emitHistoricalUpcastHelpers(target lineageRootTarget) {
	latestIndex := target.latestIndex()
	latestSuffix := l.revisionSuffix(latestIndex)
	root := target.name
	viewType := identifier(root + viewSuffix)
	decodeRevision := identifier(l.rootSymbol(target, lineageHelperDecodeRevision, ""))
	historicalParameters := parameters(
		parameterBuffer(), parameterHeader(), parameterLimitsPointer(),
		parameter(byteSliceType(), activeSaltID.Name), parameter(identifier(target.upcasterType()), upcasterID.Name),
	)
	matchRevision := invoke(identifier(l.sharedSymbol(lineageHelperMatchRevision)), headerID, limitsID, activeSaltID)

	l.directive(noInlineDirective)
	l.beginFunction(l.rootSymbol(target, lineageHelperDecodeHistorical, ""), nil, signature(historicalParameters, parameters(parameter(identifier(root)), parameter(errorID))))
	l.add(set(revisionID, token.DEFINE, matchRevision))
	l.add(giveBack(invoke(decodeRevision, revisionID, bufferID, headerID, limitsID, upcasterID)))
	l.end()

	l.directive(noInlineDirective)
	l.beginFunction(l.rootSymbol(target, lineageHelperOpenHistorical, ""), nil, signature(historicalParameters, parameters(parameter(viewType), parameter(errorID))))
	l.add(set(revisionID, token.DEFINE, matchRevision))
	l.begin(when(binaryExpression(revisionID, token.EQL, identifier(l.revisionConstant(latestSuffix)))))
	l.emitRootSectionGuard(target, latestSuffix, composite(viewType), wireErrInvalidDirectory)
	l.add(giveBack(invoke(identifier(l.rootOpenBodyName(latestIndex, root)), bufferID, headerID, limitsID)))
	l.end()
	latest, encoded := identifier("latest"), identifier("encoded")
	l.add(multiSet(expressions(latest, errID), token.DEFINE, invoke(decodeRevision, revisionID, bufferID, headerID, limitsID, upcasterID)))
	l.add(returnIf(errNotNil(), composite(viewType), errID))
	l.begin(multiSet(
		expressions(encoded, errID), token.DEFINE,
		invoke(identifier(lineageAPIEncode+root+latestSuffix+"WithOptions"), nilID, unary(token.AND, latest), composite(wireEncodeOptions)),
	))
	l.element(keyed(identifier("FingerprintSalt"), activeSaltID))
	l.element(keyed(identifier("Checksum"), binaryExpression(binaryExpression(selector(headerID, "Flags"), token.AND, selector(wireID, "FlagHasChecksum")), token.NEQ, integer(0))))
	l.end()
	l.add(returnIf(errNotNil(), composite(viewType), errID))
	l.add(returnIf(
		binaryExpression(lengthOf(activeSaltID), token.GTR, integer(0)),
		invoke(
			identifier(lineageAPIOpen+root+latestSuffix+symbolWithIdentity), encoded, limitsID,
			invoke(identifier(symbolNewPrefix+root+latestSuffix+lineageIdentitySymbol), activeSaltID),
		),
	))
	l.add(giveBack(invoke(identifier(lineageAPIOpen+root+latestSuffix), encoded, limitsID)))
	l.end()
}

// emitDecodeRevisionSwitch dispatches each matched revision of target into its isolated
// upcast chain.
//
// Takes target (lineageRootTarget) which selects the root and its revisions.
func (l *lineageEmitter) emitDecodeRevisionSwitch(target lineageRootTarget) {
	root := identifier(target.name)
	latestIndex := target.latestIndex()
	latestSuffix := l.revisionSuffix(latestIndex)
	l.beginFunction(
		l.rootSymbol(target, lineageHelperDecodeRevision, ""), nil,
		signature(
			parameters(
				parameter(identifier(l.revisionType()), "revision"), parameterBuffer(), parameterHeader(), parameterLimitsPointer(),
				parameter(identifier(target.upcasterType()), upcasterID.Name),
			),
			parameters(parameter(root), parameter(errorID)),
		),
	)
	l.begin(switchOn(nil, revisionID))
	l.cases(l.expression(l.revisionConstant(latestSuffix)))
	l.emitRootSectionGuard(target, latestSuffix, composite(root), wireErrInvalidDirectory)
	l.add(multiSet(expressions(viewID, errID), token.DEFINE, invoke(identifier(l.rootOpenBodyName(latestIndex, target.name)), bufferID, headerID, limitsID)))
	l.add(returnIf(errNotNil(), composite(root), errID))
	l.add(giveBack(invoke(selector(viewID, symbolDecode)), nilID))
	for position := len(target.revisionIndices) - 2; position >= 0; position-- {
		suffix := l.revisionSuffix(target.revisionIndices[position])
		l.cases(l.expression(l.revisionConstant(suffix)))
		l.emitRootSectionGuard(target, suffix, composite(root), wireErrInvalidDirectory)
		l.add(giveBack(invoke(identifier(l.rootSymbol(target, lineageHelperChainFrom, suffix)), bufferID, headerID, limitsID, upcasterID)))
	}
	l.cases()
	l.add(giveBack(composite(root), wireErrSchemaMismatch))
	l.end()
	l.end()
}

// emitUpcastDecodeAndSteps emits the isolated Decode<Suffix> and Step<From>To<To> helpers
// of target.
//
// Takes target (lineageRootTarget) which selects the root and its revisions.
func (l *lineageEmitter) emitUpcastDecodeAndSteps(target lineageRootTarget) {
	for position := range len(target.revisionIndices) - 1 {
		fromIndex, toIndex := target.revisionIndices[position], target.revisionIndices[position+1]
		fromSuffix, toSuffix := l.revisionSuffix(fromIndex), l.revisionSuffix(toIndex)
		fromType, toType := identifier(target.name+fromSuffix), identifier(target.name+toSuffix)

		l.beginFunction(
			l.rootSymbol(target, symbolDecode, fromSuffix), nil,
			signature(parameters(parameterBuffer(), parameterHeader(), parameterLimitsPointer()), parameters(parameter(fromType), parameter(errorID))),
		)
		l.add(multiSet(expressions(viewID, errID), token.DEFINE, invoke(identifier(l.rootOpenBodyName(fromIndex, target.name)), bufferID, headerID, limitsID)))
		l.add(returnIf(errNotNil(), composite(fromType), errID))
		l.add(giveBack(invoke(selector(viewID, symbolDecode)), nilID))
		l.end()

		l.beginFunction(
			l.rootStepName(target, fromSuffix, toSuffix), nil,
			signature(
				parameters(parameter(fromType, "previous"), parameter(identifier(target.upcasterType()), upcasterID.Name)),
				parameters(parameter(toType), parameter(errorID)),
			),
		)
		l.add(multiSet(expressions(nextID, errID), token.DEFINE, invoke(selector(upcasterID, lineageUpcastMethod(fromSuffix, toSuffix)), identifier("previous"))))
		message := fmt.Sprintf("upcast V%d to V%d: %%w", l.revisions[fromIndex].Version, l.revisions[toIndex].Version)
		l.add(returnIf(errNotNil(), composite(toType), invoke(selector(identifier("fmt"), "Errorf"), quoted(message), errID)))
		l.add(giveBack(nextID, nilID))
		l.end()
	}
}

// emitUpcastChains emits the isolated ChainFrom<Suffix> and PromoteFrom<Suffix> helpers
// that carry a decoded value of target up to the latest revision.
//
// Takes target (lineageRootTarget) which selects the root and its revisions.
func (l *lineageEmitter) emitUpcastChains(target lineageRootTarget) {
	root := identifier(target.name)
	lastPosition := len(target.revisionIndices) - 1
	upcasterParameter := parameter(identifier(target.upcasterType()), upcasterID.Name)
	for position := lastPosition - 1; position >= 0; position-- {
		startSuffix := l.revisionSuffix(target.revisionIndices[position])
		nextSuffix := l.revisionSuffix(target.revisionIndices[position+1])
		l.beginFunction(
			l.rootSymbol(target, lineageHelperChainFrom, startSuffix), nil,
			signature(parameters(parameterBuffer(), parameterHeader(), parameterLimitsPointer(), upcasterParameter), parameters(parameter(root), parameter(errorID))),
		)
		startValue := identifier(lineageUpcastCurrent + startSuffix)
		l.add(multiSet(expressions(startValue, errID), token.DEFINE, invoke(identifier(l.rootSymbol(target, symbolDecode, startSuffix)), bufferID, headerID, limitsID)))
		l.add(returnIf(errNotNil(), composite(root), errID))
		l.emitUpcastHop(target, root, startValue, identifier(lineageUpcastCurrent+nextSuffix), startSuffix, nextSuffix, position+1 == lastPosition)
		l.end()
	}

	for position := lastPosition - 1; position >= 1; position-- {
		currentSuffix := l.revisionSuffix(target.revisionIndices[position])
		nextSuffix := l.revisionSuffix(target.revisionIndices[position+1])
		l.beginFunction(
			l.rootSymbol(target, lineageHelperPromoteFrom, currentSuffix), nil,
			signature(
				parameters(parameter(identifier(target.name+currentSuffix), lineageUpcastCurrent), upcasterParameter),
				parameters(parameter(root), parameter(errorID)),
			),
		)
		l.emitUpcastHop(target, root, identifier(lineageUpcastCurrent), nextID, currentSuffix, nextSuffix, position+1 == lastPosition)
		l.end()
	}
}

// emitUpcastHop emits one upcast step and, unless it reaches the latest revision, the
// promotion of its result.
//
// Takes target (lineageRootTarget) which selects the root qualifier.
// Takes root (*ast.Ident) which names the latest root type.
// Takes value (*ast.Ident) which holds the value to upcast.
// Takes next (*ast.Ident) which receives the upcast value before promotion.
// Takes fromSuffix (string) which distinguishes the source revision.
// Takes toSuffix (string) which distinguishes the target revision.
// Takes last (bool) which is true when toSuffix is the latest revision.
func (l *lineageEmitter) emitUpcastHop(target lineageRootTarget, root, value, next *ast.Ident, fromSuffix, toSuffix string, last bool) {
	step := invoke(identifier(l.rootStepName(target, fromSuffix, toSuffix)), value, upcasterID)
	if last {
		l.add(giveBack(step))
		return
	}
	l.add(multiSet(expressions(next, errID), token.DEFINE, step))
	l.add(returnIf(errNotNil(), composite(root), errID))
	l.add(giveBack(invoke(identifier(l.rootSymbol(target, lineageHelperPromoteFrom, toSuffix)), next, upcasterID)))
}

// latestFastMatch builds the unsalted latest-revision check that lets the upcasting entry
// points skip the revision switch.
//
// Takes target (lineageRootTarget) which selects the root and whether to check its root
// section.
// Takes latestSuffix (string) which identifies the latest revision suffix.
//
// Returns ast.Expr which is true when the header matches the latest revision of target.
func latestFastMatch(target lineageRootTarget, latestSuffix string) ast.Expr {
	match := binaryExpression(
		binaryExpression(
			binaryExpression(lengthOf(activeSaltID), token.EQL, integer(0)), token.LAND,
			binaryExpression(selector(headerID, symbolSchemaFingerprint), token.EQL, identifier(expectedFingerprintVariable(target.name+latestSuffix))),
		),
		token.LAND,
		binaryExpression(selector(headerID, symbolSchemaCompatibilityID), token.EQL, identifier(expectedCompatibilityConstant(target.name+latestSuffix))),
	)
	if !target.checkRootSection {
		return match
	}
	return binaryExpression(
		match, token.LAND,
		binaryExpression(selector(headerID, symbolRootSectionID), token.EQL, identifier(rootSectionIDConstant(target.name+latestSuffix))),
	)
}

// rootDetectFunctionName names the revision detector of root.
//
// In a single-root lineage this matches lineageEmitter.detectFunctionName.
//
// Takes root (string) which names the root record.
//
// Returns string which names the generated function.
func rootDetectFunctionName(root string) string {
	return lineageAPIDetect + root + lineageRevisionSymbol
}
