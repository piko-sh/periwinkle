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
	"cmp"
	"context"
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"slices"
	"strings"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// outputLineageFileExtension ends the lineage coordinator filename.
	outputLineageFileExtension = "_lineage_pwk.go"

	// minimumUpcastRevisions sets the first lineage size that needs upcasting.
	minimumUpcastRevisions = 2

	// lineageExtraFileCapacity allows for the coordinator, tests and JSON helpers.
	lineageExtraFileCapacity = 3

	// lineageRevisionSymbol ends the generated revision type and starts its members.
	lineageRevisionSymbol = "Revision"

	// lineageRevisionUnknown names the revision member for an unmatched header.
	lineageRevisionUnknown = "Unknown"

	// lineageUpcasterSymbol ends the generated upcaster interface name.
	lineageUpcasterSymbol = "Upcaster"

	// lineageUpcastCurrent starts the local that holds the value being upcast.
	lineageUpcastCurrent = "current"

	// lineageUpcastStep starts the helper that upcasts one revision.
	lineageUpcastStep = "Step"

	// lineageUpcastHop joins the source and target revision in hop names.
	lineageUpcastHop = "To"

	// lineageAPIOpen prefixes functions that verify a frame and return a view.
	lineageAPIOpen = "Open"

	// lineageAPIVerify starts the exported functions that only verify a frame.
	lineageAPIVerify = "Verify"

	// lineageAPIEncode starts the exported functions that encode a value.
	lineageAPIEncode = "Encode"

	// lineageAPIMatch prefixes the function that dispatches a view by revision.
	lineageAPIMatch = "Match"

	// lineageAPIDetect starts the exported function that reports a frame revision.
	lineageAPIDetect = "Detect"

	// lineageAPIInspect starts the exported functions that render a frame as JSON.
	lineageAPIInspect = "Inspect"

	// lineageEncoderSymbol ends the generated reusable encoder type.
	lineageEncoderSymbol = "Encoder"

	// lineageBuilderSymbol ends the generated builder type.
	lineageBuilderSymbol = "Builder"

	// lineageDecoderSymbol ends the generated reusable decoder type.
	lineageDecoderSymbol = "Decoder"

	// lineageIdentitySymbol ends the generated identity type.
	lineageIdentitySymbol = "Identity"

	// lineagePartialViewSymbol ends the generated lazily checked view type.
	lineagePartialViewSymbol = "PartialView"
)

var (
	// ErrEmptyLineage reports that GenerateLineage received zero revisions.
	ErrEmptyLineage = errors.New("periwinkle: lineage has no revisions")

	// ErrTooManyRevisions reports that a lineage exceeds the configured revision cap.
	ErrTooManyRevisions = errors.New("periwinkle: lineage revision count exceeds limit")

	// errInvalidRevision reports a zero version, nil schema or mismatched root.
	errInvalidRevision = errors.New("periwinkle: invalid lineage revision")
)

// lineagePlan holds validated inputs for multi-revision lineage codegen.
type lineagePlan struct {
	// rootName names the generated root type.
	rootName string

	// packageName names the Go package.
	packageName string

	// prefix starts every output filename.
	prefix string

	// revisions lists the revisions in ascending order.
	revisions []schema.LineageRevision
}

// lineageEmitter emits the <prefix>_lineage_pwk.go coordinator file.
type lineageEmitter struct {
	*syntax

	// packageName names the Go package.
	packageName string

	// rootName names the generated root type.
	rootName string

	// sharedPrefix qualifies helpers shared across revisions.
	sharedPrefix string

	// revisions lists the revisions in ascending order.
	revisions []schema.LineageRevision

	// emitters holds one generator per revision in the same order.
	emitters []*emitter

	// anyHasString enables shared string helpers for the lineage.
	anyHasString bool

	// anyHasBlob enables shared blob helpers for the lineage.
	anyHasBlob bool

	// anyHasDAG enables shared graph verification helpers.
	anyHasDAG bool

	// emitRocqDirectives enables verification directives.
	emitRocqDirectives bool
}

// newLineageCoordinator creates the emitter for the lineage file that ties the revisions
// together.
//
// Takes plan (lineagePlan) which holds the ordered revisions and output names.
// Takes revisionEmitters ([]*emitter) which receives each revision's generator.
// Takes output (*packageOutput) which enforces the generation limits.
// Takes sharedPrefix (string) which qualifies helpers shared across revisions.
// Takes emitRocqDirectives (bool) which enables verification directives.
//
// Returns *lineageEmitter which starts with no string, blob or DAG sections recorded.
func newLineageCoordinator(plan lineagePlan, revisionEmitters []*emitter, output *packageOutput, sharedPrefix string, emitRocqDirectives bool) *lineageEmitter {
	coordinator := &lineageEmitter{
		revisions:          plan.revisions,
		emitters:           revisionEmitters,
		packageName:        plan.packageName,
		rootName:           plan.rootName,
		sharedPrefix:       sharedPrefix,
		syntax:             newSyntax(output, emitRocqDirectives),
		anyHasString:       false,
		anyHasBlob:         false,
		anyHasDAG:          false,
		emitRocqDirectives: emitRocqDirectives,
	}
	return coordinator
}

// emitDecodeWithUpcaster decodes the latest payload or upgrades an earlier revision.
//
// Takes root (string) which names the root Go type.
// Takes latestSuffix (string) which distinguishes the latest revision.
// Takes activeSaltFunction (string) which selects the active fingerprint salt.
func (l *lineageEmitter) emitDecodeWithUpcaster(root string, latestSuffix string, activeSaltFunction string) {
	l.beginFunction(
		symbolDecode+root+"WithUpcaster", nil,
		signature(parameters(parameterBuffer(), parameterLimits(), parameter(identifier(l.upcasterType()), upcasterID.Name), parameterSalt()),
			parameters(parameter(identifier(root)), parameter(errorID))),
	)
	l.begin(when(binaryExpression(upcasterID, token.EQL, nilID)))
	l.add(giveBack(composite(identifier(root)), selector(wireID, "ErrNilUpcaster")))
	l.end()
	fallbackLimits := identifier(symbolFallbackLimits)
	activeLimits := identifier(symbolActiveLimits)
	l.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	l.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, limitsID, unary(token.AND, fallbackLimits))))
	l.add(local(token.VAR, headerID.Name, wireHeader))
	l.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	l.begin(when(errNotNil()))
	l.add(giveBack(composite(identifier(root)), errID))
	l.end()
	l.add(set(activeSaltID, token.DEFINE, invoke(identifier(activeSaltFunction), saltID)))
	l.begin(when(binaryExpression(
		binaryExpression(
			binaryExpression(lengthOf(activeSaltID), token.EQL, integer(0)), token.LAND,
			binaryExpression(selector(headerID, symbolSchemaFingerprint), token.EQL, identifier(expectedFingerprintVariable(root+latestSuffix))),
		),
		token.LAND,
		binaryExpression(selector(headerID, symbolSchemaCompatibilityID), token.EQL, identifier(expectedCompatibilityConstant(root+latestSuffix))),
	)))
	l.add(multiSet(expressions(viewID, openErrID), token.DEFINE, invoke(identifier(l.latestEmitter().openBodyFunctionName()), bufferID, unary(token.AND, headerID), activeLimits)))
	l.begin(when(binaryExpression(openErrID, token.NEQ, nilID)))
	l.add(giveBack(composite(identifier(root)), openErrID))
	l.end()
	l.add(giveBack(invoke(selector(viewID, symbolDecode)), nilID))
	l.end()
	l.add(giveBack(invoke(identifier(l.sharedSymbol("DecodeHistorical")), bufferID, unary(token.AND, headerID), activeLimits, activeSaltID, upcasterID)))
	l.end()
}

// sharedSymbol returns a lineage-shared unexported identifier.
//
// Takes name (string) which supplies the unqualified name.
//
// Returns string which names the generated symbol.
func (l *lineageEmitter) sharedSymbol(name string) string {
	return l.sharedPrefix + name
}

// latestRevision returns the newest revision in the lineage.
//
// Returns schema.LineageRevision which holds the most recent revision.
func (l *lineageEmitter) latestRevision() schema.LineageRevision {
	return l.revisions[len(l.revisions)-1]
}

// latestEmitter returns the emitter for the newest revision.
//
// Returns *emitter which holds the schema and its naming scope.
func (l *lineageEmitter) latestEmitter() *emitter {
	return l.emitters[len(l.emitters)-1]
}

// revisionSuffix returns the "V<K>" suffix for revision index.
//
// Takes index (int) which selects the revision in ascending version order.
//
// Returns string which distinguishes this version in exported names.
func (l *lineageEmitter) revisionSuffix(index int) string {
	return schema.RevisionSuffix(l.revisions[index].Version)
}

// revisionType names the generated revision enum type.
//
// Returns string which is the root name followed by Revision.
func (l *lineageEmitter) revisionType() string {
	return l.rootName + lineageRevisionSymbol
}

// revisionConstant names the revision enum member with the given suffix.
//
// Takes suffix (string) which distinguishes the member, such as V2.
//
// Returns string which names the generated constant.
func (l *lineageEmitter) revisionConstant(suffix string) string {
	return l.revisionType() + suffix
}

// unknownRevision names the revision enum member for an unmatched header.
//
// Returns string which names the generated constant.
func (l *lineageEmitter) unknownRevision() string {
	return l.revisionConstant(lineageRevisionUnknown)
}

// upcasterType names the generated interface that upgrades earlier revisions.
//
// Returns string which names the generated interface.
func (l *lineageEmitter) upcasterType() string {
	return l.rootName + lineageUpcasterSymbol
}

// detectFunctionName names the exported revision detector.
//
// Returns string which names the generated function.
func (l *lineageEmitter) detectFunctionName() string {
	return lineageAPIDetect + l.revisionType()
}

// stepFunctionName names the helper that upcasts one revision to the next.
//
// Takes fromSuffix (string) which distinguishes the source revision.
// Takes toSuffix (string) which distinguishes the target revision.
//
// Returns string which names the generated helper.
func (l *lineageEmitter) stepFunctionName(fromSuffix, toSuffix string) string {
	return l.sharedSymbol(lineageUpcastStep + fromSuffix + lineageUpcastHop + toSuffix)
}

// revisionInternalPrefix returns "pwk<Root>V<K>_" for revision index.
//
// Takes index (int) which selects the revision in ascending version order.
//
// Returns string which qualifies unexported helpers for this revision.
func (l *lineageEmitter) revisionInternalPrefix(index int) string {
	return "pwk" + l.rootName + l.revisionSuffix(index) + "_"
}

// emitFile builds and formats the lineage coordinator.
//
// Returns []byte which contains the formatted Go source.
// Returns error which reports a generation failure or an exhausted output budget.
func (l *lineageEmitter) emitFile() ([]byte, error) {
	l.emitVersionLock()
	l.emitConstants()
	l.emitVariables()
	l.emitTypesAndMethods()
	l.emitLatestWrappers()
	l.emitDispatchEntryPoints()
	if len(l.revisions) >= minimumUpcastRevisions {
		l.emitUpcasterEntryPoints()
	}
	l.emitRevisionMatcher()
	l.emitSharedHelpers()

	return l.render(l.packageName, l.emitRocqDirectives, true)
}

// emitConstants emits revision enum constants, latest identity aliases, and DAG
// constants.
func (l *lineageEmitter) emitConstants() {
	root := l.rootName
	latestSuffix := l.revisionSuffix(len(l.revisions) - 1)
	latestSchema := l.latestRevision().Schema

	l.group(token.CONST)
	l.valueSpecification(l.unknownRevision(), identifier(l.revisionType()), integer(0))
	for index := range l.revisions {
		suffix := l.revisionSuffix(index)
		l.valueSpecification(l.revisionConstant(suffix), identifier(l.revisionType()), integer(l.revisions[index].Version))
	}
	l.valueSpecification(root+"LatestRevision", identifier(l.revisionType()), identifier(l.revisionConstant(latestSuffix)))

	l.valueSpecification(expectedCompatibilityConstant(root), nil, identifier(expectedCompatibilityConstant(root+latestSuffix)))
	l.valueSpecification("Root"+root+"SectionID", nil, identifier("Root"+root+latestSuffix+"SectionID"))

	for index := range latestSchema.Enums {
		declaration := &latestSchema.Enums[index]
		scoped := declaration.Name + latestSuffix
		for valueIndex := range declaration.Values {
			item := &declaration.Values[valueIndex]
			l.valueSpecification(enumConstantName(declaration.Name, item.Name), nil, identifier(enumConstantName(scoped, item.Name)))
		}
	}
	for index := range latestSchema.Unions {
		declaration := &latestSchema.Unions[index]
		scoped := declaration.Name + latestSuffix
		l.valueSpecification(unionTagConstant(declaration.Name, "None"), nil, identifier(unionTagConstant(scoped, "None")))
		for variantIndex := range declaration.Variants {
			variant := &declaration.Variants[variantIndex]
			l.valueSpecification(unionTagConstant(declaration.Name, variant.Name), nil, identifier(unionTagConstant(scoped, variant.Name)))
		}
	}
	l.end()
}

// emitVariables emits the latest schema fingerprint variable alias.
func (l *lineageEmitter) emitVariables() {
	root := l.rootName
	latestSuffix := l.revisionSuffix(len(l.revisions) - 1)
	l.group(token.VAR)
	l.valueSpecification(expectedFingerprintVariable(root), nil, identifier(expectedFingerprintVariable(root+latestSuffix)))
	l.end()
}

// emitTypesAndMethods emits revision enum, latest aliases, Matcher, Upcaster, and
// helpers.
func (l *lineageEmitter) emitTypesAndMethods() {
	root := l.rootName
	l.emitRevisionTypeAndMethods(root)
	l.emitLatestTypeAliases(root)
	l.emitMatcherType(root)
	if len(l.revisions) >= minimumUpcastRevisions {
		l.emitUpcasterInterface(root)
	}
	l.emitSharedStructTypes()
}

// emitRevisionTypeAndMethods emits <Root>Revision with Valid() and String().
//
// Takes root (string) which names the root Go type.
func (l *lineageEmitter) emitRevisionTypeAndMethods(root string) {
	l.typeSpecification(l.revisionType(), uint32ID, false)

	l.beginFunction(symbolValid, parameters(parameter(identifier(l.revisionType()), revisionReceiverID.Name)), signature(nil, parameters(parameter(boolID))))
	l.begin(switchOn(nil, revisionReceiverID))
	caseValues := make([]ast.Expr, len(l.revisions))
	for index := range l.revisions {
		caseValues[index] = identifier(l.revisionConstant(l.revisionSuffix(index)))
	}
	l.cases(caseValues...)
	l.add(giveBack(trueID))
	l.cases()
	l.add(giveBack(falseID))
	l.end()
	l.end()

	l.beginFunction("String", parameters(parameter(identifier(l.revisionType()), revisionReceiverID.Name)), signature(nil, parameters(parameter(stringID))))
	l.begin(switchOn(nil, revisionReceiverID))
	l.cases(l.expression(l.unknownRevision()))
	l.add(giveBack(quoted("Unknown")))
	for index := range l.revisions {
		suffix := l.revisionSuffix(index)
		l.cases(l.expression(l.revisionConstant(suffix)))
		l.add(giveBack(quoted(suffix)))
	}
	l.cases()
	l.add(giveBack(binaryExpression(
		binaryExpression(quoted(root+"Revision("), token.ADD, invoke(selector(identifier("strconv"), "FormatUint"), asUint64(revisionReceiverID), integer(decimalRadix))),
		token.ADD, quoted(")"),
	)))
	l.end()
	l.end()
}

// emitLatestTypeAliases generates unsuffixed aliases for the latest revision's Go types.
//
// Takes root (string) which names the root Go type.
func (l *lineageEmitter) emitLatestTypeAliases(root string) {
	latestSuffix := l.revisionSuffix(len(l.revisions) - 1)
	latestSchema := l.latestRevision().Schema

	l.typeSpecification(root, identifier(root+latestSuffix), true)
	l.typeSpecification(root+viewSuffix, identifier(root+latestSuffix+viewSuffix), true)
	l.typeSpecification(root+lineageEncoderSymbol, identifier(root+latestSuffix+lineageEncoderSymbol), true)
	if l.latestEmitter().scope.surface.builder() {
		l.typeSpecification(root+lineageBuilderSymbol, identifier(root+latestSuffix+lineageBuilderSymbol), true)
	}
	l.typeSpecification(root+lineageDecoderSymbol, identifier(root+latestSuffix+lineageDecoderSymbol), true)
	l.typeSpecification(root+lineageIdentitySymbol, identifier(root+latestSuffix+lineageIdentitySymbol), true)
	partialViews := l.latestEmitter().scope.surface.partialViews()
	if partialViews {
		l.typeSpecification(root+"SectionView", identifier(root+latestSuffix+"SectionView"), true)
		l.typeSpecification(root+directorySuffix, identifier(root+latestSuffix+directorySuffix), true)
		l.typeSpecification(root+lineagePartialViewSymbol, identifier(root+latestSuffix+lineagePartialViewSymbol), true)
	}

	for index := range latestSchema.Enums {
		name := latestSchema.Enums[index].Name
		l.typeSpecification(name, identifier(name+latestSuffix), true)
	}
	for index := range latestSchema.Structs {
		name := latestSchema.Structs[index].Name
		l.typeSpecification(name, identifier(name+latestSuffix), true)
		l.typeSpecification(name+viewSuffix, identifier(name+latestSuffix+viewSuffix), true)
	}
	for index := range latestSchema.Unions {
		declaration := &latestSchema.Unions[index]
		scoped := declaration.Name + latestSuffix
		l.typeSpecification(declaration.Name, l.expression(scoped), true)
		l.typeSpecification(declaration.Name+viewSuffix, identifier(scoped+viewSuffix), true)
		l.typeSpecification(unionTagType(declaration.Name), identifier(unionTagType(scoped)), true)
		for variantIndex := range declaration.Variants {
			variant := &declaration.Variants[variantIndex]
			l.typeSpecification(unionVariantStruct(declaration.Name, variant.Name), l.expression(unionVariantStruct(scoped, variant.Name)), true)
		}
	}
	for index := range latestSchema.Records {
		record := &latestSchema.Records[index]
		if record.Synthetic || record.IsRoot {
			continue
		}
		scoped := record.Name + latestSuffix
		l.typeSpecification(record.Name, l.expression(scoped), true)
		l.typeSpecification(record.Name+viewSuffix, identifier(scoped+viewSuffix), true)
		if partialViews {
			l.typeSpecification(record.Name+lineagePartialViewSymbol, identifier(scoped+lineagePartialViewSymbol), true)
		}
	}
}

// emitMatcherType emits <Root>Matcher for zero-copy multi-revision view dispatch.
//
// Takes root (string) which names the root Go type.
func (l *lineageEmitter) emitMatcherType(root string) {
	l.beginType(root+"Matcher", structOf(nil), false)
	for index := range l.revisions {
		suffix := l.revisionSuffix(index)
		l.member(parameter(signature(parameters(parameter(identifier(root+suffix+viewSuffix), "view")), parameters(parameter(errorID))), "On"+suffix))
	}
	l.end()
}

// emitUpcasterInterface emits the compile-time chained <Root>Upcaster interface.
//
// Takes root (string) which names the root Go type.
func (l *lineageEmitter) emitUpcasterInterface(root string) {
	l.beginType(l.upcasterType(), interfaceOf(nil), false)
	for index := range len(l.revisions) - 1 {
		previousSuffix := l.revisionSuffix(index)
		nextSuffix := l.revisionSuffix(index + 1)
		l.member(parameter(
			signature(parameters(parameter(identifier(root+previousSuffix), "previous")), parameters(parameter(identifier(root+nextSuffix)), parameter(errorID))),
			lineageUpcastMethod(previousSuffix, nextSuffix),
		))
	}
	l.end()
}

// emitSharedStructTypes emits shared unexported structs once for the whole lineage.
func (l *lineageEmitter) emitSharedStructTypes() {
	l.typeSpecification(l.sharedSymbol(symbolSectionMetadata), selector(wireID, "SectionMeta"), true)
}

// emitLatestWrappers generates convenience functions for the latest revision.
func (l *lineageEmitter) emitLatestWrappers() {
	root := l.rootName
	latestSuffix := l.revisionSuffix(len(l.revisions) - 1)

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
	if !l.latestEmitter().fixedRoot() {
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

	l.emitLatestForwardPair(
		lineageAPIOpen+root+"Latest", lineageAPIOpen+root+latestSuffix, root,
		parameters(parameter(identifier(root+viewSuffix)), parameter(errorID)),
	)
	l.emitLatestForwardPair(
		lineageAPIOpen+root+"LatestClone", lineageAPIOpen+root+latestSuffix+symbolClone, root,
		parameters(parameter(identifier(root+viewSuffix)), parameter(errorID)),
	)
	l.emitLatestForwardPair(
		lineageAPIVerify+root+"Latest", lineageAPIVerify+root+latestSuffix, root,
		parameters(parameter(errorID)),
	)
}

// emitLatestForwardPair generates default and WithIdentity wrappers for the latest
// revision.
//
// Takes name (string) which names the default wrapper.
// Takes target (string) which names the revision-specific function.
// Takes root (string) which identifies the schema identity type.
// Takes results ([]*ast.Field) which declares the results of both wrappers.
func (l *lineageEmitter) emitLatestForwardPair(name, target, root string, results []*ast.Field) {
	l.beginFunction(name, nil, signature(parameters(parameterBuffer(), parameterLimits()), results))
	l.add(giveBack(invoke(identifier(target), bufferID, limitsID)))
	l.end()

	l.beginFunction(
		name+symbolWithIdentity, nil,
		signature(parameters(parameterBuffer(), parameterLimits(), parameter(identifier(root+lineageIdentitySymbol), identityID.Name)), results),
	)
	l.add(giveBack(invoke(identifier(target+symbolWithIdentity), bufferID, limitsID, identityID)))
	l.end()
}

// emitDispatchEntryPoints emits DetectRevision, Verify, VerifyDetailed, and Match.
func (l *lineageEmitter) emitDispatchEntryPoints() {
	root := l.rootName
	activeSaltFunction := l.sharedSymbol("ActiveSalt")
	matchRevisionFunction := l.sharedSymbol("MatchRevision")
	fallbackLimits := identifier(symbolFallbackLimits)
	activeLimits := identifier(symbolActiveLimits)

	l.beginFunction(
		l.detectFunctionName(), nil,
		signature(parameters(parameterBuffer(), parameterLimits(), parameterSalt()), parameters(parameter(identifier(l.revisionType())), parameter(wireHeader), parameter(errorID))),
	)
	l.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	l.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, limitsID, unary(token.AND, fallbackLimits))))
	l.add(local(token.VAR, headerID.Name, wireHeader))
	l.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	l.begin(when(errNotNil()))
	l.add(giveBack(identifier(l.unknownRevision()), composite(wireHeader), errID))
	l.end()
	l.add(set(revisionID, token.DEFINE, invoke(identifier(matchRevisionFunction), unary(token.AND, headerID), activeLimits, invoke(identifier(activeSaltFunction), saltID))))
	l.begin(when(binaryExpression(revisionID, token.EQL, identifier(l.unknownRevision()))))
	l.add(giveBack(identifier(l.unknownRevision()), headerID, wireErrSchemaMismatch))
	l.end()
	l.add(giveBack(revisionID, headerID, nilID))
	l.end()

	l.emitVerifyLineageFunctions(root, activeSaltFunction, matchRevisionFunction)
	l.emitMatchFunction(root, activeSaltFunction, matchRevisionFunction)
}

// emitVerifyLineageFunctions emits Verify<Root>, Verify<Root>Detailed, and per-revision
// shims.
//
// Takes root (string) which names the root Go type.
// Takes activeSaltFunction (string) which selects the active fingerprint salt.
// Takes matchRevisionFunction (string) which identifies the revision selector.
func (l *lineageEmitter) emitVerifyLineageFunctions(root, activeSaltFunction, matchRevisionFunction string) {
	fallbackLimits := identifier(symbolFallbackLimits)
	activeLimits := identifier(symbolActiveLimits)

	l.beginFunction(lineageAPIVerify+root, nil, signature(parameters(parameterBuffer(), parameterLimits(), parameterSalt()), parameters(parameter(errorID))))
	l.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	l.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, limitsID, unary(token.AND, fallbackLimits))))
	l.add(local(token.VAR, headerID.Name, wireHeader))
	l.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	l.begin(when(errNotNil()))
	l.add(giveBack(errID))
	l.end()
	l.add(set(activeSaltID, token.DEFINE, invoke(identifier(activeSaltFunction), saltID)))
	l.add(giveBack(invoke(identifier(l.sharedSymbol("VerifyDispatched")), bufferID, unary(token.AND, headerID), activeLimits, activeSaltID, nilID)))
	l.end()

	l.beginFunction(
		lineageAPIVerify+root+"Detailed", nil,
		signature(parameters(parameterBuffer(), parameterLimits(), parameterSalt()), parameters(parameter(wireVerifyDiagnostic), parameter(errorID))),
	)
	l.add(local(token.VAR, "diagnostic", wireVerifyDiagnostic))
	l.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	l.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, limitsID, unary(token.AND, fallbackLimits))))
	l.add(local(token.VAR, headerID.Name, wireHeader))
	l.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	l.begin(when(errNotNil()))
	l.begin(when(invoke(selector(identifier("errors"), "Is"), errID, selector(wireID, "ErrChecksumMismatch"))))
	l.add(giveBack(
		diagnosticID,
		invoke(
			selector(wireID, "FailVerify"), unary(token.AND, diagnosticID), selector(wireID, "PhaseChecksum"), integer(0), integer(headerChecksumOffset), integer(0),
			quoted("checksum validation failed"), errID,
		),
	))
	l.end()
	l.add(giveBack(
		diagnosticID,
		invoke(selector(wireID, "FailVerify"), unary(token.AND, diagnosticID), wirePhaseHeader, integer(0), integer(0), integer(0), quoted("header validation failed"), errID),
	))
	l.end()
	l.add(set(activeSaltID, token.DEFINE, invoke(identifier(activeSaltFunction), saltID)))
	l.add(set(
		errID, token.ASSIGN,
		invoke(identifier(l.sharedSymbol("VerifyDispatched")), bufferID, unary(token.AND, headerID), activeLimits, activeSaltID, unary(token.AND, diagnosticID)),
	))
	l.add(giveBack(diagnosticID, errID))
	l.end()

	l.emitVerifyDispatchFunctions(matchRevisionFunction)
}

// emitVerifyDispatchFunctions emits the shared revision dispatcher and the per-revision
// verify shims it calls.
//
// Takes matchRevisionFunction (string) which identifies the revision selector.
func (l *lineageEmitter) emitVerifyDispatchFunctions(matchRevisionFunction string) {
	l.beginFunction(
		l.sharedSymbol("VerifyDispatched"), nil,
		signature(parameters(parameterBuffer(), parameterHeader(), parameterLimitsPointer(), parameter(byteSliceType(), activeSaltID.Name), parameterDiagnostic()), parameters(parameter(errorID))),
	)
	l.begin(switchOn(nil, invoke(identifier(matchRevisionFunction), headerID, limitsID, activeSaltID)))
	for index := range l.revisions {
		suffix := l.revisionSuffix(index)
		l.cases(l.expression(l.revisionConstant(suffix)))
		l.add(giveBack(invoke(identifier(l.sharedSymbol("VerifyOne"+suffix)), bufferID, headerID, limitsID, diagnosticID)))
	}
	l.cases()
	l.add(giveBack(verificationFailure(
		wirePhaseHeader, integer(0), integer(verifyHeaderCompatibilityOffset), integer(0), quoted("schema compatibility ID mismatch"),
		wireErrSchemaMismatch,
	)))
	l.end()
	l.end()

	for index := range l.revisions {
		suffix := l.revisionSuffix(index)
		prefix := l.revisionInternalPrefix(index)
		l.beginFunction(l.sharedSymbol("VerifyOne"+suffix), nil,
			signature(parameters(parameterBuffer(), parameterHeader(), parameterLimitsPointer(), parameterDiagnostic()), parameters(parameter(errorID))))
		l.add(local(token.VAR, sectionsID.Name, arrayOf(identifier(prefix+symbolSlotCount), identifier(l.sharedSymbol(symbolSectionMetadata)))))
		l.add(giveBack(invoke(identifier(l.emitters[index].verifyBodyFunctionName()), bufferID, headerID, limitsID, unary(token.AND, sectionsID), diagnosticID)))
		l.end()
	}
}

// emitMatchFunction emits Match<Root> for zero-copy multi-revision view dispatch.
//
// Takes root (string) which names the root Go type.
// Takes activeSaltFunction (string) which selects the active fingerprint salt.
// Takes matchRevisionFunction (string) which identifies the revision selector.
func (l *lineageEmitter) emitMatchFunction(root, activeSaltFunction, matchRevisionFunction string) {
	fallbackLimits := identifier(symbolFallbackLimits)
	activeLimits := identifier(symbolActiveLimits)
	l.beginFunction(
		lineageAPIMatch+root, nil,
		signature(parameters(parameterBuffer(), parameterLimits(), parameter(identifier(root+"Matcher"), "matcher"), parameterSalt()), parameters(parameter(errorID))),
	)
	l.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	l.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, limitsID, unary(token.AND, fallbackLimits))))
	l.add(local(token.VAR, headerID.Name, wireHeader))
	l.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	l.begin(when(errNotNil()))
	l.add(giveBack(errID))
	l.end()
	l.add(set(activeSaltID, token.DEFINE, invoke(identifier(activeSaltFunction), saltID)))
	l.begin(switchOn(nil, invoke(identifier(matchRevisionFunction), unary(token.AND, headerID), activeLimits, activeSaltID)))
	for index := range l.revisions {
		suffix := l.revisionSuffix(index)
		l.cases(l.expression(l.revisionConstant(suffix)))
		l.begin(when(binaryExpression(selector(identifier("matcher"), "On"+suffix), token.EQL, nilID)))
		l.add(giveBack(selector(wireID, "ErrUnhandledRevision")))
		l.end()
		l.add(multiSet(expressions(viewID, openErrID), token.DEFINE, invoke(identifier(l.emitters[index].openBodyFunctionName()), bufferID, unary(token.AND, headerID), activeLimits)))
		l.begin(when(binaryExpression(openErrID, token.NEQ, nilID)))
		l.add(giveBack(openErrID))
		l.end()
		l.add(giveBack(invoke(selector(identifier("matcher"), "On"+suffix), viewID)))
	}
	l.cases()
	l.add(giveBack(wireErrSchemaMismatch))
	l.end()
	l.end()
}

// emitUpcasterEntryPoints generates openers and decoders that upgrade older revisions.
func (l *lineageEmitter) emitUpcasterEntryPoints() {
	root := l.rootName
	latestIndex := len(l.revisions) - 1
	latestSuffix := l.revisionSuffix(latestIndex)
	activeSaltFunction := l.sharedSymbol("ActiveSalt")

	l.emitDecodeWithUpcaster(root, latestSuffix, activeSaltFunction)

	if l.emitRocqDirectives {
		viaHelpers := append([]string{l.sharedSymbol("OpenHistorical")}, l.latestEmitter().verifyBodyColdHelpers()...)
		exceptClause := "except=indirect"
		if len(l.latestEmitter().verifyDAGColdHelpers()) > 0 {
			exceptClause = "except=growth,indirect"
		}
		l.rocqLine("allocates 0 %s via=%s claim=P-CODEGEN-PERF", exceptClause, strings.Join(viaHelpers, ","))
		l.rocqLine("no-narrowing claim=P-CODEGEN-PERF")
		l.rocqLine("borrows result.0 from=buffer claim=P-CODEGEN-PERF")
		l.rocqLine("ensures upcaster == nil ==> result.1 != nil claim=P-LINEAGE-DISPATCH")
	}
	l.beginFunction(
		lineageAPIOpen+root+"WithUpcaster", nil,
		signature(
			parameters(parameterBuffer(), parameterLimits(), parameter(identifier(l.upcasterType()), upcasterID.Name), parameterSalt()),
			parameters(parameter(identifier(root+viewSuffix)), parameter(errorID)),
		),
	)
	l.begin(when(binaryExpression(upcasterID, token.EQL, nilID)))
	l.add(giveBack(composite(identifier(root+viewSuffix)), selector(wireID, "ErrNilUpcaster")))
	l.end()
	fallbackLimits := identifier(symbolFallbackLimits)
	activeLimits := identifier(symbolActiveLimits)
	l.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	l.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, limitsID, unary(token.AND, fallbackLimits))))
	l.add(local(token.VAR, headerID.Name, wireHeader))
	l.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	l.begin(when(errNotNil()))
	l.add(giveBack(composite(identifier(root+viewSuffix)), errID))
	l.end()
	l.add(set(activeSaltID, token.DEFINE, invoke(identifier(activeSaltFunction), saltID)))
	l.begin(when(binaryExpression(
		binaryExpression(
			binaryExpression(lengthOf(activeSaltID), token.EQL, integer(0)), token.LAND,
			binaryExpression(selector(headerID, symbolSchemaFingerprint), token.EQL, identifier(expectedFingerprintVariable(root+latestSuffix))),
		),
		token.LAND,
		binaryExpression(selector(headerID, symbolSchemaCompatibilityID), token.EQL, identifier(expectedCompatibilityConstant(root+latestSuffix))),
	)))
	l.add(giveBack(invoke(identifier(l.latestEmitter().openBodyFunctionName()), bufferID, unary(token.AND, headerID), activeLimits)))
	l.end()
	l.add(giveBack(invoke(identifier(l.sharedSymbol("OpenHistorical")), bufferID, unary(token.AND, headerID), activeLimits, activeSaltID, upcasterID)))
	l.end()

	l.emitHistoricalUpcastHelpers(root, latestIndex, latestSuffix)
}

// emitHistoricalUpcastHelpers generates helpers for reading and promoting older
// revisions.
//
// Takes root (string) which names the root Go type.
// Takes latestIndex (int) which selects the newest revision.
// Takes latestSuffix (string) which distinguishes the latest revision.
func (l *lineageEmitter) emitHistoricalUpcastHelpers(root string, latestIndex int, latestSuffix string) {
	matchRevisionFunction := l.sharedSymbol("MatchRevision")

	l.directive(noInlineDirective)
	l.beginFunction(
		l.sharedSymbol("DecodeHistorical"), nil,
		signature(
			parameters(parameterBuffer(), parameterHeader(), parameterLimitsPointer(), parameter(byteSliceType(), activeSaltID.Name), parameter(identifier(l.upcasterType()), upcasterID.Name)),
			parameters(parameter(identifier(root)), parameter(errorID)),
		),
	)
	l.add(set(revisionID, token.DEFINE, invoke(identifier(matchRevisionFunction), headerID, limitsID, activeSaltID)))
	l.add(giveBack(invoke(identifier(l.sharedSymbol("DecodeRevision")), revisionID, bufferID, headerID, limitsID, upcasterID)))
	l.end()

	l.directive(noInlineDirective)
	l.beginFunction(
		l.sharedSymbol("OpenHistorical"), nil,
		signature(
			parameters(parameterBuffer(), parameterHeader(), parameterLimitsPointer(), parameter(byteSliceType(), activeSaltID.Name), parameter(identifier(l.upcasterType()), upcasterID.Name)),
			parameters(parameter(identifier(root+viewSuffix)), parameter(errorID)),
		),
	)
	l.add(set(revisionID, token.DEFINE, invoke(identifier(matchRevisionFunction), headerID, limitsID, activeSaltID)))
	l.begin(when(binaryExpression(revisionID, token.EQL, identifier(l.revisionConstant(latestSuffix)))))
	l.add(giveBack(invoke(identifier(l.latestEmitter().openBodyFunctionName()), bufferID, headerID, limitsID)))
	l.end()
	l.add(multiSet(expressions(identifier("latest"), errID), token.DEFINE, invoke(identifier(l.sharedSymbol("DecodeRevision")), revisionID, bufferID, headerID, limitsID, upcasterID)))
	l.begin(when(errNotNil()))
	l.add(giveBack(composite(identifier(root+viewSuffix)), errID))
	l.end()
	l.begin(multiSet(
		expressions(identifier("encoded"), errID), token.DEFINE,
		invoke(identifier(lineageAPIEncode+root+latestSuffix+"WithOptions"), nilID, unary(token.AND, identifier("latest")), composite(wireEncodeOptions)),
	))
	l.element(keyed(identifier("FingerprintSalt"), activeSaltID))
	l.element(keyed(identifier("Checksum"), binaryExpression(binaryExpression(selector(headerID, "Flags"), token.AND, selector(wireID, "FlagHasChecksum")), token.NEQ, integer(0))))
	l.end()
	l.begin(when(errNotNil()))
	l.add(giveBack(composite(identifier(root+viewSuffix)), errID))
	l.end()
	l.begin(when(binaryExpression(lengthOf(activeSaltID), token.GTR, integer(0))))
	l.add(giveBack(invoke(
		identifier(lineageAPIOpen+root+latestSuffix+symbolWithIdentity), identifier("encoded"), limitsID,
		invoke(identifier(symbolNewPrefix+root+latestSuffix+lineageIdentitySymbol), activeSaltID),
	)))
	l.end()
	l.add(giveBack(invoke(identifier(lineageAPIOpen+root+latestSuffix), identifier("encoded"), limitsID)))
	l.end()

	l.emitDecodeRevisionSwitch(root, latestIndex, latestSuffix)
	l.emitIsolatedUpcastSteps(root, latestIndex)
}

// emitDecodeRevisionSwitch dispatches each matched revision into its isolated upcast
// chain.
//
// Takes root (string) which names the root Go type.
// Takes latestIndex (int) which selects the newest revision.
// Takes latestSuffix (string) which distinguishes the latest revision.
func (l *lineageEmitter) emitDecodeRevisionSwitch(root string, latestIndex int, latestSuffix string) {
	l.beginFunction(
		l.sharedSymbol("DecodeRevision"), nil,
		signature(
			parameters(parameter(identifier(l.revisionType()), "revision"), parameterBuffer(), parameterHeader(), parameterLimitsPointer(), parameter(identifier(l.upcasterType()), upcasterID.Name)),
			parameters(parameter(identifier(root)), parameter(errorID)),
		),
	)
	l.begin(switchOn(nil, revisionID))
	l.cases(l.expression(l.revisionConstant(latestSuffix)))
	l.add(multiSet(expressions(viewID, errID), token.DEFINE, invoke(identifier(l.latestEmitter().openBodyFunctionName()), bufferID, headerID, limitsID)))
	l.begin(when(errNotNil()))
	l.add(giveBack(composite(identifier(root)), errID))
	l.end()
	l.add(giveBack(invoke(selector(viewID, symbolDecode)), nilID))
	for index := latestIndex - 1; index >= 0; index-- {
		suffix := l.revisionSuffix(index)
		l.cases(l.expression(l.revisionConstant(suffix)))
		l.add(giveBack(invoke(identifier(l.sharedSymbol("ChainFrom"+suffix)), bufferID, headerID, limitsID, upcasterID)))
	}
	l.cases()
	l.add(giveBack(composite(identifier(root)), wireErrSchemaMismatch))
	l.end()
	l.end()
}

// emitIsolatedUpcastSteps emits lexically isolated decode and hop helpers for GC release.
//
// Takes root (string) which names the root Go type.
// Takes latestIndex (int) which selects the newest revision.
func (l *lineageEmitter) emitIsolatedUpcastSteps(root string, latestIndex int) {
	l.emitUpcastDecodeAndSteps(root, latestIndex)
	l.emitUpcastChains(root, latestIndex)
}

// emitUpcastDecodeAndSteps emits isolated DecodeV<K> and StepV<K>ToV<K+1> helpers.
//
// Takes root (string) which names the root Go type.
// Takes latestIndex (int) which selects the newest revision.
func (l *lineageEmitter) emitUpcastDecodeAndSteps(root string, latestIndex int) {
	for index := range latestIndex {
		previousSuffix := l.revisionSuffix(index)
		nextSuffix := l.revisionSuffix(index + 1)
		previousVersion := l.revisions[index].Version
		nextVersion := l.revisions[index+1].Version

		l.beginFunction(
			l.sharedSymbol(symbolDecode+previousSuffix), nil,
			signature(parameters(parameterBuffer(), parameterHeader(), parameterLimitsPointer()), parameters(parameter(identifier(root+previousSuffix)), parameter(errorID))),
		)
		l.add(multiSet(expressions(viewID, errID), token.DEFINE, invoke(identifier(l.emitters[index].openBodyFunctionName()), bufferID, headerID, limitsID)))
		l.begin(when(errNotNil()))
		l.add(giveBack(composite(identifier(root+previousSuffix)), errID))
		l.end()
		l.add(giveBack(invoke(selector(viewID, symbolDecode)), nilID))
		l.end()

		l.beginFunction(
			l.stepFunctionName(previousSuffix, nextSuffix), nil,
			signature(
				parameters(parameter(identifier(root+previousSuffix), "previous"), parameter(identifier(l.upcasterType()), upcasterID.Name)),
				parameters(parameter(identifier(root+nextSuffix)), parameter(errorID)),
			),
		)
		l.add(multiSet(expressions(nextID, errID), token.DEFINE, invoke(selector(upcasterID, lineageUpcastMethod(previousSuffix, nextSuffix)), identifier("previous"))))
		l.begin(when(errNotNil()))
		l.add(giveBack(
			composite(identifier(root+nextSuffix)),
			invoke(selector(identifier("fmt"), "Errorf"), quoted("upcast V"+fmt.Sprint(previousVersion)+" to V"+fmt.Sprint(nextVersion)+": %w"), errID),
		))
		l.end()
		l.add(giveBack(nextID, nilID))
		l.end()
	}
}

// emitUpcastChains emits isolated ChainFromV<K> and PromoteFromV<K> tail-chain helpers.
//
// Takes root (string) which names the root Go type.
// Takes latestIndex (int) which selects the newest revision.
func (l *lineageEmitter) emitUpcastChains(root string, latestIndex int) {
	for index := latestIndex - 1; index >= 0; index-- {
		startSuffix := l.revisionSuffix(index)
		nextSuffix := l.revisionSuffix(index + 1)
		l.beginFunction(
			l.sharedSymbol("ChainFrom"+startSuffix), nil,
			signature(
				parameters(parameterBuffer(), parameterHeader(), parameterLimitsPointer(), parameter(identifier(l.upcasterType()), upcasterID.Name)),
				parameters(parameter(identifier(root)), parameter(errorID)),
			),
		)
		l.add(multiSet(expressions(identifier(lineageUpcastCurrent+startSuffix), errID), token.DEFINE, invoke(identifier(l.sharedSymbol(symbolDecode+startSuffix)), bufferID, headerID, limitsID)))
		l.begin(when(errNotNil()))
		l.add(giveBack(composite(identifier(root)), errID))
		l.end()
		if index+1 == latestIndex {
			l.add(giveBack(invoke(identifier(l.stepFunctionName(startSuffix, nextSuffix)), identifier(lineageUpcastCurrent+startSuffix), upcasterID)))
		} else {
			l.add(multiSet(
				expressions(identifier(lineageUpcastCurrent+nextSuffix), errID), token.DEFINE,
				invoke(identifier(l.stepFunctionName(startSuffix, nextSuffix)), identifier(lineageUpcastCurrent+startSuffix), upcasterID),
			))
			l.begin(when(errNotNil()))
			l.add(giveBack(composite(identifier(root)), errID))
			l.end()
			l.add(giveBack(invoke(identifier(l.sharedSymbol("PromoteFrom"+nextSuffix)), identifier(lineageUpcastCurrent+nextSuffix), upcasterID)))
		}
		l.end()
	}

	for index := latestIndex - 1; index >= 1; index-- {
		currentSuffix := l.revisionSuffix(index)
		nextSuffix := l.revisionSuffix(index + 1)
		l.beginFunction(
			l.sharedSymbol("PromoteFrom"+currentSuffix), nil,
			signature(
				parameters(parameter(identifier(root+currentSuffix), lineageUpcastCurrent), parameter(identifier(l.upcasterType()), upcasterID.Name)),
				parameters(parameter(identifier(root)), parameter(errorID)),
			),
		)
		if index+1 == latestIndex {
			l.add(giveBack(invoke(identifier(l.stepFunctionName(currentSuffix, nextSuffix)), identifier(lineageUpcastCurrent), upcasterID)))
		} else {
			l.add(multiSet(expressions(nextID, errID), token.DEFINE, invoke(identifier(l.stepFunctionName(currentSuffix, nextSuffix)), identifier(lineageUpcastCurrent), upcasterID)))
			l.begin(when(errNotNil()))
			l.add(giveBack(composite(identifier(root)), errID))
			l.end()
			l.add(giveBack(invoke(identifier(l.sharedSymbol("PromoteFrom"+nextSuffix)), nextID, upcasterID)))
		}
		l.end()
	}
}

// emitSharedHelpers emits the shared unexported helper functions once under sharedPrefix.
func (l *lineageEmitter) emitSharedHelpers() {
	l.beginFunction(l.sharedSymbol("ActiveSalt"), nil, signature(parameters(parameter(arrayOf(nil, byteSliceType()), "salt")), parameters(parameter(byteSliceType()))))
	l.begin(when(binaryExpression(lengthOf(saltID), token.GTR, integer(0))))
	l.add(giveBack(indexed(saltID, integer(0))))
	l.end()
	l.add(giveBack(nilID))
	l.end()

	scope := defaultSingleScope()
	scope.internalPrefix, scope.sharedPrefix = l.sharedPrefix, l.sharedPrefix
	scope.emitRocqDirectives = l.emitRocqDirectives
	helperEmitter := &emitter{
		memoRecords: nil,
		schema:      l.latestRevision().Schema,
		root:        l.latestEmitter().root,
		recordByID:  nil,
		packageName: l.packageName,
		rootName:    l.rootName,
		scope:       scope,
		syntax:      l.syntax,
		stringSlot:  0,
		blobSlot:    0,

		hasString: l.anyHasString,
		hasBlob:   false,

		hasDeferredFills: false,

		roots:              nil,
		scopeMarks:         nil,
		scopeQueue:         nil,
		reach:              nil,
		scopeStamp:         0,
		dagWalks:           nil,
		unionSiteIndex:     nil,
		unionCycleIndex:    nil,
		byValueMapValues:   nil,
		directRecordSlices: nil,
		stringSlots:        nil,
	}
	if l.anyHasString {
		helperEmitter.emitSharedStringSlabErrorHelper()
	}
	for index := range l.revisions {
		if schemaHasCyclicDAG(l.revisions[index].Schema) {
			helperEmitter.group(token.CONST)
			helperEmitter.valueSpecification(helperEmitter.symbolDAGFinishedBit(), uint32ID, literalOf(token.INT, "0x80000000"))
			helperEmitter.end()
			break
		}
	}
}

// GenerateLineageContext emits Go source for each revision and the lineage coordinator.
//
// Generation sorts a copy of the revision list. Each schema without canonical bytes is
// resolved in place and needs exclusive access during resolution. Discard any schema
// whose resolution is interrupted by cancellation.
//
// Takes revisions ([]schema.LineageRevision) which supplies schema versions to check and
// order.
// Takes options (Options) which selects files, names and generation limits.
//
// Returns []GeneratedFile which contains the generated files in output order or nil on
// failure.
// Returns error which reports invalid input, cancellation or a generation failure.
func GenerateLineageContext(ctx context.Context, revisions []schema.LineageRevision, options Options) ([]GeneratedFile, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	plan, err := prepareLineageInputs(ctx, revisions, options)
	if err != nil {
		return nil, err
	}

	files, err := lineageFiles(ctx, plan, options)
	return checkGeneration(ctx, files, err)
}

// lineageFiles builds each revision and the shared lineage files.
//
// Takes plan (lineagePlan) which holds the ordered revisions and output names.
// Takes options (Options) which selects files, names and generation limits.
//
// Returns []GeneratedFile which contains the generated files in output order or nil on
// failure.
// Returns error which reports a generation failure or an exhausted output budget.
func lineageFiles(ctx context.Context, plan lineagePlan, options Options) ([]GeneratedFile, error) {
	if options.EmitDigest {
		for index := range plan.revisions {
			if err := checkDigestNames(plan.revisions[index].Schema); err != nil {
				return nil, err
			}
		}
	}
	files, coordinator, err := emitLineageRevisionFiles(ctx, plan, options)
	if err != nil {
		return nil, err
	}

	lineageSource, err := coordinator.emitFile()
	if err != nil {
		return nil, fmt.Errorf("codegen %s%s: %w", plan.prefix, outputLineageFileExtension, err)
	}
	files = append(files, GeneratedFile{
		Name:    plan.prefix + outputLineageFileExtension,
		Content: lineageSource,
	})

	return appendLineageOptionalFiles(files, coordinator, plan.prefix, options)
}

// emitLineageRevisionFiles emits one <prefix>_v<K>_pwk.go file per revision.
//
// Takes plan (lineagePlan) which holds the ordered revisions and output names.
// Takes options (Options) which selects files, names and generation limits.
//
// Returns []GeneratedFile which contains the generated files in output order or nil on
// failure.
// Returns *lineageEmitter which coordinates the revision-specific generators.
// Returns error which reports invalid input, cancellation or a generation failure.
func emitLineageRevisionFiles(ctx context.Context, plan lineagePlan, options Options) ([]GeneratedFile, *lineageEmitter, error) {
	sharedPrefix := "pwk" + plan.rootName + "_"
	emitRocqDirectives := options.EmitRocqDirectives
	surface, err := resolveSurface(plan.revisions[len(plan.revisions)-1].Schema, options, true)
	if err != nil {
		return nil, nil, err
	}
	output := outputFor(ctx, options)
	revisionEmitters := make([]*emitter, len(plan.revisions))
	files := make([]GeneratedFile, 0, len(plan.revisions)+lineageExtraFileCapacity)
	coordinator := newLineageCoordinator(plan, revisionEmitters, output, sharedPrefix, emitRocqDirectives)
	for index := range plan.revisions {
		if err := context.Cause(ctx); err != nil {
			return nil, nil, err
		}
		revision := plan.revisions[index]
		if err := checkRevisionSchema(output, revision.Schema, surface); err != nil {
			return nil, nil, err
		}
		root, ok := revision.Schema.RootRecord()
		if !ok {
			return nil, nil, errMissingRoot
		}
		suffix := schema.RevisionSuffix(revision.Version)
		scope := emitScope{
			typeSuffix:         suffix,
			internalPrefix:     "pwk" + plan.rootName + suffix + "_",
			sharedPrefix:       sharedPrefix,
			emitSharedHelpers:  false,
			emitRocqDirectives: emitRocqDirectives,
			surface:            surface,
		}
		generator := newEmitter(revision.Schema, root, plan.packageName, scope)
		generator.output = output
		source, emitErr := generator.emitMainFile()
		if cause := context.Cause(ctx); cause != nil {
			return nil, nil, cause
		}
		if emitErr != nil {
			return nil, nil, fmt.Errorf("codegen %s_v%d%s: %w", plan.prefix, revision.Version, outputFileExtension, emitErr)
		}

		revisionEmitters[index] = generator
		coordinator.anyHasString = coordinator.anyHasString || generator.hasString
		coordinator.anyHasBlob = coordinator.anyHasBlob || generator.hasBlob
		coordinator.anyHasDAG = coordinator.anyHasDAG || schemaHasCyclicDAG(revision.Schema)
		files = append(files, GeneratedFile{
			Name:    fmt.Sprintf("%s_v%d%s", plan.prefix, revision.Version, outputFileExtension),
			Content: source,
		})
	}

	return files, coordinator, nil
}

// appendLineageOptionalFiles emits opt-in JSON inspection and test files.
//
// Takes files ([]GeneratedFile) which contains the files already generated.
// Takes coordinator (*lineageEmitter) which shares names and types across revisions.
// Takes prefix (string) which starts the output filename.
// Takes options (Options) which selects files, names and generation limits.
//
// Returns []GeneratedFile which contains the generated files in output order or nil on
// failure.
// Returns error which reports a generation failure or an exhausted output budget.
func appendLineageOptionalFiles(
	files []GeneratedFile,
	coordinator *lineageEmitter,
	prefix string,
	options Options,
) ([]GeneratedFile, error) {
	if options.EmitJSONInspect {
		jsonSource, jsonErr := emitLineageJSONFile(coordinator)
		if jsonErr != nil {
			return nil, fmt.Errorf("codegen %s%s: %w", prefix, outputJSONFileExtension, jsonErr)
		}
		files = append(files, GeneratedFile{
			Name:    prefix + outputJSONFileExtension,
			Content: jsonSource,
		})
	}
	if options.EmitDigest {
		digestSource, digestErr := emitLineageDigestFile(coordinator)
		if digestErr != nil {
			return nil, fmt.Errorf(digestFileError, prefix+outputDigestFileExtension, digestErr)
		}
		files = append(files, GeneratedFile{
			Name:    prefix + outputDigestFileExtension,
			Content: digestSource,
		})
	}
	if options.EmitTests {
		testSource, testErr := emitLineageTestFile(coordinator, options.EmitJSONInspect)
		if testErr != nil {
			return nil, fmt.Errorf("codegen %s%s: %w", prefix, outputTestFileExtension, testErr)
		}
		files = append(files, GeneratedFile{
			Name:    prefix + outputTestFileExtension,
			Content: testSource,
		})
	}
	return files, nil
}

// prepareLineageInputs validates and sorts revisions without reordering the input slice.
//
// Takes revisions ([]schema.LineageRevision) which supplies schema versions to check and
// order.
// Takes options (Options) which selects files, names and generation limits.
//
// Returns lineagePlan which contains the sorted revisions and their shared output names.
// Returns error which reports an invalid revision or a failure to resolve its schema.
func prepareLineageInputs(ctx context.Context, revisions []schema.LineageRevision, options Options) (lineagePlan, error) {
	if len(revisions) == 0 {
		return lineagePlan{}, ErrEmptyLineage
	}
	maxRevisions := options.MaxRevisions
	if maxRevisions <= 0 {
		maxRevisions = schema.DefaultMaxLineageRevisions
	}
	if len(revisions) > maxRevisions {
		return lineagePlan{}, fmt.Errorf("%w: got %d, max %d", ErrTooManyRevisions, len(revisions), maxRevisions)
	}

	sorted := slices.Clone(revisions)
	slices.SortFunc(sorted, func(left, right schema.LineageRevision) int {
		return cmp.Compare(left.Version, right.Version)
	})

	rootName, err := validateSortedRevisions(ctx, sorted)
	if err != nil {
		return lineagePlan{}, err
	}
	packageName, prefix, err := resolveOutputNames(sorted[len(sorted)-1].Schema, options)
	if err != nil {
		return lineagePlan{}, err
	}
	return lineagePlan{
		revisions:   sorted,
		rootName:    rootName,
		packageName: packageName,
		prefix:      prefix,
	}, nil
}

// validateSortedRevisions resolves each revision and verifies versions and root names.
//
// Every revision must declare exactly one root, because lineage dispatch names one root
// per revision.
//
// Takes sorted ([]schema.LineageRevision) which lists the revisions in ascending order.
//
// Returns string which names the common root record.
// Returns error which reports an invalid revision or a failure to resolve its schema.
func validateSortedRevisions(ctx context.Context, sorted []schema.LineageRevision) (string, error) {
	rootName := ""
	for index := range sorted {
		revision := sorted[index]
		if revision.Version == 0 || revision.Schema == nil {
			return "", fmt.Errorf("%w: revision index %d has version %d", errInvalidRevision, index, revision.Version)
		}
		if index > 0 && revision.Version == sorted[index-1].Version {
			return "", fmt.Errorf("%w: duplicate version V%d", errInvalidRevision, revision.Version)
		}
		root, err := revisionRoot(ctx, revision)
		if err != nil {
			return "", err
		}
		if roots := revision.Schema.RootRecords(); len(roots) > 1 {
			return "", fmt.Errorf("%w: V%d declares %d root records", errInvalidRevision, revision.Version, len(roots))
		}
		if index == 0 {
			rootName = root.Name
		} else if root.Name != rootName {
			return "", fmt.Errorf("%w: V%d root %q does not match %q", errInvalidRevision, revision.Version, root.Name, rootName)
		}
	}
	return rootName, nil
}

// schemaHasCyclicDAG reports whether a recursive component uses @dag.
//
// Takes definition (*schema.Schema) which holds the schema and its resolved layout.
//
// Returns bool which reports whether a recursive component uses DAG verification.
func schemaHasCyclicDAG(definition *schema.Schema) bool {
	for index := range definition.SCCs {
		if definition.SCCs[index].IsCyclic && definition.SCCs[index].AnchorGraph == schema.GraphDAG {
			return true
		}
	}
	return false
}

// lineageUpcastMethod names the upcaster method that converts one revision to the next.
//
// Takes fromSuffix (string) which distinguishes the source revision.
// Takes toSuffix (string) which distinguishes the target revision.
//
// Returns string which names the interface method.
func lineageUpcastMethod(fromSuffix, toSuffix string) string {
	return "Upcast" + fromSuffix + lineageUpcastHop + toSuffix
}

// revisionRoot finds the revision root after resolving any missing layout.
//
// Takes revision (schema.LineageRevision) which supplies a schema and its version.
//
// Returns *schema.RecordDeclaration which identifies the record or is nil on failure.
// Returns error which reports an invalid revision or a failure to resolve its schema.
func revisionRoot(ctx context.Context, revision schema.LineageRevision) (*schema.RecordDeclaration, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if err := resolveForGeneration(ctx, revision.Schema); err != nil {
		return nil, fmt.Errorf("resolve V%d: %w", revision.Version, err)
	}
	root, ok := revision.Schema.RootRecord()
	if !ok {
		return nil, fmt.Errorf("%w: V%d", errMissingRoot, revision.Version)
	}
	return root, nil
}
