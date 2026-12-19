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
	"slices"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// digestMethod names the value method that returns a digest.
	digestMethod = "Digest"

	// digestToMethod names the value and view methods that stream a digest node.
	digestToMethod = "DigestTo"

	// digesterName names the digester parameter of generated digest helpers.
	digesterName = "digester"

	// digestValueName names the Go value parameter of generated digest helpers.
	digestValueName = "value"

	// digestDepthName names the depth parameter of generated digest helpers.
	digestDepthName = "depth"

	// digestCountName names the count of present fields in a record helper.
	digestCountName = "count"

	// digestMaskName names the mask of present record fields or struct members.
	digestMaskName = "presentMask"

	// digestAlgorithmSuffix ends the exported algorithm constant of a root.
	digestAlgorithmSuffix = "DigestAlgorithm"

	// digestFramePrefix starts the exported frame digest function of a root.
	digestFramePrefix = "Digest"

	// digestFrameSuffix ends the exported frame digest function of a root.
	digestFrameSuffix = "Frame"

	// digestFileError wraps a failure to generate a digest file with its name.
	digestFileError = "codegen %s: %w"

	// digestItemName names the local that holds a map value or a slice element.
	digestItemName = "item"

	// errNilValueName names the digest error for a nil required value.
	errNilValueName = "ErrNilValue"

	// nodeBytes names the Digester writer of a BYTES node.
	nodeBytes = "Bytes"

	// nodeField names the Digester writer of a record or struct field ID.
	nodeField = "Field"

	// nodeList names the Digester writer of a LIST node.
	nodeList = "List"

	// nodeMap names the Digester writer of a MAP node.
	nodeMap = "Map"

	// nodeString names the Digester writer of a STRING node.
	nodeString = "String"

	// nodeStringBytes names the Digester writer of a STRING node held as bytes.
	nodeStringBytes = "StringBytes"

	// nodeUnit names the Digester writer of a UNIT node.
	nodeUnit = "Unit"

	// digestAllocatesNone claims that a generated digest helper does not allocate.
	digestAllocatesNone = "allocates 0 claim=P-DIGEST-ZEROALLOC"

	// digestBorrowsValue claims that a value digest method only borrows its receiver.
	digestBorrowsValue = "borrows value claim=P-DIGEST-ZEROALLOC"

	// digestBorrowsView claims that a view digest method only borrows its receiver.
	digestBorrowsView = "borrows v claim=P-DIGEST-ZEROALLOC"

	// digestBorrowsBuffer claims that a frame digest function only borrows buffer.
	digestBorrowsBuffer = "borrows buffer claim=P-DIGEST-ZEROALLOC"
)

var (
	// digestStartID names the first index of the current map's sorted keys.
	digestStartID = identifier("start")

	// digestEndID names the index just past the current map's sorted keys.
	digestEndID = identifier("end")

	// digestPositionID names the current position in a sorted map or list.
	digestPositionID = identifier("position")

	// digestKeyID names the current map key or record identity.
	digestKeyID = identifier("key")

	// digestEntryID names the current map entry or list element.
	digestEntryID = identifier("entry")

	// digestEntriesID names the element count of a list stored in a map.
	digestEntriesID = identifier("entries")

	// digestOptionsID names the optional frame digest settings.
	digestOptionsID = identifier("frameOptions")

	// digestDomainID names the application domain used for hashing.
	digestDomainID = identifier("domain")

	// digestProjectionID names the flag that permits hashing a newer frame's visible fields.
	digestProjectionID = identifier("projection")

	// digestSumID names the completed logical digest.
	digestSumID = identifier("sum")

	// digestOrderID names the permutation window used for @sorted_by slices.
	digestOrderID = identifier("order")

	// digestLeftID names the first index parameter in a sort comparator.
	digestLeftID = identifier("left")

	// digestRightID names the second index parameter in a sort comparator.
	digestRightID = identifier("right")

	// digestPayloadID names the active union payload.
	digestPayloadID = identifier("payload")

	// digestLoadedID names a struct copied from a view.
	digestLoadedID = identifier("loaded")

	// digesterID names the digester parameter.
	digesterID = identifier(digesterName)

	// digestValueID names the Go value parameter.
	digestValueID = identifier(digestValueName)

	// digestDepthID names the depth parameter.
	digestDepthID = identifier(digestDepthName)

	// digestCountID names the present-field counter.
	digestCountID = identifier(digestCountName)

	// digestMaskID names the present-field bitmask.
	digestMaskID = identifier(digestMaskName)

	// digestStructCountID names the temporary struct member count.
	digestStructCountID = identifier("structCount")

	// digestStructMaskID names the temporary struct member bitmask.
	digestStructMaskID = identifier("structMask")

	// digestPackageID names the digest runtime package in generated code.
	digestPackageID = identifier("digest")

	// digestType is the runtime digest type.
	digestType = selector(digestPackageID, "Digest")

	// digesterType is a pointer to the runtime digester.
	digesterType = pointerTo(selector(digestPackageID, "Digester"))
)

// digestEmitter generates logical digest functions in a separate Go file.
type digestEmitter struct {
	*syntax

	// generator supplies the schema and the names of the revision being emitted.
	generator *emitter

	// arrays tracks array types whose helpers are queued or already written.
	arrays map[string]bool

	// pendingArrays queues array types for digest helper generation.
	pendingArrays []*schema.TypeExpression

	// pendingRaw records the @raw_ieee754 setting of each pending array.
	pendingRaw []bool

	// sourceComponent identifies the cyclic component of the record or union being emitted,
	// or is negative outside any cycle.
	sourceComponent int
}

// newDigestEmitter prepares a digest emitter for one file.
//
// Takes output (*packageOutput) which shares names and limits with the package.
// Takes rocqDirectives (bool) which enables RocqHopper directives.
//
// Returns *digestEmitter which collects the declarations.
func newDigestEmitter(output *packageOutput, rocqDirectives bool) *digestEmitter {
	return &digestEmitter{
		syntax:          newSyntax(output, rocqDirectives),
		generator:       nil,
		arrays:          make(map[string]bool),
		pendingArrays:   nil,
		pendingRaw:      nil,
		sourceComponent: -1,
	}
}

// call adds a call statement.
//
// Takes function (ast.Expr) which is the callee.
// Takes arguments (...ast.Expr) which are the arguments.
func (j *digestEmitter) call(function ast.Expr, arguments ...ast.Expr) {
	j.add(evaluate(invoke(function, arguments...)))
}

// write adds a call to a digester node writer.
//
// Takes method (string) which names the Digester method.
// Takes arguments (...ast.Expr) which are the arguments.
func (j *digestEmitter) write(method string, arguments ...ast.Expr) {
	j.call(selector(digesterID, method), arguments...)
}

// fail records a runtime error on the digester.
//
// Takes name (string) which names the error variable of the digest package.
func (j *digestEmitter) fail(name string) {
	j.write("Fail", selector(digestPackageID, name))
}

// define adds a short variable declaration.
//
// Takes names ([]string) which name the variables.
// Takes value (ast.Expr) which supplies the values.
func (j *digestEmitter) define(names []string, value ast.Expr) {
	left := make([]ast.Expr, len(names))
	for index, name := range names {
		left[index] = identifier(name)
	}
	j.add(multiSet(left, token.DEFINE, value))
}

// emitRevision writes the value and view helpers of one schema revision.
//
// Takes generator (*emitter) which supplies the schema and revision-specific names.
func (j *digestEmitter) emitRevision(generator *emitter) {
	j.generator = generator
	views := generator.scope.surface.views()
	for index := range generator.schema.Records {
		record := &generator.schema.Records[index]
		if record.Synthetic {
			continue
		}
		j.emitRecordValueHelper(record)
		if views && !generator.isSharedRoot(record) && !record.IsRoot {
			j.emitRecordViewHelper(record)
		}
	}
	if views {
		generator.forEachRoot(func() {
			j.emitRecordViewHelper(generator.root)
		})
	}
	for index := range generator.schema.Structs {
		declaration := &generator.schema.Structs[index]
		j.emitStructHelpers(declaration)
		if views {
			j.emitStructLoadHelper(declaration)
		}
	}
	for index := range generator.schema.Unions {
		declaration := &generator.schema.Unions[index]
		j.emitUnionValueHelper(declaration)
		if views && generator.unionFitsSlabs(declaration) {
			j.emitUnionViewHelper(declaration)
		}
	}
	j.emitPendingArrays()
}

// emitRootMethods generates Digest and DigestTo for the root value and DigestTo for its
// view when views are enabled.
func (j *digestEmitter) emitRootMethods() {
	generator := j.generator
	root := generator.root
	rootType := generator.typeReference(root.Name)
	j.rocqLine(digestBorrowsValue)
	j.beginFunction(digestMethod, parameters(parameter(pointerTo(identifier(rootType)), digestValueName)),
		signature(nil, parameters(parameter(digestType), parameter(errorID))))
	j.define([]string{digesterName}, invoke(selector(digestPackageID, "AcquireDigester")))
	j.call(selector(digestValueID, digestToMethod), digesterID)
	j.define([]string{"sum", errID.Name}, invoke(selector(digesterID, "Sum")))
	j.call(selector(digestPackageID, "ReleaseDigester"), digesterID)
	j.add(giveBack(digestSumID, errID))
	j.end()

	j.rocqLine(digestBorrowsValue)
	j.beginFunction(digestToMethod, parameters(parameter(pointerTo(identifier(rootType)), digestValueName)),
		signature(parameters(parameter(digesterType, digesterName)), nil))
	j.call(identifier(generator.digestRecordHelper(root.Name)), digesterID, digestValueID, rootJSONDepth(root))
	j.end()

	if !generator.scope.surface.views() {
		return
	}
	viewName := generator.rootName + viewSuffix
	j.rocqLine(digestBorrowsView)
	j.beginFunction(digestToMethod, parameters(parameter(pointerTo(identifier(viewName)), viewReceiverID.Name)),
		signature(parameters(parameter(digesterType, digesterName)), nil))
	j.begin(when(binaryExpression(binaryExpression(viewReceiverID, token.EQL, nilID), token.LOR, binaryExpression(viewRaw, token.EQL, nilID))))
	j.fail(errNilValueName)
	j.add(giveBack())
	j.end()
	j.call(identifier(generator.digestRecordViewHelper(root.Name)), digesterID, viewReceiverID, rootJSONDepth(root))
	j.end()
}

// emitAlgorithmConstant declares <Root>DigestAlgorithm.
func (j *digestEmitter) emitAlgorithmConstant() {
	j.group(token.CONST)
	j.valueSpecification(j.generator.rootName+digestAlgorithmSuffix, nil, selector(digestPackageID, "AlgorithmV1"))
	j.end()
}

// emitFrameOptionsExtraction unpacks Domain and AllowProjection from FrameOptions.
//
// Takes optionsID (*ast.Ident) which names the optional FrameOptions pointer parameter.
func (j *digestEmitter) emitFrameOptionsExtraction(optionsID *ast.Ident) {
	j.add(local(token.VAR, digestDomainID.Name, byteSliceType()))
	j.add(set(digestProjectionID, token.DEFINE, falseID))
	j.begin(when(binaryExpression(optionsID, token.NEQ, nilID)))
	j.add(set(digestDomainID, token.ASSIGN, selector(optionsID, "Domain")))
	j.add(set(digestProjectionID, token.ASSIGN, selector(optionsID, "AllowProjection")))
	j.end()
}

// emitDigestViewAndRelease hashes the view using the selected domain and depth limit.
//
// The digester checks UTF-8 only when frame verification skipped that check.
//
// Takes activeLimits (*ast.Ident) which supplies MaxDepth and SkipUTF8Check.
func (j *digestEmitter) emitDigestViewAndRelease(activeLimits *ast.Ident) {
	j.define([]string{digesterName}, invoke(selector(digestPackageID, "AcquireDigesterFor"), digestDomainID, selector(activeLimits, "MaxDepth")))
	j.write("SetTrustedUTF8", unary(token.NOT, selector(activeLimits, "SkipUTF8Check")))
	j.call(selector(viewID, digestToMethod), digesterID)
	j.define([]string{"sum", errID.Name}, invoke(selector(digesterID, "Sum")))
	j.call(selector(digestPackageID, "ReleaseDigester"), digesterID)
	j.add(giveBack(digestSumID, errID))
}

// emitFixedLeafViewFromSections points view.raw at the verified root record in sections.
//
// Takes generator (*emitter) which supplies the root layout and slot constant.
func (j *digestEmitter) emitFixedLeafViewFromSections(generator *emitter) {
	emitFixedLeafViewStatements(j.syntax, generator, sectionsID)
}

// emitFrameFunction generates Digest<Root>Frame to verify and hash a frame without
// decoding it.
//
// After verification, a fingerprint mismatch and a wider record table cause
// ErrNewerRevision unless the caller allows projection.
func (j *digestEmitter) emitFrameFunction() {
	generator := j.generator
	root := generator.rootName
	optionsType := pointerTo(selector(digestPackageID, "FrameOptions"))
	j.rocqLine(digestBorrowsBuffer)
	j.beginFunction(digestFrameFunction(root), nil, signature(
		parameters(parameterBuffer(), parameterLimits(), parameter(optionsType, digestOptionsID.Name)),
		parameters(parameter(digestType), parameter(errorID)),
	))
	fallbackLimits := identifier(symbolFallbackLimits)
	activeLimits := identifier(symbolActiveLimits)
	j.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	j.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, generator.limitsArgument(), unary(token.AND, fallbackLimits))))
	j.add(local(token.VAR, headerID.Name, wireHeader))
	j.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	j.add(returnIf(errNotNil(), composite(digestType), errID))
	j.add(local(token.VAR, viewID.Name, identifier(root+viewSuffix)))
	var sectionsArgument ast.Expr
	if generator.fixedLeafView() {
		j.add(local(token.VAR, sectionsID.Name, arrayOf(identifier(generator.symbolSlotCount()), identifier(generator.symbolSectionMetadata()))))
		j.add(set(errID, token.ASSIGN, invoke(
			identifier(generator.verifyWithHeaderFunctionName()), bufferID, unary(token.AND, headerID), activeLimits, nilID, unary(token.AND, sectionsID), nilID,
		)))
		j.add(returnIf(errNotNil(), composite(digestType), errID))
		j.emitFixedLeafViewFromSections(generator)
		sectionsArgument = sliceOf(sectionsID, nil, nil)
	} else {
		j.add(set(errID, token.ASSIGN, invoke(
			identifier(generator.openWithHeaderFunctionName()), bufferID, unary(token.AND, headerID), activeLimits, nilID, unary(token.AND, viewID),
		)))
		j.add(returnIf(errNotNil(), composite(digestType), errID))
		sectionsArgument = sliceOf(generator.rootDocSelect(viewID, sectionsID.Name), nil, nil)
	}
	j.emitFrameOptionsExtraction(digestOptionsID)
	j.begin(when(binaryExpression(
		binaryExpression(unary(token.NOT, digestProjectionID), token.LAND,
			binaryExpression(selector(headerID, symbolSchemaFingerprint), token.NEQ, identifier(expectedFingerprintVariable(root)))),
		token.LAND, invoke(selector(wireID, "HasNewerRecordStride"), sliceOf(identifier(generator.internalSymbol("SectionSpecs")), nil, nil), sectionsArgument),
	)))
	j.add(giveBack(composite(digestType), selector(digestPackageID, "ErrNewerRevision")))
	j.end()
	j.emitDigestViewAndRelease(activeLimits)
	j.end()
}

// recordDepth counts cycle anchors and shared records along the current path.
//
// The count restarts when the target lies outside the current cycle.
//
// Takes target (*schema.RecordDeclaration) which describes the record written next.
//
// Returns ast.Expr which computes the depth.
func (j *digestEmitter) recordDepth(target *schema.RecordDeclaration) ast.Expr {
	sameCycle := j.sourceComponent >= 0 && recordCycle(target) == j.sourceComponent
	switch {
	case sameCycle && isJSONDepthNode(target):
		return binaryExpression(digestDepthID, token.ADD, integer(1))
	case sameCycle:
		return digestDepthID
	case isJSONDepthNode(target):
		return integer(1)
	default:
		return integer(0)
	}
}

// unionDepth keeps the depth for a union on the same cycle and resets it otherwise.
//
// Takes declaration (*schema.UnionDeclaration) which describes the union.
//
// Returns ast.Expr which computes the depth passed to the union's helper.
func (j *digestEmitter) unionDepth(declaration *schema.UnionDeclaration) ast.Expr {
	if j.sourceComponent >= 0 && j.generator.unionCycle(declaration) == j.sourceComponent {
		return digestDepthID
	}
	return integer(0)
}

// beginRecordBody generates depth checks and reuses cached digests of linked records.
//
// Takes record (*schema.RecordDeclaration) which describes the record.
// Takes key (ast.Expr) which identifies the record for the link memo.
//
// Returns bool which reports whether the caller must end the link.
func (j *digestEmitter) beginRecordBody(record *schema.RecordDeclaration, key ast.Expr) bool {
	if isJSONDepthNode(record) {
		j.add(returnIf(unary(token.NOT, invoke(selector(digesterID, "CheckDepth"), digestDepthID))))
	}
	if !schema.IsDigestLinked(record) {
		return false
	}
	j.add(set(digestKeyID, token.DEFINE, key))
	j.add(returnIf(invoke(selector(digesterID, "ReuseLink"), digestKeyID)))
	j.write("BeginLink", digestKeyID)
	return true
}

// emitRecordBody writes a RECORD node with its field count and present fields in ID
// order.
//
// Takes fields ([]digestField) which lists the fields by ID.
// Takes plan (func(digestField) fieldPlan) which declares the field locals and returns
// how to write each field.
func (j *digestEmitter) emitRecordBody(fields []digestField, plan func(digestField) fieldPlan) {
	plans := make([]fieldPlan, len(fields))
	always := 0
	for index, field := range fields {
		plans[index] = plan(field)
		if plans[index].present == nil {
			always++
		}
	}
	conditional := len(fields) - always
	if conditional == 0 {
		j.write("Record", integer(len(fields)))
		for index, field := range fields {
			j.write(nodeField, integer(field.id))
			plans[index].emit()
		}
		return
	}
	j.emitMaskedRecordBody(fields, plans, always, conditional)
}

// emitMaskedRecordBody caches presence bits so counting and writing fields use the same
// presence checks.
//
// Takes fields ([]digestField) which lists the fields by ID.
// Takes plans ([]fieldPlan) which holds each field's presence check and writer.
// Takes always (int) which counts unconditionally present fields.
// Takes conditional (int) which counts fields with a presence predicate.
func (j *digestEmitter) emitMaskedRecordBody(fields []digestField, plans []fieldPlan, always, conditional int) {
	j.add(set(digestCountID, token.DEFINE, integer(always)))
	multiWord := conditional > bitmapWordBits
	if multiWord {
		words := (conditional + bitmapMask) / bitmapWordBits
		j.add(local(token.VAR, digestMaskID.Name, arrayOf(integer(words), uint64ID)))
	} else {
		j.add(local(token.VAR, digestMaskID.Name, uint64ID))
	}
	bitIndex := 0
	for _, current := range plans {
		if current.present == nil {
			continue
		}
		j.begin(when(current.present))
		j.add(set(maskWordExpr(multiWord, bitIndex), token.OR_ASSIGN, maskBitExpr(bitIndex)))
		j.add(increment(digestCountID, token.INC))
		j.end()
		bitIndex++
	}
	j.write("Record", digestCountID)
	bitIndex = 0
	for index, field := range fields {
		current := plans[index]
		if current.present != nil {
			j.begin(when(binaryExpression(binaryExpression(maskWordExpr(multiWord, bitIndex), token.AND, maskBitExpr(bitIndex)), token.NEQ, integer(0))))
			j.write(nodeField, integer(field.id))
			current.emit()
			j.end()
			bitIndex++
			continue
		}
		j.write(nodeField, integer(field.id))
		current.emit()
	}
}

// emitDigestFile writes the digest file of one schema or lineage revision set.
//
// Takes generators ([]*emitter) which supply the revisions, oldest first.
// Takes packageName (string) which names the generated package.
//
// Returns []byte which contains the formatted Go source.
// Returns error which reports cancellation, output limits or invalid generated syntax.
func (j *digestEmitter) emitDigestFile(generators []*emitter, packageName string) ([]byte, error) {
	for _, generator := range generators {
		j.generator = generator
		generator.forEachRoot(func() {
			j.emitAlgorithmConstant()
			j.emitRootMethods()
			if generator.scope.surface.views() {
				j.emitFrameFunction()
			}
		})
		j.emitRevision(generator)
	}
	return j.render(packageName, j.rocqDirectives, true)
}

// emitLineageRootFrameFunction generates Digest<Root>Frame for one root in a lineage.
//
// Takes l (*lineageEmitter) which supplies the ordered schema revisions.
// Takes root (string) which names the target root record.
// Takes revisionIndices ([]int) which selects revisions declaring root.
// Takes checkRootID (bool) which verifies header.RootSectionID in multi-root lineages.
func (j *digestEmitter) emitLineageRootFrameFunction(l *lineageEmitter, root string, revisionIndices []int, checkRootID bool) {
	j.rocqLine(digestBorrowsBuffer)
	j.beginFunction(digestFrameFunction(root), nil, signature(
		parameters(parameterBuffer(), parameterLimits(), parameter(pointerTo(selector(digestPackageID, "FrameOptions")), digestOptionsID.Name), parameterSalt()),
		parameters(parameter(digestType), parameter(errorID)),
	))
	fallbackLimits := identifier(symbolFallbackLimits)
	activeLimits := identifier(symbolActiveLimits)
	j.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	j.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, l.limitsArgument(root), unary(token.AND, fallbackLimits))))
	j.add(local(token.VAR, headerID.Name, wireHeader))
	j.add(set(errID, token.DEFINE, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	j.add(returnIf(errNotNil(), composite(digestType), errID))
	j.emitFrameOptionsExtraction(digestOptionsID)
	j.add(set(activeSaltID, token.DEFINE, invoke(identifier(l.sharedSymbol("ActiveSalt")), saltID)))
	j.begin(switchOn(nil, invoke(identifier(l.sharedSymbol("MatchRevision")), unary(token.AND, headerID), activeLimits, activeSaltID)))
	for _, index := range revisionIndices {
		j.emitLineageRootFrameCase(l, root, index, activeLimits, checkRootID)
	}
	j.cases()
	j.add(giveBack(composite(digestType), wireErrSchemaMismatch))
	j.end()
	j.end()
}

// emitLineageRootFrameCase writes one revision branch of Digest<Root>Frame.
//
// Takes l (*lineageEmitter) which supplies lineage names.
// Takes root (string) which names the target root record.
// Takes index (int) which selects the revision.
// Takes activeLimits (*ast.Ident) which supplies normalised limits.
// Takes checkRootID (bool) which verifies header.RootSectionID when true.
func (j *digestEmitter) emitLineageRootFrameCase(l *lineageEmitter, root string, index int, activeLimits *ast.Ident, checkRootID bool) {
	suffix := l.revisionSuffix(index)
	j.cases(identifier(l.revisionConstant(suffix)))
	if checkRootID {
		j.add(returnIf(binaryExpression(selector(headerID, symbolRootSectionID), token.NEQ, identifier("Root"+root+suffix+"SectionID")), composite(digestType), wireErrInvalidDirectory))
	}
	l.withRevisionRoot(index, root, func(generator *emitter) {
		var sectionsArgument ast.Expr
		if generator.fixedLeafView() {
			j.add(local(token.VAR, sectionsID.Name, arrayOf(identifier(generator.symbolSlotCount()), identifier(generator.symbolSectionMetadata()))))
			j.add(set(openErrID, token.DEFINE, invoke(identifier(generator.verifyBodyFunctionName()), bufferID, unary(token.AND, headerID), activeLimits, unary(token.AND, sectionsID), nilID)))
			j.add(returnIf(binaryExpression(openErrID, token.NEQ, nilID), composite(digestType), openErrID))
			j.add(local(token.VAR, viewID.Name, identifier(generator.rootName+viewSuffix)))
			j.emitFixedLeafViewFromSections(generator)
			sectionsArgument = sliceOf(sectionsID, nil, nil)
		} else {
			j.add(multiSet(expressions(viewID, openErrID), token.DEFINE,
				invoke(identifier(generator.openBodyFunctionName()), bufferID, unary(token.AND, headerID), activeLimits)))
			j.add(returnIf(binaryExpression(openErrID, token.NEQ, nilID), composite(digestType), openErrID))
			sectionsArgument = sliceOf(generator.rootDocSelect(viewID, sectionsID.Name), nil, nil)
		}
		j.begin(when(binaryExpression(
			binaryExpression(unary(token.NOT, digestProjectionID), token.LAND,
				binaryExpression(selector(headerID, symbolSchemaFingerprint), token.NEQ, identifier(expectedFingerprintVariable(root+suffix)))),
			token.LAND, invoke(selector(wireID, "HasNewerRecordStride"), sliceOf(identifier(generator.internalSymbol("SectionSpecs")), nil, nil), sectionsArgument),
		)))
		j.add(giveBack(composite(digestType), selector(digestPackageID, "ErrNewerRevision")))
		j.end()
		j.emitDigestViewAndRelease(activeLimits)
	})
}

// digestField pairs a live record field with its digest ID.
type digestField struct {
	// field points to the record field declaration.
	field *schema.FieldDeclaration

	// id is the field's logical digest ID.
	id uint64
}

// fieldPlan describes how a record helper writes one field.
type fieldPlan struct {
	// present reports whether the field holds a value other than its absent value, or is nil
	// when the field is always present.
	present ast.Expr

	// emit writes the field's node.
	emit func()
}

// digestRecordHelper names the value digest helper of a record.
//
// Takes name (string) which names the record in the schema.
//
// Returns string which names the generated helper.
func (e *emitter) digestRecordHelper(name string) string {
	return e.internalSymbol("DigestRecord_" + name)
}

// digestRecordViewHelper names the view digest helper of a record.
//
// Takes name (string) which names the record in the schema.
//
// Returns string which names the generated helper.
func (e *emitter) digestRecordViewHelper(name string) string {
	return e.internalSymbol("DigestRecordView_" + name)
}

// digestStructHelper names the value digest helper of a struct.
//
// Takes name (string) which names the struct in the schema.
//
// Returns string which names the generated helper.
func (e *emitter) digestStructHelper(name string) string {
	return e.internalSymbol("DigestStruct_" + name)
}

// digestStructCountHelper names the helper that counts the present members of a struct.
//
// Takes name (string) which names the struct in the schema.
//
// Returns string which names the generated helper.
func (e *emitter) digestStructCountHelper(name string) string {
	return e.internalSymbol("DigestStructCount_" + name)
}

// digestStructLoadHelper names the helper that copies a struct view into a Go value.
//
// Takes name (string) which names the struct in the schema.
//
// Returns string which names the generated helper.
func (e *emitter) digestStructLoadHelper(name string) string {
	return e.internalSymbol("DigestStructLoad_" + name)
}

// digestUnionHelper names the value digest helper of a union.
//
// Takes name (string) which names the union in the schema.
//
// Returns string which names the generated helper.
func (e *emitter) digestUnionHelper(name string) string {
	return e.internalSymbol("DigestUnion_" + name)
}

// digestUnionViewHelper names the view digest helper of a union.
//
// Takes name (string) which names the union in the schema.
//
// Returns string which names the generated helper.
func (e *emitter) digestUnionViewHelper(name string) string {
	return e.internalSymbol("DigestUnionView_" + name)
}

// digestArrayHelper names the digest helper of a fixed array type.
//
// Takes key (string) which identifies the array type.
//
// Returns string which names the generated helper.
func (e *emitter) digestArrayHelper(key string) string {
	return e.internalSymbol("DigestArray_" + key)
}

// digestArrayPresentHelper names the helper that reports a fixed array with a present
// element.
//
// Takes key (string) which identifies the array type.
//
// Returns string which names the generated helper.
func (e *emitter) digestArrayPresentHelper(key string) string {
	return e.internalSymbol("DigestArrayPresent_" + key)
}

// digestFrameFunction names the exported frame digest function of a root.
//
// Takes root (string) which names the root type.
//
// Returns string which is Digest<Root>Frame.
func digestFrameFunction(root string) string {
	return digestFramePrefix + root + digestFrameSuffix
}

// helperDepthParameter declares the depth parameter of record and union helpers.
//
// Returns *ast.Field which declares depth as uint32.
func helperDepthParameter() *ast.Field {
	return parameter(uint32ID, digestDepthName)
}

// maskWordExpr selects the uint64 word that stores bitIndex in presentMask.
//
// Takes multiWord (bool) which selects array indexing when more than 64 bits are needed.
// Takes bitIndex (int) which gives the zero-based conditional field index.
//
// Returns ast.Expr which addresses the target uint64 word.
func maskWordExpr(multiWord bool, bitIndex int) ast.Expr {
	if multiWord {
		return indexed(digestMaskID, integer(bitIndex/bitmapWordBits))
	}
	return digestMaskID
}

// maskBitExpr computes the single-bit uint64 constant for bitIndex.
//
// Takes bitIndex (int) which gives the zero-based conditional field index.
//
// Returns ast.Expr which is the hex constant 1 << (bitIndex & 63).
func maskBitExpr(bitIndex int) ast.Expr {
	return hexInteger(uint64(1) << (bitIndex & bitmapMask))
}

// liveDigestFields lists the non-deprecated fields of a record in digest ID order.
//
// Takes record (*schema.RecordDeclaration) which declares the fields.
//
// Returns []digestField which lists the live fields by ID.
func liveDigestFields(record *schema.RecordDeclaration) []digestField {
	identifiers := schema.FieldDigestIDs(record)
	fields := make([]digestField, 0, len(record.Fields))
	for index := range record.Fields {
		if record.Fields[index].Deprecated {
			continue
		}
		fields = append(fields, digestField{field: &record.Fields[index], id: identifiers[index]})
	}
	slices.SortFunc(fields, func(left, right digestField) int {
		switch {
		case left.id < right.id:
			return -1
		case left.id > right.id:
			return 1
		}
		return 0
	})
	return fields
}

// emitSingleSchemaDigestFile generates the digest file of a single schema.
//
// Takes generator (*emitter) which supplies the layout and names.
//
// Returns []byte which contains the formatted Go source.
// Returns error which reports cancellation, output limits or invalid generated syntax.
func emitSingleSchemaDigestFile(generator *emitter) ([]byte, error) {
	writer := newDigestEmitter(generator.output, generator.scope.emitRocqDirectives)
	return writer.emitDigestFile([]*emitter{generator}, generator.packageName)
}

// emitLineageDigestFile generates digest methods for each revision and a shared frame
// digest function.
//
// Takes l (*lineageEmitter) which supplies the ordered schema revisions.
//
// Returns []byte which contains the formatted Go source.
// Returns error which reports cancellation, output limits or invalid generated syntax.
func emitLineageDigestFile(l *lineageEmitter) ([]byte, error) {
	writer := newDigestEmitter(l.output, l.emitRocqDirectives)
	writer.group(token.CONST)
	if l.multiRoot {
		for _, root := range l.latestRevision().Schema.RootRecords() {
			writer.valueSpecification(root.Name+digestAlgorithmSuffix, nil, selector(digestPackageID, "AlgorithmV1"))
		}
	} else {
		writer.valueSpecification(l.rootName+digestAlgorithmSuffix, nil, selector(digestPackageID, "AlgorithmV1"))
	}
	writer.end()
	for _, generator := range l.emitters {
		writer.generator = generator
		generator.forEachRoot(func() {
			writer.emitRootMethods()
		})
		writer.emitRevision(generator)
	}
	if l.multiRoot {
		for _, root := range l.latestRevision().Schema.RootRecords() {
			writer.emitLineageRootFrameFunction(l, root.Name, l.rootRevisionIndices(root.Name), true)
		}
	} else {
		allIndices := make([]int, len(l.emitters))
		for index := range l.emitters {
			allIndices[index] = index
		}
		writer.emitLineageRootFrameFunction(l, l.rootName, allIndices, false)
	}
	return writer.render(l.packageName, l.emitRocqDirectives, true)
}

// checkDigestNames rejects schemas whose root fields would collide with the generated
// Digest and DigestTo methods.
//
// Takes definition (*schema.Schema) which holds the records.
//
// Returns error which wraps ErrIncompatibleOptions on a collision.
func checkDigestNames(definition *schema.Schema) error {
	for index := range definition.Records {
		record := &definition.Records[index]
		if !record.IsRoot {
			continue
		}
		for fieldIndex := range record.Fields {
			field := &record.Fields[fieldIndex]
			if field.Deprecated {
				continue
			}
			switch goName(field.Name) {
			case digestMethod, digestToMethod:
				return fmt.Errorf("%w: field %q of root %q has the same name as a generated digest method; rename the field or leave digests out",
					ErrIncompatibleOptions, field.Name, record.Name)
			}
		}
	}
	return nil
}
