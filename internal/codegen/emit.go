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
	"context"
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"strings"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

const (
	// outputFileExtension ends the main generated filename.
	outputFileExtension = "_pwk.go"

	// outputJSONFileExtension ends the JSON inspection filename.
	outputJSONFileExtension = "_json_pwk.go"

	// outputDigestFileExtension ends the opt-in logical digest filename.
	outputDigestFileExtension = "_digest_pwk.go"

	// outputDigestTestFileExtension ends the generated digest test filename.
	outputDigestTestFileExtension = "_digest_pwk_test.go"

	// outputTestFileExtension ends the generated test filename.
	outputTestFileExtension = "_pwk_test.go"

	// withIdentitySuffix ends entry points that take a precomputed schema identity.
	withIdentitySuffix = "WithIdentity"
)

var (
	// ErrNilSchema reports a nil schema passed to GenerateContext.
	ErrNilSchema = errors.New("periwinkle: schema is nil")

	// errMissingRoot reports that the schema does not declare a root record.
	errMissingRoot = errors.New("periwinkle: schema has no root record")

	// errUnresolvedSchema reports a schema whose layout resolution found an error.
	errUnresolvedSchema = errors.New("periwinkle: schema failed resolution")

	// ErrInvalidPackage rejects names that are not valid Go package identifiers.
	ErrInvalidPackage = errors.New("periwinkle: invalid package name")

	// ErrInvalidPrefix reports an output prefix that cannot name a local file.
	ErrInvalidPrefix = errors.New("periwinkle: invalid filename prefix")

	// ErrOutputLimit reports an exhausted per-file or aggregate generation budget.
	ErrOutputLimit = errors.New("periwinkle: generated output exceeds limit")

	// ErrIncompatibleOptions reports generation options that cannot be combined.
	ErrIncompatibleOptions = errors.New("periwinkle: incompatible generation options")

	// wireOpenHeaderNormalisedAndVerifyChecksumInto selects the header reader that verifies
	// the optional checksum using already-normalised limits.
	wireOpenHeaderNormalisedAndVerifyChecksumInto = selector(wireID, "OpenHeaderNormalisedAndVerifyChecksumInto")
)

// Options configures Go code generation for a resolved Periwinkle schema.
type Options struct {
	// PackageOverride replaces the schema package name when non-empty.
	PackageOverride string

	// FilePrefix replaces the default filename stem when non-empty.
	FilePrefix string

	// GeneratorVersion overrides the semantic version written to generated file headers when
	// non-empty.
	GeneratorVersion string

	// MaxRevisions limits lineage length or selects schema.DefaultMaxLineageRevisions when
	// non-positive.
	MaxRevisions int

	// MaxFileBytes limits each formatted file or selects DefaultMaxFileBytes when
	// non-positive.
	MaxFileBytes int

	// MaxTotalBytes limits all formatted output or selects DefaultMaxTotalBytes when
	// non-positive.
	MaxTotalBytes int

	// ExplicitSurface marks which surface fields were explicitly configured by the caller so
	// they override defaults declared in the schema's emit block.
	ExplicitSurface SurfaceMask

	// OmitAccessors removes optional accessor families unless other generated APIs or tests
	// require them.
	OmitAccessors AccessorSet

	// DecodeMode selects none, root or full owned decoding.
	DecodeMode DecodeMode

	// EmitTests includes generated tests and fuzz targets.
	EmitTests bool

	// EmitJSONInspect includes JSON inspection helpers.
	EmitJSONInspect bool

	// EmitDigest adds logical digest functions in a separate file without changing the other
	// generated files.
	EmitDigest bool

	// EmitRocqDirectives includes verification directives in the generated source.
	EmitRocqDirectives bool

	// OmitPartialViews leaves out section and directory views, and also trusted root views
	// unless OmitTrustedView is explicitly configured.
	OmitPartialViews bool

	// OmitTrustedView leaves out TrustedView and Open<Root>Trusted.
	OmitTrustedView bool

	// OmitEncoder leaves out the encoder, its entry points and the builder.
	OmitEncoder bool

	// OmitBuilder leaves out the arena builder while keeping the encoder.
	OmitBuilder bool

	// OmitViews leaves out all views, their openers and decoders.
	OmitViews bool

	// OmitDecode leaves out Decode, DecodeInto and the reusable decoder.
	OmitDecode bool

	// OmitSaltedIdentity leaves out Identity, New<Root>Identity, *WithIdentity entry points
	// and embedded canonical AST literals.
	OmitSaltedIdentity bool

	// OmitVerifyOnEncode leaves out encoder-side verification under EncodeOptions.Limits and
	// omits the verifier altogether when views are disabled.
	OmitVerifyOnEncode bool
}

// GeneratedFile pairs a relative output filename with formatted Go source bytes.
type GeneratedFile struct {
	// Name gives the relative output path.
	Name string

	// Content holds the formatted Go source.
	Content []byte
}

// emitMainFile builds and formats the Go implementation for one schema.
//
// Returns []byte which contains the formatted Go source.
// Returns error which reports a generation failure or an exhausted output budget.
func (e *emitter) emitMainFile() ([]byte, error) {
	//rocq:meter name=codegen_main
	if e.multiRoot() {
		return e.emitMultiRootMainFile()
	}
	if e.scope.emitSharedHelpers {
		e.emitVersionLock()
	}
	e.emitConstants()
	e.emitEnums()
	e.emitDTOs()
	if e.scope.surface.views() || e.scope.surface.verifier() {
		e.emitViews()
	}
	if e.scope.surface.partialViews() {
		e.emitPartialViewsForSurface()
	}
	e.emitEntryPoints()
	if e.scope.surface.verifier() {
		e.emitVerifier()
	}
	if e.scope.surface.encoder() {
		e.emitEncoder()
	}

	return e.render(e.packageName, e.scope.emitRocqDirectives, e.scope.emitSharedHelpers)
}

// emitConstants declares the schema identity, layout constants and root limits preset.
func (e *emitter) emitConstants() {
	e.group(token.CONST)
	e.valueSpecification(expectedCompatibilityConstant(e.rootName), uint64ID, hexInteger(e.schema.CompatibilityID))
	e.valueSpecification(rootSectionIDConstant(e.rootName), uint16ID, integer(e.schema.RootSectionID))

	e.emitLayoutConstants()
	e.end()

	e.group(token.VAR)
	e.valueSpecification(expectedFingerprintVariable(e.rootName), nil, formatFingerprintLiteral(e.schema.Fingerprint))
	if e.scope.surface.saltedIdentity() {
		e.valueSpecification(e.internalSymbol("CanonicalAST"), nil, formatByteSliceLiteral(e.schema.CanonicalASTBytes))
		e.valueSpecification(e.internalSymbol("LineageAST"), nil, formatByteSliceLiteral(e.schema.LineageASTBytes))
	}
	e.emitLimitsPresetSpecification(e.root)
	e.end()
}

// emitLayoutConstants writes the slot count, section slots and IDs, and record epoch
// offsets into the current constant group.
func (e *emitter) emitLayoutConstants() {
	e.valueSpecification(e.internalSymbol("SlotCount"), nil, integer(len(e.schema.Sections)))
	for index := range e.schema.Sections {
		section := &e.schema.Sections[index]
		e.valueSpecification(e.slotConstant(section), uint16ID, integer(section.Slot))
		e.valueSpecification(e.sectionIDConstant(section), uint16ID, integer(section.SectionID))
	}
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		for epochIndex := range record.Epochs {
			epoch := &record.Epochs[epochIndex]
			e.valueSpecification(e.strideConstant(record.Name, epoch.Epoch), uint32ID, integer(epoch.EndOffset))
		}
	}
}

// emitEnums emits all schema enum types, typed constants, Valid(), and String().
func (e *emitter) emitEnums() {
	for index := range e.schema.Enums {
		e.emitOneEnum(&e.schema.Enums[index])
	}
}

// emitOneEnum renders a single enum declaration with Valid and String methods.
//
// Takes declaration (*schema.EnumDeclaration) which defines the enum members.
func (e *emitter) emitOneEnum(declaration *schema.EnumDeclaration) {
	e.emitTypeAlias(declaration.Name)
	enumName := e.scopedType(declaration.Name)
	e.typeSpecification(enumName, e.expression(declaration.Underlying.GoType()), false)

	e.group(token.CONST)
	for index := range declaration.Values {
		item := &declaration.Values[index]
		e.valueSpecification(enumConstantName(enumName, item.Name), identifier(enumName), integer(item.Value))
	}
	e.end()

	e.beginFunction(symbolValid, parameters(parameter(identifier(enumName), viewReceiverID.Name)), signature(nil, parameters(parameter(boolID))))
	if minimumName, maximumName, minimumValue, contiguous := contiguousEnumBounds(declaration, enumName); contiguous {
		if !declaration.Underlying.IsSigned() && minimumValue == 0 {
			e.add(giveBack(binaryExpression(viewReceiverID, token.LEQ, identifier(maximumName))))
		} else {
			e.add(giveBack(binaryExpression(binaryExpression(viewReceiverID, token.GEQ, identifier(minimumName)), token.LAND, binaryExpression(viewReceiverID, token.LEQ, identifier(maximumName)))))
		}
	} else {
		e.begin(switchOn(nil, viewReceiverID))
		caseValues := make([]ast.Expr, len(declaration.Values))
		for index := range declaration.Values {
			caseValues[index] = identifier(enumConstantName(enumName, declaration.Values[index].Name))
		}
		e.cases(caseValues...)
		e.add(giveBack(trueID))
		e.cases()
		e.add(giveBack(falseID))
		e.end()
	}
	e.end()

	e.beginFunction("String", parameters(parameter(identifier(enumName), viewReceiverID.Name)), signature(nil, parameters(parameter(stringID))))
	e.begin(switchOn(nil, viewReceiverID))
	for index := range declaration.Values {
		item := &declaration.Values[index]
		e.cases(identifier(enumConstantName(enumName, item.Name)))
		e.add(giveBack(quoted(item.Name)))
	}
	e.cases()
	if declaration.Underlying.IsSigned() {
		e.add(giveBack(binaryExpression(
			binaryExpression(quoted(enumName+"("), token.ADD, invoke(selector(identifier("strconv"), "FormatInt"), invoke(identifier("int64"), viewReceiverID), integer(decimalRadix))),
			token.ADD, quoted(")"),
		)))
	} else {
		e.add(giveBack(binaryExpression(
			binaryExpression(quoted(enumName+"("), token.ADD, invoke(selector(identifier("strconv"), "FormatUint"), asUint64(viewReceiverID), integer(decimalRadix))), token.ADD,
			quoted(")"),
		)))
	}
	e.end()
	e.end()
}

// emitDTOs emits fieldalignment-ordered DTO structs for structs, unions, and records.
func (e *emitter) emitDTOs() {
	for index := range e.schema.Structs {
		e.emitStructDTO(&e.schema.Structs[index])
	}
	for index := range e.schema.Unions {
		e.emitUnionDTO(&e.schema.Unions[index])
	}
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if record.Synthetic {
			continue
		}
		e.emitRecordDTO(record)
	}
}

// emitStructDTO emits a fieldalignment-ordered Go DTO struct for a schema struct.
//
// Takes structDeclaration (*schema.StructDeclaration) which describes the inline struct.
func (e *emitter) emitStructDTO(structDeclaration *schema.StructDeclaration) {
	specifications := e.collectStructFieldSpecifications(structDeclaration)
	e.emitTypeAlias(structDeclaration.Name)
	structName := e.scopedType(structDeclaration.Name)
	e.beginType(structName, structOf(nil), false)
	for _, specification := range specifications {
		e.member(parameter(e.expression(specification.typeName), specification.name))
	}
	e.end()
}

// emitUnionDTO emits a typed tag enum, sealed sum interface, and variant structs.
//
// Takes declaration (*schema.UnionDeclaration) which declares the union.
func (e *emitter) emitUnionDTO(declaration *schema.UnionDeclaration) {
	e.emitTypeAlias(declaration.Name)
	unionName := e.scopedType(declaration.Name)
	tagType := unionTagType(unionName)
	e.typeSpecification(tagType, uint8ID, false)

	e.group(token.CONST)
	e.valueSpecification(unionTagConstant(unionName, "None"), identifier(tagType), integer(0))
	for index := range declaration.Variants {
		variant := &declaration.Variants[index]
		e.valueSpecification(unionTagConstant(unionName, variant.Name), identifier(tagType), integer(variant.Tag))
	}
	e.end()

	e.beginFunction(symbolValid, parameters(parameter(identifier(tagType), "t")), signature(nil, parameters(parameter(boolID))))
	e.emitUnionTagValidBody(declaration, unionName)
	e.end()

	e.beginFunction("String", parameters(parameter(identifier(tagType), "t")), signature(nil, parameters(parameter(stringID))))
	e.begin(switchOn(nil, enumReceiverID))
	e.cases(identifier(unionTagConstant(unionName, "None")))
	e.add(giveBack(quoted("None")))
	for index := range declaration.Variants {
		variant := &declaration.Variants[index]
		e.cases(identifier(unionTagConstant(unionName, variant.Name)))
		e.add(giveBack(quoted(variant.Name)))
	}
	e.cases()
	e.add(giveBack(binaryExpression(binaryExpression(quoted(tagType+"("), token.ADD,
		invoke(selector(identifier("strconv"), "FormatUint"), asUint64(enumReceiverID), integer(decimalRadix))), token.ADD, quoted(")"))))
	e.end()
	e.end()

	e.beginType(unionName, interfaceOf(nil), false)
	e.member(parameter(signature(nil, parameters(parameter(identifier(tagType)))), "Tag"))
	e.member(parameter(signature(nil, nil), "pwkUnion_"+unionName))
	e.end()

	for index := range declaration.Variants {
		e.emitUnionVariantStruct(unionName, tagType, &declaration.Variants[index])
	}
}

// emitUnionTagValidBody emits the body of (<Union>Tag).Valid().
//
// Takes declaration (*schema.UnionDeclaration) which declares the union.
// Takes unionName (string) which names the generated union.
func (e *emitter) emitUnionTagValidBody(declaration *schema.UnionDeclaration, unionName string) {
	if minimumName, maximumName, contiguous := contiguousUnionTagBounds(declaration, unionName); contiguous {
		e.add(giveBack(binaryExpression(binaryExpression(enumReceiverID, token.GEQ, identifier(minimumName)), token.LAND, binaryExpression(enumReceiverID, token.LEQ, identifier(maximumName)))))
		return
	}
	e.begin(switchOn(nil, enumReceiverID))
	caseValues := make([]ast.Expr, len(declaration.Variants))
	for index := range declaration.Variants {
		caseValues[index] = identifier(unionTagConstant(unionName, declaration.Variants[index].Name))
	}
	e.cases(caseValues...)
	e.add(giveBack(trueID))
	e.cases()
	e.add(giveBack(falseID))
	e.end()
}

// emitUnionVariantStruct renders one concrete variant DTO type implementing unionName.
//
// Takes unionName (string) which names the generated union.
// Takes tagType (string) which names the discriminator type.
// Takes variant (*schema.UnionVariant) which declares the active union arm.
func (e *emitter) emitUnionVariantStruct(unionName, tagType string, variant *schema.UnionVariant) {
	structName := unionVariantStruct(unionName, variant.Name)
	tagConstant := unionTagConstant(unionName, variant.Name)
	if variant.PayloadKind == schema.UnionPayloadUnit {
		e.typeSpecification(structName, structOf(nil), false)
	} else {
		payloadType, _, _, _ := e.dtoTypeForExpression(variant.Payload, false)
		e.beginType(structName, structOf(nil), false)
		e.member(parameter(e.expression(payloadType), valueFieldName.Name))
		e.end()
	}

	e.function("Tag", parameters(parameter(identifier(structName))), signature(nil, parameters(parameter(identifier(tagType)))), blockOf(giveBack(identifier(tagConstant))))
	e.function("pwkUnion_"+unionName, parameters(parameter(identifier(structName))), signature(nil, nil), blockOf())
}

// emitRecordDTO emits a fieldalignment-ordered Go DTO struct for a schema record.
//
// Takes record (*schema.RecordDeclaration) which defines the record to encode.
func (e *emitter) emitRecordDTO(record *schema.RecordDeclaration) {
	specifications := e.collectRecordFieldSpecifications(record)
	e.emitTypeAlias(record.Name)
	recordName := e.scopedType(record.Name)
	e.beginType(recordName, structOf(nil), false)
	for _, specification := range specifications {
		e.member(parameter(e.expression(specification.typeName), specification.name))
	}
	e.end()
}

// emitPartialViewsForSurface generates partial, section and directory views and strips
// directory identity wrappers when salted identity is disabled.
func (e *emitter) emitPartialViewsForSurface() {
	start := len(e.declarations)
	e.emitPartialViews()
	if e.scope.surface.saltedIdentity() {
		return
	}
	suffix := directorySuffix + withIdentitySuffix
	kept := e.declarations[:start]
	for _, declaration := range e.declarations[start:] {
		function, ok := declaration.(*ast.FuncDecl)
		if ok && function.Recv == nil && strings.HasSuffix(function.Name.Name, suffix) {
			e.release(declaration)
			continue
		}
		kept = append(kept, declaration)
	}
	e.declarations = kept
}

// emitEntryPoints generates the public functions for the current root.
func (e *emitter) emitEntryPoints() {
	root := e.rootName
	e.emitLimitsPreset()
	e.emitIdentity(root)
	if e.scope.surface.verifier() {
		e.emitVerifyEntryPoints(root)
	}
	e.emitOpenEntryPoints(root)
	if e.scope.surface.encoder() {
		e.emitEncodeEntryPoints(root)
	}
}

// emitVerifyEntryPoints emits the verification functions for one root.
//
// Takes root (string) which names the root Go type.
func (e *emitter) emitVerifyEntryPoints(root string) {
	verifyFunction := e.verifyFunctionName()

	e.beginFunction("Verify"+root, nil, signature(parameters(parameterBuffer(), parameterLimits()), parameters(parameter(errorID))))
	if e.fixedScalarRootFastPath() {
		e.emitResolveDefaultLimits()
		e.emitFixedScalarRootFastPath(giveBack(nilID))
	}
	e.add(giveBack(invoke(identifier(verifyFunction), bufferID, limitsID, nilID, nilID)))
	e.end()

	e.beginFunction("Verify"+root+"Detailed", nil, signature(parameters(parameterBuffer(), parameterLimits()), parameters(parameter(wireVerifyDiagnostic), parameter(errorID))))
	e.add(local(token.VAR, "diagnostic", wireVerifyDiagnostic))
	e.add(set(errID, token.DEFINE, invoke(identifier(verifyFunction), bufferID, limitsID, nilID, unary(token.AND, diagnosticID))))
	e.add(giveBack(diagnosticID, errID))
	e.end()

	if !e.scope.surface.saltedIdentity() {
		return
	}
	e.beginFunction(
		"Verify"+root+withIdentitySuffix, nil,
		signature(parameters(parameterBuffer(), parameterLimits(), parameter(identifier(e.identityTypeName()), identityID.Name)), parameters(parameter(errorID))),
	)
	e.add(giveBack(invoke(identifier(verifyFunction), bufferID, limitsID, unary(token.AND, identityID), nilID)))
	e.end()
}

// emitIdentity generates the schema identity type and its constructor.
//
// The constructor precomputes the salted fingerprint and compatibility ID for reuse. When
// salted identity is disabled, an unexported identity struct is emitted only if the
// verifier requires the parameter type.
//
// Takes root (string) which names the root Go type.
func (e *emitter) emitIdentity(root string) {
	if !e.scope.surface.saltedIdentity() {
		if e.scope.surface.verifier() && e.root == e.roots[0] {
			e.beginType(e.identityTypeName(), structOf(nil), false)
			e.member(parameter(uint64ID, symbolSchemaCompatibilityID))
			e.member(parameter(arrayOf(integer(size16), byteID), symbolSchemaFingerprint))
			e.end()
		}
		return
	}
	identityType := e.identityTypeName()
	e.beginType(identityType, structOf(nil), false)
	e.member(parameter(uint64ID, symbolSchemaCompatibilityID))
	e.member(parameter(arrayOf(integer(size16), byteID), symbolSchemaFingerprint))
	e.end()

	e.beginFunction("New"+identityType, nil, signature(parameters(parameter(byteSliceType(), saltID.Name)), parameters(parameter(identifier(identityType)))))
	e.begin(when(binaryExpression(lengthOf(saltID), token.EQL, integer(0))))
	e.add(giveBack(composite(
		identifier(identityType),
		keyed(identifier(symbolSchemaCompatibilityID), identifier(expectedCompatibilityConstant(root))),
		keyed(identifier(symbolSchemaFingerprint), identifier(expectedFingerprintVariable(root))),
	)))
	e.end()
	e.add(giveBack(composite(
		identifier(identityType),
		keyed(identifier(symbolSchemaCompatibilityID), invoke(selector(wireID, "SaltedCompatibilityID"), identifier(e.internalSymbol("LineageAST")), saltID)),
		keyed(identifier(symbolSchemaFingerprint), invoke(selector(wireID, "SaltedFingerprint"), identifier(e.internalSymbol("CanonicalAST")), saltID)),
	)))
	e.end()
}

// emitOpenEntryPoints builds verified views and the header and section entry points.
//
// Takes root (string) which names the root Go type.
func (e *emitter) emitOpenEntryPoints(root string) {
	if !e.scope.surface.views() {
		e.emitOpenHeaderEntryPoint(root)
		return
	}
	e.emitDirectOpen(root, openPrefix+root, bufferID)

	if e.scope.surface.saltedIdentity() {
		e.beginFunction(
			openPrefix+root+withIdentitySuffix, nil,
			signature(
				parameters(parameterBuffer(), parameterLimits(), parameter(identifier(e.identityTypeName()), identityID.Name)),
				openResults(root),
			),
		)
		e.emitOpenReturn(root, bufferID, unary(token.AND, identityID))
		e.end()
	}

	e.emitOpenWithHeader(root)
	if e.scope.typeSuffix != "" {
		e.emitOpenBody(root)
	}

	e.emitDirectOpen(root, openPrefix+root+symbolClone, invoke(selector(slicesID, symbolClone), bufferID))

	if e.scope.surface.saltedIdentity() {
		e.beginFunction(
			openPrefix+root+symbolClone+withIdentitySuffix, nil,
			signature(
				parameters(parameterBuffer(), parameterLimits(), parameter(identifier(e.identityTypeName()), identityID.Name)),
				openResults(root),
			),
		)
		e.emitOpenReturn(root, invoke(selector(slicesID, symbolClone), bufferID), unary(token.AND, identityID))
		e.end()
	}

	e.emitOpenHeaderEntryPoint(root)
	if e.scope.surface.partialViews() {
		e.emitOpenSectionEntryPoints(root)
	}
	if e.scope.surface.trustedViews() {
		e.emitTrustedRoot(root)
	}
}

// emitOpenSectionEntryPoints generates section openers for the default identity and a
// caller-supplied identity.
//
// Takes root (string) which names the root Go type.
func (e *emitter) emitOpenSectionEntryPoints(root string) {
	e.beginFunction(
		openPrefix+root+"Section", nil,
		signature(parameters(parameterBuffer(), parameter(uint16ID, sectionIDParameter), parameterLimits()), parameters(parameter(identifier(root+"SectionView")), parameter(errorID))),
	)
	e.add(giveBack(invoke(
		identifier(e.openSectionFunctionName()), bufferID, identifier(sectionIDParameter), limitsID,
		identifier(expectedCompatibilityConstant(root)), identifier(expectedFingerprintVariable(root)),
	)))
	e.end()

	if !e.scope.surface.saltedIdentity() {
		return
	}
	e.beginFunction(
		openPrefix+root+"Section"+withIdentitySuffix, nil,
		signature(
			parameters(parameterBuffer(), parameter(uint16ID, sectionIDParameter), parameterLimits(), parameter(identifier(e.identityTypeName()), identityID.Name)),
			parameters(parameter(identifier(root+"SectionView")), parameter(errorID)),
		),
	)
	e.add(giveBack(invoke(
		identifier(e.openSectionFunctionName()), bufferID, identifier(sectionIDParameter), limitsID,
		selector(identityID, symbolSchemaCompatibilityID), selector(identityID, symbolSchemaFingerprint),
	)))
	e.end()
}

// emitOpenHeaderEntryPoint emits Open<Root>Header, which checks a frame header and its
// root section ID without verifying the body.
//
// Takes root (string) which names the root Go type.
func (e *emitter) emitOpenHeaderEntryPoint(root string) {
	e.beginFunction(openPrefix+root+"Header", nil, signature(parameters(parameterBuffer(), parameterLimits()), parameters(parameter(wireHeader, headerID.Name), parameter(errorID, errID.Name))))
	e.add(set(errID, token.ASSIGN, invoke(wireOpenHeaderInto, bufferID, e.limitsArgument(), unary(token.AND, headerID))))
	e.add(returnIf(errNotNil(), composite(wireHeader), errID))
	e.add(returnIf(binaryExpression(selector(headerID, symbolRootSectionID), token.NEQ, identifier(rootSectionIDConstant(root))), composite(wireHeader), wireErrInvalidDirectory))
	e.add(giveBack(headerID, nilID))
	e.end()
}

// emitEncodeEntryPoints emits top-level EncodeWithOptions and Encode wrappers.
//
// Takes root (string) which names the root Go type.
func (e *emitter) emitEncodeEntryPoints(root string) {
	if e.scope.emitRocqDirectives {
		e.rocqLine("inline claim=P-CODEGEN-PERF")
		e.rocqLine("borrows root claim=P-CODEGEN-PERF")
		e.rocqLine("ensures root == nil ==> result.1 != nil claim=P-CODEGEN-PERF")
	}
	e.beginFunction(
		"Encode"+root+"WithOptions", nil,
		signature(
			parameters(parameterDestination(), parameter(pointerTo(identifier(root)), "root"), parameter(wireEncodeOptions, "options")),
			parameters(parameter(byteSliceType()), parameter(errorID)),
		),
	)
	e.add(local(token.VAR, encoderID.Name, identifier(root+encoderSuffix)))
	onceMethod := "EncodeWithOptions"
	if !e.fixedRoot() {
		onceMethod = "pwkEncodeOnce"
	}
	e.add(giveBack(invoke(selector(encoderID, onceMethod), destinationID, rootID, optionsID)))
	e.end()

	e.beginFunction(
		"Encode"+root, nil,
		signature(
			parameters(parameterDestination(), parameter(pointerTo(identifier(root)), "root"), parameter(variadic(selector(wireID, "EncodeOption")), "options")),
			parameters(parameter(byteSliceType()), parameter(errorID)),
		),
	)
	e.add(local(token.VAR, encoderID.Name, identifier(root+encoderSuffix)))
	if e.fixedRoot() {
		e.add(giveBack(spreadCall(selector(encoderID, "Encode"), destinationID, rootID, optionsID)))
	} else {
		e.add(giveBack(invoke(selector(encoderID, onceMethod), destinationID, rootID, spreadCall(selector(wireID, "ApplyEncodeOptions"), optionsID))))
	}
	e.end()

	if e.scope.surface.verifyOnEncode() {
		e.beginFunction(
			root+"EncodeOptions", nil,
			signature(parameters(parameter(wireVerifyLimits, limitsID.Name)), parameters(parameter(wireEncodeOptions))),
		)
		e.add(giveBack(invoke(selector(wireID, "EncodeOptionsWithLimits"), limitsID)))
		e.end()
	}
}

// emitDirectOpen emits a frame opener using the default unsalted schema identity.
//
// Takes root (string) which names the root Go type.
// Takes name (string) which names the generated function.
// Takes frame (ast.Expr) which selects the input buffer or a copy.
func (e *emitter) emitDirectOpen(root, name string, frame ast.Expr) {
	e.beginFunction(
		name, nil,
		signature(parameters(parameterBuffer(), parameterLimits()), openResults(root)),
	)
	e.emitOpenReturn(root, frame, nilID)
	e.end()
}

// emitOpenReturn builds the verified view in the opener's own storage.
//
// Takes root (string) which names the root Go type.
// Takes frame (ast.Expr) which supplies the view's bytes after header and checksum
// validation.
// Takes identity (ast.Expr) which supplies a precomputed schema identity or nil.
func (e *emitter) emitOpenReturn(root string, frame, identity ast.Expr) {
	viewType := identifier(root + viewSuffix)
	limits := e.limitsArgument()
	if identity == nilID && frame == bufferID && e.fixedScalarRootFastPath() {
		e.emitResolveDefaultLimits()
		limits = limitsID
		e.emitFixedScalarRootFastPath(giveBack(composite(viewType, keyed(rawID, rawID)), nilID))
	}
	fallbackLimits := identifier("fallbackLimits")
	activeLimits := identifier("activeLimits")
	e.add(local(token.VAR, fallbackLimits.Name, wireVerifyLimits))
	e.add(set(activeLimits, token.DEFINE, invoke(wireResolveVerifyLimits, limits, unary(token.AND, fallbackLimits))))
	e.add(local(token.VAR, headerID.Name, wireHeader))
	e.add(set(errID, token.ASSIGN, invoke(wireOpenHeaderNormalisedAndVerifyChecksumInto, bufferID, activeLimits, unary(token.AND, headerID))))
	e.add(returnIf(errNotNil(), composite(viewType), errID))
	e.add(set(errID, token.ASSIGN, invoke(
		identifier(e.openWithHeaderFunctionName()), frame, unary(token.AND, headerID), activeLimits, identity, unary(token.AND, viewID),
	)))
	e.add(returnIf(errNotNil(), composite(viewType), errID))
	e.add(giveBack(viewID, nilID))
}

// emitOpenWithHeader generates a view opener for frames with a verified header.
//
// Takes root (string) which names the root Go type.
func (e *emitter) emitOpenWithHeader(root string) {
	e.beginFunction(
		e.openWithHeaderFunctionName(), nil,
		signature(
			parameters(
				parameterBuffer(), parameterHeader(), parameterLimitsPointer(), e.parameterIdentityPointer(),
				parameter(pointerTo(identifier(root+viewSuffix)), viewID.Name),
			),
			parameters(parameter(errorID)),
		),
	)
	if e.fixedLeafView() {
		e.add(local(token.VAR, sectionsID.Name, arrayOf(identifier(e.symbolSlotCount()), identifier(e.symbolSectionMetadata()))))
		e.begin(ifStatement(
			set(errID, token.DEFINE, invoke(identifier(e.verifyWithHeaderFunctionName()), bufferID, headerID, limitsID, identityID, unary(token.AND, sectionsID), nilID)),
			errNotNil(), blockOf(), nil,
		))
		e.add(giveBack(errID))
		e.end()
		e.emitFixedLeafViewInitialisation(sectionsID)
		e.add(giveBack(nilID))
		e.end()
		return
	}
	sectionsRef := e.rootDocSelect(viewID, sectionsID.Name)
	e.begin(ifStatement(
		set(errID, token.DEFINE, invoke(identifier(e.verifyWithHeaderFunctionName()), bufferID, headerID, limitsID, identityID, unary(token.AND, sectionsRef), nilID)),
		errNotNil(), blockOf(), nil,
	))
	e.add(giveBack(errID))
	e.end()
	e.add(set(e.rootDocSelect(viewID, bufferID.Name), token.ASSIGN, bufferID))
	e.emitOpenViewInitialisation()
	e.add(giveBack(nilID))
	e.end()
}

// emitOpenBody emits the identity-verified view opener for lineage dispatch.
//
// Takes root (string) which names the root Go type.
func (e *emitter) emitOpenBody(root string) {
	e.emitOpenBodyRocqDirectives()
	e.beginFunction(
		e.openBodyFunctionName(), nil,
		signature(parameters(parameterBuffer(), parameterHeader(), parameterLimitsPointer()), parameters(parameter(identifier(root+viewSuffix)), parameter(errorID))),
	)
	e.add(local(token.VAR, "view", identifier(root+viewSuffix)))
	if e.fixedLeafView() {
		e.add(local(token.VAR, sectionsID.Name, arrayOf(identifier(e.symbolSlotCount()), identifier(e.symbolSectionMetadata()))))
		e.begin(ifStatement(
			set(errID, token.DEFINE, invoke(identifier(e.verifyBodyFunctionName()), bufferID, headerID, limitsID, unary(token.AND, sectionsID), nilID)),
			errNotNil(), blockOf(), nil,
		))
		e.add(giveBack(composite(identifier(root+viewSuffix)), errID))
		e.end()
		e.emitFixedLeafViewInitialisation(sectionsID)
		e.add(giveBack(viewID, nilID))
		e.end()
		return
	}
	sectionsRef := e.rootDocSelect(viewID, sectionsID.Name)
	e.begin(ifStatement(
		set(errID, token.DEFINE, invoke(identifier(e.verifyBodyFunctionName()), bufferID, headerID, limitsID, unary(token.AND, sectionsRef), nilID)),
		errNotNil(), blockOf(), nil,
	))
	e.add(giveBack(composite(identifier(root+viewSuffix)), errID))
	e.end()
	e.add(set(e.rootDocSelect(viewID, bufferID.Name), token.ASSIGN, bufferID))
	e.emitOpenViewInitialisation()
	e.add(giveBack(viewID, nilID))
	e.end()
}

// emitFixedLeafViewInitialisation points the view at the verified root record.
//
// Takes sections (ast.Expr) which supplies the section offsets and strides.
func (e *emitter) emitFixedLeafViewInitialisation(sections ast.Expr) {
	emitFixedLeafViewStatements(e.syntax, e, sections)
}

// emitOpenViewInitialisation caches the root bytes, slab slices and the depth limit used
// for verification and JSON output.
func (e *emitter) emitOpenViewInitialisation() {
	rootSection := &e.schema.Sections[e.root.Slot]
	sectionsRef := e.rootDocSelect(viewID, sectionsID.Name)
	e.add(set(identifier(symbolRootMetadata), token.DEFINE, indexed(sectionsRef, identifier(e.slotConstant(rootSection)))))
	e.add(set(identifier(symbolRootOffset), token.DEFINE, asUint64(selector(identifier(symbolRootMetadata), metaOffset))))
	e.add(set(
		selector(viewID, rawID.Name), token.ASSIGN,
		invoke(
			parenthesised(pointerTo(arrayOf(integer(e.root.Epoch0Stride), byteID))),
			sliceOf(bufferID, identifier(symbolRootOffset), binaryExpression(identifier(symbolRootOffset), token.ADD, integer(e.root.Epoch0Stride))),
		),
	))
	if e.rootHasStrings() {
		e.emitSlabView(e.stringSlot, stringMetadataID, stringOffsetID, "string")
	}
	if e.rootHasBlobs() {
		e.emitSlabView(e.blobSlot, blobMetadataID, blobOffsetID, "blob")
	}
	e.add(set(e.rootDocSelect(viewID, maxDepthID.Name), token.ASSIGN, limitsMaxDepth))
	if e.schema.UsesValue {
		e.add(evaluate(invoke(e.rootDocSelect(viewID, symbolInitValues))))
	}
}

// emitSlabView splits the verified slab into its offset table and data region.
//
// Takes slot (uint16) which selects the section metadata.
// Takes metadata (ast.Expr) which names the section metadata.
// Takes offset (ast.Expr) which supplies the byte offset expression.
// Takes prefix (string) which distinguishes string and blob fields.
func (e *emitter) emitSlabView(slot uint16, metadata, offset ast.Expr, prefix string) {
	section := &e.schema.Sections[slot]
	lookup := indexed(e.rootDocSelect(viewID, sectionsID.Name), identifier(e.slotConstant(section)))
	e.begin(ifStatement(set(metadata, token.DEFINE, lookup), selector(metadata, symbolPresent), blockOf(), nil))
	e.add(set(offset, token.DEFINE, asUint64(selector(metadata, metaOffset))))
	entries := binaryExpression(asUint64(selector(metadata, metaCount)), token.ADD, integer(1))
	offsets16Field := e.rootDocSelect(viewID, prefix+"Offsets16")
	e.add(set(offsets16Field, token.ASSIGN, binaryExpression(binaryExpression(selector(metadata, metaFlags), token.AND, wireSectionFlagOffsets16), token.NEQ, integer(0))))
	e.add(set(endOffsetID, token.DEFINE, binaryExpression(entries, token.MUL, integer(size4))))
	e.begin(when(offsets16Field))
	e.add(set(endOffsetID, token.ASSIGN, binaryExpression(entries, token.MUL, integer(size2))))
	e.end()
	start := binaryExpression(offset, token.ADD, endOffsetID)
	end := binaryExpression(offset, token.ADD, asUint64(selector(metadata, metaByteLength)))
	e.add(set(e.rootDocSelect(viewID, prefix+"Offsets"), token.ASSIGN, sliceOf(bufferID, offset, start)))
	e.add(set(e.rootDocSelect(viewID, prefix+"Data"), token.ASSIGN, sliceOf(bufferID, start, end)))
	e.end()
}

// outputFiles builds the main source and any requested companion files.
//
// Takes prefix (string) which starts the output filename.
// Takes options (Options) which selects files, names and generation limits.
//
// Returns []GeneratedFile which contains the generated files in output order or nil on
// failure.
// Returns error which reports a generation failure or an exhausted output budget.
func (e *emitter) outputFiles(prefix string, options Options) ([]GeneratedFile, error) {
	mainSource, err := e.emitMainFile()

	if err != nil {
		return nil, fmt.Errorf("codegen %s: %w", prefix+outputFileExtension, err)
	}

	files := make([]GeneratedFile, 0, lineageExtraFileCapacity)
	files = append(files, GeneratedFile{
		Name:    prefix + outputFileExtension,
		Content: mainSource,
	})

	if options.EmitJSONInspect {
		jsonSource, jsonErr := emitSingleSchemaJSONFile(e)
		if jsonErr != nil {
			return nil, fmt.Errorf("codegen %s: %w", prefix+outputJSONFileExtension, jsonErr)
		}
		files = append(files, GeneratedFile{
			Name:    prefix + outputJSONFileExtension,
			Content: jsonSource,
		})
	}

	if options.EmitDigest {
		digestSource, digestErr := emitSingleSchemaDigestFile(e)
		if digestErr != nil {
			return nil, fmt.Errorf(digestFileError, prefix+outputDigestFileExtension, digestErr)
		}
		files = append(files, GeneratedFile{
			Name:    prefix + outputDigestFileExtension,
			Content: digestSource,
		})
	}

	if options.EmitTests {
		testSource, err := e.emitTestFile()
		if err != nil {
			return nil, fmt.Errorf("codegen %s: %w", prefix+outputTestFileExtension, err)
		}
		files = append(files, GeneratedFile{
			Name:    prefix + outputTestFileExtension,
			Content: testSource,
		})
	}

	if options.EmitDigest && options.EmitTests {
		digestTestSource, digestErr := emitDigestTestFile(e)
		if digestErr != nil {
			return nil, fmt.Errorf(digestFileError, prefix+outputDigestTestFileExtension, digestErr)
		}
		files = append(files, GeneratedFile{
			Name:    prefix + outputDigestTestFileExtension,
			Content: digestTestSource,
		})
	}

	return files, nil
}

// GenerateContext emits Go source for one schema and discards partial output on error.
//
// Vet the schema first. Generation rejects layout errors and invalid Go identifiers but
// relies on vetting to catch name collisions. If CanonicalASTBytes is empty, generation
// needs exclusive access to resolve the schema in place. Discard the schema if
// cancellation interrupts resolution.
//
// Takes definition (*schema.Schema) which supplies the schema to generate.
// Takes options (Options) which selects files, names and generation limits.
//
// Returns []GeneratedFile which contains the generated files in output order or nil on
// failure.
// Returns error which reports invalid input, cancellation or a generation failure.
func GenerateContext(ctx context.Context, definition *schema.Schema, options Options) ([]GeneratedFile, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if definition == nil {
		return nil, ErrNilSchema
	}
	if err := resolveForGeneration(ctx, definition); err != nil {
		return nil, fmt.Errorf("resolve schema: %w", err)
	}
	root, ok := definition.RootRecord()
	if !ok {
		return nil, errMissingRoot
	}

	packageName, prefix, err := resolveOutputNames(definition, options)
	if err != nil {
		return nil, err
	}
	surface, err := resolveSurface(definition, options, false)
	if err != nil {
		return nil, err
	}
	if err := checkCountAccessorNames(definition, surface); err != nil {
		return nil, err
	}
	if options.EmitDigest {
		if err := checkDigestNames(definition); err != nil {
			return nil, err
		}
	}

	output := outputFor(ctx, options)
	if err := output.checkSchema(definition); err != nil {
		return nil, err
	}
	scope := defaultSingleScope()
	scope.emitRocqDirectives = options.EmitRocqDirectives
	scope.surface = surface
	generator := newEmitter(definition, root, packageName, scope)
	generator.output = output
	files, err := generator.outputFiles(prefix, options)
	return checkGeneration(ctx, files, err)
}

// openResults lets the verifier fill the section directory in the returned view.
//
// Takes root (string) which names the root Go type.
//
// Returns []*ast.Field which names the generated view and error results.
func openResults(root string) []*ast.Field {
	return parameters(parameter(identifier(root+viewSuffix), viewID.Name), parameter(errorID, errID.Name))
}

// emitFixedLeafViewStatements appends statements that populate view.raw from sections.
//
// Takes target (*syntax) which receives the statements.
// Takes generator (*emitter) which supplies the root layout and slot constant.
// Takes sections (ast.Expr) which supplies the section offsets and strides.
func emitFixedLeafViewStatements(target *syntax, generator *emitter, sections ast.Expr) {
	rootSection := &generator.schema.Sections[generator.root.Slot]
	target.add(set(identifier(symbolRootMetadata), token.DEFINE, indexed(sections, identifier(generator.slotConstant(rootSection)))))
	target.add(set(identifier(symbolRootOffset), token.DEFINE, asUint64(selector(identifier(symbolRootMetadata), metaOffset))))
	if len(generator.root.Epochs) == 1 {
		target.add(set(
			selector(viewID, rawID.Name), token.ASSIGN,
			invoke(
				parenthesised(pointerTo(arrayOf(integer(generator.root.Epoch0Stride), byteID))),
				sliceOf(bufferID, identifier(symbolRootOffset), binaryExpression(identifier(symbolRootOffset), token.ADD, integer(generator.root.Epoch0Stride))),
			),
		))
		return
	}
	target.add(set(
		selector(viewID, rawID.Name), token.ASSIGN,
		sliceOf(bufferID, identifier(symbolRootOffset), binaryExpression(identifier(symbolRootOffset), token.ADD, asUint64(selector(identifier(symbolRootMetadata), metaStride)))),
	))
}

// newEmitter indexes record sections and caches the records that need shared decoding.
//
// Takes definition (*schema.Schema) which holds the schema and its resolved layout.
// Takes root (*schema.RecordDeclaration) which declares the root record.
// Takes packageName (string) which names the destination Go package.
// Takes scope (emitScope) which selects revision naming and shared helpers.
//
// Returns *emitter which holds the schema and its naming scope.
func newEmitter(definition *schema.Schema, root *schema.RecordDeclaration, packageName string, scope emitScope) *emitter {
	generator := &emitter{
		memoRecords:        memoisedDecodeRecords(definition),
		schema:             definition,
		root:               root,
		roots:              definition.RootRecords(),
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
		recordByID:         make(map[uint16]int, len(definition.Records)),
		packageName:        packageName,
		rootName:           root.Name + scope.typeSuffix,
		scope:              scope,
		syntax:             newSyntax(nil, scope.emitRocqDirectives),
		stringSlot:         0,
		blobSlot:           0,

		hasString: false,
		hasBlob:   false,

		hasDeferredFills: hasDeferredFillRecord(definition),
	}

	for index := range definition.Sections {
		section := &definition.Sections[index]
		if section.Kind == wire.SectionKindStringSlab {
			generator.hasString = true
			generator.stringSlot = section.Slot
		}
		if section.Kind == wire.SectionKindBlobSlab {
			generator.hasBlob = true
			generator.blobSlot = section.Slot
		}
		if section.Kind == wire.SectionKindRecordTable && section.RecordIndex >= 0 {
			generator.recordByID[section.SectionID] = section.RecordIndex
		}
	}
	return generator
}

// resolveForGeneration resolves the layout if needed and rejects layout errors.
//
// Takes definition (*schema.Schema) which is resolved in place when needed.
//
// Returns error which reports cancellation or the first error-severity resolution
// diagnostic.
func resolveForGeneration(ctx context.Context, definition *schema.Schema) error {
	if len(definition.CanonicalASTBytes) == 0 {
		if _, err := schema.ResolveContext(ctx, definition); err != nil {
			return err
		}
	}
	for _, diagnostic := range definition.ResolutionDiagnostics {
		if diagnostic.Severity == schema.SeverityError {
			return fmt.Errorf("%w: %s %s", errUnresolvedSchema, diagnostic.Code, diagnostic.Message)
		}
	}
	return nil
}
