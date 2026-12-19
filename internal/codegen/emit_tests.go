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
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"slices"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

const (
	// testSeedFunction prefixes each generated seed helper.
	testSeedFunction = "pwkTestValidSeed"

	// testRecordCountOffset locates the count within the first section descriptor.
	testRecordCountOffset = 8

	// fuzzByteLimitShift sets the binary exponent of the fuzz input byte limit.
	fuzzByteLimitShift = 20

	// fuzzAllocationSamples sets the number of measured verification runs per input.
	fuzzAllocationSamples = 3

	// fuzzWorkLimit limits records and expanded DAG paths in the bounded verifier.
	fuzzWorkLimit = 1 << 16

	// maxSeedWork bounds field visits, including rejected union alternatives.
	maxSeedWork = 1 << 16

	// testConstructorPrefix starts the generated constructors.
	testConstructorPrefix = "New"

	// testIdentitySuffix marks functions that accept a precomputed identity.
	testIdentitySuffix = "WithIdentity"

	// testRejectedSeedMessage ends the failure message for a seed that does not open.
	testRejectedSeedMessage = " rejected the seed: %v"

	// testCanonicalEncodeRounds counts the repeated encodes in the canonical encoding
	// target.
	testCanonicalEncodeRounds = 3

	// testUnitPrefix starts each generated unit test name.
	testUnitPrefix = "Test"

	// testFuzzPrefix starts each generated fuzz target name.
	testFuzzPrefix = "Fuzz"

	// sharedViewReaders sets how many goroutines read one root view at the same time.
	sharedViewReaders = 4
)

var (
	// testFatalf reports a fatal test failure with formatted details.
	testFatalf = selector(testID, "Fatalf")

	// testFunctionArgument declares the testing handle in a generated test.
	testFunctionArgument = parameter(pointerTo(selector(testingID, "T")), "t")

	// testLimits selects the default wire verification limits.
	testLimits = selector(wireID, "DefaultVerifyLimits")

	// fuzzAdd appends a generated example to the fuzz corpus.
	fuzzAdd = selector(fuzzID, "Add")

	// testAllocs names the measured allocation count.
	testAllocs = identifier("allocs")

	// testAllocsPerRun measures the allocations of a function.
	testAllocsPerRun = selector(testingID, "AllocsPerRun")

	// testDecoded names a value decoded from a view.
	testDecoded = identifier("decoded")

	// testFresh names a value decoded without reusing state.
	testFresh = identifier("fresh")

	// testGot names the bytes produced by the path under test.
	testGot = identifier("got")

	// testGotErr names the error from the path under test.
	testGotErr = identifier("gotErr")

	// testWantErr names the error from the reference path.
	testWantErr = identifier("wantErr")

	// testRound names the loop counter of a repeated check.
	testRound = identifier("round")

	// testFuzzRun starts the fuzz target body.
	testFuzzRun = selector(fuzzID, testFuzzPrefix)

	// testReencoded names the bytes produced after decoding and encoding again.
	testReencoded = identifier("reencoded")

	// testCompatible names the compatibility verification limits.
	testCompatible = identifier("compatibilityLimits")

	// testStrict names the strict verification limits.
	testStrict = identifier("strictLimits")

	// testAllocationLimits names the limits with reusable scratch space for the allocation
	// check.
	testAllocationLimits = identifier("allocationLimits")

	// testHeaderErr names the error from opening the header.
	testHeaderErr = identifier("headerErr")

	// testLengthLimits caps strings and blobs at one byte and collections at one element.
	testLengthLimits = identifier("lengthLimits")

	// testLengthErr names the error from verifying under testLengthLimits.
	testLengthErr = identifier("lengthErr")

	// testCorruptCount names the seed with an invalid record count.
	testCorruptCount = identifier("corruptCount")

	// errSeedCycle reports a required reference with no finite initialiser.
	errSeedCycle = errors.New("required cycle has no finite test seed")
)

// seedBuilder tracks the active declarations and the work left for one test seed.
type seedBuilder struct {
	// source supplies the resolved schema and revision-specific Go names.
	source *emitter

	// active identifies declarations on the current path through the schema.
	active map[string]bool

	// remaining counts field and variant visits left in this seed.
	remaining int
}

// visit limits seed expansion before descending into another field or variant.
//
// Takes depth (uint32) which counts nested required values.
//
// Returns error which reports cancellation or a depth or work limit.
func (b *seedBuilder) visit(depth uint32) error {
	if err := b.source.interrupted(); err != nil {
		return err
	}
	if depth > wire.DefaultMaxDepth || b.remaining <= 0 {
		return fmt.Errorf("%w: required test seed exceeds depth or work limit", ErrOutputLimit)
	}
	b.remaining--
	return nil
}

// record builds a record literal without optional or retired fields.
//
// Takes record (*schema.RecordDeclaration) which describes the required record.
// Takes depth (uint32) which counts nested required values.
//
// Returns ast.Expr which constructs a fresh record value.
// Returns error which reports a cycle, invalid field or exhausted generation budget.
func (b *seedBuilder) record(record *schema.RecordDeclaration, depth uint32) (ast.Expr, error) {
	if err := b.visit(depth); err != nil {
		return nil, err
	}
	if record == nil || record.Synthetic || !token.IsIdentifier(record.Name) {
		return nil, fmt.Errorf("%w: invalid test seed record", errSyntax)
	}
	if b.active[record.Name] {
		return nil, fmt.Errorf("%w: %s", errSeedCycle, record.Name)
	}
	b.active[record.Name] = true
	defer delete(b.active, record.Name)
	literal := composite(identifier(b.source.typeReference(record.Name)))
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated || field.Type.Optional {
			if err := b.visit(depth); err != nil {
				return nil, err
			}
			continue
		}
		value, err := b.field(&field.Type, depth+1, false)
		if err != nil {
			return nil, fmt.Errorf("seed %s.%s: %w", record.Name, field.Name, err)
		}
		if value.value != nil {
			literal.Elts = append(literal.Elts, keyed(identifier(goName(field.Name)), value.value))
		}
	}
	return literal, nil
}

// field chooses the zero value only when the field can encode it.
//
// Takes expression (*schema.TypeExpression) which describes the field type.
// Takes depth (uint32) which counts nested required values.
// Takes inline (bool) which restricts the field to a fixed-width type.
//
// Returns seedValue which supplies the required initialiser.
// Returns error which reports an invalid type, a cycle or exhausted budget.
func (b *seedBuilder) field(expression *schema.TypeExpression, depth uint32, inline bool) (seedValue, error) {
	if err := b.visit(depth); err != nil {
		return seedValue{}, err
	}
	if expression == nil || expression.Optional {
		return seedValue{}, fmt.Errorf("%w: invalid required test seed field", errSyntax)
	}
	switch expression.Kind {
	case schema.TypeNamed:
		return b.named(expression.Name, depth, inline)
	case schema.TypeArray:
		return b.array(expression, depth)
	case schema.TypeScalar:
		if expression.Scalar.Size() != 0 {
			return seedValue{}, nil
		}
	case schema.TypeString, schema.TypeBytes, schema.TypeValue:
		if !inline {
			return seedValue{}, nil
		}
	case schema.TypeSlice:
		if !inline && expression.Element != nil {
			return seedValue{}, nil
		}
	case schema.TypeMap:
		if !inline && expression.Key != nil && expression.Value != nil {
			return seedValue{}, nil
		}
	}
	return seedValue{}, fmt.Errorf("%w: invalid test seed field of kind %s", errSyntax, expression.Kind)
}

// named resolves a required named field in the current revision.
//
// Takes name (string) which identifies the declared type.
// Takes depth (uint32) which counts nested required values.
// Takes inline (bool) which excludes records and unions from inline layouts.
//
// Returns seedValue which initialises the declared field.
// Returns error which reports an unknown or invalid type or an impossible seed.
func (b *seedBuilder) named(name string, depth uint32, inline bool) (seedValue, error) {
	if enumeration, ok := b.source.isEnum(name); ok {
		return b.enumeration(enumeration)
	}
	if declaration, ok := b.source.isStruct(name); ok {
		return b.structure(declaration, depth)
	}
	if !inline {
		if union, ok := b.source.isUnion(name); ok {
			expression, err := b.union(union, depth)
			return seedValue{value: expression, kind: nil, elements: 0}, err
		}
		if record, ok := b.source.isRecord(name); ok {
			expression, err := b.record(record, depth)
			if err != nil {
				return seedValue{}, err
			}
			return seedValue{value: unary(token.AND, expression), kind: nil, elements: 0}, nil
		}
	}
	return seedValue{}, fmt.Errorf("%w: unsupported test seed type %q", errSyntax, name)
}

// enumeration selects a declared member even when zero is outside the enum.
//
// Takes declaration (*schema.EnumDeclaration) which supplies the members in source order.
//
// Returns seedValue which names the first member in the current revision.
// Returns error which reports an empty enum or invalid member name.
func (b *seedBuilder) enumeration(declaration *schema.EnumDeclaration) (seedValue, error) {
	if len(declaration.Values) == 0 || !token.IsIdentifier(declaration.Values[0].Name) {
		return seedValue{}, fmt.Errorf("%w: enum %s has no valid seed member", errSyntax, declaration.Name)
	}
	name := b.source.scopedType(declaration.Name)
	return seedValue{elements: 0, kind: identifier(b.source.typeReference(declaration.Name)), value: identifier(enumConstantName(name, declaration.Values[0].Name))}, nil
}

// structure builds an inline struct literal only when a field needs initialisation.
//
// Takes declaration (*schema.StructDeclaration) which lists the inline fields.
// Takes depth (uint32) which counts nested required values.
//
// Returns seedValue which holds the initialiser or permits the zero value.
// Returns error which reports a cycle, invalid field or exhausted budget.
func (b *seedBuilder) structure(declaration *schema.StructDeclaration, depth uint32) (seedValue, error) {
	if b.active[declaration.Name] {
		return seedValue{}, fmt.Errorf("%w: %s", errSeedCycle, declaration.Name)
	}
	b.active[declaration.Name] = true
	defer delete(b.active, declaration.Name)
	kind := identifier(b.source.typeReference(declaration.Name))
	literal := composite(kind)
	for index := range declaration.Fields {
		field := &declaration.Fields[index]
		value, err := b.field(&field.Type, depth+1, true)
		if err != nil {
			return seedValue{}, fmt.Errorf("seed %s.%s: %w", declaration.Name, field.Name, err)
		}
		if value.value != nil {
			literal.Elts = append(literal.Elts, keyed(identifier(goName(field.Name)), value.value))
		}
	}
	if len(literal.Elts) == 0 {
		return seedValue{}, nil
	}
	return seedValue{elements: 0, kind: kind, value: literal}, nil
}

// array fills required elements with a loop so source size does not grow with length.
//
// Takes expression (*schema.TypeExpression) which supplies the length and element type.
// Takes depth (uint32) which counts nested required values.
//
// Returns seedValue which initialises the array or permits the zero value.
// Returns error which reports invalid dimensions or an invalid element.
func (b *seedBuilder) array(expression *schema.TypeExpression, depth uint32) (seedValue, error) {
	if expression.ArrayLength == 0 {
		return seedValue{}, fmt.Errorf("%w: empty fixed array in test seed", errSyntax)
	}
	element, err := b.field(expression.Element, depth+1, true)
	if err != nil {
		return seedValue{}, err
	}
	count := max(element.elements, 1)
	if count > wire.DefaultMaxRecordStride/expression.ArrayLength {
		return seedValue{}, fmt.Errorf("%w: test seed array exceeds the default record stride", ErrOutputLimit)
	}
	result := seedValue{kind: nil, value: nil, elements: count * expression.ArrayLength}
	if element.value == nil {
		return result, nil
	}
	result.kind = arrayOf(integer(expression.ArrayLength), element.kind)
	values, index := identifier("seedValues"), identifier("seedIndex")
	result.value = invoke(closure(signature(nil, parameters(parameter(result.kind))), blockOf(
		local(token.VAR, values.Name, result.kind),
		rangeLoop(index, nil, values, blockOf(set(indexed(values, index), token.ASSIGN, element.value))),
		giveBack(values),
	)))
	return result, nil
}

// union tries alternatives in declaration order until a variant has a finite payload.
//
// Takes declaration (*schema.UnionDeclaration) which supplies the candidate variants.
// Takes depth (uint32) which counts nested required values.
//
// Returns ast.Expr which constructs a concrete union variant.
// Returns error which reports an invalid variant or a union with no finite payload.
func (b *seedBuilder) union(declaration *schema.UnionDeclaration, depth uint32) (ast.Expr, error) {
	if len(declaration.Variants) == 0 {
		return nil, fmt.Errorf("%w: empty union %s", errSyntax, declaration.Name)
	}
	for index := range declaration.Variants {
		if err := b.visit(depth); err != nil {
			return nil, err
		}
		variant := &declaration.Variants[index]
		value, err := b.payload(variant, depth)
		if errors.Is(err, errSeedCycle) {
			continue
		}
		if err != nil {
			return nil, err
		}
		wrapper := identifier(unionVariantStruct(b.source.scopedType(declaration.Name), variant.Name))
		if value == nil {
			return composite(wrapper), nil
		}
		return composite(wrapper, keyed(identifier("Value"), value)), nil
	}
	return nil, fmt.Errorf("%w: union %s", errSeedCycle, declaration.Name)
}

// payload checks that the selected variant carries the declared payload type.
//
// Takes variant (*schema.UnionVariant) which describes the candidate payload.
// Takes depth (uint32) which counts nested required values.
//
// Returns ast.Expr which supplies the payload or is nil when no value is needed.
// Returns error which reports invalid metadata or an impossible payload.
func (b *seedBuilder) payload(variant *schema.UnionVariant, depth uint32) (ast.Expr, error) {
	payload := variant.Payload
	if !token.IsIdentifier(variant.Name) || (payload != nil && payload.Optional) || (payload == nil) != (variant.PayloadKind == schema.UnionPayloadUnit) {
		return nil, fmt.Errorf("%w: invalid union variant %q", errSyntax, variant.Name)
	}
	switch variant.PayloadKind {
	case schema.UnionPayloadUnit:
		return nil, nil
	case schema.UnionPayloadScalar, schema.UnionPayloadString, schema.UnionPayloadBytes, schema.UnionPayloadValue:
		if validSeedPayload(variant) {
			return nil, nil
		}
	case schema.UnionPayloadEnum:
		if declaration, ok := b.source.isEnum(payload.Name); ok && payload.Kind == schema.TypeNamed {
			value, err := b.enumeration(declaration)
			return value.value, err
		}
	case schema.UnionPayloadRecord:
		if record, ok := b.source.isRecord(payload.Name); ok && payload.Kind == schema.TypeNamed {
			value, err := b.record(record, depth)
			if err != nil {
				return nil, err
			}
			return unary(token.AND, value), nil
		}
	}
	return nil, fmt.Errorf("%w: invalid payload for variant %s", errSyntax, variant.Name)
}

// seedValue carries a typed initialiser for a required field.
type seedValue struct {
	// kind holds the Go element type when a fixed array needs an initialiser.
	kind ast.Expr

	// value supplies the initialiser or is nil when the zero value is valid.
	value ast.Expr

	// elements counts nested array elements before a new dimension is added.
	elements uint32
}

// emitTestFile generates the schema checks and fuzz targets.
//
// Returns []byte which contains the formatted test source.
// Returns error which reports an invalid seed or a generation failure.
func (e *emitter) emitTestFile() ([]byte, error) {
	if e == nil || e.syntax == nil || e.schema == nil || e.root == nil {
		return nil, errMissingRoot
	}
	buffer := newSyntax(e.output, false)
	if e.anyRootHasMapField() {
		writeTestReinsertHelper(buffer)
	}
	var err error
	e.forEachRoot(func() {
		if err == nil {
			err = e.writeRootTests(buffer)
		}
	})
	if err != nil {
		return nil, err
	}
	return buffer.render(e.packageName, false, false)
}

// writeRootTests writes the seed helper, schema checks and fuzz targets of the root being
// emitted.
//
// Takes buffer (*syntax) which receives the generated tests.
//
// Returns error which reports an invalid seed or a generation failure.
func (e *emitter) writeRootTests(buffer *syntax) error {
	root := e.rootName
	seed := e.testSeedName()
	if err := e.writeTestSeedHelper(buffer, seed); err != nil {
		return err
	}
	e.writeTestFingerprintGolden(buffer, root)
	e.writeTestSchemaIdentity(buffer, root)
	if e.scope.surface.views() && e.scope.surface.partialViews() {
		e.writeTestDirectoryMatchesSections(buffer, root)
	}
	writeFuzzVerifyNoPanicAndZeroAlloc(buffer, root, seed)
	writeFuzzBijectivity(buffer, root, seed)
	writeFuzzLinearWorkBound(buffer, root, seed)
	e.writeFuzzInvalidUTF8Replace(buffer, root)
	e.writeFuzzDecodeIntoReuse(buffer, root)
	e.writeTestDecodeIntoSteadyState(buffer, root)
	e.writeFuzzBuilderReuse(buffer, root)
	e.writeTestBuilderSteadyState(buffer, root)
	e.writeFuzzCanonicalEncode(buffer, root)
	e.writeTestSharedView(buffer, root)
	return nil
}

// testSeedName names the seed helper of the root being emitted.
//
// Returns string which is the plain helper name for a single root and carries the root
// name otherwise.
func (e *emitter) testSeedName() string {
	if e.multiRoot() {
		return testSeedFunction + e.rootName
	}
	return testSeedFunction
}

// writeTestSeedHelper emits a function that encodes a valid seed for one revision.
//
// Takes buffer (*syntax) which receives the generated function.
// Takes name (string) which identifies the test helper.
//
// Returns error which reports an invalid seed or a generation failure.
func (e *emitter) writeTestSeedHelper(buffer *syntax, name string) error {
	if e == nil || e.syntax == nil || e.schema == nil || e.root == nil {
		return errMissingRoot
	}
	builder := seedBuilder{source: e, active: make(map[string]bool), remaining: maxSeedWork}
	seed, err := builder.record(e.root, 0)
	if err != nil {
		return err
	}
	buffer.beginFunction(name, nil, signature(parameters(parameter(selector(testingID, "TB"), "tb")), parameters(parameter(byteSliceType()))))
	buffer.add(evaluate(invoke(selector(identifier("tb"), "Helper"))))
	buffer.add(set(seedID, token.DEFINE, seed))
	buffer.add(multiSet(expressions(outputID, errID), token.DEFINE, invoke(identifier(lineageAPIEncode+e.rootName), nilID, unary(token.AND, seedID))))
	buffer.begin(when(errNotNil()))
	buffer.add(evaluate(invoke(selector(identifier("tb"), "Fatalf"), quoted(lineageAPIEncode+e.rootName+" seed failed: %v"), errID)))
	buffer.end()
	buffer.add(giveBack(outputID))
	buffer.end()
	return buffer.err
}

// writeTestFingerprintGolden checks the schema fingerprint and compatibility ID.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes root (string) which names the root record in generated Go.
func (e *emitter) writeTestFingerprintGolden(buffer *syntax, root string) {
	buffer.beginFunction(testUnitPrefix+testRootName(root)+"SchemaFingerprintGolden", nil, signature(parameters(testFunctionArgument), nil))
	buffer.add(set(identifier("wantFingerprint"), token.DEFINE, formatFingerprintLiteral(e.schema.Fingerprint)))
	buffer.begin(when(binaryExpression(identifier(expectedFingerprintVariable(root)), token.NEQ, identifier("wantFingerprint"))))
	buffer.add(evaluate(invoke(
		testFatalf,
		quoted("schema fingerprint drifted: got %x, want %x"),
		identifier(expectedFingerprintVariable(root)),
		identifier("wantFingerprint"),
	)))
	buffer.end()
	buffer.add(local(token.CONST, "wantCompatibility", uint64ID, hexInteger(e.schema.CompatibilityID)))
	buffer.begin(when(binaryExpression(identifier(expectedCompatibilityConstant(root)), token.NEQ, identifier("wantCompatibility"))))
	buffer.add(evaluate(invoke(
		testFatalf,
		quoted("schema compatibility ID drifted: got 0x%016x, want 0x%016x"),
		identifier(expectedCompatibilityConstant(root)),
		identifier("wantCompatibility"),
	)))
	buffer.end()
	buffer.end()
}

// writeTestSchemaIdentity generates checks for fingerprint mismatches and salted
// identities.
//
// Compatible verification accepts a changed fingerprint. RequireFingerprint must reject
// the same frame with ErrSchemaMismatch.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes root (string) which names the root record in generated Go.
func (e *emitter) writeTestSchemaIdentity(buffer *syntax, root string) {
	identityType := e.identityTypeName()
	mismatched := identifier("mismatched")
	exactLimits := identifier("exactLimits")
	salt := identifier("salt")
	salted := identifier("salted")
	verifyWithIdentity := identifier(lineageAPIVerify + root + testIdentitySuffix)
	unsaltedIdentity := invoke(identifier(testConstructorPrefix+identityType), nilID)

	buffer.beginFunction(testUnitPrefix+testRootName(root)+"SchemaIdentity", nil, signature(parameters(testFunctionArgument), nil))
	buffer.add(set(validID, token.DEFINE, invoke(identifier(e.testSeedName()), testID)))
	buffer.add(set(mismatched, token.DEFINE, spreadCall(appendID, invoke(byteSliceType(), nilID), validID)))
	buffer.add(set(indexed(mismatched, integer(verifyHeaderFingerprintOffset)), token.XOR_ASSIGN, integer(1)))
	buffer.add(set(exactLimits, token.DEFINE, invoke(testLimits, invoke(selector(wireID, "WithRequireFingerprint")))))
	writeTestExpectSuccess(buffer, invoke(identifier(lineageAPIVerify+root), mismatched, nilID), "compatible Verify"+root+" rejected a fingerprint mismatch")
	writeTestExpectError(buffer, invoke(identifier(lineageAPIVerify+root), mismatched, unary(token.AND, exactLimits)), wireErrSchemaMismatch, "RequireFingerprint accepted a fingerprint mismatch")
	writeTestExpectError(
		buffer, invoke(verifyWithIdentity, mismatched, unary(token.AND, exactLimits), unsaltedIdentity),
		wireErrSchemaMismatch, verifyWithIdentity.Name+" accepted a fingerprint mismatch",
	)
	writeTestExpectSuccess(buffer, invoke(verifyWithIdentity, validID, unary(token.AND, exactLimits), unsaltedIdentity), verifyWithIdentity.Name+" rejected the seed")

	buffer.add(multiSet(expressions(viewID, errID), token.DEFINE, invoke(identifier(lineageAPIOpen+root+testIdentitySuffix), validID, unary(token.AND, exactLimits), unsaltedIdentity)))
	buffer.begin(when(errNotNil()))
	buffer.add(evaluate(invoke(testFatalf, quoted(lineageAPIOpen+root+testIdentitySuffix+" failed: %v"), errID)))
	buffer.end()
	buffer.add(set(testDecoded, token.DEFINE, invoke(selector(viewID, symbolDecode))))
	buffer.add(set(salt, token.DEFINE, invoke(byteSliceType(), quoted("periwinkle-identity"))))
	buffer.add(multiSet(
		expressions(salted, errID), token.DEFINE,
		invoke(identifier(lineageAPIEncode+root), nilID, unary(token.AND, testDecoded), invoke(selector(wireID, "WithFingerprintSalt"), salt)),
	))
	buffer.begin(when(errNotNil()))
	buffer.add(evaluate(invoke(testFatalf, quoted("salted Encode"+root+" failed: %v"), errID)))
	buffer.end()
	buffer.add(set(identityID, token.DEFINE, invoke(identifier(testConstructorPrefix+identityType), salt)))
	writeTestExpectSuccess(buffer, invoke(verifyWithIdentity, salted, unary(token.AND, exactLimits), identityID), verifyWithIdentity.Name+" rejected a salted frame")
	writeTestExpectError(buffer, invoke(verifyWithIdentity, salted, unary(token.AND, exactLimits), unsaltedIdentity), wireErrSchemaMismatch, "unsalted identity accepted a salted frame")
	writeIdentityEncodeAndAllocationCheck(buffer, root, salted, unary(token.AND, exactLimits))
	if e.scope.surface.views() && e.scope.surface.partialViews() {
		writePartialIdentityChecks(buffer, root, mismatched, salted, unary(token.AND, exactLimits), unsaltedIdentity)
	}
	buffer.end()
}

// writeFuzzInvalidUTF8Replace generates a fuzz test for a root with a direct string
// field.
//
// Replacement must match strings.ToValidUTF8 and pass strict verification. Invalid map
// keys must still fail with ErrInvalidUTF8.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes root (string) which names the root record in generated Go.
func (e *emitter) writeFuzzInvalidUTF8Replace(buffer *syntax, root string) {
	valueField := e.rootReplaceableStringField()
	if valueField == nil {
		return
	}
	valueName := goName(valueField.Name)
	value := identifier("value")
	seedView := identifier("seedView")
	decoded := testDecoded
	encoded := identifier("encoded")
	strictLimits := testStrict
	replace := invoke(selector(wireID, "WithInvalidUTF8"), selector(wireID, "UTF8Replace"))
	buffer.beginFunction(testFuzzPrefix+testRootName(root)+"InvalidUTF8Replace", nil, signature(parameters(testFuzzParameter()), nil))
	for _, example := range []string{"", "plain", "a\xffb", "\xc0\x80", "\xed\xa0\x80tail", "ok\xf0\x9f"} {
		buffer.add(evaluate(invoke(fuzzAdd, quoted(example))))
	}
	buffer.add(set(strictLimits, token.DEFINE, invoke(testLimits, testStrictCanonicalOption())))
	buffer.add(multiSet(expressions(seedView, errID), token.DEFINE, invoke(identifier(lineageAPIOpen+root), invoke(identifier(e.testSeedName()), fuzzID), unary(token.AND, strictLimits))))
	buffer.begin(when(errNotNil()))
	buffer.add(evaluate(invoke(selector(fuzzID, "Fatalf"), quoted(lineageAPIOpen+root+testRejectedSeedMessage), errID)))
	buffer.end()
	e.writeInvalidUTF8KeyCheck(buffer, root, seedView, replace)
	buffer.begin(evaluate(invoke(
		testFuzzRun,
		closure(signature(parameters(testFunctionArgument, parameter(stringID, value.Name)), nil), blockOf()),
	)))
	buffer.add(set(decoded, token.DEFINE, invoke(selector(seedView, symbolDecode))))
	buffer.add(set(selector(decoded, valueName), token.ASSIGN, value))
	buffer.add(multiSet(expressions(encoded, errID), token.DEFINE, invoke(identifier(lineageAPIEncode+root), nilID, unary(token.AND, decoded), replace)))
	buffer.begin(when(errNotNil()))
	buffer.add(evaluate(invoke(testFatalf, quoted("UTF8Replace encode failed: %v"), errID)))
	buffer.end()
	buffer.add(multiSet(expressions(viewID, errID), token.DEFINE, invoke(identifier(lineageAPIOpen+root), encoded, unary(token.AND, strictLimits))))
	buffer.begin(when(errNotNil()))
	buffer.add(evaluate(invoke(testFatalf, quoted("strict verification rejected a UTF8Replace frame: %v"), errID)))
	buffer.end()
	want := invoke(selector(identifier("strings"), "ToValidUTF8"), value, invoke(stringID, selector(identifier("utf8"), "RuneError")))
	buffer.begin(ifStatement(
		set(testGot, token.DEFINE, selector(invoke(selector(viewID, symbolDecode)), valueName)),
		binaryExpression(testGot, token.NEQ, want), blockOf(), nil,
	))
	buffer.add(evaluate(invoke(testFatalf, quoted("decoded %q, want %q"), testGot, want)))
	buffer.end()
	buffer.end()
	buffer.end()
}

// writeInvalidUTF8KeyCheck requires invalid map keys to fail under UTF8Replace.
//
// Takes buffer (*syntax) which receives the generated statements.
// Takes root (string) which names the root record in generated Go.
// Takes seedView (ast.Expr) which names the opened seed view.
// Takes replace (ast.Expr) which selects the UTF8Replace encode option.
func (e *emitter) writeInvalidUTF8KeyCheck(buffer *syntax, root string, seedView, replace ast.Expr) {
	mapField := e.rootZeroValueMapField()
	if mapField == nil {
		return
	}
	mapType, _, _, _ := e.dtoTypeForExpression(&mapField.Type, false)
	valueType, _, _, _ := e.dtoMapValueType(mapField.Type.Value)
	keyedRoot := identifier("keyedRoot")
	zeroValue := identifier("zeroValue")
	buffer.add(set(keyedRoot, token.DEFINE, invoke(selector(seedView, symbolDecode))))
	buffer.add(local(token.VAR, zeroValue.Name, e.expression(valueType)))
	buffer.add(set(selector(keyedRoot, goName(mapField.Name)), token.ASSIGN, composite(e.expression(mapType), keyed(quoted("\xff"), zeroValue))))
	buffer.begin(ifStatement(
		multiSet(expressions(blankID, errID), token.ASSIGN, invoke(identifier(lineageAPIEncode+root), nilID, unary(token.AND, keyedRoot), replace)),
		unary(token.NOT, invoke(testErrorsIs, errID, selector(wireID, "ErrInvalidUTF8"))), blockOf(), nil,
	))
	buffer.add(evaluate(invoke(selector(fuzzID, "Fatalf"), quoted("UTF8Replace accepted an invalid map key: %v"), errID)))
	buffer.end()
}

// rootReplaceableStringField finds the first direct, required string field of the root.
//
// Returns *schema.FieldDeclaration which identifies the field or is nil when the root has
// none.
func (e *emitter) rootReplaceableStringField() *schema.FieldDeclaration {
	if !e.hasString {
		return nil
	}
	for index := range e.root.Fields {
		field := &e.root.Fields[index]
		if field.Deprecated || field.Type.Kind != schema.TypeString || field.Type.Optional || isSortKeyField(e.root, field) {
			continue
		}
		return field
	}
	return nil
}

// rootZeroValueMapField finds a root map whose zero value encodes without error.
//
// Returns *schema.FieldDeclaration which identifies the map field or is nil.
func (e *emitter) rootZeroValueMapField() *schema.FieldDeclaration {
	for index := range e.root.Fields {
		field := &e.root.Fields[index]
		if field.Deprecated || field.Type.Kind != schema.TypeMap || field.Type.Value == nil || field.Type.Value.Optional {
			continue
		}
		switch field.Type.Value.Kind {
		case schema.TypeScalar, schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeValue:
			return field
		case schema.TypeArray, schema.TypeMap, schema.TypeNamed:
		}
	}
	return nil
}

// writeFuzzDecodeIntoReuse checks that reusing the decoder and destination preserves
// results and errors, including across string mode changes when available.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes root (string) which names the root record in generated Go.
func (e *emitter) writeFuzzDecodeIntoReuse(buffer *syntax, root string) {
	rootType := e.typeReference(e.root.Name)
	decoder := identifier("decoder")
	destination := identifier("destination")
	buffer.beginFunction(testFuzzPrefix+testRootName(root)+"DecodeIntoReuse", nil, signature(parameters(testFuzzParameter()), nil))
	buffer.add(set(validID, token.DEFINE, invoke(identifier(e.testSeedName()), fuzzID)))
	buffer.add(evaluate(invoke(fuzzAdd, validID, validID)))
	buffer.add(evaluate(invoke(fuzzAdd, validID, composite(byteSliceType()))))
	buffer.add(set(testCompatible, token.DEFINE, invoke(testLimits)))
	hasStrings := e.rootHasStrings()
	if hasStrings {
		buffer.add(set(identifier("modes"), token.DEFINE, e.expression("[]wire.StringMode{wire.CopyStrings, wire.PinStrings, wire.CopyStrings}")))
	}
	buffer.begin(evaluate(invoke(
		testFuzzRun,
		closure(signature(parameters(testFunctionArgument, parameter(byteSliceType(), "first", "second")), nil), blockOf()),
	)))
	buffer.add(local(token.VAR, decoder.Name, identifier(root+"Decoder")))
	buffer.add(local(token.VAR, destination.Name, identifier(rootType)))
	buffer.begin(rangeLoop(testRound, dataID, e.expression("[][]byte{first, second, first}"), blockOf()))
	buffer.add(multiSet(expressions(viewID, errID), token.DEFINE, invoke(identifier(lineageAPIOpen+root), dataID, unary(token.AND, testCompatible))))
	buffer.begin(when(errNotNil()))
	buffer.add(branchTo(token.CONTINUE))
	buffer.end()
	if hasStrings {
		buffer.add(evaluate(invoke(selector(decoder, "SetStrings"), e.expression("modes[round]"))))
	}
	buffer.add(evaluate(invoke(selector(viewID, symbolDecodeInto), unary(token.AND, destination), unary(token.AND, decoder))))
	buffer.add(set(testFresh, token.DEFINE, invoke(selector(viewID, symbolDecode))))
	buffer.add(multiSet(expressions(identifier("want"), testWantErr), token.DEFINE, invoke(identifier(lineageAPIEncode+root), nilID, unary(token.AND, testFresh))))
	buffer.add(multiSet(expressions(testGot, testGotErr), token.DEFINE, invoke(identifier(lineageAPIEncode+root), nilID, unary(token.AND, destination))))
	buffer.begin(when(e.expression("(wantErr == nil) != (gotErr == nil) || !bytes.Equal(want, got)")))
	buffer.add(evaluate(invoke(testFatalf, quoted("reused DecodeInto differs from Decode in round %d: %v, %v"), testRound, testGotErr, testWantErr)))
	buffer.end()
	buffer.end()
	buffer.end()
	buffer.end()
}

// writeTestDecodeIntoSteadyState checks allocation costs for a warm DecodeInto with
// strings pinned when available.
//
// The budget is zero for arena-backed values. Other schemas may allocate up to the cost
// of a fresh Decode.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes root (string) which names the root record in generated Go.
func (e *emitter) writeTestDecodeIntoSteadyState(buffer *syntax, root string) {
	rootType := e.typeReference(e.root.Name)
	decoder := identifier("decoder")
	destination := identifier("destination")
	budget := identifier("budget")
	buffer.beginFunction(testUnitPrefix+testRootName(root)+"DecodeIntoSteadyState", nil, signature(parameters(testFunctionArgument), nil))
	buffer.add(set(validID, token.DEFINE, invoke(identifier(e.testSeedName()), testID)))
	buffer.add(set(testStrict, token.DEFINE, invoke(testLimits, testStrictCanonicalOption())))
	buffer.add(multiSet(expressions(viewID, errID), token.DEFINE, invoke(identifier(lineageAPIOpen+root), validID, unary(token.AND, testStrict))))
	buffer.begin(when(errNotNil()))
	buffer.add(evaluate(invoke(testFatalf, quoted(lineageAPIOpen+root+testRejectedSeedMessage), errID)))
	buffer.end()
	buffer.add(local(token.VAR, decoder.Name, identifier(root+"Decoder")))
	if e.rootHasStrings() {
		buffer.add(evaluate(invoke(selector(decoder, "SetStrings"), selector(wireID, "PinStrings"))))
	}
	buffer.add(local(token.VAR, destination.Name, identifier(rootType)))
	buffer.add(evaluate(invoke(selector(viewID, symbolDecodeInto), unary(token.AND, destination), unary(token.AND, decoder))))
	buffer.add(multiSet(expressions(testReencoded, errID), token.DEFINE, invoke(identifier(lineageAPIEncode+root), nilID, unary(token.AND, destination))))
	buffer.begin(when(e.expression("err != nil || !bytes.Equal(reencoded, valid)")))
	buffer.add(evaluate(invoke(testFatalf, quoted("pinned DecodeInto did not round-trip the seed: %v"), errID)))
	buffer.end()
	buffer.add(set(budget, token.DEFINE, literalOf(token.FLOAT, "0.0")))
	if !e.decodeIntoAllocationFree() {
		buffer.begin(set(budget, token.ADD_ASSIGN, invoke(testAllocsPerRun, integer(fuzzAllocationSamples), closure(signature(nil, nil), blockOf()))))
		buffer.add(set(blankID, token.ASSIGN, invoke(selector(viewID, symbolDecode))))
		buffer.end()
	}
	buffer.begin(set(testAllocs, token.DEFINE, invoke(testAllocsPerRun, integer(fuzzAllocationSamples), closure(signature(nil, nil), blockOf()))))
	buffer.add(evaluate(invoke(selector(viewID, symbolDecodeInto), unary(token.AND, destination), unary(token.AND, decoder))))
	buffer.end()
	buffer.begin(when(binaryExpression(testAllocs, token.GTR, budget)))
	buffer.add(evaluate(invoke(testFatalf, quoted("warm pinned DecodeInto allocated %v times, budget %v"), testAllocs, budget)))
	buffer.end()
	buffer.add(evaluate(invoke(selector(decoder, "Reset"))))
	buffer.add(evaluate(invoke(selector(viewID, symbolDecodeInto), unary(token.AND, destination), unary(token.AND, decoder))))
	buffer.begin(ifStatement(
		multiSet(expressions(identifier("again"), errID), token.DEFINE, invoke(identifier(lineageAPIEncode+root), nilID, unary(token.AND, destination))),
		e.expression("err != nil || !bytes.Equal(again, valid)"), blockOf(), nil,
	))
	buffer.add(evaluate(invoke(testFatalf, quoted("DecodeInto after Reset did not round-trip the seed: %v"), errID)))
	buffer.end()
	buffer.end()
}

// writeFuzzBuilderReuse checks that reusing a builder across inputs produces the same
// bytes as a fresh encoder.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes root (string) which names the root record in generated Go.
func (e *emitter) writeFuzzBuilderReuse(buffer *syntax, root string) {
	builder := identifier("builder")
	buffer.beginFunction(testFuzzPrefix+testRootName(root)+"BuilderReuse", nil, signature(parameters(testFuzzParameter()), nil))
	buffer.add(set(validID, token.DEFINE, invoke(identifier(e.testSeedName()), fuzzID)))
	buffer.add(evaluate(invoke(fuzzAdd, validID, validID)))
	buffer.add(evaluate(invoke(fuzzAdd, validID, composite(byteSliceType()))))
	buffer.add(set(testCompatible, token.DEFINE, invoke(testLimits)))
	buffer.begin(evaluate(invoke(
		testFuzzRun,
		closure(signature(parameters(testFunctionArgument, parameter(byteSliceType(), "first", "second")), nil), blockOf()),
	)))
	buffer.add(local(token.VAR, builder.Name, identifier(root+"Builder")))
	buffer.begin(rangeLoop(testRound, dataID, e.expression("[][]byte{first, second, first}"), blockOf()))
	buffer.add(multiSet(expressions(viewID, errID), token.DEFINE, invoke(identifier(lineageAPIOpen+root), dataID, unary(token.AND, testCompatible))))
	buffer.begin(when(errNotNil()))
	buffer.add(branchTo(token.CONTINUE))
	buffer.end()
	buffer.add(set(testFresh, token.DEFINE, invoke(selector(viewID, symbolDecode))))
	buffer.add(multiSet(expressions(identifier("want"), testWantErr), token.DEFINE, invoke(identifier(lineageAPIEncode+root), nilID, unary(token.AND, testFresh))))
	buffer.add(set(rootID, token.DEFINE, invoke(selector(builder, testConstructorPrefix+goName(e.root.Name)))))
	buffer.add(set(unary(token.MUL, rootID), token.ASSIGN, testFresh))
	buffer.add(multiSet(expressions(testGot, testGotErr), token.DEFINE, invoke(selector(builder, lineageAPIEncode), nilID, rootID)))
	buffer.begin(when(e.expression("(wantErr == nil) != (gotErr == nil) || !bytes.Equal(want, got)")))
	buffer.add(evaluate(invoke(testFatalf, quoted("reused builder differs from Encode in round %d: %v, %v"), testRound, testGotErr, testWantErr)))
	buffer.end()
	buffer.end()
	buffer.end()
	buffer.end()
}

// writeTestBuilderSteadyState checks that encoding the seed with a warm builder allocates
// nothing.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes root (string) which names the root record in generated Go.
func (e *emitter) writeTestBuilderSteadyState(buffer *syntax, root string) {
	builder := identifier("builder")
	output := identifier("encoded")
	buffer.beginFunction(testUnitPrefix+testRootName(root)+"BuilderSteadyState", nil, signature(parameters(testFunctionArgument), nil))
	buffer.add(set(validID, token.DEFINE, invoke(identifier(e.testSeedName()), testID)))
	buffer.add(set(testStrict, token.DEFINE, invoke(testLimits, testStrictCanonicalOption())))
	buffer.add(multiSet(expressions(viewID, errID), token.DEFINE, invoke(identifier(lineageAPIOpen+root), validID, unary(token.AND, testStrict))))
	buffer.begin(when(errNotNil()))
	buffer.add(evaluate(invoke(testFatalf, quoted(lineageAPIOpen+root+testRejectedSeedMessage), errID)))
	buffer.end()
	buffer.add(set(testFresh, token.DEFINE, invoke(selector(viewID, symbolDecode))))
	buffer.add(local(token.VAR, builder.Name, identifier(root+"Builder")))
	buffer.add(set(output, token.DEFINE, invoke(makeID, byteSliceType(), integer(0), lengthOf(validID))))
	buffer.begin(set(identifier("encode"), token.DEFINE, closure(signature(nil, nil), blockOf())))
	buffer.add(set(rootID, token.DEFINE, invoke(selector(builder, testConstructorPrefix+goName(e.root.Name)))))
	buffer.add(set(unary(token.MUL, rootID), token.ASSIGN, testFresh))
	buffer.add(multiSet(expressions(output, errID), token.ASSIGN, invoke(selector(builder, lineageAPIEncode), sliceOf(output, nil, integer(0)), rootID)))
	buffer.begin(when(e.expression("err != nil || !bytes.Equal(encoded, valid)")))
	buffer.add(evaluate(invoke(testFatalf, quoted("builder did not reproduce the seed: %v"), errID)))
	buffer.end()
	buffer.end()
	buffer.add(evaluate(invoke(identifier("encode"))))
	buffer.add(set(testAllocs, token.DEFINE, invoke(testAllocsPerRun, integer(fuzzAllocationSamples), identifier("encode"))))
	buffer.begin(when(binaryExpression(testAllocs, token.GTR, integer(0))))
	buffer.add(evaluate(invoke(testFatalf, quoted("warm builder encode allocated %v times"), testAllocs)))
	buffer.end()
	buffer.end()
}

// anyRootHasMapField reports whether a root of the schema declares a map field.
//
// Returns bool which is true when the canonical encoding target needs the reinsert
// helper.
func (e *emitter) anyRootHasMapField() bool {
	for _, root := range e.roots {
		if len(rootMapFields(root)) > 0 {
			return true
		}
	}
	return false
}

// writeFuzzCanonicalEncode checks that map insertion order, encoder reuse and builder
// storage leave the encoded bytes unchanged.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes root (string) which names the root record in generated Go.
func (e *emitter) writeFuzzCanonicalEncode(buffer *syntax, root string) {
	rootType := e.typeReference(e.root.Name)
	encoder := identifier("encoder")
	builder := identifier("builder")
	fresh := testFresh
	permuted := identifier("permuted")
	buffer.beginFunction(testFuzzPrefix+testRootName(root)+"CanonicalEncode", nil, signature(parameters(testFuzzParameter()), nil))
	buffer.add(evaluate(invoke(fuzzAdd, invoke(identifier(e.testSeedName()), fuzzID))))
	buffer.add(set(testCompatible, token.DEFINE, invoke(testLimits)))
	buffer.begin(evaluate(invoke(
		testFuzzRun,
		closure(signature(parameters(testFunctionArgument, parameter(byteSliceType(), dataID.Name)), nil), blockOf()),
	)))
	buffer.add(multiSet(expressions(viewID, errID), token.DEFINE, invoke(identifier(lineageAPIOpen+root), dataID, unary(token.AND, testCompatible))))
	buffer.begin(when(errNotNil()))
	buffer.add(giveBack())
	buffer.end()
	buffer.add(set(fresh, token.DEFINE, invoke(selector(viewID, symbolDecode))))
	buffer.add(multiSet(expressions(identifier("want"), errID), token.DEFINE, invoke(identifier(lineageAPIEncode+root), nilID, unary(token.AND, fresh))))
	buffer.begin(when(errNotNil()))
	buffer.add(giveBack())
	buffer.end()
	buffer.add(set(permuted, token.DEFINE, fresh))
	for _, field := range rootMapFields(e.root) {
		name := goName(field.Name)
		buffer.add(set(selector(permuted, name), token.ASSIGN, invoke(identifier("pwkTestReinsert"), selector(fresh, name))))
	}
	buffer.add(local(token.VAR, encoder.Name, identifier(root+lineageEncoderSymbol)))
	buffer.add(local(token.VAR, builder.Name, identifier(root+"Builder")))
	buffer.begin(rangeLoop(testRound, nil, integer(testCanonicalEncodeRounds), blockOf()))
	buffer.add(multiSet(expressions(identifier("again"), identifier("againErr")), token.DEFINE, invoke(identifier(lineageAPIEncode+root), nilID, unary(token.AND, permuted))))
	buffer.add(multiSet(expressions(blankID, blankID), token.ASSIGN, invoke(selector(encoder, lineageAPIEncode), nilID, invoke(newID, identifier(rootType)))))
	buffer.add(multiSet(expressions(identifier("reused"), identifier("reusedErr")), token.DEFINE, invoke(selector(encoder, lineageAPIEncode), nilID, unary(token.AND, fresh))))
	buffer.add(set(rootID, token.DEFINE, invoke(selector(builder, testConstructorPrefix+goName(e.root.Name)))))
	buffer.add(set(unary(token.MUL, rootID), token.ASSIGN, permuted))
	buffer.add(multiSet(expressions(identifier("built"), identifier("builtErr")), token.DEFINE, invoke(selector(builder, lineageAPIEncode), nilID, rootID)))
	buffer.begin(when(e.expression("againErr != nil || reusedErr != nil || builtErr != nil || !bytes.Equal(want, again) || !bytes.Equal(want, reused) || !bytes.Equal(want, built)")))
	buffer.add(evaluate(invoke(testFatalf, quoted("encoding is not canonical in round %d: %v, %v, %v"), testRound, identifier("againErr"), identifier("reusedErr"), identifier("builtErr"))))
	buffer.end()
	buffer.end()
	buffer.end()
	buffer.end()
}

// writeTestSharedView checks concurrent reads of one view over an unchanged frame.
//
// Each goroutine must decode the view and reproduce the original frame byte for byte.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes root (string) which names the root record in generated Go.
func (e *emitter) writeTestSharedView(buffer *syntax, root string) {
	group := identifier("group")
	buffer.beginFunction(testUnitPrefix+testRootName(root)+"SharedView", nil, signature(parameters(testFunctionArgument), nil))
	buffer.add(set(validID, token.DEFINE, invoke(identifier(e.testSeedName()), testID)))
	buffer.add(multiSet(expressions(viewID, errID), token.DEFINE, invoke(identifier(lineageAPIOpen+root), validID, nilID)))
	buffer.begin(when(errNotNil()))
	buffer.add(evaluate(invoke(testFatalf, quoted(lineageAPIOpen+root+testRejectedSeedMessage), errID)))
	buffer.end()
	buffer.add(local(token.VAR, group.Name, selector(identifier("sync"), "WaitGroup")))
	buffer.begin(rangeLoop(nil, nil, integer(sharedViewReaders), blockOf()))
	buffer.begin(evaluate(invoke(selector(group, "Go"), closure(signature(nil, nil), blockOf()))))
	buffer.add(set(testDecoded, token.DEFINE, invoke(selector(viewID, symbolDecode))))
	buffer.add(multiSet(expressions(identifier("encoded"), identifier("encodeErr")), token.DEFINE, invoke(identifier(lineageAPIEncode+root), nilID, unary(token.AND, testDecoded))))
	buffer.begin(when(e.expression("encodeErr != nil || !bytes.Equal(encoded, valid)")))
	buffer.add(evaluate(invoke(selector(testID, "Errorf"), quoted("concurrent Decode of a shared view did not round-trip the seed: %v"), identifier("encodeErr"))))
	buffer.end()
	buffer.end()
	buffer.end()
	buffer.add(evaluate(invoke(selector(group, "Wait"))))
	buffer.end()
}

// decodeIntoAllocationFree reports whether a warm pinned DecodeInto allocates nothing.
//
// Union payloads other than records and unit variants are boxed into an interface. A
// record other than the direct root builds a fresh Go map per map field. The direct root
// allocates its optional inline values, which have no record index, and the optional
// values of its maps.
//
// Returns bool which reports whether the schema avoids every such allocation.
func (e *emitter) decodeIntoAllocationFree() bool {
	for index := range e.schema.Unions {
		if testUnionBoxesPayload(&e.schema.Unions[index]) {
			return false
		}
	}
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		if record.Synthetic {
			continue
		}
		for fieldIndex := range record.Fields {
			field := &record.Fields[fieldIndex]
			if !field.Deprecated && e.decodeIntoFieldAllocates(record, field) {
				return false
			}
		}
	}
	return true
}

// decodeIntoFieldAllocates reports whether a warm pinned DecodeInto allocates for one
// live field.
//
// Takes record (*schema.RecordDeclaration) which declares the field.
// Takes field (*schema.FieldDeclaration) which describes the field to decode.
//
// Returns bool which is true when decoding the field allocates.
func (e *emitter) decodeIntoFieldAllocates(record *schema.RecordDeclaration, field *schema.FieldDeclaration) bool {
	if !isDirectRoot(record) {
		return field.Type.Kind == schema.TypeMap
	}
	if _, ok := e.optionalArenaElementType(field); ok {
		return true
	}
	value := field.Type.Value
	if field.Type.Kind != schema.TypeMap || value == nil || !mapValueNeedsView(value) || value.Kind == schema.TypeSlice {
		return false
	}
	_, isRecord := e.isRecord(value.Name)
	return !isRecord
}

// writeIdentityEncodeAndAllocationCheck tests salted encoding and allocation-free
// verification with a precomputed identity.
//
// Takes buffer (*syntax) which receives the generated statements.
// Takes root (string) which names the root record in generated Go.
// Takes salted (ast.Expr) which names the frame encoded with the salt.
// Takes exactLimits (ast.Expr) which names the limits that require the fingerprint.
func writeIdentityEncodeAndAllocationCheck(buffer *syntax, root string, salted, exactLimits ast.Expr) {
	viaIdentity := identifier("viaIdentity")
	verifyWithIdentity := lineageAPIVerify + root + testIdentitySuffix
	buffer.add(local(token.VAR, encoderID.Name, identifier(root+lineageEncoderSymbol)))
	buffer.add(multiSet(
		expressions(viaIdentity, errID), token.DEFINE,
		invoke(selector(encoderID, "EncodeWithIdentity"), nilID, unary(token.AND, testDecoded), identityID, composite(wireEncodeOptions)),
	))
	buffer.begin(when(binaryExpression(errNotNil(), token.LOR, unary(token.NOT, invoke(selector(identifier("bytes"), "Equal"), viaIdentity, salted)))))
	buffer.add(evaluate(invoke(testFatalf, quoted("EncodeWithIdentity differs from a salted encode: %v"), errID)))
	buffer.end()
	buffer.begin(set(testAllocs, token.DEFINE, invoke(testAllocsPerRun, integer(fuzzAllocationSamples), closure(signature(nil, nil), blockOf()))))
	buffer.add(set(blankID, token.ASSIGN, invoke(identifier(verifyWithIdentity), salted, exactLimits, identityID)))
	buffer.end()
	buffer.begin(when(binaryExpression(testAllocs, token.NEQ, integer(0))))
	buffer.add(evaluate(invoke(testFatalf, quoted(verifyWithIdentity+" allocated %v times"), testAllocs)))
	buffer.end()
}

// writeTestExpectError fails the generated test unless a call returns the wanted error.
//
// Takes buffer (*syntax) which receives the generated statements.
// Takes call (ast.Expr) which returns the error to check.
// Takes want (ast.Expr) which selects the wanted error.
// Takes message (string) which starts the failure message.
func writeTestExpectError(buffer *syntax, call, want ast.Expr, message string) {
	buffer.begin(ifStatement(set(errID, token.DEFINE, call), unary(token.NOT, invoke(testErrorsIs, errID, want)), blockOf(), nil))
	buffer.add(evaluate(invoke(testFatalf, quoted(message+": got %v"), errID)))
	buffer.end()
}

// writeTestExpectSuccess fails the generated test when a call returns an error.
//
// Takes buffer (*syntax) which receives the generated statements.
// Takes call (ast.Expr) which returns the error to check.
// Takes message (string) which starts the failure message.
func writeTestExpectSuccess(buffer *syntax, call ast.Expr, message string) {
	buffer.begin(ifStatement(set(errID, token.DEFINE, call), errNotNil(), blockOf(), nil))
	buffer.add(evaluate(invoke(testFatalf, quoted(message+": %v"), errID)))
	buffer.end()
}

// validSeedPayload recognises a primitive union payload with a usable zero value.
//
// Takes variant (*schema.UnionVariant) which supplies the resolved payload.
//
// Returns bool which reports whether the payload kind matches its type.
func validSeedPayload(variant *schema.UnionVariant) bool {
	switch variant.PayloadKind {
	case schema.UnionPayloadScalar:
		return variant.Payload.Kind == schema.TypeScalar && variant.Payload.Scalar.InlineUnionCapable()
	case schema.UnionPayloadString:
		return variant.Payload.Kind == schema.TypeString
	case schema.UnionPayloadBytes:
		return variant.Payload.Kind == schema.TypeBytes
	case schema.UnionPayloadValue:
		return variant.Payload.Kind == schema.TypeValue
	case schema.UnionPayloadUnit, schema.UnionPayloadEnum, schema.UnionPayloadRecord:
		return false
	}
	return false
}

// writeFuzzVerifyNoPanicAndZeroAlloc checks verification and its allocation budget.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes root (string) which names the root record in generated Go.
// Takes seed (string) which names the generated helper that encodes a valid seed.
func writeFuzzVerifyNoPanicAndZeroAlloc(buffer *syntax, root, seed string) {
	buffer.beginFunction("FuzzVerify"+root+"NoPanicAndZeroAlloc", nil, signature(parameters(testFuzzParameter()), nil))
	buffer.add(set(validID, token.DEFINE, invoke(identifier(seed), fuzzID)))
	buffer.add(evaluate(invoke(fuzzAdd, validID)))
	buffer.add(evaluate(invoke(fuzzAdd, composite(byteSliceType()))))
	buffer.begin(when(binaryExpression(lengthOf(validID), token.GEQ, wireHeaderSize)))
	buffer.add(evaluate(invoke(fuzzAdd, sliceOf(validID, nil, binaryExpression(wireHeaderSize, token.SUB, integer(1))))))
	buffer.add(evaluate(invoke(fuzzAdd, sliceOf(validID, nil, wireHeaderSize))))
	buffer.end()
	buffer.add(set(testCorruptCount, token.DEFINE, spreadCall(appendID, invoke(byteSliceType(), nilID), validID)))
	buffer.begin(when(binaryExpression(
		lengthOf(testCorruptCount),
		token.GEQ,
		binaryExpression(wireHeaderSize, token.ADD, wireSectionDescriptorSize),
	)))
	for offset := range size4 {
		position := binaryExpression(wireHeaderSize, token.ADD, integer(testRecordCountOffset+offset))
		buffer.add(set(indexed(testCorruptCount, position), token.ASSIGN, literalOf(token.INT, "0xFF")))
	}
	buffer.add(evaluate(invoke(fuzzAdd, testCorruptCount)))
	buffer.end()
	buffer.add(set(testCompatible, token.DEFINE, invoke(testLimits)))
	buffer.add(set(testStrict, token.DEFINE, invoke(testLimits, testStrictCanonicalOption())))
	buffer.begin(evaluate(invoke(
		testFuzzRun,
		closure(signature(parameters(testFunctionArgument, parameter(byteSliceType(), dataID.Name)), nil), blockOf()),
	)))
	buffer.add(set(identifier("errCompatibility"), token.DEFINE, invoke(identifier(lineageAPIVerify+root), dataID, unary(token.AND, testCompatible))))
	buffer.add(set(blankID, token.ASSIGN, invoke(identifier(lineageAPIVerify+root), dataID, unary(token.AND, testStrict))))
	writeFuzzAllocationCheck(buffer, root, testCompatible)
	buffer.begin(when(binaryExpression(identifier("errCompatibility"), token.EQL, nilID)))
	buffer.add(multiSet(expressions(viewID, openErrID), token.DEFINE, invoke(identifier(lineageAPIOpen+root), dataID, unary(token.AND, testCompatible))))
	buffer.begin(when(binaryExpression(openErrID, token.NEQ, nilID)))
	buffer.add(evaluate(invoke(testFatalf, quoted(lineageAPIOpen+root+" failed after Verify succeeded: %v"), openErrID)))
	buffer.end()
	buffer.add(set(blankID, token.ASSIGN, invoke(selector(viewID, symbolDecode))))
	buffer.end()
	buffer.end()
	buffer.end()
}

// writeFuzzAllocationCheck measures verification allocations for inputs up to one
// mebibyte.
//
// The warm-up run sizes reusable scratch space for large DAGs and string tables.
//
// Takes buffer (*syntax) which receives the allocation assertion.
// Takes root (string) which names the root record in generated Go.
// Takes limits (ast.Expr) which selects the verification limits.
func writeFuzzAllocationCheck(buffer *syntax, root string, limits ast.Expr) {
	buffer.begin(when(binaryExpression(lengthOf(dataID), token.LEQ, binaryExpression(integer(1), token.SHL, integer(fuzzByteLimitShift)))))
	buffer.add(set(testAllocationLimits, token.DEFINE, limits))
	buffer.add(set(selector(testAllocationLimits, "Scratch"), token.ASSIGN, invoke(newID, selector(wireID, "VerifyScratch"))))
	buffer.begin(set(testAllocs, token.DEFINE, invoke(testAllocsPerRun, integer(fuzzAllocationSamples), closure(signature(nil, nil), blockOf()))))
	buffer.add(set(blankID, token.ASSIGN, invoke(identifier(lineageAPIVerify+root), dataID, unary(token.AND, testAllocationLimits))))
	buffer.end()
	buffer.begin(when(binaryExpression(testAllocs, token.NEQ, integer(0))))
	buffer.add(evaluate(invoke(testFatalf, quoted(lineageAPIVerify+root+" allocated %v times on input len %d"), testAllocs, lengthOf(dataID))))
	buffer.end()
	buffer.end()
}

// writeFuzzBijectivity checks that strict decoding preserves canonical bytes.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes root (string) which names the root record in generated Go.
// Takes seed (string) which names the generated helper that encodes a valid seed.
func writeFuzzBijectivity(buffer *syntax, root, seed string) {
	buffer.beginFunction(testFuzzPrefix+testRootName(root)+"BijectivityNonMalleability", nil, signature(parameters(testFuzzParameter()), nil))
	buffer.add(set(validID, token.DEFINE, invoke(identifier(seed), fuzzID)))
	buffer.add(evaluate(invoke(fuzzAdd, validID)))
	buffer.add(set(testStrict, token.DEFINE, invoke(testLimits, testStrictCanonicalOption())))
	buffer.begin(evaluate(invoke(
		testFuzzRun,
		closure(signature(parameters(testFunctionArgument, parameter(byteSliceType(), dataID.Name)), nil), blockOf()),
	)))
	buffer.begin(ifStatement(set(errID, token.DEFINE, invoke(identifier(lineageAPIVerify+root), dataID, unary(token.AND, testStrict))), errNotNil(), blockOf(), nil))
	buffer.add(giveBack())
	buffer.end()
	buffer.add(multiSet(expressions(viewID, errID), token.DEFINE, invoke(identifier(lineageAPIOpen+root), dataID, unary(token.AND, testStrict))))
	buffer.begin(when(errNotNil()))
	buffer.add(evaluate(invoke(testFatalf, quoted(lineageAPIOpen+root+" failed on strict-valid input: %v"), errID)))
	buffer.end()
	buffer.add(set(testDecoded, token.DEFINE, invoke(selector(viewID, symbolDecode))))
	buffer.add(multiSet(expressions(identifier("header"), testHeaderErr), token.DEFINE, invoke(identifier(lineageAPIOpen+root+"Header"), dataID, unary(token.AND, testStrict))))
	buffer.begin(when(binaryExpression(testHeaderErr, token.NEQ, nilID)))
	buffer.add(evaluate(invoke(testFatalf, quoted(lineageAPIOpen+root+"Header failed on strict-valid input: %v"), testHeaderErr)))
	buffer.end()
	buffer.add(local(token.VAR, testReencoded.Name, byteSliceType()))
	buffer.begin(when(

		binaryExpression(binaryExpression(selector(identifier("header"), "Flags"), token.AND, selector(wireID, "FlagHasChecksum")), token.NEQ, integer(0))))
	buffer.add(multiSet(
		expressions(testReencoded, errID),
		token.ASSIGN,
		invoke(identifier(lineageAPIEncode+root), nilID, unary(token.AND, testDecoded), invoke(selector(wireID, "WithChecksum"), trueID)),
	))
	buffer.otherwise(nil)
	buffer.add(multiSet(expressions(testReencoded, errID), token.ASSIGN, invoke(identifier(lineageAPIEncode+root), nilID, unary(token.AND, testDecoded))))
	buffer.end()
	buffer.begin(when(errNotNil()))
	buffer.add(evaluate(invoke(testFatalf, quoted("re-encode failed on strict-valid input: %v"), errID)))
	buffer.end()
	buffer.begin(when(unary(token.NOT, invoke(selector(identifier("bytes"), "Equal"), dataID, testReencoded))))
	buffer.add(evaluate(invoke(
		testFatalf,
		quoted("bijectivity violation: input (%d B) != re-encoded (%d B)"),
		lengthOf(dataID),
		lengthOf(testReencoded),
	)))
	buffer.end()
	buffer.end()
	buffer.end()
}

// writeFuzzLinearWorkBound checks diagnostic offsets, directory sizes and length limits.
//
// Tighter limits must never turn a rejection into a success. A frame rejected only under
// tighter limits must fail with ErrLimitExceeded.
//
// Takes buffer (*syntax) which receives the generated test code.
// Takes root (string) which names the root record in generated Go.
// Takes seed (string) which names the generated helper that encodes a valid seed.
func writeFuzzLinearWorkBound(buffer *syntax, root, seed string) {
	buffer.beginFunction(testFuzzPrefix+testRootName(root)+"LinearWorkBound", nil, signature(parameters(testFuzzParameter()), nil))
	buffer.add(set(validID, token.DEFINE, invoke(identifier(seed), fuzzID)))
	buffer.add(evaluate(invoke(fuzzAdd, validID)))
	workLimits := []ast.Expr{
		invoke(selector(wireID, "WithMaxBytes"), binaryExpression(integer(1), token.SHL, integer(fuzzByteLimitShift))),
		invoke(selector(wireID, "WithMaxRecordsTotal"), integer(fuzzWorkLimit)),
		invoke(selector(wireID, "WithMaxDAGExpandedPaths"), integer(fuzzWorkLimit)),
	}
	buffer.add(set(limitsID, token.DEFINE, invoke(testLimits, workLimits...)))
	buffer.add(set(testLengthLimits, token.DEFINE, invoke(testLimits, slices.Concat(workLimits, []ast.Expr{
		invoke(selector(wireID, "WithMaxStringBytes"), integer(1)),
		invoke(selector(wireID, "WithMaxBlobBytes"), integer(1)),
		invoke(selector(wireID, "WithMaxSliceLength"), integer(1)),
	})...)))

	buffer.begin(evaluate(invoke(
		testFuzzRun,
		closure(signature(parameters(testFunctionArgument, parameter(byteSliceType(), dataID.Name)), nil), blockOf()),
	)))
	buffer.add(multiSet(expressions(diagnosticID, errID), token.DEFINE, invoke(identifier(lineageAPIVerify+root+"Detailed"), dataID, unary(token.AND, limitsID))))
	buffer.add(multiSet(expressions(blankID, testLengthErr), token.DEFINE, invoke(identifier(lineageAPIVerify+root+"Detailed"), dataID, unary(token.AND, testLengthLimits))))
	buffer.begin(when(binaryExpression(errNotNil(), token.LAND, binaryExpression(testLengthErr, token.EQL, nilID))))
	buffer.add(evaluate(invoke(testFatalf, quoted("tighter length limits accepted a frame rejected with %v"), errID)))
	buffer.end()
	buffer.begin(when(binaryExpression(
		binaryExpression(errID, token.EQL, nilID), token.LAND,
		binaryExpression(
			binaryExpression(testLengthErr, token.NEQ, nilID), token.LAND,
			unary(token.NOT, invoke(testErrorsIs, testLengthErr, wireErrLimitExceeded)),
		),
	)))
	buffer.add(evaluate(invoke(testFatalf, quoted("length limits gave %v instead of ErrLimitExceeded"), testLengthErr)))
	buffer.end()
	buffer.begin(when(errNotNil()))
	buffer.begin(when(binaryExpression(selector(diagnosticID, "ByteOffset"), token.GTR, asUint64(lengthOf(dataID)))))
	buffer.add(evaluate(invoke(
		testFatalf,
		quoted("diagnostic ByteOffset %d exceeds len(data) %d"),
		selector(diagnosticID, "ByteOffset"),
		lengthOf(dataID),
	)))
	buffer.end()
	buffer.add(giveBack())
	buffer.end()
	buffer.add(multiSet(expressions(headerID, testHeaderErr), token.DEFINE, invoke(identifier(lineageAPIOpen+root+"Header"), dataID, unary(token.AND, limitsID))))
	buffer.begin(when(binaryExpression(testHeaderErr, token.NEQ, nilID)))
	buffer.add(evaluate(invoke(testFatalf, quoted(lineageAPIOpen+root+"Header failed after Verify succeeded: %v"), testHeaderErr)))
	buffer.end()
	buffer.begin(when(binaryExpression(
		binaryExpression(asUint64(selector(headerID, "SectionCount")), token.MUL, asUint64(wireSectionDescriptorSize)),
		token.GTR,
		asUint64(lengthOf(dataID)),
	)))
	buffer.add(evaluate(invoke(testFatalf, quoted("section directory exceeds buffer size"))))
	buffer.end()
	buffer.end()
	buffer.end()
}

// rootMapFields lists the map fields a root record declares directly.
//
// Takes root (*schema.RecordDeclaration) which declares the root record.
//
// Returns []*schema.FieldDeclaration which holds the live map fields in declaration
// order.
func rootMapFields(root *schema.RecordDeclaration) []*schema.FieldDeclaration {
	var fields []*schema.FieldDeclaration
	for index := range root.Fields {
		field := &root.Fields[index]
		if !field.Deprecated && field.Type.Kind == schema.TypeMap {
			fields = append(fields, field)
		}
	}
	return fields
}

// writeTestReinsertHelper generates a map copy in Go's iteration order to vary the
// insertion order.
//
// A nil map stays nil.
//
// Takes buffer (*syntax) which receives the generated helper.
func writeTestReinsertHelper(buffer *syntax) {
	keyType := identifier("K")
	valueType := identifier("V")
	source := identifier("source")
	value := identifier("value")
	kind := signature(parameters(parameter(mapOf(keyType, valueType), source.Name)), parameters(parameter(mapOf(keyType, valueType))))
	kind.TypeParams = &ast.FieldList{List: []*ast.Field{parameter(identifier("comparable"), keyType.Name), parameter(identifier("any"), valueType.Name)}}
	buffer.registerName("comparable", token.IDENT)
	buffer.registerName("any", token.IDENT)
	buffer.beginFunction("pwkTestReinsert", nil, kind)
	buffer.add(returnIf(binaryExpression(source, token.EQL, nilID), nilID))
	buffer.add(set(identifier("target"), token.DEFINE, invoke(makeID, mapOf(keyType, valueType), lengthOf(source))))
	buffer.begin(rangeLoop(identifier("key"), value, source, blockOf()))
	buffer.add(set(indexed(identifier("target"), identifier("key")), token.ASSIGN, value))
	buffer.end()
	buffer.add(giveBack(identifier("target")))
	buffer.end()
}

// testUnionBoxesPayload reports whether decoding a union boxes a payload into an
// interface.
//
// Takes declaration (*schema.UnionDeclaration) which lists the variants.
//
// Returns bool which is true when a variant carries a payload other than a record.
func testUnionBoxesPayload(declaration *schema.UnionDeclaration) bool {
	for index := range declaration.Variants {
		kind := declaration.Variants[index].PayloadKind
		if kind != schema.UnionPayloadUnit && kind != schema.UnionPayloadRecord {
			return true
		}
	}
	return false
}

// testStrictCanonicalOption selects strict canonical verification in generated tests.
//
// Returns ast.Expr which calls wire.WithStrictCanonical.
func testStrictCanonicalOption() ast.Expr {
	return invoke(selector(wireID, "WithStrictCanonical"))
}

// testFuzzParameter declares the testing handle of a generated fuzz target.
//
// Returns *ast.Field which declares f *testing.F.
func testFuzzParameter() *ast.Field {
	return parameter(pointerTo(selector(testingID, "F")), fuzzID.Name)
}

// testRootName capitalises a lowercase root so go test discovers the generated tests.
//
// Takes root (string) which names the schema root.
//
// Returns string which follows the Test or Fuzz prefix.
func testRootName(root string) string {
	if len(root) > 0 && root[0] >= 'a' && root[0] <= 'z' {
		return goName(root)
	}
	return root
}
