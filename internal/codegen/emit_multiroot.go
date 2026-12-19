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
	"math"
	"strings"
	"unicode"
	"unicode/utf8"

	"piko.sh/periwinkle/internal/schema"
)

var (
	// errMultiRootShape reports a schema with several roots that the generator cannot emit,
	// such as one whose roots are referenced or recursive.
	errMultiRootShape = errors.New("periwinkle: unsupported multi-root schema")
)

// emitMultiRootMainFile generates shared Go code and separate entry points for each root.
//
// Returns []byte which contains the formatted Go source.
// Returns error which reports a generation failure or an exhausted output budget.
func (e *emitter) emitMultiRootMainFile() ([]byte, error) {
	if err := e.checkMultiRootShape(); err != nil {
		return nil, err
	}
	if e.scope.emitSharedHelpers {
		e.emitVersionLock()
	}
	e.emitMultiRootConstants()
	e.emitEnums()
	e.emitDTOs()
	if e.scope.surface.views() || e.scope.surface.verifier() {
		e.emitViews()
	}
	if e.scope.surface.partialViews() {
		e.emitPartialViewsForSurface()
	}
	e.forEachRoot(e.emitEntryPoints)
	e.emitRootDispatch()
	if e.scope.surface.verifier() {
		e.emitVerifier()
	}
	if e.scope.surface.encoder() {
		e.emitEncoder()
	}
	return e.render(e.packageName, e.scope.emitRocqDirectives, e.scope.emitSharedHelpers)
}

// checkMultiRootShape rejects cycles and incoming references to roots because a frame can
// contain only one root.
//
// Returns error which reports the first offending root.
func (e *emitter) checkMultiRootShape() error {
	for _, root := range e.roots {
		if !isDirectRoot(root) {
			return fmt.Errorf("%w: root %q is part of a cycle", errMultiRootShape, root.Name)
		}
	}
	for index := range e.schema.Records {
		record := &e.schema.Records[index]
		for fieldIndex := range record.Fields {
			for target := range e.schema.FieldTargetRecords(&record.Fields[fieldIndex]) {
				if e.schema.Records[target].IsRoot {
					return fmt.Errorf("%w: %s.%s references root %q", errMultiRootShape, record.Name, record.Fields[fieldIndex].Name, e.schema.Records[target].Name)
				}
			}
		}
	}
	return nil
}

// emitMultiRootConstants declares the schema identity, layout and per-root limits.
//
// Each root exposes the same fingerprint and compatibility ID under its own names.
func (e *emitter) emitMultiRootConstants() {
	schemaCompatibility := expectedCompatibilityConstant(e.scope.typeSuffix)
	schemaFingerprint := expectedFingerprintVariable(e.scope.typeSuffix)
	e.group(token.CONST)
	e.valueSpecification(schemaCompatibility, uint64ID, hexInteger(e.schema.CompatibilityID))
	for _, root := range e.roots {
		e.valueSpecification(expectedCompatibilityConstant(e.scopedType(root.Name)), uint64ID, identifier(schemaCompatibility))
	}
	for _, root := range e.roots {
		e.valueSpecification(rootSectionIDConstant(e.scopedType(root.Name)), uint16ID, integer(root.SectionID))
	}
	for _, root := range e.roots {
		e.valueSpecification(e.rootKindConstant(root), uint16ID, identifier(rootSectionIDConstant(e.scopedType(root.Name))))
	}
	e.emitLayoutConstants()
	e.end()

	e.group(token.VAR)
	e.valueSpecification(schemaFingerprint, nil, formatFingerprintLiteral(e.schema.Fingerprint))
	for _, root := range e.roots {
		e.valueSpecification(expectedFingerprintVariable(e.scopedType(root.Name)), nil, identifier(schemaFingerprint))
	}
	if e.scope.surface.saltedIdentity() {
		e.valueSpecification(e.internalSymbol("CanonicalAST"), nil, formatByteSliceLiteral(e.schema.CanonicalASTBytes))
		e.valueSpecification(e.internalSymbol("LineageAST"), nil, formatByteSliceLiteral(e.schema.LineageASTBytes))
	}
	for _, root := range e.roots {
		e.emitLimitsPresetSpecification(root)
	}
	e.end()
}

// emitRootDispatch generates Peek<Schema>Root to identify a frame's root from its header.
//
// The check accepts only known root IDs and uses the v1 format limits for size and
// section count. Open<Root> applies the caller's limits and verifies the whole frame,
// including the root ID.
func (e *emitter) emitRootDispatch() {
	e.beginFunction(
		"Peek"+e.schemaGoName()+"Root", nil,
		signature(parameters(parameterBuffer()), parameters(parameter(uint16ID), parameter(errorID))),
	)
	formatMaxima := composite(
		selector(wireID, "VerifyLimits"),
		keyed(identifier("MaxBytes"), selector(wireID, "MaxWireBytesV1")),
		keyed(identifier("MaxSections"), integer(math.MaxUint16)),
	)
	e.add(local(token.VAR, headerID.Name, wireHeader))
	e.add(ifStatement(
		set(errID, token.DEFINE, invoke(wireOpenHeaderInto, bufferID, unary(token.AND, formatMaxima), unary(token.AND, headerID))),
		errNotNil(), blockOf(giveBack(integer(0), errID)), nil,
	))
	e.begin(switchOn(nil, selector(headerID, symbolRootSectionID)))
	kinds := make([]ast.Expr, 0, len(e.roots))
	for _, root := range e.roots {
		kinds = append(kinds, identifier(e.rootKindConstant(root)))
	}
	e.cases(kinds...)
	e.add(giveBack(selector(headerID, symbolRootSectionID), nilID))
	e.end()
	e.add(giveBack(integer(0), wireErrInvalidDirectory))
	e.end()
}

// rootKindConstant names the constant that identifies frames of one root.
//
// Takes root (*schema.RecordDeclaration) which declares the root.
//
// Returns string which is <Schema>RootKind<Root>.
func (e *emitter) rootKindConstant(root *schema.RecordDeclaration) string {
	return e.schemaGoName() + "RootKind" + e.scopedType(root.Name)
}

// schemaGoName capitalises each underscore-separated word to form an exported Go name.
//
// Returns string which names the schema in generated identifiers.
func (e *emitter) schemaGoName() string {
	var builder strings.Builder
	for word := range strings.SplitSeq(e.schema.Name, "_") {
		if word == "" {
			continue
		}
		first, size := utf8.DecodeRuneInString(word)
		builder.WriteString(string(unicode.ToUpper(first)))
		builder.WriteString(word[size:])
	}
	return builder.String() + e.scope.typeSuffix
}
