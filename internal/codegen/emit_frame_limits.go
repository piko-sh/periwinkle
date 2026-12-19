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

	"piko.sh/periwinkle/internal/schema"
)

const (
	// limitsPresetStem identifies a root's preset in generated variable names.
	limitsPresetStem = "Limits_"

	// setDefaultLimitsPrefix starts the name Set<Root>DefaultLimits.
	setDefaultLimitsPrefix = "Set"

	// setDefaultLimitsSuffix ends the name Set<Root>DefaultLimits.
	setDefaultLimitsSuffix = "DefaultLimits"

	// presetResolveMethod names the method that selects the root's limits.
	presetResolveMethod = "Resolve"

	// planLimitsField names the encoder field used to limit dynamic values.
	planLimitsField = "planLimits"
)

// limitsPresetName identifies the current root's limits preset.
//
// Returns string which names the variable shared by all revisions of the root.
func (e *emitter) limitsPresetName() string {
	return e.scope.sharedPrefix + limitsPresetStem + e.root.Name
}

// limitsArgument builds the current root's call to LimitsPreset.Resolve.
//
// Returns ast.Expr which uses the root's default when the caller passes nil.
func (e *emitter) limitsArgument() ast.Expr {
	return invoke(selector(identifier(e.limitsPresetName()), presetResolveMethod), limitsID)
}

// emitResolveDefaultLimits assigns the root's default when the caller passes nil.
func (e *emitter) emitResolveDefaultLimits() {
	e.add(set(limitsID, token.ASSIGN, e.limitsArgument()))
}

// encoderPresetDefault reports whether encoding uses default limits.
//
// Returns bool which is true when verify_on_encode and verify_on_encode_default are both
// enabled.
func (e *emitter) encoderPresetDefault() bool {
	return e.scope.surface.verifyOnEncodeDefault && e.scope.surface.verifyOnEncode()
}

// encoderUsesPlanLimits reports whether frame planning needs dynamic value limits.
//
// Returns bool which is true for schemas with value fields.
func (e *emitter) encoderUsesPlanLimits() bool {
	return e.schema.UsesValue
}

// emitLimitsPresetSpecification adds a root's limits preset to the current var group.
//
// Takes root (*schema.RecordDeclaration) which supplies the root name.
func (e *emitter) emitLimitsPresetSpecification(root *schema.RecordDeclaration) {
	if !e.scope.emitSharedHelpers {
		return
	}
	name := e.scope.sharedPrefix + limitsPresetStem + root.Name
	group, ok := e.top().(*ast.GenDecl)
	if !ok {
		e.fail("limits preset outside a declaration group: " + name)
		return
	}
	e.registerName(name, token.VAR)
	group.Specs = append(group.Specs, &ast.ValueSpec{Names: []*ast.Ident{identifier(name)}, Type: selector(wireID, "LimitsPreset")})
}

// emitLimitsPreset declares Set<Root>DefaultLimits outside lineage revision files.
func (e *emitter) emitLimitsPreset() {
	if !e.scope.emitSharedHelpers {
		return
	}
	emitSetDefaultLimits(e.syntax, e.limitsPresetName(), e.rootName)
}

// limitsArgument builds a call to the root's shared LimitsPreset.Resolve method.
//
// Takes root (string) which names the root record.
//
// Returns ast.Expr which uses the root's default when the caller passes nil.
func (l *lineageEmitter) limitsArgument(root string) ast.Expr {
	return invoke(selector(identifier(l.sharedSymbol(limitsPresetStem+root)), presetResolveMethod), limitsID)
}

// emitLimitsPreset declares one preset and setter shared by all revisions of a root.
//
// Takes root (string) which names the root record.
func (l *lineageEmitter) emitLimitsPreset(root string) {
	emitLimitsPresetDeclarations(l.syntax, l.sharedSymbol(limitsPresetStem+root), root)
}

// emitLimitsPresetDeclarations writes a preset variable and Set<Root>DefaultLimits.
//
// Takes target (*syntax) which receives the declarations.
// Takes presetName (string) which names the preset variable.
// Takes root (string) which names the public root type.
func emitLimitsPresetDeclarations(target *syntax, presetName, root string) {
	target.registerName(presetName, token.VAR)
	target.declare(&ast.GenDecl{Tok: token.VAR, Specs: []ast.Spec{
		&ast.ValueSpec{Names: []*ast.Ident{identifier(presetName)}, Type: selector(wireID, "LimitsPreset")},
	}})
	emitSetDefaultLimits(target, presetName, root)
}

// emitSetDefaultLimits writes Set<Root>DefaultLimits.
//
// Takes target (*syntax) which receives the function.
// Takes presetName (string) which names the preset variable.
// Takes root (string) which names the public root type.
func emitSetDefaultLimits(target *syntax, presetName, root string) {
	target.beginFunction(setDefaultLimitsPrefix+root+setDefaultLimitsSuffix, nil, signature(parameters(parameterLimits()), nil))
	target.add(evaluate(invoke(selector(identifier(presetName), "SetDefault"), limitsID)))
	target.end()
}

// emitFrameMaxBytesCheck rejects oversized frames before allocating the output buffer.
//
// An explicit non-zero MaxBytes sets the limit. When verification is on by default and no
// limits are set, the encoder checks against wire.DefaultMaxBytes.
func (e *emitter) emitFrameMaxBytesCheck() {
	if !e.scope.surface.verifyOnEncode() {
		return
	}
	limits := selector(optionsID, symbolLimitsField)
	maxBytes := selector(limits, "MaxBytes")
	e.add(returnIf(
		binaryExpression(
			binaryExpression(binaryExpression(limits, token.NEQ, nilID), token.LAND, binaryExpression(maxBytes, token.NEQ, integer(0))),
			token.LAND, binaryExpression(totalLengthID, token.GTR, maxBytes),
		),
		nilID, wireErrLimitExceeded,
	))
	if e.encoderPresetDefault() {
		e.add(returnIf(
			binaryExpression(binaryExpression(limits, token.EQL, nilID), token.LAND, binaryExpression(totalLengthID, token.GTR, selector(wireID, "DefaultMaxBytes"))),
			nilID, wireErrLimitExceeded,
		))
	}
}
