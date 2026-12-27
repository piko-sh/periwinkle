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

	"piko.sh/periwinkle/internal/schema"
)

// coordinatorPrefix returns the schema symbol for multi-root lineages or rootName
// otherwise.
//
// Returns string which prefixes shared lineage helper names.
func (p lineagePlan) coordinatorPrefix() string {
	if p.multiRoot {
		return p.schemaSymbol
	}
	return p.rootName
}

// coordinatorPrefix returns the schema symbol for multi-root lineages or the root name
// for single-root lineages.
//
// Returns string which prefixes the lineage revision type and shared helpers.
func (l *lineageEmitter) coordinatorPrefix() string {
	if l.multiRoot {
		return l.schemaSymbol
	}
	return l.rootName
}

// revisionIdentityRoot returns the root name used to reference Expected* identity symbols
// for revisionIndex.
//
// All roots in a schema share the same schema fingerprint and compatibility ID.
//
// Takes revisionIndex (int) which selects a revision in ascending order.
//
// Returns string which gives the first root record name of that revision.
func (l *lineageEmitter) revisionIdentityRoot(revisionIndex int) string {
	if !l.multiRoot {
		return l.rootName
	}
	roots := l.revisions[revisionIndex].Schema.RootRecords()
	return roots[0].Name
}

// rootRevisionIndices returns the ascending revision indices that declare rootName as a
// @root record.
//
// Takes rootName (string) which names the root record.
//
// Returns []int which indexes l.revisions for every revision declaring rootName.
func (l *lineageEmitter) rootRevisionIndices(rootName string) []int {
	var indices []int
	for index := range l.revisions {
		if _, ok := findSchemaRootByName(l.revisions[index].Schema, rootName); ok {
			indices = append(indices, index)
		}
	}
	return indices
}

// withRevisionRoot runs callback with l.emitters[revisionIndex] temporarily focused on
// rootName.
//
// A single-root lineage passes the emitter unchanged. When the revision does not declare
// rootName, the callback does not run and a generation error is recorded.
//
// Takes revisionIndex (int) which selects the revision emitter.
// Takes rootName (string) which names the target root record.
// Takes callback (func(*emitter)) which inspects the focused emitter.
func (l *lineageEmitter) withRevisionRoot(revisionIndex int, rootName string, callback func(*emitter)) {
	generator := l.emitters[revisionIndex]
	if !l.multiRoot {
		callback(generator)
		return
	}
	root, ok := findSchemaRootByName(generator.schema, rootName)
	if !ok {
		l.failWith(fmt.Errorf("%w: V%d does not declare root %q", errInvalidRevision, l.revisions[revisionIndex].Version, rootName))
		return
	}
	savedRoot, savedName, savedStamp := generator.root, generator.rootName, generator.scopeStamp
	generator.selectRoot(root)
	defer func() {
		if savedStamp == 0 {
			generator.root, generator.rootName, generator.scopeStamp = savedRoot, savedName, 0
			return
		}
		generator.selectRoot(savedRoot)
	}()
	callback(generator)
}

// rootOpenBodyName returns the per-revision pwkOpenBody helper name for rootName.
//
// Takes revisionIndex (int) which selects the revision emitter.
// Takes rootName (string) which names the target root record.
//
// Returns string which names the generated open-body helper.
func (l *lineageEmitter) rootOpenBodyName(revisionIndex int, rootName string) string {
	name := ""
	l.withRevisionRoot(revisionIndex, rootName, func(generator *emitter) {
		name = generator.openBodyFunctionName()
	})
	return name
}

// rootVerifyBodyName returns the per-revision pwkVerifyBody helper name for rootName.
//
// Takes revisionIndex (int) which selects the revision emitter.
// Takes rootName (string) which names the target root record.
//
// Returns string which names the generated verify-body helper.
func (l *lineageEmitter) rootVerifyBodyName(revisionIndex int, rootName string) string {
	name := ""
	l.withRevisionRoot(revisionIndex, rootName, func(generator *emitter) {
		name = generator.verifyBodyFunctionName()
	})
	return name
}

// rootIsFixed reports whether rootName is a fixed-size root in revisionIndex.
//
// Takes revisionIndex (int) which selects the revision emitter.
// Takes rootName (string) which names the target root record.
//
// Returns bool which is true when the root has a fixed-root layout.
func (l *lineageEmitter) rootIsFixed(revisionIndex int, rootName string) bool {
	fixed := false
	l.withRevisionRoot(revisionIndex, rootName, func(generator *emitter) {
		fixed = generator.fixedRoot()
	})
	return fixed
}

// emitMultiRootConstants emits schema-level revision constants, per-root latest identity
// constants, and shared enum/union constants.
func (l *lineageEmitter) emitMultiRootConstants() {
	latestSuffix := l.revisionSuffix(len(l.revisions) - 1)
	latestSchema := l.latestRevision().Schema

	l.group(token.CONST)
	l.valueSpecification(l.unknownRevision(), identifier(l.revisionType()), integer(0))
	for index := range l.revisions {
		suffix := l.revisionSuffix(index)
		l.valueSpecification(l.revisionConstant(suffix), identifier(l.revisionType()), integer(l.revisions[index].Version))
	}
	l.valueSpecification(l.coordinatorPrefix()+"LatestRevision", identifier(l.revisionType()), identifier(l.revisionConstant(latestSuffix)))

	for _, root := range latestSchema.RootRecords() {
		l.valueSpecification(expectedCompatibilityConstant(root.Name), nil, identifier(expectedCompatibilityConstant(root.Name+latestSuffix)))
		l.valueSpecification(rootSectionIDConstant(root.Name), nil, identifier(rootSectionIDConstant(root.Name+latestSuffix)))
	}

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

// emitMultiRootVariables emits latest schema fingerprint variable aliases for every root
// in the newest revision.
func (l *lineageEmitter) emitMultiRootVariables() {
	latestSuffix := l.revisionSuffix(len(l.revisions) - 1)
	l.group(token.VAR)
	for _, root := range l.latestRevision().Schema.RootRecords() {
		l.valueSpecification(expectedFingerprintVariable(root.Name), nil, identifier(expectedFingerprintVariable(root.Name+latestSuffix)))
	}
	l.end()
}

// emitMultiRootLatestAliases emits unsuffixed type aliases for every latest root and all
// shared declarations in the latest revision.
func (l *lineageEmitter) emitMultiRootLatestAliases() {
	latestSuffix := l.revisionSuffix(len(l.revisions) - 1)
	latestSchema := l.latestRevision().Schema
	builderEnabled := l.latestEmitter().scope.surface.builder()
	partialViews := l.latestEmitter().scope.surface.partialViews()

	for _, root := range latestSchema.RootRecords() {
		name := root.Name
		l.typeSpecification(name, identifier(name+latestSuffix), true)
		l.typeSpecification(name+viewSuffix, identifier(name+latestSuffix+viewSuffix), true)
		l.typeSpecification(name+lineageEncoderSymbol, identifier(name+latestSuffix+lineageEncoderSymbol), true)
		if builderEnabled {
			l.typeSpecification(name+lineageBuilderSymbol, identifier(name+latestSuffix+lineageBuilderSymbol), true)
		}
		l.typeSpecification(name+lineageDecoderSymbol, identifier(name+latestSuffix+lineageDecoderSymbol), true)
		l.typeSpecification(name+lineageIdentitySymbol, identifier(name+latestSuffix+lineageIdentitySymbol), true)
		if partialViews {
			l.typeSpecification(name+"SectionView", identifier(name+latestSuffix+"SectionView"), true)
			l.typeSpecification(name+directorySuffix, identifier(name+latestSuffix+directorySuffix), true)
			l.typeSpecification(name+lineagePartialViewSymbol, identifier(name+latestSuffix+lineagePartialViewSymbol), true)
		}
	}

	l.emitLatestSharedDeclarationAliases(latestSchema, latestSuffix, partialViews)
}

// emitLatestSharedDeclarationAliases emits unsuffixed aliases for enums, structs, unions
// and non-root records in latestSchema.
//
// Takes latestSchema (*schema.Schema) which supplies the latest declarations.
// Takes latestSuffix (string) which identifies the latest revision suffix.
// Takes partialViews (bool) which enables partial view aliases when true.
func (l *lineageEmitter) emitLatestSharedDeclarationAliases(latestSchema *schema.Schema, latestSuffix string, partialViews bool) {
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
		l.typeSpecification(declaration.Name, identifier(scoped), true)
		l.typeSpecification(unionTagType(declaration.Name), identifier(unionTagType(scoped)), true)
		l.typeSpecification(declaration.Name+viewSuffix, identifier(scoped+viewSuffix), true)
		for variantIndex := range declaration.Variants {
			variant := &declaration.Variants[variantIndex]
			l.typeSpecification(declaration.Name+variant.Name, identifier(scoped+variant.Name), true)
		}
	}
	for index := range latestSchema.Records {
		record := &latestSchema.Records[index]
		if record.Synthetic || record.IsRoot {
			continue
		}
		l.typeSpecification(record.Name, identifier(record.Name+latestSuffix), true)
		l.typeSpecification(record.Name+viewSuffix, identifier(record.Name+latestSuffix+viewSuffix), true)
		if partialViews {
			l.typeSpecification(record.Name+lineagePartialViewSymbol, identifier(record.Name+latestSuffix+lineagePartialViewSymbol), true)
		}
	}
}

// findSchemaRootByName finds the declared @root record matching name in definition.
//
// Takes definition (*schema.Schema) which supplies the schema.
// Takes name (string) which names the root record to find.
//
// Returns *schema.RecordDeclaration which points to the matching root, or nil.
// Returns bool which is true when a matching root was found.
func findSchemaRootByName(definition *schema.Schema, name string) (*schema.RecordDeclaration, bool) {
	for _, root := range definition.RootRecords() {
		if root.Name == name {
			return root, true
		}
	}
	return nil, false
}
