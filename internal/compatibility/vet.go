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

package compatibility

import (
	"cmp"
	"context"
	"fmt"
	"go/token"
	"math"
	"slices"
	"strings"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// maximumArrayLength bounds each fixed array dimension.
	maximumArrayLength = 65535

	// maximumStackStructFields limits temporary field layouts stored on the stack.
	maximumStackStructFields = 32

	// structVisitUnseen marks a struct outside the traversal so far.
	structVisitUnseen uint8 = 0

	// structVisitActive marks a struct on the current containment path.
	structVisitActive uint8 = 1

	// structVisitDone marks a struct whose fields have been checked.
	structVisitDone uint8 = 2
)

// diagnosticKey uniquely identifies a diagnostic for deduplication.
type diagnosticKey struct {
	// code identifies the diagnostic category.
	code string

	// file names the source for diagnostic deduplication.
	file string

	// message describes the reported problem.
	message string

	// line identifies the source line.
	line int

	// column identifies the source column.
	column int

	// severity distinguishes warnings from errors at the same location.
	severity schema.Severity
}

// structFieldLayout holds the byte size and alignment of one struct field.
type structFieldLayout struct {
	// size counts bytes in the field layout.
	size uint32

	// alignment specifies the required field alignment in bytes.
	alignment uint32
}

// enumDefinition shares the enum checks with field and union validation.
type enumDefinition struct {
	// members indexes names available as field defaults.
	members map[string]struct{}

	// underlying defines the storage width and allowed member values.
	underlying schema.ScalarKind
}

// vetState holds indexed declaration tables and deduplicated diagnostics during Vet.
type vetState struct {
	// schema supplies declarations and resolved type indices.
	schema *schema.Schema

	// seen records diagnostics already emitted.
	seen map[diagnosticKey]struct{}

	// declarationNames tracks user declarations across all type kinds.
	declarationNames map[string]struct{}

	// mapNames maps synthetic map names to record indices.
	mapNames map[string]int

	// enums indexes the first declaration of each enum.
	enums map[string]enumDefinition

	// structNames maps struct names to declaration indices.
	structNames map[string]int

	// unionNames maps union names to declaration indices.
	unionNames map[string]int

	// recordNames maps user record names to declaration indices.
	recordNames map[string]int

	// diagnostics collects the findings in discovery order.
	diagnostics []schema.Diagnostic

	// limit caps retained diagnostics.
	limit int
}

// add appends a deduplicated SeverityError diagnostic to v.
//
// Takes code (string) which identifies the diagnostic.
// Takes position (schema.Position) which locates the source of the finding.
// Takes message (string) which describes the problem.
func (v *vetState) add(code string, position schema.Position, message string) {
	v.addWithSeverity(schema.SeverityError, code, position, message)
}

// addWarning appends a deduplicated SeverityWarning diagnostic to v.
//
// Takes code (string) which identifies the diagnostic.
// Takes position (schema.Position) which locates the source of the finding.
// Takes message (string) which describes the problem.
func (v *vetState) addWarning(code string, position schema.Position, message string) {
	v.addWithSeverity(schema.SeverityWarning, code, position, message)
}

// addWithSeverity appends a deduplicated diagnostic with the given severity to v.
//
// Takes severity (schema.Severity) which distinguishes warnings from errors.
// Takes code (string) which identifies the diagnostic.
// Takes position (schema.Position) which locates the source of the finding.
// Takes message (string) which describes the problem.
func (v *vetState) addWithSeverity(
	severity schema.Severity,
	code string,
	position schema.Position,
	message string,
) {
	if len(v.diagnostics) > v.limit {
		return
	}
	key := diagnosticKey{
		code:     code,
		file:     position.File,
		message:  message,
		line:     position.Line,
		column:   position.Column,
		severity: severity,
	}
	if _, exists := v.seen[key]; exists {
		return
	}
	v.seen[key] = struct{}{}
	//rocq:meter name=vet_diag
	v.diagnostics = append(v.diagnostics, schema.Diagnostic{
		Code:     code,
		Message:  message,
		Position: position,
		Severity: severity,
	})
}

// hasUserDeclaration reports whether name is declared as a user-defined top-level type.
//
// Takes name (string) which identifies the declaration.
//
// Returns bool which reports whether a user declared the name.
func (v *vetState) hasUserDeclaration(name string) bool {
	_, ok := v.declarationNames[name]
	return ok
}

// checkAll checks declarations, record relationships and generated identifiers.
//
// Returns error which reports cancellation and its cause.
func (v *vetState) checkAll(ctx context.Context) error {
	for _, step := range []func(*vetState){
		(*vetState).checkPackageAndSchemaName, (*vetState).indexAndCheckTopLevelDeclarations,
		(*vetState).checkRoots, (*vetState).checkEnums, (*vetState).checkStructs,
		(*vetState).checkStructCycles, (*vetState).checkUnions,
	} {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		step(v)
		if len(v.diagnostics) > v.limit {
			return context.Cause(ctx)
		}
	}
	for _, step := range []func(context.Context, *vetState) error{checkRecords, checkSCCRules, checkGeneratedNames} {
		if err := step(ctx, v); err != nil {
			return err
		}
		if len(v.diagnostics) > v.limit {
			break
		}
	}
	return context.Cause(ctx)
}

// checkPackageAndSchemaName enforces P011 on the schema package and name.
func (v *vetState) checkPackageAndSchemaName() {
	if !isValidIdentifier(v.schema.Package) || isGoKeyword(v.schema.Package) {
		v.add(
			schema.CodeInvalidIdentifier,
			v.schema.Position,
			fmt.Sprintf("invalid Go package name %q", v.schema.Package),
		)
	}
	if !isValidIdentifier(v.schema.Name) || isGoKeyword(v.schema.Name) {
		v.add(
			schema.CodeInvalidIdentifier,
			v.schema.Position,
			fmt.Sprintf("invalid schema name %q", v.schema.Name),
		)
	}
}

// indexAndCheckTopLevelDeclarations enforces P003, P011, P012, and P013 on declarations.
func (v *vetState) indexAndCheckTopLevelDeclarations() {
	for index := range v.schema.Enums {
		declaration := &v.schema.Enums[index]
		v.registerTopLevelName(declaration.Name, declaration.Position)
	}
	for index := range v.schema.Structs {
		declaration := &v.schema.Structs[index]
		v.registerTopLevelName(declaration.Name, declaration.Position)
		if _, exists := v.structNames[declaration.Name]; !exists {
			v.structNames[declaration.Name] = index
		}
	}
	for index := range v.schema.Unions {
		declaration := &v.schema.Unions[index]
		v.registerTopLevelName(declaration.Name, declaration.Position)
		if _, exists := v.unionNames[declaration.Name]; !exists {
			v.unionNames[declaration.Name] = index
		}
	}
	for index := range v.schema.Records {
		declaration := &v.schema.Records[index]
		if declaration.Synthetic {
			v.mapNames[declaration.Name] = index
			continue
		}
		v.registerTopLevelName(declaration.Name, declaration.Position)
		if _, exists := v.recordNames[declaration.Name]; !exists {
			v.recordNames[declaration.Name] = index
		}
	}
}

// registerTopLevelName checks uniqueness, identifier syntax, reserved prefixes, and
// generated name collisions for a top-level declaration.
//
// Takes name (string) which identifies the declaration.
// Takes position (schema.Position) which locates the source of the finding.
func (v *vetState) registerTopLevelName(name string, position schema.Position) {
	if !isValidIdentifier(name) {
		v.add(schema.CodeInvalidIdentifier, position, fmt.Sprintf("invalid declaration identifier %q", name))
	} else if reason, reserved := reservedDeclarationReason(name); reserved {
		v.add(schema.CodeNameCollision, position, fmt.Sprintf("declaration name %q %s", name, reason))
	}
	if strings.HasPrefix(name, schema.SyntheticMapRecordPrefix) ||
		strings.HasPrefix(name, schema.SyntheticVectorSectionPrefix) {
		v.add(
			schema.CodeReservedPrefix,
			position,
			fmt.Sprintf("declaration %q uses reserved synthetic prefix", name),
		)
	}
	if _, exists := v.declarationNames[name]; exists {
		v.add(schema.CodeDuplicateDeclaration, position, fmt.Sprintf("duplicate top-level declaration %q", name))
		return
	}
	v.declarationNames[name] = struct{}{}
}

// checkRoots reports a missing root (P001), a reference to a root in a schema with
// multiple roots (P038) or an invalid record-level @since (P039).
//
// Each root in a multi-root schema owns its frame independently. Only a secondary root
// can declare a later epoch with @since to preserve the compatibility ID.
func (v *vetState) checkRoots() {
	roots := v.schema.RootRecords()
	if len(roots) == 0 {
		v.add(schema.CodeMissingRoot, v.schema.Position, "schema is missing a root record declaration")
	}
	for index := range v.schema.Records {
		record := &v.schema.Records[index]
		if record.Since == 0 {
			continue
		}
		switch {
		case !record.IsRoot:
			v.add(schema.CodeInvalidRootSince, record.Position, fmt.Sprintf("record %q uses a record level @since but is not a root", record.Name))
		case len(roots) > 0 && roots[0] == record:
			v.add(schema.CodeInvalidRootSince, record.Position, fmt.Sprintf("primary root %q cannot use a record level @since", record.Name))
		case record.Since > schema.MaxEpoch:
			v.add(schema.CodeInvalidRootSince, record.Position, fmt.Sprintf("root %q @since(%d) exceeds the maximum epoch %d", record.Name, record.Since, schema.MaxEpoch))
		}
	}
	if len(roots) > 1 {
		v.checkRootReferences()
		v.checkRootExportedNames(roots)
	}
}

// checkRootExportedNames enforces P013 on roots whose exported names are equal.
//
// Generated tests capitalise an unexported root name, so roots such as rec and Rec would
// declare the same test function.
//
// Takes roots ([]*schema.RecordDeclaration) which lists the roots in declaration order.
func (v *vetState) checkRootExportedNames(roots []*schema.RecordDeclaration) {
	owners := make(map[string]string, len(roots))
	for _, root := range roots {
		exported := root.Name
		if !token.IsExported(exported) {
			exported = schema.ExportGoName(exported)
		}
		if previous, exists := owners[exported]; exists && previous != root.Name {
			v.add(
				schema.CodeNameCollision,
				root.Position,
				fmt.Sprintf("root %q and root %q both produce the exported Go name %q", root.Name, previous, exported),
			)
			continue
		}
		owners[exported] = root.Name
	}
}

// checkRootReferences enforces P038 on every record field in a schema with several roots.
func (v *vetState) checkRootReferences() {
	for index := range v.schema.Records {
		record := &v.schema.Records[index]
		for fieldIndex := range record.Fields {
			field := &record.Fields[fieldIndex]
			for target := range v.schema.FieldTargetRecords(field) {
				targetRecord := &v.schema.Records[target]
				if !targetRecord.IsRoot {
					continue
				}
				v.add(
					schema.CodeRootReferenced,
					field.Position,
					fmt.Sprintf("field %s.%s references root record %q; a schema with several roots cannot reference a root", record.Name, field.Name, targetRecord.Name),
				)
			}
		}
	}
}

// checkEnums enforces P006, P007, P008, P011, and P036 on every enum declaration.
func (v *vetState) checkEnums() {
	for index := range v.schema.Enums {
		v.checkOneEnum(&v.schema.Enums[index])
	}
}

// checkOneEnum validates a single enum declaration.
//
// Takes declaration (*schema.EnumDeclaration) which supplies the declaration.
func (v *vetState) checkOneEnum(declaration *schema.EnumDeclaration) {
	validUnderlying := declaration.Underlying.IsInteger()
	if !validUnderlying {
		v.add(
			schema.CodeInvalidEnumType,
			declaration.Position,
			fmt.Sprintf("enum %q underlying type %s must be an integer type", declaration.Name, schema.QuotedPreview(declaration.Underlying.String())),
		)
	}
	seenNames := make(map[string]struct{}, len(declaration.Values))
	if _, exists := v.enums[declaration.Name]; !exists {
		v.enums[declaration.Name] = enumDefinition{members: seenNames, underlying: declaration.Underlying}
	}
	if len(declaration.Values) == 0 {
		v.add(schema.CodeEmptyDeclaration, declaration.Position, fmt.Sprintf("enum %q must declare at least one value", declaration.Name))
		return
	}

	seenValues := make(map[int64]string, len(declaration.Values))
	for valueIndex := range declaration.Values {
		item := &declaration.Values[valueIndex]
		if !isValidIdentifier(item.Name) {
			v.add(schema.CodeInvalidIdentifier, item.Position, fmt.Sprintf("invalid enum value name %q in %q", item.Name, declaration.Name))
		} else if constant := declaration.Name + item.Name; isGoKeyword(constant) || isReservedDeclaration(constant) {
			v.add(
				schema.CodeNameCollision,
				item.Position,
				fmt.Sprintf("enum member %s.%s produces the Go constant %q, which is reserved by Go or generated code", declaration.Name, item.Name, constant),
			)
		}
		if _, exists := seenNames[item.Name]; exists {
			v.add(schema.CodeDuplicateEnum, item.Position, fmt.Sprintf("duplicate enum value name %q in %q", item.Name, declaration.Name))
		} else {
			seenNames[item.Name] = struct{}{}
		}
		if previous, exists := seenValues[item.Value]; exists {
			v.add(
				schema.CodeDuplicateEnum,
				item.Position,
				fmt.Sprintf("duplicate enum value %d on %s.%s (already used by %s)", item.Value, declaration.Name, item.Name, previous),
			)
		} else {
			seenValues[item.Value] = item.Name
		}
		if validUnderlying && !int64FitsScalar(item.Value, declaration.Underlying) {
			v.add(
				schema.CodeEnumOutOfRange,
				item.Position,
				fmt.Sprintf("enum value %s.%s = %d is out of range for %s", declaration.Name, item.Name, item.Value, declaration.Underlying.String()),
			)
		}
	}
}

// checkStructs enforces P004, P005, P008, P011, P013, P021, P026, P028, and P050.
func (v *vetState) checkStructs() {
	for index := range v.schema.Structs {
		v.checkOneStruct(&v.schema.Structs[index])
	}
}

// checkOneStruct validates fields of a single struct declaration.
//
// Takes declaration (*schema.StructDeclaration) which supplies the declaration.
func (v *vetState) checkOneStruct(declaration *schema.StructDeclaration) {
	if len(declaration.Fields) == 0 {
		v.add(schema.CodeEmptyDeclaration, declaration.Position, fmt.Sprintf("struct %q must declare at least one field", declaration.Name))
		return
	}

	seen := make(map[string]struct{}, len(declaration.Fields))
	for fieldIndex := range declaration.Fields {
		field := &declaration.Fields[fieldIndex]
		v.checkStructFieldName(declaration.Name, field, seen)
		v.checkStructFieldType(declaration.Name, field)
		if field.RawIEEE754 && !isFloatRawIEEE754Eligible(&field.Type, 0) {
			v.add(
				schema.CodeInvalidRawIEEE754,
				field.Position,
				fmt.Sprintf("@raw_ieee754 on struct field %s.%s requires a float type", declaration.Name, field.Name),
			)
		}
	}
	for _, attribute := range declaration.DuplicateAttributes {
		v.add(
			schema.CodeDuplicateAttribute,
			declaration.Position,
			fmt.Sprintf("duplicate attribute %q on struct %q", attribute, declaration.Name),
		)
	}
	v.checkStructSortedBy(declaration)
	v.checkStructPadding(declaration)
}

// checkStructSortedBy enforces P032 on a struct's @sorted_by(Field) annotation.
//
// Takes declaration (*schema.StructDeclaration) which supplies the struct declaration.
func (v *vetState) checkStructSortedBy(declaration *schema.StructDeclaration) {
	if declaration.SortedBy == "" {
		return
	}
	targetIndex := slices.IndexFunc(declaration.Fields, func(field schema.StructField) bool {
		return field.Name == declaration.SortedBy
	})
	if targetIndex < 0 {
		v.add(
			schema.CodeInvalidSortedBy,
			declaration.Position,
			fmt.Sprintf("struct %q @sorted_by(%s) references unknown field", declaration.Name, declaration.SortedBy),
		)
		return
	}
	target := &declaration.Fields[targetIndex]
	if !isOrderableSortedByType(v, &target.Type) {
		v.add(
			schema.CodeInvalidSortedBy,
			target.Position,
			fmt.Sprintf("struct %q @sorted_by(%s) field type %s is not orderable in v1", declaration.Name, declaration.SortedBy, schema.QuotedPreview(target.Type.String())),
		)
	}
}

// checkStructPadding emits P050 when reordering struct fields reduces wire size.
//
// Takes declaration (*schema.StructDeclaration) which supplies the declaration.
func (v *vetState) checkStructPadding(declaration *schema.StructDeclaration) {
	if len(declaration.Fields) < 2 || declaration.Size == 0 || declaration.Alignment == 0 {
		return
	}
	for fieldIndex := range declaration.Fields {
		if declaration.Fields[fieldIndex].Alignment == 0 {
			return
		}
	}
	optimalSize := optimalStructWireSize(declaration.Fields)
	if optimalSize > 0 && optimalSize < declaration.Size {
		v.addWarning(
			schema.CodeStructPadding,
			declaration.Position,
			fmt.Sprintf(
				"struct %q has %d bytes of avoidable wire padding (size %d bytes; reordering fields reduces it to %d bytes)",
				declaration.Name,
				declaration.Size-optimalSize,
				declaration.Size,
				optimalSize,
			),
		)
	}
}

// checkStructFieldName validates naming, duplicates, and collisions on a struct field.
//
// Takes structName (string) which names the containing struct.
// Takes field (*schema.StructField) which supplies the field declaration.
// Takes seen (map[string]struct{}) which tracks previously declared names.
func (v *vetState) checkStructFieldName(
	structName string,
	field *schema.StructField,
	seen map[string]struct{},
) {
	if !isValidIdentifier(field.Name) {
		v.add(schema.CodeInvalidIdentifier, field.Position, fmt.Sprintf("invalid struct field name %q in %q", field.Name, structName))
	}
	if _, exists := seen[field.Name]; exists {
		v.add(schema.CodeDuplicateField, field.Position, fmt.Sprintf("duplicate field %q in struct %q", field.Name, structName))
	} else {
		seen[field.Name] = struct{}{}
	}
	if isReservedStructMethodName(schema.ExportGoName(field.Name)) {
		v.add(
			schema.CodeNameCollision,
			field.Position,
			fmt.Sprintf("struct field %s.%s collides with a generated method name", structName, field.Name),
		)
	}
}

// checkStructFieldType checks field inlineability, type references and array bounds.
//
// Takes structName (string) which names the containing struct.
// Takes field (*schema.StructField) which supplies the field declaration.
func (v *vetState) checkStructFieldType(structName string, field *schema.StructField) {
	if field.Type.Optional {
		v.add(
			schema.CodeInvalidStructField,
			field.Position,
			fmt.Sprintf("struct field %s.%s cannot be optional", structName, field.Name),
		)
	}
	switch field.Type.Kind {
	case schema.TypeScalar:
		if field.Type.Scalar == schema.ScalarNone {
			v.add(schema.CodeUnknownType, field.Position, fmt.Sprintf("struct field %s.%s has unknown scalar type", structName, field.Name))
		}
	case schema.TypeNamed:
		v.checkStructNamedField(structName, field)
	case schema.TypeArray:
		checkArrayType(v, &field.Type, field.Position, 0)
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
		v.add(
			schema.CodeInvalidStructField,
			field.Position,
			fmt.Sprintf("struct field %s.%s has non-inlineable type %s", structName, field.Name, schema.QuotedPreview(field.Type.String())),
		)
	default:
		v.add(
			schema.CodeInvalidStructField,
			field.Position,
			fmt.Sprintf("struct field %s.%s has unsupported type kind", structName, field.Name),
		)
	}
}

// checkStructNamedField checks whether a named struct field refers to an enum or struct.
//
// Takes structName (string) which names the containing struct.
// Takes field (*schema.StructField) which supplies the field declaration.
func (v *vetState) checkStructNamedField(structName string, field *schema.StructField) {
	target := field.Type.Name
	if _, ok := v.enums[target]; ok {
		return
	}
	if _, ok := v.structNames[target]; ok {
		return
	}
	if _, ok := v.recordNames[target]; ok {
		v.add(
			schema.CodeInvalidStructField,
			field.Position,
			fmt.Sprintf("struct field %s.%s cannot embed record %q inline", structName, field.Name, target),
		)
		return
	}
	if _, ok := v.unionNames[target]; ok {
		v.add(
			schema.CodeInvalidStructField,
			field.Position,
			fmt.Sprintf("struct field %s.%s cannot embed union %q inline", structName, field.Name, target),
		)
		return
	}
	v.add(
		schema.CodeUnknownType,
		field.Position,
		fmt.Sprintf("struct field %s.%s references unknown type %q", structName, field.Name, target),
	)
}

// checkStructCycles enforces P027 by running a 3-colour DFS over struct fields.
func (v *vetState) checkStructCycles() {
	if len(v.schema.Structs) == 0 {
		return
	}
	state := make([]uint8, len(v.schema.Structs))
	for index := range v.schema.Structs {
		if state[index] == structVisitUnseen {
			v.visitStructCycle(index, state)
		}
	}
}

// visitStructCycle performs DFS from struct index to detect value containment cycles.
//
// Takes index (int) which selects the struct declaration.
// Takes state ([]uint8) which tracks struct visits for cycle detection.
func (v *vetState) visitStructCycle(index int, state []uint8) {
	state[index] = structVisitActive
	declaration := &v.schema.Structs[index]
	for fieldIndex := range declaration.Fields {
		field := &declaration.Fields[fieldIndex]
		targetName, ok := unwrapInlineNamedTarget(&field.Type, 0)
		if !ok {
			continue
		}
		targetIndex, isStruct := v.structNames[targetName]
		if !isStruct {
			continue
		}
		switch state[targetIndex] {
		case structVisitActive:
			v.add(
				schema.CodeCyclicStruct,
				field.Position,
				fmt.Sprintf("cyclic struct containment between %q and %q", declaration.Name, targetName),
			)
		case structVisitUnseen:
			v.visitStructCycle(targetIndex, state)
		case structVisitDone:
		}
	}
	state[index] = structVisitDone
}

// checkUnions enforces P004, P005, P008, P011, P029, P030, and P031 on unions.
func (v *vetState) checkUnions() {
	for index := range v.schema.Unions {
		v.checkOneUnion(&v.schema.Unions[index])
	}
}

// checkOneUnion validates all variants of a single union declaration.
//
// Takes declaration (*schema.UnionDeclaration) which supplies the declaration.
func (v *vetState) checkOneUnion(declaration *schema.UnionDeclaration) {
	if len(declaration.Variants) == 0 {
		v.add(schema.CodeEmptyDeclaration, declaration.Position, fmt.Sprintf("union %q must declare at least one variant", declaration.Name))
		return
	}

	seenNames := make(map[string]struct{}, len(declaration.Variants))
	seenTags := make(map[uint8]string, len(declaration.Variants))
	ownedTargets := make(map[string]string, len(declaration.Variants))

	for variantIndex := range declaration.Variants {
		variant := &declaration.Variants[variantIndex]
		v.checkUnionVariantMetadata(declaration.Name, variant, seenNames, seenTags)
		v.checkUnionVariantPayload(declaration.Name, variant, ownedTargets)
	}
}

// checkUnionVariantMetadata checks variant names and numeric tags for conflicts.
//
// Takes unionName (string) which names the containing union.
// Takes variant (*schema.UnionVariant) which supplies the union variant.
// Takes seenNames (map[string]struct{}) which tracks earlier member names.
// Takes seenTags (map[uint8]string) which tracks earlier union tags.
func (v *vetState) checkUnionVariantMetadata(
	unionName string,
	variant *schema.UnionVariant,
	seenNames map[string]struct{},
	seenTags map[uint8]string,
) {
	if !isValidIdentifier(variant.Name) {
		v.add(schema.CodeInvalidIdentifier, variant.Position, fmt.Sprintf("invalid union variant name %q in %q", variant.Name, unionName))
	}
	if _, exists := seenNames[variant.Name]; exists {
		v.add(schema.CodeDuplicateField, variant.Position, fmt.Sprintf("duplicate variant %q in union %q", variant.Name, unionName))
	} else {
		seenNames[variant.Name] = struct{}{}
	}
	if variant.Tag == 0 {
		v.add(
			schema.CodeInvalidUnionTag,
			variant.Position,
			fmt.Sprintf("union variant %s.%s cannot use reserved tag 0", unionName, variant.Name),
		)
		return
	}
	if previous, exists := seenTags[variant.Tag]; exists {
		v.add(
			schema.CodeInvalidUnionTag,
			variant.Position,
			fmt.Sprintf("union variant %s.%s duplicates tag %d used by %s", unionName, variant.Name, variant.Tag, previous),
		)
		return
	}
	seenTags[variant.Tag] = variant.Name
}

// checkUnionVariantPayload validates a union variant's payload type (P004, P030, P031).
//
// Takes unionName (string) which names the containing union.
// Takes variant (*schema.UnionVariant) which supplies the union variant.
// Takes ownedTargets (map[string]string) which maps owned records to the variants
// referencing them.
func (v *vetState) checkUnionVariantPayload(
	unionName string,
	variant *schema.UnionVariant,
	ownedTargets map[string]string,
) {
	if variant.Payload == nil {
		return
	}
	payload := variant.Payload
	if payload.Optional {
		v.add(
			schema.CodeInvalidUnionPayload,
			variant.Position,
			fmt.Sprintf("union variant %s.%s payload cannot be optional", unionName, variant.Name),
		)
		return
	}
	switch payload.Kind {
	case schema.TypeScalar:
		if payload.Scalar == schema.ScalarNone {
			v.add(schema.CodeUnknownType, variant.Position, fmt.Sprintf("union variant %s.%s has unknown scalar payload", unionName, variant.Name))
			return
		}
		if !payload.Scalar.InlineUnionCapable() {
			v.add(
				schema.CodeInvalidUnionPayload,
				variant.Position,
				fmt.Sprintf("union variant %s.%s scalar %q exceeds 4-byte inline payload limit", unionName, variant.Name, payload.Scalar.String()),
			)
		}
	case schema.TypeString, schema.TypeBytes, schema.TypeValue:
	case schema.TypeNamed:
		v.checkNamedUnionPayload(unionName, variant, payload.Name, ownedTargets)
	case schema.TypeArray, schema.TypeSlice, schema.TypeMap:
		v.add(
			schema.CodeInvalidUnionPayload,
			variant.Position,
			fmt.Sprintf("union variant %s.%s payload %s is not allowed in v1", unionName, variant.Name, schema.QuotedPreview(payload.String())),
		)
	default:
		v.add(
			schema.CodeInvalidUnionPayload,
			variant.Position,
			fmt.Sprintf("union variant %s.%s has unsupported payload kind", unionName, variant.Name),
		)
	}
}

// checkNamedUnionPayload validates an enum or record payload on a union variant.
//
// Takes unionName (string) which names the containing union.
// Takes variant (*schema.UnionVariant) which supplies the union variant.
// Takes targetName (string) which identifies the referenced declaration.
// Takes ownedTargets (map[string]string) which maps owned records to the variants
// referencing them.
func (v *vetState) checkNamedUnionPayload(
	unionName string,
	variant *schema.UnionVariant,
	targetName string,
	ownedTargets map[string]string,
) {
	if enum, ok := v.enums[targetName]; ok {
		if enum.underlying.IsInteger() && !enum.underlying.InlineUnionCapable() {
			v.add(
				schema.CodeInvalidUnionPayload,
				variant.Position,
				fmt.Sprintf("union variant %s.%s enum %q exceeds 4-byte inline payload limit", unionName, variant.Name, targetName),
			)
		}
		return
	}
	if recordIndex, ok := v.recordNames[targetName]; ok {
		targetRecord := &v.schema.Records[recordIndex]
		if targetRecord.Graph == schema.GraphOwned {
			if previous, exists := ownedTargets[targetName]; exists {
				v.add(
					schema.CodeAmbiguousUnionOwner,
					variant.Position,
					fmt.Sprintf("union %s variants %q and %q both own record %q", unionName, previous, variant.Name, targetName),
				)
			} else {
				ownedTargets[targetName] = variant.Name
			}
		}
		return
	}
	if _, ok := v.structNames[targetName]; ok {
		v.add(
			schema.CodeInvalidUnionPayload,
			variant.Position,
			fmt.Sprintf("union variant %s.%s cannot hold struct %q directly", unionName, variant.Name, targetName),
		)
		return
	}
	if _, ok := v.unionNames[targetName]; ok {
		v.add(
			schema.CodeInvalidUnionPayload,
			variant.Position,
			fmt.Sprintf("union variant %s.%s cannot hold nested union %q", unionName, variant.Name, targetName),
		)
		return
	}
	v.add(
		schema.CodeUnknownType,
		variant.Position,
		fmt.Sprintf("union variant %s.%s references unknown type %q", unionName, variant.Name, targetName),
	)
}

// Vet checks schema semantics and wire layout. An unresolved schema requires exclusive
// access because Vet resolves the layout in place.
//
// Takes definition (*schema.Schema) which supplies the schema.
//
// Returns []schema.Diagnostic which lists errors and warnings in reporting order.
func Vet(definition *schema.Schema) []schema.Diagnostic {
	return vetInBackground(definition)
}

// VetContext checks wire layout and schema semantics.
//
// An unresolved schema requires exclusive access. Discard the schema if cancellation
// interrupts resolution.
//
// Takes definition (*schema.Schema) which supplies the schema.
//
// Returns []schema.Diagnostic which lists errors and warnings in reporting order.
// Returns error which reports cancellation and its cause.
func VetContext(ctx context.Context, definition *schema.Schema) ([]schema.Diagnostic, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if definition == nil {
		return []schema.Diagnostic{
			{
				Code:     schema.CodeNilSchema,
				Message:  "schema is nil",
				Position: schema.Position{},
				Severity: schema.SeverityError,
			},
		}, nil
	}
	if !definition.Resolved {
		if _, err := schema.ResolveContext(ctx, definition); err != nil {
			return nil, err
		}
	}
	limit := definition.MaxDiagnostics
	if limit <= 0 {
		limit = schema.DefaultMaxDiagnostics
	}
	for _, issue := range definition.ResolutionDiagnostics {
		if issue.Code == schema.CodeLimit {
			return []schema.Diagnostic{issue}, nil
		}
	}

	state := vetState{
		limit:            limit,
		mapNames:         make(map[string]int),
		schema:           definition,
		seen:             make(map[diagnosticKey]struct{}),
		declarationNames: make(map[string]struct{}, len(definition.Enums)+len(definition.Structs)+len(definition.Unions)+len(definition.Records)),
		enums:            make(map[string]enumDefinition, len(definition.Enums)),
		structNames:      make(map[string]int, len(definition.Structs)),
		unionNames:       make(map[string]int, len(definition.Unions)),
		recordNames:      make(map[string]int, len(definition.Records)),
		diagnostics:      nil,
	}
	if err := state.checkAll(ctx); err != nil {
		return nil, err
	}
	if len(definition.ResolutionDiagnostics) > 0 && !slices.ContainsFunc(state.diagnostics, func(item schema.Diagnostic) bool { return item.Severity == schema.SeverityError }) {
		issue := definition.ResolutionDiagnostics[0]
		state.add(issue.Code, issue.Position, issue.Message)
	}
	return schema.LimitDiagnostics(state.diagnostics, limit), nil
}

// vetInBackground runs VetContext without cancellation. It is kept out of Vet so that Vet
// stays inlinable.
//
// Takes definition (*schema.Schema) which supplies the schema.
//
// Returns []schema.Diagnostic which lists the findings, or one P000 error if the run
// failed.
func vetInBackground(definition *schema.Schema) []schema.Diagnostic {
	diagnostics, err := VetContext(context.Background(), definition)
	if err != nil {
		return stoppedDiagnostics(err)
	}
	return diagnostics
}

// alignUpWire rounds value up to the next multiple of power-of-two alignment.
//
// Takes value (uint64) which supplies the unaligned offset.
// Takes alignment (uint64) which specifies the required byte alignment.
//
// Returns uint64 which gives the aligned wire offset.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-COMPAT-VET
//rocq:ensures alignment <= 1 ==> result == value claim=P-COMPAT-VET
//rocq:ensures alignment > 1 && (alignment & (alignment - 1)) == 0 ==> (result & (alignment - 1)) == 0 claim=P-COMPAT-VET
//rocq:proof rocq/proofs/compatibility/alignUpWire.v#alignUpWire_contract
func alignUpWire(value, alignment uint64) uint64 {
	if alignment <= 1 {
		return value
	}
	mask := alignment - 1
	return (value + mask) &^ mask
}

// optimalAlignedWireSizeCore computes the aligned size without sorting or allocating.
//
// Invalid alignments and totals above math.MaxUint32 produce a zero result.
//
// The calculation panics if it reaches a field without a matching alignment.
//
// Takes sizes ([]uint32) which lists field sizes in bytes.
// Takes alignments ([]uint32) which supplies one byte alignment per field.
//
// Returns uint32 which gives the aligned size in bytes when available.
// Returns bool which is false only when the fields need sorting.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:terminates claim=P-COMPAT-VET
//rocq:requires len(sizes) == len(alignments) claim=P-COMPAT-VET
//rocq:ensures len(sizes) == 0 ==> result.0 == 0 && result.1 claim=P-COMPAT-VET
//rocq:proof rocq/proofs/compatibility/optimalAlignedWireSizeCore.v#optimalAlignedWireSizeCore_contract
func optimalAlignedWireSizeCore(sizes, alignments []uint32) (uint32, bool) {
	if len(sizes) == 0 {
		return 0, true
	}
	var totalBytes uint64
	maximumAlignment := uint64(1)
	//rocq:invariant 0 <= index && index <= len(sizes)
	//rocq:decreases len(sizes) - index
	for index := range sizes {
		alignment := uint64(alignments[index])
		if alignment == 0 || (alignment&(alignment-1)) != 0 {
			return 0, true
		}
		size := uint64(sizes[index])
		if size&(alignment-1) != 0 {
			return 0, false
		}
		totalBytes += size
		if totalBytes > math.MaxUint32 {
			return 0, true
		}
		maximumAlignment = max(maximumAlignment, alignment)
	}
	aligned := alignUpWire(totalBytes, maximumAlignment)
	if aligned > math.MaxUint32 {
		return 0, true
	}
	return uint32(aligned), true
}

// optimalAlignedStructWireSize computes the aligned size without allocating when each
// field size is a multiple of its power-of-two alignment. Invalid alignments and totals
// above math.MaxUint32 produce a zero result.
//
// Takes fields ([]schema.StructField) which lists the fields in declaration order.
//
// Returns uint32 which gives the aligned size in bytes when available.
// Returns bool which is false only when the fields need sorting.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures len(fields) == 0 ==> result.0 == 0 && result.1 claim=P-COMPAT-VET
func optimalAlignedStructWireSize(fields []schema.StructField) (uint32, bool) {
	if len(fields) == 0 {
		return 0, true
	}
	if len(fields) <= maximumStackStructFields {
		var sizeBuffer [maximumStackStructFields]uint32
		var alignmentBuffer [maximumStackStructFields]uint32
		for index := range fields {
			sizeBuffer[index] = fields[index].Size
			alignmentBuffer[index] = fields[index].Alignment
		}
		return optimalAlignedWireSizeCore(sizeBuffer[:len(fields)], alignmentBuffer[:len(fields)])
	}
	var totalBytes uint64
	maximumAlignment := uint64(1)
	for index := range fields {
		alignment := uint64(fields[index].Alignment)
		if alignment == 0 || (alignment&(alignment-1)) != 0 {
			return 0, true
		}
		size := uint64(fields[index].Size)
		if size&(alignment-1) != 0 {
			return 0, false
		}
		totalBytes += size
		if totalBytes > math.MaxUint32 {
			return 0, true
		}
		maximumAlignment = max(maximumAlignment, alignment)
	}
	aligned := alignUpWire(totalBytes, maximumAlignment)
	if aligned > math.MaxUint32 {
		return 0, true
	}
	return uint32(aligned), true
}

// optimalStructWireSize computes the size for fields ordered by descending alignment and
// then by descending size.
//
// Takes fields ([]schema.StructField) which lists the fields in declaration order.
//
// Returns uint32 which gives the size in bytes or zero for invalid layouts.
//
//rocq:ensures len(fields) == 0 ==> result == 0 claim=P-COMPAT-VET
func optimalStructWireSize(fields []schema.StructField) uint32 {
	if size, decided := optimalAlignedStructWireSize(fields); decided {
		return size
	}
	pairs := make([]structFieldLayout, len(fields))
	maximumAlignment := uint64(1)
	for index := range fields {
		alignment := uint64(fields[index].Alignment)
		if alignment == 0 || (alignment&(alignment-1)) != 0 {
			return 0
		}
		pairs[index] = structFieldLayout{
			size:      fields[index].Size,
			alignment: fields[index].Alignment,
		}
		maximumAlignment = max(maximumAlignment, alignment)
	}
	slices.SortStableFunc(pairs, func(left, right structFieldLayout) int {
		return cmp.Or(cmp.Compare(right.alignment, left.alignment), cmp.Compare(right.size, left.size))
	})
	var cursor uint64
	for index := range pairs {
		aligned := alignUpWire(cursor, uint64(pairs[index].alignment))
		if aligned > math.MaxUint32 {
			return 0
		}
		cursor = aligned + uint64(pairs[index].size)
		if cursor > math.MaxUint32 {
			return 0
		}
	}
	total := alignUpWire(cursor, maximumAlignment)
	if total > math.MaxUint32 {
		return 0
	}
	return uint32(total)
}

// reservedDeclarationReason explains why a valid identifier cannot name a declaration.
//
// Takes name (string) which is a valid schema identifier.
//
// Returns string which completes the sentence after the quoted name.
// Returns bool which is true when the name is reserved.
func reservedDeclarationReason(name string) (string, bool) {
	switch {
	case isGoKeyword(name):
		return "is a Go keyword", true
	case name == builtinValueTypeName:
		return "is the built-in dynamic value type", true
	case isReservedDeclaration(name):
		return "is reserved by generated Go code", true
	default:
		return "", false
	}
}
