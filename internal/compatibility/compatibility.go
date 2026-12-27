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
	"context"
	"fmt"
	"math"
	"slices"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// fastEpochBufferSize caps stack-buffered epoch prefix checks without allocating.
	fastEpochBufferSize = 8
)

// CompatibilityError describes a single schema compatibility violation between two
// revisions.
type CompatibilityError struct {
	// Code identifies the violated constraint.
	Code string

	// Message describes the finding.
	Message string

	// Subject names the affected schema item.
	Subject string
}

// String formats e for human-readable diagnostic output.
//
// Returns string which describes the incompatibility and its subject.
//
//rocq:nopanic claim=P-COMPAT-EVOLVE
//rocq:ensures len(result) > 0 claim=P-COMPAT-EVOLVE
func (e CompatibilityError) String() string {
	if e.Subject != "" {
		return fmt.Sprintf("[%s] %s: %s", e.Code, e.Subject, e.Message)
	}
	return fmt.Sprintf("[%s] %s", e.Code, e.Message)
}

// comparison retains the first compatibility errors in reporting order.
type comparison struct {
	// zeroReadable caches whether each published struct accepts an all-zero value.
	zeroReadable map[string]bool

	// issues holds the retained errors, including any omission notice.
	issues []CompatibilityError

	// limit caps the number of retained errors.
	limit int

	// omitted reports whether the final entry records further errors.
	omitted bool
}

// stopped reports whether the comparison can stop scanning declarations.
//
// Returns bool which reports cancellation or an omitted diagnostic.
func (c *comparison) stopped(ctx context.Context) bool {
	return c.omitted || ctx.Err() != nil
}

// add records a finding or replaces the last entry when another error exceeds the limit.
//
// Takes code (string) which identifies the diagnostic.
// Takes subject (string) which names the affected schema item.
// Takes message (string) which describes the incompatibility.
func (c *comparison) add(code, subject, message string) {
	if len(c.issues) < c.limit {
		c.issues = append(c.issues, CompatibilityError{Code: code, Subject: subject, Message: message})
		return
	}
	if !c.omitted && len(c.issues) > 0 {
		c.issues[len(c.issues)-1] = CompatibilityError{
			Code: schema.CodeLimit, Subject: "schema", Message: fmt.Sprintf("diagnostic limit %d exceeded, further diagnostics omitted", c.limit),
		}
	}
	c.omitted = true
}

// resolvePair checks both layouts and records the first diagnostic from each unresolved
// schema.
//
// Takes oldSchema (*schema.Schema) which supplies the published schema.
// Takes newSchema (*schema.Schema) which supplies the proposed schema.
//
// Returns bool which is true when both layouts resolved.
// Returns error which reports cancellation and its cause.
func (c *comparison) resolvePair(ctx context.Context, oldSchema, newSchema *schema.Schema) (bool, error) {
	resolved := true
	for _, candidate := range []*schema.Schema{oldSchema, newSchema} {
		if !candidate.Resolved {
			if _, err := schema.ResolveContext(ctx, candidate); err != nil {
				return false, err
			}
		}
		if len(candidate.ResolutionDiagnostics) > 0 {
			issue := candidate.ResolutionDiagnostics[0]
			c.add(issue.Code, candidate.Name, "unresolved wire layout: "+issue.Message)
			resolved = false
		}
	}
	return resolved, nil
}

// checkVectorsCompatibility verifies the layout and target of every existing vector.
//
// Takes previous (*schema.Schema) which supplies the earlier schema.
// Takes current (*schema.Schema) which supplies the proposed schema.
func (c *comparison) checkVectorsCompatibility(ctx context.Context, previous, current *schema.Schema) {
	for index := range previous.Sections {
		if c.stopped(ctx) {
			return
		}
		previousSection := &previous.Sections[index]
		if previousSection.Kind != schema.SectionKindFixedVector {
			continue
		}
		next, ok := current.SectionByID(previousSection.SectionID)
		if !ok ||
			next.Kind != previousSection.Kind ||
			next.OwnerField != previousSection.OwnerField ||
			next.OwnerRecord != previousSection.OwnerRecord ||
			next.Stride != previousSection.Stride ||
			next.ReferenceTargetSectionID != previousSection.ReferenceTargetSectionID ||
			next.IsReferenceVector != previousSection.IsReferenceVector ||
			next.ElementRawIEEE754 != previousSection.ElementRawIEEE754 ||
			!typeExpressionEqual(previousSection.ElementType, next.ElementType, 0) {
			c.add(schema.CodeFieldChanged, previousSection.Name, "vector section changed or was removed")
		}
	}
}

// checkSchemaIdentity enforces P080 (package and primary root name), P081
// (SchemaCompatibilityID) and P091 (root set).
//
// Takes oldSchema (*schema.Schema) which supplies the published schema.
// Takes newSchema (*schema.Schema) which supplies the proposed schema.
func (c *comparison) checkSchemaIdentity(oldSchema, newSchema *schema.Schema) {
	if oldSchema.Package != newSchema.Package {
		c.add(
			schema.CodeIdentityChanged,
			"package",
			fmt.Sprintf("package name changed from %q to %q", oldSchema.Package, newSchema.Package),
		)
	}

	oldRoot, oldHasRoot := oldSchema.RootRecord()
	newRoot, newHasRoot := newSchema.RootRecord()
	switch {
	case oldHasRoot != newHasRoot:
		c.add(schema.CodeIdentityChanged, "root", "root record presence changed")
	case oldHasRoot && oldRoot.Name != newRoot.Name:
		c.add(
			schema.CodeIdentityChanged,
			"root",
			fmt.Sprintf("root record changed from %q to %q", oldRoot.Name, newRoot.Name),
		)
	}

	c.checkRootSet(oldSchema, newSchema)

	if oldSchema.UsesValue {
		if !newSchema.UsesValue ||
			newSchema.ValueNodeSectionID != oldSchema.ValueNodeSectionID ||
			newSchema.ValueMapSectionID != oldSchema.ValueMapSectionID {
			c.add(
				schema.CodeFieldChanged,
				"value",
				fmt.Sprintf(
					"dynamic value section IDs changed from (%d, %d) to (%d, %d)",
					oldSchema.ValueNodeSectionID, oldSchema.ValueMapSectionID,
					newSchema.ValueNodeSectionID, newSchema.ValueMapSectionID,
				),
			)
		}
	}

	if oldSchema.CompatibilityID != newSchema.CompatibilityID {
		c.add(
			schema.CodeCompatibilityIDChanged,
			"schemaCompatibilityID",
			fmt.Sprintf("schemaCompatibilityID changed from 0x%016x to 0x%016x", oldSchema.CompatibilityID, newSchema.CompatibilityID),
		)
	}
}

// checkRootSet enforces P091 on the roots of a schema with one or more roots.
//
// Published records must keep their root status. A new root must declare a record-level
// @since(N) so the epoch-zero compatibility ID excludes the root and records reachable
// only through it. The fingerprint still covers every root.
//
// Takes oldSchema (*schema.Schema) which supplies the published schema.
// Takes newSchema (*schema.Schema) which supplies the proposed schema.
func (c *comparison) checkRootSet(oldSchema, newSchema *schema.Schema) {
	for _, oldRoot := range oldSchema.RootRecords() {
		newRecord, ok := newSchema.RecordByName(oldRoot.Name)
		if !ok || !newRecord.IsRoot {
			c.add(schema.CodeRootSetChanged, oldRoot.Name, fmt.Sprintf("root record %q is no longer a root", oldRoot.Name))
		}
	}
	for _, newRoot := range newSchema.RootRecords() {
		oldRecord, existed := oldSchema.RecordByName(newRoot.Name)
		switch {
		case existed && !oldRecord.IsRoot:
			c.add(schema.CodeRootSetChanged, newRoot.Name, fmt.Sprintf("existing record %q cannot become a root", newRoot.Name))
		case !existed && newRoot.Since == 0:
			c.add(schema.CodeRootSetChanged, newRoot.Name, fmt.Sprintf("new root record %q must declare a record level @since(N)", newRoot.Name))
		}
	}
}

// checkStructsCompatibility enforces P082 on every struct present in oldSchema.
//
// Takes oldSchema (*schema.Schema) which supplies the published schema.
// Takes newSchema (*schema.Schema) which supplies the proposed schema.
func (c *comparison) checkStructsCompatibility(ctx context.Context, oldSchema, newSchema *schema.Schema) {
	for index := range oldSchema.Structs {
		if c.stopped(ctx) {
			return
		}
		oldStruct := &oldSchema.Structs[index]
		newStruct, ok := newSchema.StructByName(oldStruct.Name)
		if !ok {
			c.add(
				schema.CodeStructChanged,
				oldStruct.Name,
				fmt.Sprintf("existing struct %q was removed", oldStruct.Name),
			)
			continue
		}
		c.checkOneStructCompatibility(ctx, oldStruct, newStruct)
	}
}

// checkOneStructCompatibility checks exact binary layout stability of a single struct.
//
// Takes oldStruct (*schema.StructDeclaration) which supplies the published struct.
// Takes newStruct (*schema.StructDeclaration) which supplies the proposed struct.
func (c *comparison) checkOneStructCompatibility(ctx context.Context, oldStruct, newStruct *schema.StructDeclaration) {
	if oldStruct.SortedBy != newStruct.SortedBy {
		c.add(
			schema.CodeStructChanged,
			oldStruct.Name,
			fmt.Sprintf("struct %q @sorted_by changed from %q to %q", oldStruct.Name, oldStruct.SortedBy, newStruct.SortedBy),
		)
	}
	if oldStruct.Size != newStruct.Size || oldStruct.Alignment != newStruct.Alignment {
		c.add(
			schema.CodeStructChanged,
			oldStruct.Name,
			fmt.Sprintf(
				"struct %q layout changed from size=%d align=%d to size=%d align=%d",
				oldStruct.Name,
				oldStruct.Size,
				oldStruct.Alignment,
				newStruct.Size,
				newStruct.Alignment,
			),
		)
	}
	if len(oldStruct.Fields) != len(newStruct.Fields) {
		c.add(
			schema.CodeStructChanged,
			oldStruct.Name,
			fmt.Sprintf("struct %q field count changed from %d to %d", oldStruct.Name, len(oldStruct.Fields), len(newStruct.Fields)),
		)
	}

	shared := min(len(oldStruct.Fields), len(newStruct.Fields))
	for fieldIndex := range shared {
		if c.stopped(ctx) {
			return
		}
		oldField := &oldStruct.Fields[fieldIndex]
		newField := &newStruct.Fields[fieldIndex]
		if !structFieldsEqual(oldField, newField) {
			c.add(
				schema.CodeStructChanged,
				oldStruct.Name+"."+oldField.Name,
				fmt.Sprintf("struct field %s.%s changed name, type, offset, alignment, or @raw_ieee754", oldStruct.Name, oldField.Name),
			)
		}
	}
}

// checkEnumsCompatibility enforces P083 on every enum present in oldSchema.
//
// Takes oldSchema (*schema.Schema) which supplies the published schema.
// Takes newSchema (*schema.Schema) which supplies the proposed schema.
func (c *comparison) checkEnumsCompatibility(ctx context.Context, oldSchema, newSchema *schema.Schema) {
	for index := range oldSchema.Enums {
		if c.stopped(ctx) {
			return
		}
		oldEnum := &oldSchema.Enums[index]
		newEnum, ok := newSchema.EnumByName(oldEnum.Name)
		if !ok {
			c.add(
				schema.CodeEnumChanged,
				oldEnum.Name,
				fmt.Sprintf("existing enum %q was removed", oldEnum.Name),
			)
			continue
		}
		c.checkOneEnumCompatibility(ctx, oldEnum, newEnum)
	}
}

// checkOneEnumCompatibility validates underlying type, @open policy, and members of one
// enum.
//
// Takes oldEnum (*schema.EnumDeclaration) which supplies the published enum.
// Takes newEnum (*schema.EnumDeclaration) which supplies the proposed enum.
func (c *comparison) checkOneEnumCompatibility(ctx context.Context, oldEnum, newEnum *schema.EnumDeclaration) {
	if oldEnum.Underlying != newEnum.Underlying {
		c.add(
			schema.CodeEnumChanged,
			oldEnum.Name,
			fmt.Sprintf("enum %q underlying type changed from %s to %s", oldEnum.Name, oldEnum.Underlying.String(), newEnum.Underlying.String()),
		)
	}
	if oldEnum.Open && !newEnum.Open {
		c.add(
			schema.CodeEnumChanged,
			oldEnum.Name,
			fmt.Sprintf("enum %q dropped @open annotation", oldEnum.Name),
		)
	}

	newValues := make(map[string]int64, len(newEnum.Values))
	for index := range newEnum.Values {
		if c.stopped(ctx) {
			return
		}
		newValues[newEnum.Values[index].Name] = newEnum.Values[index].Value
	}

	oldValues := make(map[string]int64, len(oldEnum.Values))
	for index := range oldEnum.Values {
		if c.stopped(ctx) {
			return
		}
		oldValue := &oldEnum.Values[index]
		oldValues[oldValue.Name] = oldValue.Value
		newValue, exists := newValues[oldValue.Name]
		if !exists {
			c.add(
				schema.CodeEnumChanged,
				oldEnum.Name+"."+oldValue.Name,
				fmt.Sprintf("enum value %s.%s was removed", oldEnum.Name, oldValue.Name),
			)
			continue
		}
		if newValue != oldValue.Value {
			c.add(
				schema.CodeEnumChanged,
				oldEnum.Name+"."+oldValue.Name,
				fmt.Sprintf("enum value %s.%s changed from %d to %d", oldEnum.Name, oldValue.Name, oldValue.Value, newValue),
			)
		}
	}

	if !oldEnum.Open && !c.stopped(ctx) {
		c.checkClosedEnumAdditions(ctx, newEnum, oldValues)
	}
}

// checkClosedEnumAdditions rejects new names in a published closed enum.
//
// Takes newEnum (*schema.EnumDeclaration) which supplies the proposed values.
// Takes oldValues (map[string]int64) which indexes published values by name.
func (c *comparison) checkClosedEnumAdditions(ctx context.Context, newEnum *schema.EnumDeclaration, oldValues map[string]int64) {
	for index := range newEnum.Values {
		if c.stopped(ctx) {
			return
		}
		newValue := &newEnum.Values[index]
		if _, exists := oldValues[newValue.Name]; !exists {
			c.add(
				schema.CodeEnumChanged,
				newEnum.Name+"."+newValue.Name,
				fmt.Sprintf("cannot add value %s.%s to closed enum %q", newEnum.Name, newValue.Name, newEnum.Name),
			)
		}
	}
}

// checkUnionsCompatibility enforces P084 on every union present in oldSchema.
//
// Takes oldSchema (*schema.Schema) which supplies the published schema.
// Takes newSchema (*schema.Schema) which supplies the proposed schema.
func (c *comparison) checkUnionsCompatibility(ctx context.Context, oldSchema, newSchema *schema.Schema) {
	for index := range oldSchema.Unions {
		if c.stopped(ctx) {
			return
		}
		oldUnion := &oldSchema.Unions[index]
		newUnion, ok := newSchema.UnionByName(oldUnion.Name)
		if !ok {
			c.add(
				schema.CodeUnionChanged,
				oldUnion.Name,
				fmt.Sprintf("existing union %q was removed", oldUnion.Name),
			)
			continue
		}
		c.checkOneUnionCompatibility(ctx, oldUnion, newUnion)
	}
}

// checkOneUnionCompatibility verifies that union variants are strictly unchanged in v1.
//
// Takes oldUnion (*schema.UnionDeclaration) which supplies the published union.
// Takes newUnion (*schema.UnionDeclaration) which supplies the proposed union.
func (c *comparison) checkOneUnionCompatibility(ctx context.Context, oldUnion, newUnion *schema.UnionDeclaration) {
	newByName := make(map[string]*schema.UnionVariant, len(newUnion.Variants))
	for index := range newUnion.Variants {
		if c.stopped(ctx) {
			return
		}
		variant := &newUnion.Variants[index]
		newByName[variant.Name] = variant
	}

	oldNames := make(map[string]struct{}, len(oldUnion.Variants))
	for index := range oldUnion.Variants {
		if c.stopped(ctx) {
			return
		}
		oldVariant := &oldUnion.Variants[index]
		oldNames[oldVariant.Name] = struct{}{}
		newVariant, exists := newByName[oldVariant.Name]
		if !exists {
			c.add(
				schema.CodeUnionChanged,
				oldUnion.Name+"."+oldVariant.Name,
				fmt.Sprintf("union variant %s.%s was removed", oldUnion.Name, oldVariant.Name),
			)
			continue
		}
		if !unionVariantsEqual(oldVariant, newVariant) {
			c.add(
				schema.CodeUnionChanged,
				oldUnion.Name+"."+oldVariant.Name,
				fmt.Sprintf("union variant %s.%s changed tag or payload", oldUnion.Name, oldVariant.Name),
			)
		}
	}

	for index := range newUnion.Variants {
		if c.stopped(ctx) {
			return
		}
		newVariant := &newUnion.Variants[index]
		if _, exists := oldNames[newVariant.Name]; !exists {
			c.add(
				schema.CodeUnionChanged,
				oldUnion.Name+"."+newVariant.Name,
				fmt.Sprintf("cannot add variant %s.%s to closed v1 union %q", oldUnion.Name, newVariant.Name, oldUnion.Name),
			)
		}
	}
}

// checkRecordsCompatibility checks published records for removal, changes to the wire
// contract or reassigned logical digest IDs.
//
// Takes oldSchema (*schema.Schema) which supplies the published schema.
// Takes newSchema (*schema.Schema) which supplies the proposed schema.
func (c *comparison) checkRecordsCompatibility(ctx context.Context, oldSchema, newSchema *schema.Schema) {
	for index := range oldSchema.Records {
		if c.stopped(ctx) {
			return
		}
		oldRecord := &oldSchema.Records[index]
		newRecord, ok := newSchema.RecordByName(oldRecord.Name)
		if !ok {
			c.add(
				schema.CodeRecordSectionChanged,
				oldRecord.Name,
				fmt.Sprintf("existing record %q was removed", oldRecord.Name),
			)
			continue
		}
		c.checkOneRecordCompatibility(ctx, oldSchema, newSchema, oldRecord, newRecord)
	}
}

// checkOneRecordCompatibility checks the section ID, graph policy, sort key, fields and
// epoch strides.
//
// Takes oldSchema (*schema.Schema) which supplies the published schema.
// Takes newSchema (*schema.Schema) which supplies the proposed schema.
// Takes oldRecord (*schema.RecordDeclaration) which supplies the published record.
// Takes newRecord (*schema.RecordDeclaration) which supplies the proposed record.
func (c *comparison) checkOneRecordCompatibility(ctx context.Context, oldSchema, newSchema *schema.Schema, oldRecord, newRecord *schema.RecordDeclaration) {
	if oldRecord.SectionID != newRecord.SectionID {
		c.add(
			schema.CodeRecordSectionChanged,
			oldRecord.Name,
			fmt.Sprintf("record %q SectionID changed from %d to %d", oldRecord.Name, oldRecord.SectionID, newRecord.SectionID),
		)
	}
	if oldRecord.Graph != newRecord.Graph {
		c.add(
			schema.CodeRecordPolicyChanged,
			oldRecord.Name,
			fmt.Sprintf("record %q GraphKind changed from %s to %s", oldRecord.Name, oldRecord.Graph.String(), newRecord.Graph.String()),
		)
	}
	if oldRecord.SortedBy != newRecord.SortedBy {
		c.add(
			schema.CodeRecordPolicyChanged,
			oldRecord.Name,
			fmt.Sprintf("record %q @sorted_by changed from %q to %q", oldRecord.Name, oldRecord.SortedBy, newRecord.SortedBy),
		)
	}

	c.checkRecordFieldsCompatibility(ctx, oldSchema, newSchema, oldRecord, newRecord)
	c.checkRecordEpochsCompatibility(ctx, oldRecord, newRecord)
}

// checkExistingRecordField checks one published record field against its proposed version.
//
// Only the first problem of a field is reported.
//
// Takes oldSchema (*schema.Schema) which supplies the published schema.
// Takes oldRecord (*schema.RecordDeclaration) which supplies the published record.
// Takes oldField (*schema.FieldDeclaration) which supplies the published field.
// Takes newField (*schema.FieldDeclaration) which supplies the proposed field, or is nil
// when the field was deleted.
// Takes oldID (uint64) which gives the published logical digest ID.
// Takes newID (uint64) which gives the proposed logical digest ID.
func (c *comparison) checkExistingRecordField(
	ctx context.Context,
	oldSchema *schema.Schema,
	oldRecord *schema.RecordDeclaration,
	oldField, newField *schema.FieldDeclaration,
	oldID, newID uint64,
) {
	target := oldRecord.Name + "." + oldField.Name
	switch {
	case newField == nil:
		c.add(schema.CodeFieldDeleted, target, fmt.Sprintf("field %s was deleted instead of marked deprecated", target))
	case !recordFieldsWireCompatible(oldField, newField):
		c.add(schema.CodeFieldChanged, target, fmt.Sprintf("field %s changed epoch, offset, width, alignment, type, bitmask, @nullable, @raw_ieee754, or default", target))
	case oldField.Deprecated && !newField.Deprecated:
		c.add(schema.CodeFieldChanged, target, fmt.Sprintf("deprecated field %s cannot be un-deprecated", target))
	case newField.Deprecated && !oldField.Deprecated && !c.zeroValueReadable(ctx, oldSchema, &oldField.Type, 0):
		c.add(
			schema.CodeFieldZeroUnreadable,
			target,
			fmt.Sprintf("field %s cannot be deprecated because older readers reject the zero value that writers leave in a deprecated field", target),
		)
	case oldID != newID:
		c.add(
			schema.CodeDigestIdentity,
			target,
			fmt.Sprintf("field %s changed its logical digest ID from %d to %d; keep the ID so that digests of existing values stay the same", target, oldID, newID),
		)
	}
}

// checkRecordFieldsCompatibility checks field removal, layout changes, additions to
// published epochs, readability of zero bytes and logical digest IDs.
//
// Writers leave deprecated fields as zero bytes. Readers also see zero for fields missing
// from older frames. P092 rejects changes that make those zeros invalid for another
// revision. P095 rejects a change to an existing field's logical digest ID.
//
// Takes oldSchema (*schema.Schema) which supplies the published schema.
// Takes newSchema (*schema.Schema) which supplies the proposed schema.
// Takes oldRecord (*schema.RecordDeclaration) which supplies the published record.
// Takes newRecord (*schema.RecordDeclaration) which supplies the proposed record.
func (c *comparison) checkRecordFieldsCompatibility(ctx context.Context, oldSchema, newSchema *schema.Schema, oldRecord, newRecord *schema.RecordDeclaration) {
	newByName := make(map[string]*schema.FieldDeclaration, len(newRecord.Fields))
	newIndex := make(map[string]int, len(newRecord.Fields))
	for index := range newRecord.Fields {
		if c.stopped(ctx) {
			return
		}
		field := &newRecord.Fields[index]
		newByName[field.Name] = field
		newIndex[field.Name] = index
	}

	oldIDs := schema.FieldDigestIDs(oldRecord)
	newIDs := schema.FieldDigestIDs(newRecord)
	oldNames := make(map[string]struct{}, len(oldRecord.Fields))
	for index := range oldRecord.Fields {
		if c.stopped(ctx) {
			return
		}
		oldField := &oldRecord.Fields[index]
		oldNames[oldField.Name] = struct{}{}
		newField := newByName[oldField.Name]
		var newID uint64
		if newField != nil {
			newID = newIDs[newIndex[oldField.Name]]
		}
		c.checkExistingRecordField(ctx, oldSchema, oldRecord, oldField, newField, oldIDs[index], newID)
	}

	c.checkNewRecordFields(ctx, newSchema, oldRecord, newRecord, oldNames)
}

// checkNewRecordFields enforces P089 and P092 on the fields a record gains.
//
// Takes newSchema (*schema.Schema) which supplies the proposed schema.
// Takes oldRecord (*schema.RecordDeclaration) which supplies the published record.
// Takes newRecord (*schema.RecordDeclaration) which supplies the proposed record.
// Takes oldNames (map[string]struct{}) which holds the published field names.
func (c *comparison) checkNewRecordFields(ctx context.Context, newSchema *schema.Schema, oldRecord, newRecord *schema.RecordDeclaration, oldNames map[string]struct{}) {
	lastPublishedEpoch := maximumRecordEpoch(oldRecord)
	for index := range newRecord.Fields {
		if c.stopped(ctx) {
			return
		}
		newField := &newRecord.Fields[index]
		if _, exists := oldNames[newField.Name]; exists {
			continue
		}
		if newField.Since <= lastPublishedEpoch {
			c.add(
				schema.CodePublishedEpochAdded,
				oldRecord.Name+"."+newField.Name,
				fmt.Sprintf("new field %s.%s added to published epoch %d (must be > %d)", oldRecord.Name, newField.Name, newField.Since, lastPublishedEpoch),
			)
		}
		if !newField.Deprecated && isRequiredRecordReference(newSchema, &newField.Type) {
			c.add(
				schema.CodeFieldZeroUnreadable,
				oldRecord.Name+"."+newField.Name,
				fmt.Sprintf("new field %s.%s must be optional because frames written before it have no record for it to reference", oldRecord.Name, newField.Name),
			)
		}
	}
}

// checkRecordEpochsCompatibility enforces P090 on every existing epoch stride.
//
// Takes oldRecord (*schema.RecordDeclaration) which supplies the published record.
// Takes newRecord (*schema.RecordDeclaration) which supplies the proposed record.
func (c *comparison) checkRecordEpochsCompatibility(ctx context.Context, oldRecord, newRecord *schema.RecordDeclaration) {
	if epochsPrefixFastMatch(oldRecord.Epochs, newRecord.Epochs) {
		return
	}
	for index := range oldRecord.Epochs {
		if c.stopped(ctx) {
			return
		}
		oldEpoch := &oldRecord.Epochs[index]
		if index >= len(newRecord.Epochs) {
			c.add(
				schema.CodeEpochStrideChanged,
				fmt.Sprintf("%s@epoch%d", oldRecord.Name, oldEpoch.Epoch),
				fmt.Sprintf("record %q epoch %d is missing in new schema", oldRecord.Name, oldEpoch.Epoch),
			)
			continue
		}
		newEpoch := &newRecord.Epochs[index]
		if oldEpoch.StartOffset != newEpoch.StartOffset || oldEpoch.EndOffset != newEpoch.EndOffset {
			c.add(
				schema.CodeEpochStrideChanged,
				fmt.Sprintf("%s@epoch%d", oldRecord.Name, oldEpoch.Epoch),
				fmt.Sprintf(
					"record %q epoch %d stride changed from [%d..%d) to [%d..%d)",
					oldRecord.Name,
					oldEpoch.Epoch,
					oldEpoch.StartOffset,
					oldEpoch.EndOffset,
					newEpoch.StartOffset,
					newEpoch.EndOffset,
				),
			)
		}
	}
}

// zeroValueReadable reports whether a reader accepts all zero bytes for a live field of
// the given type.
//
// Takes definition (*schema.Schema) which resolves named types and is the published
// schema for every call on c.
// Takes expression (*schema.TypeExpression) which describes the field type.
// Takes depth (int) which bounds the walk through nested structs and arrays.
//
// Returns bool which is false for a required record reference, a required union, a closed
// enum with no zero member, or a struct or array that holds one of them.
func (c *comparison) zeroValueReadable(ctx context.Context, definition *schema.Schema, expression *schema.TypeExpression, depth int) bool {
	if expression.Optional {
		return true
	}
	if depth > schema.MaximumTypeDepth {
		return false
	}
	switch expression.Kind {
	case schema.TypeArray:
		return expression.Element != nil && c.zeroValueReadable(ctx, definition, expression.Element, depth+1)
	case schema.TypeNamed:
		return c.namedZeroValueReadable(ctx, definition, expression.Name, depth)
	case schema.TypeScalar, schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
		return true
	}
	return false
}

// namedZeroValueReadable checks whether a named type accepts all-zero bytes.
//
// The cache limits the work to one visit per struct. Cancellation returns true without
// caching the result, and the caller discards the comparison.
//
// Takes definition (*schema.Schema) which resolves named types.
// Takes name (string) which names the enum, struct, union or record.
// Takes depth (int) which bounds the walk through nested structs and arrays.
//
// Returns bool which reports whether the zero value is valid.
func (c *comparison) namedZeroValueReadable(ctx context.Context, definition *schema.Schema, name string, depth int) bool {
	if enumDeclaration, ok := definition.EnumByName(name); ok {
		return enumDeclaration.Open || slices.ContainsFunc(enumDeclaration.Values, func(value schema.EnumValue) bool { return value.Value == 0 })
	}
	structDeclaration, ok := definition.StructByName(name)
	if !ok {
		return false
	}
	if readable, known := c.zeroReadable[name]; known {
		return readable
	}
	if ctx.Err() != nil {
		return true
	}
	readable := true
	for index := range structDeclaration.Fields {
		if !c.zeroValueReadable(ctx, definition, &structDeclaration.Fields[index].Type, depth+1) {
			readable = false
			break
		}
	}
	if ctx.Err() != nil {
		return true
	}
	if c.zeroReadable == nil {
		c.zeroReadable = make(map[string]bool, len(definition.Structs))
	}
	c.zeroReadable[name] = readable
	return readable
}

// Check compares the proposed schema with the published wire contract. Unresolved schemas
// require exclusive access because Check resolves their layouts in place.
//
// Takes oldSchema (*schema.Schema) which supplies the published schema.
// Takes newSchema (*schema.Schema) which supplies the proposed schema.
//
// Returns []CompatibilityError which lists incompatible changes in reporting order.
func Check(oldSchema, newSchema *schema.Schema) []CompatibilityError {
	return checkInBackground(oldSchema, newSchema)
}

// CheckContext compares the proposed schema with the published wire contract.
//
// Unresolved schemas require exclusive access. Discard a schema if cancellation
// interrupts its resolution.
//
// Takes oldSchema (*schema.Schema) which supplies the published schema.
// Takes newSchema (*schema.Schema) which supplies the proposed schema.
//
// Returns []CompatibilityError which lists incompatible changes in reporting order.
// Returns error which reports cancellation and its cause.
func CheckContext(ctx context.Context, oldSchema, newSchema *schema.Schema) ([]CompatibilityError, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if oldSchema == nil || newSchema == nil {
		return []CompatibilityError{
			{
				Code:    schema.CodeNilSchema,
				Message: "both old and new schemas must be non-nil",
				Subject: "schema",
			},
		}, nil
	}
	limit := newSchema.MaxDiagnostics
	if limit <= 0 {
		limit = oldSchema.MaxDiagnostics
	}
	if limit <= 0 {
		limit = schema.DefaultMaxDiagnostics
	}
	result := comparison{zeroReadable: nil, issues: nil, limit: limit, omitted: false}
	resolved, err := result.resolvePair(ctx, oldSchema, newSchema)
	if err != nil {
		return nil, err
	}
	if !resolved {
		return result.issues, nil
	}
	result.checkSchemaIdentity(oldSchema, newSchema)
	for _, step := range []func(context.Context, *schema.Schema, *schema.Schema){
		result.checkStructsCompatibility, result.checkEnumsCompatibility,
		result.checkUnionsCompatibility, result.checkRecordsCompatibility, result.checkVectorsCompatibility,
		result.checkClaimOrderCompatibility,
	} {
		if result.stopped(ctx) {
			break
		}
		step(ctx, oldSchema, newSchema)
	}
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	return result.issues, nil
}

// checkInBackground runs CheckContext without cancellation. It is kept out of Check so
// that Check stays inlinable.
//
// Takes oldSchema (*schema.Schema) which supplies the published schema.
// Takes newSchema (*schema.Schema) which supplies the proposed schema.
//
// Returns []CompatibilityError which lists the findings, or one P000 issue if the check
// failed.
func checkInBackground(oldSchema, newSchema *schema.Schema) []CompatibilityError {
	issues, err := CheckContext(context.Background(), oldSchema, newSchema)
	if err != nil {
		return stoppedIssues(err)
	}
	return issues
}

// stoppedIssues builds the P000 issue that Check returns when CheckContext fails.
//
// Takes err (error) which explains why the check stopped.
//
// Returns []CompatibilityError which holds one P000 issue.
func stoppedIssues(err error) []CompatibilityError {
	return []CompatibilityError{{Code: schema.CodeLimit, Message: stoppedMessage(err), Subject: "schema"}}
}

// stoppedDiagnostics builds the P000 error that Vet and VetLineage return when their
// context variant fails.
//
// Takes err (error) which explains why the run stopped.
//
// Returns []schema.Diagnostic which holds one P000 error.
func stoppedDiagnostics(err error) []schema.Diagnostic {
	return []schema.Diagnostic{{Code: schema.CodeLimit, Message: stoppedMessage(err), Position: schema.Position{}, Severity: schema.SeverityError}}
}

// stoppedMessage describes a check that ended before it finished.
//
// Takes err (error) which explains why the check stopped.
//
// Returns string which names the cause.
func stoppedMessage(err error) string {
	return "check stopped before completion: " + err.Error()
}

// structFieldsEqual reports whether two inline struct fields have identical layout.
//
// Takes left (*schema.StructField) which supplies the published field.
// Takes right (*schema.StructField) which supplies the proposed field.
//
// Returns bool which reports whether the field names, types and layouts match.
func structFieldsEqual(left, right *schema.StructField) bool {
	return left.Name == right.Name &&
		left.Offset == right.Offset &&
		left.Size == right.Size &&
		left.Alignment == right.Alignment &&
		left.RawIEEE754 == right.RawIEEE754 &&
		typeExpressionEqual(&left.Type, &right.Type, 0)
}

// unionVariantsEqual reports whether two union variants have identical tag and payload.
//
// Takes left (*schema.UnionVariant) which supplies the published variant.
// Takes right (*schema.UnionVariant) which supplies the proposed variant.
//
// Returns bool which reports whether tags, payloads and target sections match.
func unionVariantsEqual(left, right *schema.UnionVariant) bool {
	return left.Tag == right.Tag && left.TargetSectionID == right.TargetSectionID &&
		left.PayloadKind == right.PayloadKind &&
		left.PayloadSize == right.PayloadSize &&
		typeExpressionEqual(left.Payload, right.Payload, 0)
}

// recordFieldsWireCompatible reports whether an existing field kept its wire contract.
//
// Takes oldField (*schema.FieldDeclaration) which supplies the published field.
// Takes newField (*schema.FieldDeclaration) which supplies the proposed field.
//
// Returns bool which reports whether the field retains its encoding and default.
func recordFieldsWireCompatible(oldField, newField *schema.FieldDeclaration) bool {
	return oldField.Since == newField.Since && oldField.HasTargetSection == newField.HasTargetSection && oldField.TargetSectionID == newField.TargetSectionID &&
		oldField.Layout.Offset == newField.Layout.Offset &&
		oldField.Layout.Size == newField.Layout.Size &&
		oldField.Layout.Alignment == newField.Layout.Alignment &&
		oldField.Layout.HasBitmask == newField.Layout.HasBitmask &&
		oldField.Layout.BitmaskBit == newField.Layout.BitmaskBit &&
		oldField.Nullable == newField.Nullable &&
		oldField.RawIEEE754 == newField.RawIEEE754 &&
		typeExpressionEqual(&oldField.Type, &newField.Type, 0) &&
		defaultLiteralEqual(oldField.Default, newField.Default)
}

// maximumRecordEpoch returns the highest published epoch index on record.
//
// Takes record (*schema.RecordDeclaration) which supplies the record declaration.
//
// Returns uint32 which gives the last declared epoch or zero for an empty record.
func maximumRecordEpoch(record *schema.RecordDeclaration) uint32 {
	if len(record.Epochs) > 0 {
		return record.Epochs[len(record.Epochs)-1].Epoch
	}
	var maximumEpoch uint32
	for index := range record.Fields {
		maximumEpoch = max(maximumEpoch, record.Fields[index].Since)
	}
	return maximumEpoch
}

// typeExpressionEqual compares type structures up to the hard type depth limit.
//
// Takes left (*schema.TypeExpression) which supplies the published type expression.
// Takes right (*schema.TypeExpression) which supplies the proposed type expression.
// Takes depth (int) which counts enclosing types.
//
// Returns bool which reports whether the type expressions match within the depth limit.
func typeExpressionEqual(left, right *schema.TypeExpression, depth int) bool {
	if left == nil || right == nil {
		return left == right
	}
	if depth > schema.MaximumTypeDepth {
		return false
	}
	return left.Kind == right.Kind &&
		left.Optional == right.Optional &&
		left.Scalar == right.Scalar &&
		left.Name == right.Name &&
		left.ArrayLength == right.ArrayLength &&
		typeExpressionEqual(left.Element, right.Element, depth+1) &&
		typeExpressionEqual(left.Key, right.Key, depth+1) &&
		typeExpressionEqual(left.Value, right.Value, depth+1)
}

// defaultLiteralEqual compares two DefaultLiteral values deterministically.
//
// Takes left (schema.DefaultLiteral) which supplies the published default.
// Takes right (schema.DefaultLiteral) which supplies the proposed default.
//
// Returns bool which reports whether defaults match, comparing floats by bit pattern.
func defaultLiteralEqual(left, right schema.DefaultLiteral) bool {
	if left.Kind != right.Kind {
		return false
	}
	switch left.Kind {
	case schema.DefaultNone:
		return true
	case schema.DefaultBool:
		return left.BoolValue == right.BoolValue
	case schema.DefaultInt:
		return left.IntValue == right.IntValue
	case schema.DefaultUint:
		return left.UintValue == right.UintValue
	case schema.DefaultFloat:
		return math.Float64bits(left.FloatValue) == math.Float64bits(right.FloatValue)
	case schema.DefaultEnum:
		return left.EnumValue == right.EnumValue
	case schema.DefaultString:
		return left.StringValue == right.StringValue
	default:
		return false
	}
}

// isRequiredRecordReference reports whether a field type is a record reference that must
// be present.
//
// Takes definition (*schema.Schema) which resolves named types.
// Takes expression (*schema.TypeExpression) which describes the field type.
//
// Returns bool which is true for a non-optional reference to a record.
func isRequiredRecordReference(definition *schema.Schema, expression *schema.TypeExpression) bool {
	if expression.Optional || expression.Kind != schema.TypeNamed {
		return false
	}
	_, isRecord := definition.RecordByName(expression.Name)
	return isRecord
}

// epochsPrefixFastMatch checks small epoch tables on the stack without allocating.
//
// Takes oldEpochs ([]schema.EpochLayout) which holds the published record epochs.
// Takes newEpochs ([]schema.EpochLayout) which holds the proposed record epochs.
//
// Returns bool which is true when both tables fit the stack buffer and match as a prefix.
func epochsPrefixFastMatch(oldEpochs, newEpochs []schema.EpochLayout) bool {
	if len(oldEpochs) > fastEpochBufferSize || len(newEpochs) > fastEpochBufferSize {
		return false
	}
	var oldStarts, oldEnds, newStarts, newEnds [fastEpochBufferSize]uint32
	for index := range oldEpochs {
		oldStarts[index] = oldEpochs[index].StartOffset
		oldEnds[index] = oldEpochs[index].EndOffset
	}
	for index := range newEpochs {
		newStarts[index] = newEpochs[index].StartOffset
		newEnds[index] = newEpochs[index].EndOffset
	}
	return epochPrefixCompatible(
		oldStarts[:len(oldEpochs)],
		oldEnds[:len(oldEpochs)],
		newStarts[:len(newEpochs)],
		newEnds[:len(newEpochs)],
	)
}

// epochPrefixCompatible reports whether every published epoch keeps its exact start and
// end offsets in the proposed epoch sequence.
//
// Takes oldStarts ([]uint32) which holds the published epoch start offsets.
// Takes oldEnds ([]uint32) which holds the published epoch end offsets.
// Takes newStarts ([]uint32) which holds the proposed epoch start offsets.
// Takes newEnds ([]uint32) which holds the proposed epoch end offsets.
//
// Returns bool which is true when the published epochs form an exact prefix.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:terminates claim=P-COMPAT-EVOLVE
//rocq:nopanic claim=P-COMPAT-EVOLVE
//rocq:requires len(oldStarts) == len(oldEnds) && len(newStarts) == len(newEnds) claim=P-COMPAT-EVOLVE
//rocq:ensures len(oldStarts) > len(newStarts) ==> !result claim=P-COMPAT-EVOLVE
//rocq:ensures len(oldStarts) == 0 ==> result claim=P-COMPAT-EVOLVE
//rocq:ensures result ==> len(oldStarts) <= len(newStarts) && (forall i in [0, len(oldStarts)): old(oldStarts)[i] == old(newStarts)[i] && old(oldEnds)[i] == old(newEnds)[i]) claim=P-COMPAT-EVOLVE
//rocq:proof rocq/proofs/compatibility/epochPrefixCompatible.v#epochPrefixCompatible_contract
func epochPrefixCompatible(oldStarts, oldEnds, newStarts, newEnds []uint32) bool {
	if len(oldStarts) > len(newStarts) {
		return false
	}
	//rocq:invariant 0 <= index && index <= len(oldStarts) && (forall k in [0, index): oldStarts[k] == newStarts[k] && oldEnds[k] == newEnds[k])
	//rocq:decreases len(oldStarts) - index
	for index := range oldStarts {
		if oldStarts[index] != newStarts[index] || oldEnds[index] != newEnds[index] {
			return false
		}
	}
	return true
}
