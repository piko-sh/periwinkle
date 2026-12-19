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
	"maps"
	"math"
	"slices"

	"piko.sh/periwinkle/internal/schema"
)

// checkRecords validates all non-synthetic record declarations and explicit @id values.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
//
// Returns error which reports cancellation and its cause.
func checkRecords(ctx context.Context, state *vetState) error {
	usedExplicitIDs := make(map[uint16]string, len(state.schema.Records))
	for index := range state.schema.Records {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		record := &state.schema.Records[index]
		if record.Synthetic {
			continue
		}
		checkRecordAttributes(state, record, usedExplicitIDs)
		checkRecordFields(state, record)
		checkRecordEpochs(state, record)
		checkRecordSortedBy(state, record)
		checkRecordDigestIDs(state, record)
	}
	return nil
}

// checkRecordAttributes validates P009, P010, P014, P037, and P044 on record.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes record (*schema.RecordDeclaration) which supplies the record declaration.
// Takes usedExplicitIDs (map[uint16]string) which records section IDs reserved by earlier
// records.
func checkRecordAttributes(state *vetState, record *schema.RecordDeclaration, usedExplicitIDs map[uint16]string) {
	if record.HasExplicitID {
		if record.ExplicitID < schema.SectionIDFirstSchema || record.ExplicitID >= schema.SectionIDReservedMax {
			state.add(
				schema.CodeInvalidSectionID,
				record.Position,
				fmt.Sprintf("record %q explicit @id(%d) must be in range 2..65534", record.Name, record.ExplicitID),
			)
		} else if owner, exists := usedExplicitIDs[record.ExplicitID]; exists {
			state.add(
				schema.CodeDuplicateSectionID,
				record.Position,
				fmt.Sprintf("record %q @id(%d) duplicates section ID used by %q", record.Name, record.ExplicitID, owner),
			)
		} else {
			usedExplicitIDs[record.ExplicitID] = record.Name
		}
	} else if record.SectionID == 0 && len(state.schema.Sections) > 0 {
		state.add(
			schema.CodeInvalidSectionID,
			record.Position,
			fmt.Sprintf("record %q could not be assigned a valid section ID", record.Name),
		)
	}

	for _, attribute := range record.DuplicateAttributes {
		state.add(
			schema.CodeDuplicateAttribute,
			record.Position,
			fmt.Sprintf("duplicate attribute %q on record %q", attribute, record.Name),
		)
	}
	if record.GraphAttributeCount > 1 {
		state.add(
			schema.CodeConflictingGraphAttributes,
			record.Position,
			fmt.Sprintf("record %q has mutually exclusive graph annotations", record.Name),
		)
	}
	if record.IsRoot && (record.Graph == schema.GraphShared || record.SortedBy != "") {
		state.add(
			schema.CodeInvalidRootAttribute,
			record.Position,
			fmt.Sprintf("root record %q cannot use @shared or @sorted_by", record.Name),
		)
	}
}

// checkRecordFields validates field names, types, attributes, and defaults on record.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes record (*schema.RecordDeclaration) which supplies the record declaration.
func checkRecordFields(state *vetState, record *schema.RecordDeclaration) {
	seen := make(map[string]struct{}, len(record.Fields))
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		checkRecordFieldName(state, record, field, seen)
		checkRecordFieldType(state, record, field)
		checkRecordFieldAttributes(state, record.Name, field)
		checkRecordFieldDefault(state, record.Name, field)
	}
}

// checkRecordFieldName enforces P005, P011, and P013 on a record field name.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes record (*schema.RecordDeclaration) which supplies the record declaration.
// Takes field (*schema.FieldDeclaration) which supplies the field declaration.
// Takes seen (map[string]struct{}) which tracks previously declared names.
func checkRecordFieldName(
	state *vetState,
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	seen map[string]struct{},
) {
	if !isValidIdentifier(field.Name) {
		state.add(schema.CodeInvalidIdentifier, field.Position, fmt.Sprintf("invalid field name %q in record %q", field.Name, record.Name))
	}
	if _, exists := seen[field.Name]; exists {
		state.add(schema.CodeDuplicateField, field.Position, fmt.Sprintf("duplicate field %q in record %q", field.Name, record.Name))
	} else {
		seen[field.Name] = struct{}{}
	}
	exported := schema.ExportGoName(field.Name)
	if isReservedRecordMethodName(exported, record.IsRoot) {
		state.add(
			schema.CodeNameCollision,
			field.Position,
			fmt.Sprintf("field %s.%s collides with generated method %s", record.Name, field.Name, exported),
		)
	}
}

// checkRecordFieldType enforces P004, P012, P028, P033, and P034 on a record field.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes record (*schema.RecordDeclaration) which supplies the record declaration.
// Takes field (*schema.FieldDeclaration) which supplies the field declaration.
func checkRecordFieldType(state *vetState, record *schema.RecordDeclaration, field *schema.FieldDeclaration) {
	switch field.Type.Kind {
	case schema.TypeScalar:
		if field.Type.Scalar == schema.ScalarNone {
			state.add(schema.CodeUnknownType, field.Position, fmt.Sprintf("field %s.%s has unknown scalar type", record.Name, field.Name))
		}
	case schema.TypeString, schema.TypeBytes, schema.TypeValue:
	case schema.TypeNamed:
		if !state.hasUserDeclaration(field.Type.Name) {
			state.add(
				schema.CodeUnknownType,
				field.Position,
				fmt.Sprintf("field %s.%s references unknown type %q", record.Name, field.Name, field.Type.Name),
			)
		}
	case schema.TypeArray:
		checkArrayType(state, &field.Type, field.Position, 0)
	case schema.TypeSlice:
		checkSliceFieldType(state, record.Name, field)
	case schema.TypeMap:
		checkMapFieldType(state, record.Name, field)
	default:
		state.add(schema.CodeUnknownType, field.Position, fmt.Sprintf("field %s.%s has unsupported type kind", record.Name, field.Name))
	}
}

// checkSliceFieldType enforces P004, P028, and P034 on a []T field.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes recordName (string) which names the containing record.
// Takes field (*schema.FieldDeclaration) which supplies the field declaration.
func checkSliceFieldType(state *vetState, recordName string, field *schema.FieldDeclaration) {
	if field.Type.Optional {
		state.add(
			schema.CodeInvalidSlice,
			field.Position,
			fmt.Sprintf("slice field %s.%s cannot be optional", recordName, field.Name),
		)
	}
	element := field.Type.Element
	if element == nil {
		state.add(schema.CodeUnknownType, field.Position, fmt.Sprintf("slice field %s.%s is missing element type", recordName, field.Name))
		return
	}
	if element.Optional {
		state.add(
			schema.CodeInvalidSlice,
			field.Position,
			fmt.Sprintf("slice field %s.%s cannot contain optional elements", recordName, field.Name),
		)
	}
	switch element.Kind {
	case schema.TypeSlice, schema.TypeMap:
		state.add(
			schema.CodeInvalidSlice,
			field.Position,
			fmt.Sprintf("nested slice %s on %s.%s is not supported in v1", schema.QuotedPreview(field.Type.String()), recordName, field.Name),
		)
	case schema.TypeArray:
		checkArrayType(state, element, field.Position, 0)
	case schema.TypeNamed:
		if !state.hasUserDeclaration(element.Name) {
			state.add(
				schema.CodeUnknownType,
				field.Position,
				fmt.Sprintf("slice field %s.%s references unknown type %q", recordName, field.Name, element.Name),
			)
		}
	case schema.TypeScalar:
		if element.Scalar == schema.ScalarNone {
			state.add(schema.CodeUnknownType, field.Position, fmt.Sprintf("slice field %s.%s has unknown scalar element", recordName, field.Name))
		}
	case schema.TypeString, schema.TypeBytes, schema.TypeValue:
	default:
		state.add(schema.CodeUnknownType, field.Position, fmt.Sprintf("slice field %s.%s has unsupported element kind", recordName, field.Name))
	}
}

// checkMapFieldType enforces P004, P012, P028, P033, and P034 on a map[K]V field.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes recordName (string) which names the containing record.
// Takes field (*schema.FieldDeclaration) which supplies the field declaration.
func checkMapFieldType(state *vetState, recordName string, field *schema.FieldDeclaration) {
	if field.Type.Optional {
		state.add(schema.CodeInvalidMap, field.Position, fmt.Sprintf("map field %s.%s cannot be optional", recordName, field.Name))
	}
	if field.Type.Key == nil || field.Type.Key.Kind != schema.TypeString || field.Type.Key.Optional {
		state.add(
			schema.CodeInvalidMap,
			field.Position,
			fmt.Sprintf("map field %s.%s must use non-optional string keys in v1", recordName, field.Name),
		)
	}
	value := field.Type.Value
	if value == nil {
		state.add(schema.CodeUnknownType, field.Position, fmt.Sprintf("map field %s.%s is missing value type", recordName, field.Name))
		return
	}
	switch value.Kind {
	case schema.TypeMap:
		state.add(
			schema.CodeInvalidMap,
			field.Position,
			fmt.Sprintf("nested map on %s.%s is not supported in v1; wrap in a record", recordName, field.Name),
		)
	case schema.TypeSlice:
		checkMapValueSlice(state, recordName, field.Name, field.Position, value)
	case schema.TypeArray:
		checkArrayType(state, value, field.Position, 0)
	case schema.TypeNamed:
		if !state.hasUserDeclaration(value.Name) {
			state.add(
				schema.CodeUnknownType,
				field.Position,
				fmt.Sprintf("map field %s.%s references unknown value type %q", recordName, field.Name, value.Name),
			)
		}
	case schema.TypeScalar:
		if value.Scalar == schema.ScalarNone {
			state.add(schema.CodeUnknownType, field.Position, fmt.Sprintf("map field %s.%s has unknown scalar value type", recordName, field.Name))
		}
	case schema.TypeString, schema.TypeBytes, schema.TypeValue:
	default:
		state.add(schema.CodeUnknownType, field.Position, fmt.Sprintf("map field %s.%s has unsupported value kind", recordName, field.Name))
	}

	syntheticName := schema.SyntheticMapRecordName(recordName, field.Name)
	if state.hasUserDeclaration(syntheticName) {
		state.add(
			schema.CodeReservedPrefix,
			field.Position,
			fmt.Sprintf("map field %s.%s collides with declaration %q", recordName, field.Name, syntheticName),
		)
	}
}

// checkMapValueSlice validates a slice used as a map value type.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes recordName (string) which names the containing record.
// Takes fieldName (string) which identifies the field in diagnostics.
// Takes position (schema.Position) which locates the source of the finding.
// Takes value (*schema.TypeExpression) which describes the slice stored as a map value.
func checkMapValueSlice(state *vetState, recordName, fieldName string, position schema.Position, value *schema.TypeExpression) {
	if value.Optional || (value.Element != nil && value.Element.Optional) {
		state.add(schema.CodeInvalidSlice, position, fmt.Sprintf("map field %s.%s cannot contain an optional slice or optional elements", recordName, fieldName))
		return
	}
	if value.Element == nil {
		state.add(schema.CodeUnknownType, position, fmt.Sprintf("map field %s.%s value slice is missing element type", recordName, fieldName))
		return
	}
	if value.Element.Kind == schema.TypeSlice || value.Element.Kind == schema.TypeMap {
		state.add(schema.CodeInvalidSlice, position, fmt.Sprintf("nested slice in map value %s.%s is not supported in v1", recordName, fieldName))
		return
	}
	if value.Element.Kind == schema.TypeArray {
		checkArrayType(state, value.Element, position, 0)
		return
	}
	if value.Element.Kind == schema.TypeNamed && !state.hasUserDeclaration(value.Element.Name) {
		state.add(schema.CodeUnknownType, position, fmt.Sprintf("map field %s.%s references unknown type %q", recordName, fieldName, value.Element.Name))
	}
}

// checkArrayType validates P004 and P028 for a fixed-length inline array [N]T.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes expression (*schema.TypeExpression) which describes the type expression.
// Takes position (schema.Position) which locates the source of the finding.
// Takes depth (int) which counts enclosing types.
func checkArrayType(state *vetState, expression *schema.TypeExpression, position schema.Position, depth int) {
	if expression == nil || depth > schema.MaximumArrayNesting {
		state.add(schema.CodeInvalidArray, position, "fixed array nesting exceeds maximum depth")
		return
	}
	if expression.ArrayLength == 0 || expression.ArrayLength > maximumArrayLength {
		state.add(
			schema.CodeInvalidArray,
			position,
			fmt.Sprintf("fixed array length %d must be in range 1..%d", expression.ArrayLength, maximumArrayLength),
		)
	}
	if expression.Element == nil {
		state.add(schema.CodeInvalidArray, position, "fixed array is missing element type")
		return
	}
	if expression.Element.Optional {
		state.add(schema.CodeInvalidArray, position, "fixed array element type cannot be optional")
		return
	}
	checkArrayElement(state, expression.Element, position, depth)
	if elementSize, ok := inlineElementByteSize(state, expression.Element, 0); ok {
		if uint64(expression.ArrayLength)*uint64(elementSize) > math.MaxUint32 {
			state.add(schema.CodeInvalidArray, position, "fixed array byte size overflows uint32")
		}
	}
}

// checkArrayElement verifies that a fixed array element is inlineable.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes element (*schema.TypeExpression) which describes the collection element.
// Takes position (schema.Position) which locates the source of the finding.
// Takes depth (int) which counts enclosing types.
func checkArrayElement(state *vetState, element *schema.TypeExpression, position schema.Position, depth int) {
	switch element.Kind {
	case schema.TypeScalar:
		if element.Scalar == schema.ScalarNone {
			state.add(schema.CodeUnknownType, position, "fixed array has unknown scalar element type")
		}
	case schema.TypeArray:
		checkArrayType(state, element, position, depth+1)
	case schema.TypeNamed:
		if _, ok := state.enums[element.Name]; ok {
			return
		}
		if _, ok := state.structNames[element.Name]; ok {
			return
		}
		if _, ok := state.recordNames[element.Name]; ok {
			state.add(schema.CodeInvalidArray, position, fmt.Sprintf("fixed array cannot contain record %q", element.Name))
			return
		}
		if _, ok := state.unionNames[element.Name]; ok {
			state.add(schema.CodeInvalidArray, position, fmt.Sprintf("fixed array cannot contain union %q", element.Name))
			return
		}
		state.add(schema.CodeUnknownType, position, fmt.Sprintf("fixed array references unknown type %q", element.Name))
	case schema.TypeString, schema.TypeBytes, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
		state.add(schema.CodeInvalidArray, position, fmt.Sprintf("fixed array element type %s is not inlineable", schema.QuotedPreview(element.String())))
	default:
		state.add(schema.CodeInvalidArray, position, "fixed array has unsupported element type")
	}
}

// inlineElementByteSize returns the inline byte size of an element type if known.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes expression (*schema.TypeExpression) which describes the type expression.
// Takes depth (int) which counts enclosing types.
//
// Returns uint32 which gives the byte size on success.
// Returns bool which reports whether the size could be determined.
func inlineElementByteSize(
	state *vetState,
	expression *schema.TypeExpression,
	depth int,
) (uint32, bool) {
	if expression == nil || depth > schema.MaximumTypeDepth {
		return 0, false
	}
	switch expression.Kind {
	case schema.TypeScalar:
		size := expression.Scalar.Size()
		return size, size > 0
	case schema.TypeNamed:
		return inlineNamedByteSize(state, expression.Name)
	case schema.TypeArray:
		return inlineArrayByteSize(state, expression, depth)
	default:
		return 0, false
	}
}

// inlineNamedByteSize returns the inline byte size of a named enum or struct.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes name (string) which identifies the declaration.
//
// Returns uint32 which gives the byte size on success.
// Returns bool which reports whether the size could be determined.
func inlineNamedByteSize(state *vetState, name string) (uint32, bool) {
	if enum, ok := state.enums[name]; ok {
		size := enum.underlying.Size()
		return size, size > 0
	}
	structIndex, ok := state.structNames[name]
	if !ok {
		return 0, false
	}
	size := state.schema.Structs[structIndex].Size
	return size, size > 0
}

// inlineArrayByteSize returns the saturating byte size of a fixed array expression.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes expression (*schema.TypeExpression) which describes the type expression.
// Takes depth (int) which counts enclosing types.
//
// Returns uint32 which gives the byte size on success.
// Returns bool which reports whether the size could be determined.
func inlineArrayByteSize(
	state *vetState,
	expression *schema.TypeExpression,
	depth int,
) (uint32, bool) {
	if expression.ArrayLength == 0 || expression.Element == nil {
		return 0, false
	}
	child, ok := inlineElementByteSize(state, expression.Element, depth+1)
	if !ok {
		return 0, false
	}
	total := uint64(expression.ArrayLength) * uint64(child)
	if total > math.MaxUint32 {
		return math.MaxUint32, true
	}
	return uint32(total), true
}

// checkRecordFieldAttributes enforces P021 (@raw_ieee754) and P022 (@nullable).
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes recordName (string) which names the containing record.
// Takes field (*schema.FieldDeclaration) which supplies the field declaration.
func checkRecordFieldAttributes(state *vetState, recordName string, field *schema.FieldDeclaration) {
	if field.RawIEEE754 && !isFloatRawIEEE754Eligible(&field.Type, 0) {
		state.add(
			schema.CodeInvalidRawIEEE754,
			field.Position,
			fmt.Sprintf("@raw_ieee754 on %s.%s requires a float type", recordName, field.Name),
		)
	}
	if field.Nullable && (field.Type.Kind != schema.TypeString || !field.Type.Optional) {
		state.add(
			schema.CodeInvalidNullable,
			field.Position,
			fmt.Sprintf("@nullable on %s.%s is allowed only on ?string", recordName, field.Name),
		)
	}
}

// checkRecordFieldDefault enforces P023 and P024 on a record field default literal.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes recordName (string) which names the containing record.
// Takes field (*schema.FieldDeclaration) which supplies the field declaration.
func checkRecordFieldDefault(state *vetState, recordName string, field *schema.FieldDeclaration) {
	if field.Default.Kind == schema.DefaultNone {
		return
	}
	if field.Type.Optional {
		state.add(
			schema.CodeDefaultOnOptional,
			field.Position,
			fmt.Sprintf("optional field %s.%s cannot declare a default value", recordName, field.Name),
		)
		return
	}
	switch field.Type.Kind {
	case schema.TypeScalar:
		if !defaultFitsScalar(field.Default, field.Type.Scalar) {
			state.add(
				schema.CodeInvalidDefault,
				field.Position,
				fmt.Sprintf("default literal on %s.%s is incompatible with %s", recordName, field.Name, field.Type.Scalar.String()),
			)
		}
	case schema.TypeNamed:
		checkNamedFieldDefault(state, recordName, field)
	case schema.TypeString, schema.TypeBytes, schema.TypeArray, schema.TypeSlice, schema.TypeMap, schema.TypeValue:
		state.add(
			schema.CodeInvalidDefault,
			field.Position,
			fmt.Sprintf("default literal is not supported on %s.%s of type %s", recordName, field.Name, schema.QuotedPreview(field.Type.String())),
		)
	default:
		state.add(schema.CodeInvalidDefault, field.Position, fmt.Sprintf("invalid default literal on %s.%s", recordName, field.Name))
	}
}

// checkNamedFieldDefault validates a default literal on a named record field.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes recordName (string) which names the containing record.
// Takes field (*schema.FieldDeclaration) which supplies the field declaration.
func checkNamedFieldDefault(state *vetState, recordName string, field *schema.FieldDeclaration) {
	enum, isEnum := state.enums[field.Type.Name]
	if !isEnum {
		if state.hasUserDeclaration(field.Type.Name) {
			state.add(
				schema.CodeInvalidDefault,
				field.Position,
				fmt.Sprintf("default literal is not supported on %s.%s of type %q", recordName, field.Name, field.Type.Name),
			)
		}
		return
	}
	if field.Default.Kind != schema.DefaultEnum {
		state.add(
			schema.CodeInvalidDefault,
			field.Position,
			fmt.Sprintf("enum field %s.%s requires an enum member default", recordName, field.Name),
		)
		return
	}
	if _, exists := enum.members[field.Default.EnumValue]; exists {
		return
	}
	state.add(
		schema.CodeInvalidDefault,
		field.Position,
		fmt.Sprintf("unknown enum default %q for %s.%s (%s)", field.Default.EnumValue, recordName, field.Name, field.Type.Name),
	)
}

// checkRecordEpochs enforces P020 (> 64 bitmask fields) and P025 (contiguous @since).
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes record (*schema.RecordDeclaration) which supplies the record declaration.
func checkRecordEpochs(state *vetState, record *schema.RecordDeclaration) {
	if len(record.Fields) == 0 {
		return
	}
	epochCounts := make(map[uint32]int)
	bitmaskCounts := make(map[uint32]int)
	var maximumEpoch uint32

	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		epochCounts[field.Since]++
		maximumEpoch = max(maximumEpoch, field.Since)
		if fieldNeedsBitmask(state, field) {
			bitmaskCounts[field.Since]++
		}
	}

	if maximumEpoch > schema.MaxEpoch {
		state.add(schema.CodeNonContiguousSince, record.Position, fmt.Sprintf("record %q exceeds maximum @since epoch %d", record.Name, schema.MaxEpoch))
	} else if uint64(maximumEpoch)+1 != uint64(len(epochCounts)) {
		missing := findFirstMissingEpoch(epochCounts)
		state.add(
			schema.CodeNonContiguousSince,
			record.Position,
			fmt.Sprintf("record %q has non-contiguous @since epochs (missing epoch %d)", record.Name, missing),
		)
	}

	for _, epoch := range slices.Sorted(maps.Keys(bitmaskCounts)) {
		count := bitmaskCounts[epoch]
		if count > schema.MaxPresenceBitsPerEpoch {
			state.add(
				schema.CodeTooManyBitmaskFields,
				record.Position,
				fmt.Sprintf("record %q epoch %d has %d bitmask fields (max %d)", record.Name, epoch, count, schema.MaxPresenceBitsPerEpoch),
			)
		}
	}
}

// fieldNeedsBitmask reports whether field consumes a presence bit in its epoch bitmask.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes field (*schema.FieldDeclaration) which supplies the field declaration.
//
// Returns bool which reports whether an explicit presence bit is needed.
func fieldNeedsBitmask(state *vetState, field *schema.FieldDeclaration) bool {
	if !field.Type.Optional {
		return false
	}
	switch field.Type.Kind {
	case schema.TypeScalar, schema.TypeArray:
		return true
	case schema.TypeString:
		return field.Nullable
	case schema.TypeNamed:
		if _, ok := state.enums[field.Type.Name]; ok {
			return true
		}
		_, ok := state.structNames[field.Type.Name]
		return ok
	default:
		return false
	}
}

// checkRecordSortedBy enforces P032 and P035 on a record's @sorted_by annotation.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes record (*schema.RecordDeclaration) which supplies the record declaration.
func checkRecordSortedBy(state *vetState, record *schema.RecordDeclaration) {
	if record.SortedBy == "" {
		return
	}
	var target *schema.FieldDeclaration
	for index := range record.Fields {
		if record.Fields[index].Name == record.SortedBy {
			target = &record.Fields[index]
			break
		}
	}
	if target == nil {
		state.add(
			schema.CodeInvalidSortedBy,
			record.Position,
			fmt.Sprintf("record %q @sorted_by(%s) references unknown field", record.Name, record.SortedBy),
		)
		return
	}
	if target.Deprecated {
		state.add(
			schema.CodeDeprecatedSortedBy,
			target.Position,
			fmt.Sprintf("record %q @sorted_by(%s) cannot reference a deprecated field", record.Name, record.SortedBy),
		)
		return
	}
	if target.Type.Optional || !isOrderableSortedByType(state, &target.Type) {
		state.add(
			schema.CodeInvalidSortedBy,
			target.Position,
			fmt.Sprintf("record %q @sorted_by(%s) field type %s is not orderable in v1", record.Name, record.SortedBy, schema.QuotedPreview(target.Type.String())),
		)
	}
}

// isOrderableSortedByType reports whether expression is a valid v1 @sorted_by key type.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes expression (*schema.TypeExpression) which describes the type expression.
//
// Returns bool which reports whether the field can be a sorting key.
func isOrderableSortedByType(state *vetState, expression *schema.TypeExpression) bool {
	switch expression.Kind {
	case schema.TypeString:
		return true
	case schema.TypeScalar:
		return expression.Scalar.IsInteger()
	case schema.TypeNamed:
		_, ok := state.enums[expression.Name]
		return ok
	default:
		return false
	}
}

// checkSCCRules reports recursive group violations.
//
// It includes P040 through P043 and P045 findings from resolution and checks P046 and
// P047 directly.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
//
// Returns error which reports cancellation and its cause.
func checkSCCRules(ctx context.Context, state *vetState) error {
	if err := context.Cause(ctx); err != nil {
		return err
	}
	for _, issue := range state.schema.ResolutionDiagnostics {
		if isGraphRuleCode(issue.Code) {
			state.add(issue.Code, issue.Position, issue.Message)
		}
	}
	checkTreeSliceTargets(state)
	checkUninhabitedRecords(state)
	return nil
}

// checkTreeSliceTargets enforces P046 for @tree slices in the same SCC.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
func checkTreeSliceTargets(state *vetState) {
	for recordIndex := range state.schema.Records {
		record := &state.schema.Records[recordIndex]
		if record.Graph == schema.GraphTree && record.InCyclicSCC {
			checkOneTreeRecordSlices(state, record)
		}
	}
}

// checkOneTreeRecordSlices checks slice fields on one cyclic @tree record for P046.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes record (*schema.RecordDeclaration) which supplies the record declaration.
func checkOneTreeRecordSlices(state *vetState, record *schema.RecordDeclaration) {
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		target, ok := sliceTargetRecord(state, field)
		if !ok || target.SCCIndex != record.SCCIndex {
			continue
		}
		if target.Graph == schema.GraphDAG || target.Graph == schema.GraphShared {
			state.add(
				schema.CodeTreeSliceToSharedOrDAG,
				field.Position,
				fmt.Sprintf("@tree record %q slice field %q cannot target %s record %q in the same SCC", record.Name, field.Name, target.Graph.String(), target.Name),
			)
		}
	}
}

// sliceTargetRecord resolves the target RecordDeclaration of a non-deprecated []Named
// field.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes field (*schema.FieldDeclaration) which supplies the field declaration.
//
// Returns *schema.RecordDeclaration which points to the target declaration or is nil.
// Returns bool which reports whether the slice references records.
func sliceTargetRecord(state *vetState, field *schema.FieldDeclaration) (*schema.RecordDeclaration, bool) {
	if field.Deprecated || field.Type.Kind != schema.TypeSlice || field.Type.Element == nil {
		return nil, false
	}
	if field.Type.Element.Kind != schema.TypeNamed {
		return nil, false
	}
	targetIndex, ok := state.recordNames[field.Type.Element.Name]
	if !ok {
		return nil, false
	}
	return &state.schema.Records[targetIndex], true
}

// isValidIdentifier reports whether name is a non-blank ASCII schema/Go identifier.
//
// Takes name (string) which supplies the identifier to check.
//
// Returns bool which reports whether the name is a valid non-blank schema identifier.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:cost iterations <= len(name) claim=P-COMPAT-VET
//rocq:terminates claim=P-COMPAT-VET
//rocq:ensures name == "" ==> !result claim=P-COMPAT-VET
//rocq:ensures name == "_" ==> !result claim=P-COMPAT-VET
//rocq:ensures result ==> len(name) > 0 claim=P-COMPAT-VET
func isValidIdentifier(name string) bool {
	if name == "" || name == "_" {
		return false
	}
	first := name[0]
	if !isASCIILetter(first) && first != '_' {
		return false
	}
	//rocq:invariant 1 <= index && index <= len(name)
	//rocq:decreases len(name) - index
	for index := 1; index < len(name); index++ {
		character := name[index]
		if !isASCIILetter(character) && !isASCIIDigit(character) && character != '_' {
			return false
		}
	}
	return true
}

// isASCIILetter reports whether character is an ASCII alphabetic letter.
//
// Takes character (byte) which supplies the byte to classify.
//
// Returns bool which reports whether the byte is an ASCII letter.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-COMPAT-VET
//rocq:ensures ('A' <= character && character <= 'Z') ==> result claim=P-COMPAT-VET
//rocq:ensures ('a' <= character && character <= 'z') ==> result claim=P-COMPAT-VET
//rocq:ensures ('0' <= character && character <= '9') ==> !result claim=P-COMPAT-VET
func isASCIILetter(character byte) bool {
	return (character >= 'A' && character <= 'Z') || (character >= 'a' && character <= 'z')
}

// isASCIIDigit reports whether character is an ASCII decimal digit.
//
// Takes character (byte) which supplies the byte to classify.
//
// Returns bool which reports whether the byte is an ASCII digit.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-COMPAT-VET
//rocq:ensures result == ('0' <= character && character <= '9') claim=P-COMPAT-VET
func isASCIIDigit(character byte) bool {
	return character >= '0' && character <= '9'
}

// isGoKeyword reports whether name is one of Go's 25 reserved keywords.
//
// Takes name (string) which supplies the identifier to check.
//
// Returns bool which reports whether Go reserves the name as a keyword.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-COMPAT-VET
//rocq:ensures name == "" ==> !result claim=P-COMPAT-VET
//rocq:ensures name == "func" ==> result claim=P-COMPAT-VET
//rocq:ensures name == "type" ==> result claim=P-COMPAT-VET
func isGoKeyword(name string) bool {
	switch name {
	case "break", "case", "chan", "const", "continue",
		"default", "defer", "else", "fallthrough", "for",
		"func", "go", "goto", "if", "import",
		"interface", "map", "package", "range", "return",
		"select", "struct", "switch", "type", "var":
		return true
	default:
		return false
	}
}

// isReservedStructMethodName reports whether exported collides with a struct view method.
//
// Takes exported (string) which supplies the generated Go name.
//
// Returns bool which reports whether the name conflicts with a struct view method.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-COMPAT-VET
//rocq:ensures exported == "" ==> !result claim=P-COMPAT-VET
//rocq:ensures exported == "Decode" ==> result claim=P-COMPAT-VET
func isReservedStructMethodName(exported string) bool {
	switch exported {
	case "At", "Decode", "Encode", "Len", "Reset":
		return true
	default:
		return false
	}
}

// isReservedRecordMethodName reports whether exported collides with a record method.
//
// Takes exported (string) which supplies the generated Go name.
// Takes isRoot (bool) which enables the root view checks when true.
//
// Returns bool which reports whether the name conflicts with a record method.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-COMPAT-VET
//rocq:ensures exported == "RecordIndex" ==> result claim=P-COMPAT-VET
//rocq:ensures exported == "" ==> !result claim=P-COMPAT-VET
func isReservedRecordMethodName(exported string, isRoot bool) bool {
	switch exported {
	case "RecordIndex", "At", "Decode", "Encode", "Len", "Reset":
		return true
	case "CloneStringSlab", "StringBytes", "DecodeInto":
		return isRoot
	default:
		return false
	}
}

// isFloatRawIEEE754Eligible reports whether expression may carry @raw_ieee754.
//
// Takes expression (*schema.TypeExpression) which describes the type expression.
// Takes depth (int) which counts enclosing types.
//
// Returns bool which reports whether the type permits @raw_ieee754.
func isFloatRawIEEE754Eligible(expression *schema.TypeExpression, depth int) bool {
	if expression == nil || depth > schema.MaximumTypeDepth {
		return false
	}
	switch expression.Kind {
	case schema.TypeScalar:
		return expression.Scalar.IsFloat()
	case schema.TypeArray, schema.TypeSlice:
		return isFloatRawIEEE754Eligible(expression.Element, depth+1)
	case schema.TypeMap:
		return isFloatRawIEEE754Eligible(expression.Value, depth+1)
	default:
		return false
	}
}

// unwrapInlineNamedTarget strips [N]T wrappers to find a named inline target type.
//
// Takes expression (*schema.TypeExpression) which describes the type expression.
// Takes depth (int) which counts enclosing types.
//
// Returns string which names the underlying declaration when present.
// Returns bool which reports whether an inline name was found.
func unwrapInlineNamedTarget(expression *schema.TypeExpression, depth int) (string, bool) {
	if expression == nil || depth > schema.MaximumTypeDepth {
		return "", false
	}
	switch expression.Kind {
	case schema.TypeNamed:
		return expression.Name, true
	case schema.TypeArray:
		return unwrapInlineNamedTarget(expression.Element, depth+1)
	default:
		return "", false
	}
}

// int64FitsScalar reports whether value fits within the range of integer scalar kind.
//
// Takes value (int64) which supplies the integer to check.
// Takes kind (schema.ScalarKind) which selects the scalar type.
//
// Returns bool which reports whether the integer fits the selected scalar.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-COMPAT-VET
//rocq:ensures kind == schema.ScalarI64 ==> result claim=P-COMPAT-VET
//rocq:ensures kind == schema.ScalarU64 ==> result == (value >= 0) claim=P-COMPAT-VET
//rocq:ensures kind == schema.ScalarNone ==> !result claim=P-COMPAT-VET
//rocq:ensures kind == schema.ScalarBool ==> !result claim=P-COMPAT-VET
func int64FitsScalar(value int64, kind schema.ScalarKind) bool {
	switch kind {
	case schema.ScalarI8:
		return value >= math.MinInt8 && value <= math.MaxInt8
	case schema.ScalarU8:
		return value >= 0 && value <= math.MaxUint8
	case schema.ScalarI16:
		return value >= math.MinInt16 && value <= math.MaxInt16
	case schema.ScalarU16:
		return value >= 0 && value <= math.MaxUint16
	case schema.ScalarI32:
		return value >= math.MinInt32 && value <= math.MaxInt32
	case schema.ScalarU32:
		return value >= 0 && value <= math.MaxUint32
	case schema.ScalarI64:
		return true
	case schema.ScalarU64:
		return value >= 0
	default:
		return false
	}
}

// defaultFitsScalar reports whether literal is a valid default literal for scalar kind.
//
// Takes literal (schema.DefaultLiteral) which supplies the declared default.
// Takes kind (schema.ScalarKind) which selects the scalar type.
//
// Returns bool which reports whether the literal can initialise the scalar.
func defaultFitsScalar(literal schema.DefaultLiteral, kind schema.ScalarKind) bool {
	switch kind {
	case schema.ScalarBool:
		return literal.Kind == schema.DefaultBool
	case schema.ScalarI8, schema.ScalarI16, schema.ScalarI32, schema.ScalarI64:
		return defaultFitsSignedInteger(literal, kind)
	case schema.ScalarU8, schema.ScalarU16, schema.ScalarU32, schema.ScalarU64:
		return defaultFitsUnsignedInteger(literal, kind)
	case schema.ScalarF32, schema.ScalarF64:
		return defaultFitsFloat(literal, kind)
	default:
		return false
	}
}

// defaultFitsSignedInteger validates an integer default against a signed scalar width.
//
// Takes literal (schema.DefaultLiteral) which supplies the declared default.
// Takes kind (schema.ScalarKind) which selects the scalar type.
//
// Returns bool which reports whether the literal fits the signed range.
func defaultFitsSignedInteger(literal schema.DefaultLiteral, kind schema.ScalarKind) bool {
	minimumValue, maximumSigned, maximumUnsigned := signedBounds(kind)
	switch literal.Kind {
	case schema.DefaultInt:
		return literal.IntValue >= minimumValue && literal.IntValue <= maximumSigned
	case schema.DefaultUint:
		return literal.UintValue <= maximumUnsigned
	default:
		return false
	}
}

// defaultFitsUnsignedInteger checks a default against the unsigned scalar range.
//
// Takes literal (schema.DefaultLiteral) which supplies the declared default.
// Takes kind (schema.ScalarKind) which selects the scalar type.
//
// Returns bool which reports whether the literal fits the unsigned range.
func defaultFitsUnsignedInteger(literal schema.DefaultLiteral, kind schema.ScalarKind) bool {
	maximumValue := unsignedMaximum(kind)
	switch literal.Kind {
	case schema.DefaultUint:
		return literal.UintValue <= maximumValue
	case schema.DefaultInt:
		return literal.IntValue >= 0 && uint64(literal.IntValue) <= maximumValue
	default:
		return false
	}
}

// defaultFitsFloat validates a numeric default against f32 or f64.
//
// Takes literal (schema.DefaultLiteral) which supplies the declared default.
// Takes kind (schema.ScalarKind) which selects the scalar type.
//
// Returns bool which reports whether the literal is finite and within range.
func defaultFitsFloat(literal schema.DefaultLiteral, kind schema.ScalarKind) bool {
	switch literal.Kind {
	case schema.DefaultFloat:
		if math.IsNaN(literal.FloatValue) || math.IsInf(literal.FloatValue, 0) {
			return false
		}
		if kind == schema.ScalarF32 {
			return math.Abs(literal.FloatValue) <= math.MaxFloat32
		}
		return true
	case schema.DefaultInt, schema.DefaultUint:
		return true
	default:
		return false
	}
}

// signedBounds returns the inclusive min, signed max, and unsigned max for kind.
//
// Takes kind (schema.ScalarKind) which selects the scalar type.
//
// Returns int64 which gives the inclusive minimum.
// Returns int64 which gives the inclusive maximum.
// Returns uint64 which represents the same maximum for unsigned comparisons.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-COMPAT-VET
//rocq:ensures result.0 <= result.1 claim=P-COMPAT-VET
//rocq:ensures result.1 >= 0 claim=P-COMPAT-VET
func signedBounds(kind schema.ScalarKind) (minimumValue, maximumSigned int64, maximumUnsigned uint64) {
	switch kind {
	case schema.ScalarI8:
		return math.MinInt8, math.MaxInt8, math.MaxInt8
	case schema.ScalarI16:
		return math.MinInt16, math.MaxInt16, math.MaxInt16
	case schema.ScalarI32:
		return math.MinInt32, math.MaxInt32, math.MaxInt32
	case schema.ScalarI64:
		return math.MinInt64, math.MaxInt64, math.MaxInt64
	default:
		return 0, 0, 0
	}
}

// unsignedMaximum returns the inclusive maximum for an unsigned integer scalar.
//
// Takes kind (schema.ScalarKind) which selects the scalar type.
//
// Returns uint64 which gives the inclusive maximum or zero for an unsupported kind.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-COMPAT-VET
//rocq:ensures kind == schema.ScalarU8 ==> result == math.MaxUint8 claim=P-COMPAT-VET
//rocq:ensures kind == schema.ScalarU16 ==> result == math.MaxUint16 claim=P-COMPAT-VET
//rocq:ensures kind == schema.ScalarU32 ==> result == math.MaxUint32 claim=P-COMPAT-VET
//rocq:ensures kind == schema.ScalarU64 ==> result == math.MaxUint64 claim=P-COMPAT-VET
func unsignedMaximum(kind schema.ScalarKind) uint64 {
	switch kind {
	case schema.ScalarU8:
		return math.MaxUint8
	case schema.ScalarU16:
		return math.MaxUint16
	case schema.ScalarU32:
		return math.MaxUint32
	case schema.ScalarU64:
		return math.MaxUint64
	default:
		return 0
	}
}

// findFirstMissingEpoch returns the lowest epoch index absent from epochCounts.
//
// Takes epochCounts (map[uint32]int) which maps declared epochs to their field counts.
//
// Returns uint32 which gives the first epoch without a field.
func findFirstMissingEpoch(epochCounts map[uint32]int) uint32 {
	for epoch := uint32(0); ; epoch++ {
		if _, exists := epochCounts[epoch]; !exists {
			return epoch
		}
		if epoch == math.MaxUint32 {
			return epoch
		}
	}
}

// isGraphRuleCode reports whether resolution checks the recursive group rule.
//
// Takes code (string) which identifies a diagnostic.
//
// Returns bool which is true for P040, P041, P042, P043 and P045.
func isGraphRuleCode(code string) bool {
	switch code {
	case schema.CodeSharedInTreeSCC, schema.CodeUnannotatedCycle, schema.CodeMultipleAnchors,
		schema.CodeExternalSCCBypass, schema.CodeNonRecursiveGraphAttribute:
		return true
	default:
		return false
	}
}
