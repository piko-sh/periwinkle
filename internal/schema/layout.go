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

package schema

import (
	"cmp"
	"context"
	"fmt"
	"math"
	"slices"
)

const (
	// duplicateTypeFormat formats a diagnostic for a repeated type name.
	duplicateTypeFormat = "duplicate type declaration %q"

	// MaxEpoch caps wire epoch numbers to bound epoch table sizes.
	MaxEpoch = 4096

	// maximumWireSize bounds aligned offsets to the signed 32-bit range.
	maximumWireSize = math.MaxInt32 &^ (RecordAlignment - 1)

	// bitmaskBitsUint8 counts bits in an eight-bit presence mask.
	bitmaskBitsUint8 = 8

	// bitmaskBitsUint16 counts bits in a 16-bit presence mask.
	bitmaskBitsUint16 = 16

	// bitmaskBitsUint32 counts bits in a 32-bit presence mask.
	bitmaskBitsUint32 = 32

	// visitUnvisited marks a struct with no layout yet.
	visitUnvisited uint8 = 0

	// visitActive marks a struct on the active resolution path.
	visitActive uint8 = 1

	// visitDone marks a struct whose layout has been processed.
	visitDone uint8 = 2

	// MaximumArrayNesting is the fixed wire format limit on nesting fixed arrays.
	MaximumArrayNesting = 16

	// maximumSections counts the non-reserved section IDs.
	maximumSections = int(SectionIDReservedMax - SectionIDFirstSchema)
)

// fieldMetric holds the size, alignment and presence requirements of a field.
type fieldMetric struct {
	// size counts bytes in the field layout.
	size uint32

	// alignment specifies the required field alignment in bytes.
	alignment uint32

	// bitmaskBit selects the assigned presence bit.
	bitmaskBit uint8

	// needsBitmask reports whether a presence bit is required.
	needsBitmask bool
}

// epochPlacement holds the placed fields, interior padding and offsets for one epoch.
type epochPlacement struct {
	// fields lists the placed field layouts in wire order.
	fields []FieldLayout

	// pads lists the interior padding spans inserted before aligned fields.
	pads []PadSpan

	// bitmaskOffset gives the presence bitmask offset within the record.
	bitmaskOffset uint32

	// cursor marks the next free byte after the last field or bitmask.
	cursor uint32
}

// ResolveContext computes wire layouts and fingerprints, replacing the schema's derived
// state under exclusive access. Discard the partially resolved schema if cancellation
// interrupts resolution.
//
// Takes definition (*Schema) which receives computed layouts and diagnostics.
//
// Returns []Diagnostic which shares the schema's stored findings when available.
// Returns error which reports cancellation and its cause.
//
//rocq:ensures definition == nil && result.1 == nil ==> len(result.0) == 1 claim=P-SCHEMA-LAYOUT
func ResolveContext(ctx context.Context, definition *Schema) ([]Diagnostic, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if definition == nil {
		return []Diagnostic{newErrorDiagnostic(CodeNilSchema, Position{}, "schema is nil")}, nil
	}
	resetResolvedState(definition)
	definition.Limits = definition.Limits.Normalised()
	diagnostics := indexDeclarations(definition)
	diagnostics, err := resolveLayout(ctx, definition, diagnostics)
	if err != nil {
		return nil, err
	}
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	definition.Resolved = true
	definition.ResolutionDiagnostics = LimitDiagnostics(diagnostics, definition.MaxDiagnostics)
	return definition.ResolutionDiagnostics, nil
}

// resolveLayout checks expansion costs before computing offsets and section identities.
//
// Takes definition (*Schema) which supplies the schema.
// Takes diagnostics ([]Diagnostic) which collects earlier findings.
//
// Returns []Diagnostic which lists findings from each completed pass.
// Returns error which reports cancellation and its cause.
func resolveLayout(ctx context.Context, definition *Schema, diagnostics []Diagnostic) ([]Diagnostic, error) {
	if definition.diagnosticsExceeded(diagnostics) {
		return diagnostics, nil
	}
	if issue, ok := checkExpansion(ctx, definition); !ok {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		return append(diagnostics, issue), nil
	}
	for _, step := range []func(context.Context, *Schema) []Diagnostic{desugarMaps, layoutStructs, resolveUnions, layoutRecords} {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		diagnostics = append(diagnostics, step(ctx, definition)...)
		if definition.diagnosticsExceeded(diagnostics) {
			return diagnostics, nil
		}
	}
	if err := computeIntroducedEpochs(ctx, definition); err != nil {
		return nil, err
	}
	computeSlabUsage(definition)
	diagnostics = append(diagnostics, assignSections(definition)...)
	if definition.diagnosticsExceeded(diagnostics) {
		return diagnostics, nil
	}
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	graphDiagnostics, err := resolveSCCs(ctx, definition)
	if err != nil {
		return nil, err
	}
	return fingerprintCleanLayout(ctx, definition, append(diagnostics, graphDiagnostics...))
}

// resetResolvedState clears derived data so repeated layout resolution gives the same
// result.
//
// Takes definition (*Schema) which supplies the schema.
func resetResolvedState(definition *Schema) {
	definition.Resolved = false
	definition.ResolutionDiagnostics = nil
	definition.sectionByID = nil
	kept := definition.Records[:0]
	for index := range definition.Records {
		if !definition.Records[index].Synthetic {
			record := definition.Records[index]
			record.Epochs = nil
			record.KnownStride = 0
			record.Epoch0Stride = 0
			record.IntroducedEpoch = 0
			record.SectionID = 0
			record.Slot = 0
			record.SCCIndex = -1
			record.SortedByFieldIndex = -1
			record.InCyclicSCC = false
			record.IsSCCAnchor = false
			record.IsSCCIntermediate = false
			resetFieldState(record.Fields)
			kept = append(kept, record)
		}
	}
	clear(definition.Records[len(kept):])
	definition.Records = kept
	definition.Sections = nil
	definition.SCCs = nil
	definition.TopologicalVerifyOrder = nil
	definition.TopologicalRecordOrder = nil
	definition.CanonicalASTBytes = nil
	definition.LineageASTBytes = nil
	definition.Fingerprint = [FingerprintBytes]byte{}
	definition.CompatibilityID = 0
	definition.RootRecordIndex = -1
	definition.RootRecordIndices = nil
	definition.RootSectionID = 0
	definition.UsesStrings = false
	definition.UsesBlobs = false
	definition.Epoch0UsesStrings = false
	definition.Epoch0UsesBlobs = false
}

// resetFieldState clears resolved fields on every FieldDeclaration in fields.
//
// Takes fields ([]FieldDeclaration) which lists the fields in declaration order.
func resetFieldState(fields []FieldDeclaration) {
	for index := range fields {
		fields[index].DesugaredRecord = ""
		fields[index].Layout = FieldLayout{}
		fields[index].TargetSectionID = 0
		fields[index].HasTargetSection = false
		fields[index].useSlabReference = false
	}
}

// indexDeclarations populates lookup maps and checks duplicate top-level type names.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns []Diagnostic which lists the layout errors found during resolution.
func indexDeclarations(definition *Schema) []Diagnostic {
	definition.enumIndex = make(map[string]int, len(definition.Enums))
	definition.structIndex = make(map[string]int, len(definition.Structs))
	definition.unionIndex = make(map[string]int, len(definition.Unions))
	definition.recordIndex = make(map[string]int, len(definition.Records))
	definition.sectionByID = make(map[uint16]int)

	seen := make(map[string]struct{}, len(definition.Enums)+len(definition.Structs)+len(definition.Unions)+len(definition.Records))
	var diagnostics []Diagnostic
	register := func(name string, position Position, index int, declarations map[string]int) {
		if _, exists := seen[name]; exists {
			if !definition.diagnosticsExceeded(diagnostics) {
				diagnostics = append(diagnostics, newErrorDiagnostic(CodeDuplicateDeclaration, position, fmt.Sprintf(duplicateTypeFormat, name)))
			}
			return
		}
		seen[name] = struct{}{}
		declarations[name] = index
	}
	for index := range definition.Enums {
		declaration := &definition.Enums[index]
		register(declaration.Name, declaration.Position, index, definition.enumIndex)
	}
	for index := range definition.Structs {
		declaration := &definition.Structs[index]
		register(declaration.Name, declaration.Position, index, definition.structIndex)
	}
	for index := range definition.Unions {
		declaration := &definition.Unions[index]
		register(declaration.Name, declaration.Position, index, definition.unionIndex)
	}
	for index := range definition.Records {
		declaration := &definition.Records[index]
		if declaration.IsRoot {
			if definition.RootRecordIndex < 0 {
				definition.RootRecordIndex = index
			}
			definition.RootRecordIndices = append(definition.RootRecordIndices, index)
		}
		register(declaration.Name, declaration.Position, index, definition.recordIndex)
	}
	return diagnostics
}

// layoutStructs validates acyclicity and lays out every struct in declaration order.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns []Diagnostic which lists the layout errors found during resolution.
func layoutStructs(ctx context.Context, definition *Schema) []Diagnostic {
	state := make([]uint8, len(definition.Structs))
	var diagnostics []Diagnostic
	for index := range definition.Structs {
		if ctx.Err() != nil {
			return diagnostics
		}
		if state[index] == visitUnvisited {
			diagnostics = layoutStructDFS(definition, index, state, diagnostics)
			if definition.diagnosticsExceeded(diagnostics) {
				return diagnostics
			}
		}
	}
	return diagnostics
}

// layoutStructDFS lays out struct index after laying out any nested struct dependencies.
//
// Takes definition (*Schema) which supplies the schema.
// Takes index (int) which selects the struct declaration.
// Takes state ([]uint8) which tracks struct visits for cycle detection.
// Takes diagnostics ([]Diagnostic) which collects earlier findings.
//
// Returns []Diagnostic which lists the layout errors found during resolution.
func layoutStructDFS(definition *Schema, index int, state []uint8, diagnostics []Diagnostic) []Diagnostic {
	state[index] = visitActive
	structDeclaration := &definition.Structs[index]

	var cursor uint32
	maximumAlignment := scalarWidth1
	pads := make([]PadSpan, 0)

	for fieldIndex := range structDeclaration.Fields {
		field := &structDeclaration.Fields[fieldIndex]
		size, alignment, fieldDiagnostics := resolveStructFieldSize(definition, structDeclaration.Name, field, state)
		diagnostics = append(diagnostics, fieldDiagnostics...)
		if definition.diagnosticsExceeded(diagnostics) {
			return diagnostics
		}
		if alignment == 0 {
			continue
		}
		aligned, ok := checkedOffset(cursor, alignment, size)
		if !ok {
			state[index] = visitDone
			return append(diagnostics, newErrorDiagnostic(CodeLimit, field.Position, "struct layout exceeds the wire size limit"))
		}
		if aligned > cursor {
			pads = append(pads, PadSpan{Offset: cursor, Length: aligned - cursor})
		}
		field.Offset = aligned
		field.Size = size
		field.Alignment = alignment
		cursor = aligned + size
		maximumAlignment = max(maximumAlignment, alignment)
	}

	totalSize := alignUp(cursor, maximumAlignment)
	if totalSize > cursor {
		pads = append(pads, PadSpan{Offset: cursor, Length: totalSize - cursor})
	}
	structDeclaration.Size = totalSize
	structDeclaration.Alignment = maximumAlignment
	structDeclaration.Pads = pads
	state[index] = visitDone

	return diagnostics
}

// resolveStructFieldSize computes inline byte width and alignment for one struct field.
//
// Takes definition (*Schema) which supplies the schema.
// Takes structName (string) which names the containing struct.
// Takes field (*StructField) which supplies the field declaration.
// Takes state ([]uint8) which tracks struct visits for cycle detection.
//
// Returns uint32 which gives the inline size in bytes.
// Returns uint32 which gives the required alignment in bytes.
// Returns []Diagnostic which lists the layout errors found during resolution.
func resolveStructFieldSize(
	definition *Schema,
	structName string,
	field *StructField,
	state []uint8,
) (size, alignment uint32, diagnostics []Diagnostic) {
	if field.Type.Optional {
		return 0, 0, []Diagnostic{newErrorDiagnostic(
			CodeInvalidStructField,
			field.Position,
			fmt.Sprintf("struct field %s.%s cannot be optional", structName, field.Name),
		)}
	}
	return resolveInlineTypeMetrics(definition, &field.Type, state, 0)
}

// resolveInlineTypeMetrics resolves byte width and alignment for an inline value type.
//
// Takes definition (*Schema) which supplies the schema.
// Takes expression (*TypeExpression) which describes the type expression and must not be
// nil.
// Takes state ([]uint8) which tracks struct visits for cycle detection.
// Takes depth (int) which counts enclosing types.
//
// Returns uint32 which gives the inline size in bytes.
// Returns uint32 which gives the required alignment in bytes.
// Returns []Diagnostic which lists the layout errors found during resolution.
func resolveInlineTypeMetrics(
	definition *Schema,
	expression *TypeExpression,
	state []uint8,
	depth int,
) (size, alignment uint32, diagnostics []Diagnostic) {
	if depth > MaximumArrayNesting {
		return 0, 0, []Diagnostic{newErrorDiagnostic(
			CodeInvalidArray,
			expression.Position,
			fmt.Sprintf("fixed array nesting exceeds limit %d", MaximumArrayNesting),
		)}
	}

	switch expression.Kind {
	case TypeScalar:
		return expression.Scalar.Size(), expression.Scalar.Alignment(), nil
	case TypeNamed:
		return resolveInlineNamedMetrics(definition, expression, state)
	case TypeArray:
		return resolveInlineArrayMetrics(definition, expression, state, depth)
	case TypeString, TypeBytes, TypeSlice, TypeMap:
		return 0, 0, []Diagnostic{newErrorDiagnostic(
			CodeInvalidStructField,
			expression.Position,
			fmt.Sprintf("type %s is not inlineable inside a struct or fixed array", QuotedPreview(expression.String())),
		)}
	default:
		return 0, 0, []Diagnostic{newErrorDiagnostic(
			CodeInvalidStructField,
			expression.Position,
			fmt.Sprintf("unsupported inline type kind %q", expression.Kind.String()),
		)}
	}
}

// resolveInlineNamedMetrics resolves an enum or struct type used inline.
//
// Takes definition (*Schema) which supplies the schema.
// Takes expression (*TypeExpression) which describes the type expression.
// Takes state ([]uint8) which tracks struct visits for cycle detection.
//
// Returns uint32 which gives the inline size in bytes.
// Returns uint32 which gives the required alignment in bytes.
// Returns []Diagnostic which lists the layout errors found during resolution.
func resolveInlineNamedMetrics(
	definition *Schema,
	expression *TypeExpression,
	state []uint8,
) (size, alignment uint32, diagnostics []Diagnostic) {
	if enumDeclaration, ok := definition.EnumByName(expression.Name); ok {
		return enumDeclaration.Underlying.Size(), enumDeclaration.Underlying.Alignment(), nil
	}
	if structIndex, ok := definition.structIndex[expression.Name]; ok {
		if state != nil {
			if state[structIndex] == visitActive {
				return 0, 0, []Diagnostic{newErrorDiagnostic(
					CodeCyclicStruct,
					expression.Position,
					fmt.Sprintf("recursive struct cycle involving %q", expression.Name),
				)}
			}
			if state[structIndex] == visitUnvisited {
				nestedDiagnostics := layoutStructDFS(definition, structIndex, state, nil)
				return definition.Structs[structIndex].Size, definition.Structs[structIndex].Alignment, nestedDiagnostics
			}
		}
		return definition.Structs[structIndex].Size, definition.Structs[structIndex].Alignment, nil
	}
	if _, ok := definition.RecordByName(expression.Name); ok {
		return 0, 0, []Diagnostic{newErrorDiagnostic(
			CodeInvalidStructField,
			expression.Position,
			fmt.Sprintf("record %q cannot be stored inline inside a struct or fixed array", expression.Name),
		)}
	}
	if _, ok := definition.UnionByName(expression.Name); ok {
		return 0, 0, []Diagnostic{newErrorDiagnostic(
			CodeInvalidStructField,
			expression.Position,
			fmt.Sprintf("union %q cannot be stored inline inside a struct or fixed array", expression.Name),
		)}
	}
	return 0, 0, []Diagnostic{newErrorDiagnostic(
		CodeUnknownType,
		expression.Position,
		fmt.Sprintf("unknown type %q", expression.Name),
	)}
}

// resolveInlineArrayMetrics resolves a fixed-length inline array [N]T.
//
// Takes definition (*Schema) which supplies the schema.
// Takes expression (*TypeExpression) which describes the type expression.
// Takes state ([]uint8) which tracks struct visits for cycle detection.
// Takes depth (int) which counts enclosing types.
//
// Returns uint32 which gives the inline size in bytes.
// Returns uint32 which gives the required alignment in bytes.
// Returns []Diagnostic which lists the layout errors found during resolution.
func resolveInlineArrayMetrics(
	definition *Schema,
	expression *TypeExpression,
	state []uint8,
	depth int,
) (size, alignment uint32, diagnostics []Diagnostic) {
	if expression.ArrayLength == 0 || expression.Element == nil {
		return 0, 0, []Diagnostic{newErrorDiagnostic(
			CodeInvalidArray,
			expression.Position,
			"fixed array length must be greater than zero",
		)}
	}
	elementSize, elementAlignment, elementDiagnostics := resolveInlineTypeMetrics(definition, expression.Element, state, depth+1)
	if elementAlignment == 0 {
		return 0, 0, elementDiagnostics
	}
	total := uint64(expression.ArrayLength) * uint64(elementSize)
	if total > uint64(maximumWireSize) {
		elementDiagnostics = append(elementDiagnostics, newErrorDiagnostic(
			CodeInvalidArray,
			expression.Position,
			"fixed array exceeds the wire size limit",
		))
		return 0, 0, elementDiagnostics
	}
	return uint32(total), elementAlignment, elementDiagnostics
}

// resolveUnions classifies every union variant's payload kind and wire size.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns []Diagnostic which lists the layout errors found during resolution.
func resolveUnions(ctx context.Context, definition *Schema) []Diagnostic {
	var diagnostics []Diagnostic
	for unionIndex := range definition.Unions {
		if ctx.Err() != nil {
			return diagnostics
		}
		unionDeclaration := &definition.Unions[unionIndex]
		for variantIndex := range unionDeclaration.Variants {
			variant := &unionDeclaration.Variants[variantIndex]
			if diagnostic, ok := resolveOneUnionVariant(definition, unionDeclaration.Name, variant); !ok {
				diagnostics = append(diagnostics, diagnostic)
				if definition.diagnosticsExceeded(diagnostics) {
					return diagnostics
				}
			}
		}
	}
	return diagnostics
}

// resolveOneUnionVariant resolves PayloadKind and PayloadSize for a single union arm.
//
// Takes definition (*Schema) which supplies the schema.
// Takes unionName (string) which names the containing union.
// Takes variant (*UnionVariant) which supplies the union variant.
//
// Returns Diagnostic which describes the error or is empty on success.
// Returns bool which is true when validation succeeds.
func resolveOneUnionVariant(definition *Schema, unionName string, variant *UnionVariant) (Diagnostic, bool) {
	variant.TargetSectionID = 0
	variant.PayloadKind = UnionPayloadUnit
	variant.PayloadSize = 0
	if variant.Payload == nil {
		return Diagnostic{}, true
	}

	payload := variant.Payload
	switch payload.Kind {
	case TypeScalar:
		if !payload.Scalar.InlineUnionCapable() {
			return newErrorDiagnostic(
				CodeInvalidUnionPayload,
				variant.Position,
				fmt.Sprintf("union %s.%s scalar %q exceeds 4-byte inline payload limit", unionName, variant.Name, payload.Scalar.String()),
			), false
		}
		variant.PayloadKind = UnionPayloadScalar
		variant.PayloadSize = payload.Scalar.Size()
		return Diagnostic{}, true
	case TypeString:
		variant.PayloadKind = UnionPayloadString
		variant.PayloadSize = ReferenceSize
		return Diagnostic{}, true
	case TypeBytes:
		variant.PayloadKind = UnionPayloadBytes
		variant.PayloadSize = ReferenceSize
		return Diagnostic{}, true
	case TypeNamed:
		return resolveNamedUnionVariant(definition, unionName, variant, payload.Name)
	case TypeArray, TypeSlice, TypeMap:
		return newErrorDiagnostic(
			CodeInvalidUnionPayload,
			variant.Position,
			fmt.Sprintf("union %s.%s payload %s is not permitted in v1", unionName, variant.Name, QuotedPreview(payload.String())),
		), false
	default:
		return newErrorDiagnostic(
			CodeInvalidUnionPayload,
			variant.Position,
			fmt.Sprintf("union %s.%s has unsupported payload kind", unionName, variant.Name),
		), false
	}
}

// resolveNamedUnionVariant resolves an enum or record payload inside a union variant.
//
// Takes definition (*Schema) which supplies the schema.
// Takes unionName (string) which names the containing union.
// Takes variant (*UnionVariant) which supplies the union variant.
// Takes typeName (string) which identifies the referenced type.
//
// Returns Diagnostic which describes the error or is empty on success.
// Returns bool which is true when validation succeeds.
func resolveNamedUnionVariant(
	definition *Schema,
	unionName string,
	variant *UnionVariant,
	typeName string,
) (Diagnostic, bool) {
	if enumDeclaration, ok := definition.EnumByName(typeName); ok {
		if !enumDeclaration.Underlying.InlineUnionCapable() {
			return newErrorDiagnostic(
				CodeInvalidUnionPayload,
				variant.Position,
				fmt.Sprintf("union %s.%s enum %q exceeds 4-byte inline payload limit", unionName, variant.Name, typeName),
			), false
		}
		variant.PayloadKind = UnionPayloadEnum
		variant.PayloadSize = enumDeclaration.Underlying.Size()
		return Diagnostic{}, true
	}
	if _, ok := definition.RecordByName(typeName); ok {
		variant.PayloadKind = UnionPayloadRecord
		variant.PayloadSize = ReferenceSize
		return Diagnostic{}, true
	}
	if hasTypeName(definition, typeName) {
		return newErrorDiagnostic(
			CodeInvalidUnionPayload,
			variant.Position,
			fmt.Sprintf("union %s.%s payload %q must be an enum or record", unionName, variant.Name, typeName),
		), false
	}
	return newErrorDiagnostic(
		CodeUnknownType,
		variant.Position,
		fmt.Sprintf("union %s.%s references unknown type %q", unionName, variant.Name, typeName),
	), false
}

// layoutRecords computes epoch-ordered wire layouts for every record in definition.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns []Diagnostic which lists the layout errors found during resolution.
func layoutRecords(ctx context.Context, definition *Schema) []Diagnostic {
	var diagnostics []Diagnostic
	for index := range definition.Records {
		if ctx.Err() != nil {
			return diagnostics
		}
		diagnostics = append(diagnostics, layoutOneRecord(definition, &definition.Records[index])...)
		if definition.diagnosticsExceeded(diagnostics) {
			return diagnostics
		}
	}
	return diagnostics
}

// layoutOneRecord computes all epochs, bitmasks, offsets, pads, and strides for record.
//
// Takes definition (*Schema) which supplies the schema.
// Takes record (*RecordDeclaration) which supplies the record declaration.
//
// Returns []Diagnostic which lists the layout errors found during resolution.
func layoutOneRecord(definition *Schema, record *RecordDeclaration) []Diagnostic {
	metrics, maximumEpoch, diagnostics := computeRecordFieldMetrics(definition, record)
	if definition.diagnosticsExceeded(diagnostics) {
		return diagnostics
	}

	if maximumEpoch > MaxEpoch || (len(record.Fields) > 0 && uint64(maximumEpoch) >= uint64(len(record.Fields))) {
		return append(diagnostics, newErrorDiagnostic(CodeNonContiguousSince, record.Position, "epoch exceeds the layout limit or skips earlier epochs"))
	}
	byEpoch := groupFieldsByEpoch(record.Fields, maximumEpoch)
	if issues := checkContiguousEpochs(definition, record, byEpoch); len(issues) > 0 {
		return append(diagnostics, issues...)
	}

	epochs := make([]EpochLayout, 0, maximumEpoch+1)
	var previousEnd uint32
	for epoch := range maximumEpoch + 1 {
		layout, epochDiagnostics := layoutSingleEpoch(record, epoch, previousEnd, byEpoch[epoch], metrics)
		diagnostics = append(diagnostics, epochDiagnostics...)
		if len(epochDiagnostics) > 0 {
			return diagnostics
		}
		epochs = append(epochs, layout)
		previousEnd = layout.EndOffset
	}

	resolveReferenceNames(record.Fields)
	record.Epochs = epochs
	record.Epoch0Stride = epochs[0].EndOffset
	record.KnownStride = epochs[len(epochs)-1].EndOffset
	record.SortedByFieldIndex = findFieldIndex(record.Fields, record.SortedBy)

	return diagnostics
}

// computeRecordFieldMetrics computes wire metrics and max epoch for all fields of record.
//
// Takes definition (*Schema) which supplies the schema.
// Takes record (*RecordDeclaration) which supplies the record declaration.
//
// Returns []fieldMetric which lists metrics in field order.
// Returns uint32 which gives the highest declared epoch.
// Returns []Diagnostic which lists invalid field types.
func computeRecordFieldMetrics(definition *Schema, record *RecordDeclaration) ([]fieldMetric, uint32, []Diagnostic) {
	metrics := make([]fieldMetric, len(record.Fields))
	var maximumEpoch uint32
	var diagnostics []Diagnostic

	for index := range record.Fields {
		field := &record.Fields[index]
		maximumEpoch = max(maximumEpoch, field.Since)
		metric, fieldDiagnostics := resolveRecordFieldMetric(definition, field)
		diagnostics = append(diagnostics, fieldDiagnostics...)
		if definition.diagnosticsExceeded(diagnostics) {
			return nil, 0, diagnostics
		}
		metrics[index] = metric
	}
	return metrics, maximumEpoch, diagnostics
}

// resolveRecordFieldMetric computes wire width, alignment, and bitmask status for field.
//
// Takes definition (*Schema) which supplies the schema.
// Takes field (*FieldDeclaration) which supplies the field declaration.
//
// Returns fieldMetric which describes byte layout and presence requirements.
// Returns []Diagnostic which lists the layout errors found during resolution.
func resolveRecordFieldMetric(definition *Schema, field *FieldDeclaration) (fieldMetric, []Diagnostic) {
	switch field.Type.Kind {
	case TypeScalar:
		return fieldMetric{
			size:         field.Type.Scalar.Size(),
			alignment:    field.Type.Scalar.Alignment(),
			bitmaskBit:   0,
			needsBitmask: field.Type.Optional,
		}, nil
	case TypeString:
		return fieldMetric{
			size:         ReferenceSize,
			alignment:    ReferenceAlignment,
			bitmaskBit:   0,
			needsBitmask: field.Type.Optional && field.Nullable,
		}, nil
	case TypeBytes:
		return fieldMetric{size: ReferenceSize, alignment: ReferenceAlignment, bitmaskBit: 0, needsBitmask: false}, nil
	case TypeSlice, TypeMap:
		return fieldMetric{size: SliceReferenceSize, alignment: SliceReferenceAlignment, bitmaskBit: 0, needsBitmask: false}, nil
	case TypeArray:
		size, alignment, diagnostics := resolveInlineTypeMetrics(definition, &field.Type, nil, 0)
		return fieldMetric{size: size, alignment: alignment, bitmaskBit: 0, needsBitmask: field.Type.Optional}, diagnostics
	case TypeNamed:
		return resolveNamedRecordFieldMetric(definition, field)
	default:
		return fieldMetric{}, []Diagnostic{newErrorDiagnostic(CodeUnknownType, field.Position, "unsupported field type kind")}
	}
}

// resolveNamedRecordFieldMetric resolves a named enum, struct, union, or record field.
//
// Takes definition (*Schema) which supplies the schema.
// Takes field (*FieldDeclaration) which supplies the field declaration.
//
// Returns fieldMetric which describes byte layout and presence requirements.
// Returns []Diagnostic which lists the layout errors found during resolution.
func resolveNamedRecordFieldMetric(definition *Schema, field *FieldDeclaration) (fieldMetric, []Diagnostic) {
	name := field.Type.Name
	if enumDeclaration, ok := definition.EnumByName(name); ok {
		return fieldMetric{
			size:         enumDeclaration.Underlying.Size(),
			alignment:    enumDeclaration.Underlying.Alignment(),
			bitmaskBit:   0,
			needsBitmask: field.Type.Optional,
		}, nil
	}
	if structDeclaration, ok := definition.StructByName(name); ok {
		return fieldMetric{
			size:         structDeclaration.Size,
			alignment:    structDeclaration.Alignment,
			bitmaskBit:   0,
			needsBitmask: field.Type.Optional,
		}, nil
	}
	if _, ok := definition.RecordByName(name); ok {
		return fieldMetric{size: ReferenceSize, alignment: ReferenceAlignment, bitmaskBit: 0, needsBitmask: false}, nil
	}
	if _, ok := definition.UnionByName(name); ok {
		return fieldMetric{size: UnionSize, alignment: UnionAlignment, bitmaskBit: 0, needsBitmask: false}, nil
	}
	return fieldMetric{}, []Diagnostic{newErrorDiagnostic(
		CodeUnknownType,
		field.Position,
		fmt.Sprintf("unknown type %q on field %q", name, field.Name),
	)}
}

// groupFieldsByEpoch partitions field indices by their @since epoch in declaration order.
//
// Takes fields ([]FieldDeclaration) which lists the fields in declaration order.
// Takes maximumEpoch (uint32) which gives the highest field epoch.
//
// Returns [][]int which lists field indices for each epoch in declaration order.
func groupFieldsByEpoch(fields []FieldDeclaration, maximumEpoch uint32) [][]int {
	byEpoch := make([][]int, maximumEpoch+1)
	for index := range fields {
		epoch := fields[index].Since
		byEpoch[epoch] = append(byEpoch[epoch], index)
	}
	return byEpoch
}

// checkContiguousEpochs emits P024 when a non-empty record skips an intermediate epoch.
//
// Takes definition (*Schema) which sets the diagnostic limit.
// Takes record (*RecordDeclaration) which supplies the record declaration.
// Takes byEpoch ([][]int) which groups field indices by their declared epoch.
//
// Returns []Diagnostic which lists the layout errors found during resolution.
func checkContiguousEpochs(definition *Schema, record *RecordDeclaration, byEpoch [][]int) []Diagnostic {
	if len(record.Fields) == 0 || len(byEpoch) <= 1 {
		return nil
	}
	var diagnostics []Diagnostic
	for epoch := range byEpoch {
		if len(byEpoch[epoch]) == 0 {
			diagnostics = append(diagnostics, newErrorDiagnostic(
				CodeNonContiguousSince,
				record.Position,
				fmt.Sprintf("record %q has no fields for @since(%d)", record.Name, epoch),
			))
			if definition.diagnosticsExceeded(diagnostics) {
				return diagnostics
			}
		}
	}
	return diagnostics
}

// layoutSingleEpoch lays out fields and the presence mask in descending alignment order.
// Equally aligned fields retain their declaration order.
//
// Takes record (*RecordDeclaration) which supplies the record declaration.
// Takes epoch (uint32) which identifies the layout epoch.
// Takes startOffset (uint32) which locates the epoch within the record.
// Takes fieldIndices ([]int) which lists fields assigned to this epoch.
// Takes metrics ([]fieldMetric) which supplies field sizes, alignments and presence
// requirements.
//
// Returns EpochLayout which describes the aligned epoch and its padding.
// Returns []Diagnostic which reports mask, offset or field index errors.
func layoutSingleEpoch(
	record *RecordDeclaration,
	epoch uint32,
	startOffset uint32,
	fieldIndices []int,
	metrics []fieldMetric,
) (EpochLayout, []Diagnostic) {
	if record == nil || len(metrics) != len(record.Fields) {
		return EpochLayout{}, []Diagnostic{newErrorDiagnostic(CodeLimit, Position{}, "invalid epoch layout inputs")}
	}
	for _, index := range fieldIndices {
		if index < 0 || index >= len(metrics) {
			return EpochLayout{}, []Diagnostic{newErrorDiagnostic(CodeLimit, record.Position, "invalid epoch field index")}
		}
	}
	var diagnostics []Diagnostic
	bitCount := assignEpochBitmaskBits(fieldIndices, metrics)
	if bitCount > MaxPresenceBitsPerEpoch {
		diagnostics = append(diagnostics, newErrorDiagnostic(
			CodeTooManyBitmaskFields,
			record.Position,
			fmt.Sprintf("record %q epoch %d has %d bitmask fields (max %d)", record.Name, epoch, bitCount, MaxPresenceBitsPerEpoch),
		))
	}

	maskSize := bitmaskWidth(bitCount)
	if startOffset > maximumWireSize-maskSize {
		return EpochLayout{}, []Diagnostic{newErrorDiagnostic(CodeLimit, record.Position, "epoch mask exceeds the wire size limit")}
	}

	ordered := slices.Clone(fieldIndices)
	slices.SortStableFunc(ordered, func(left, right int) int {
		return cmp.Compare(metrics[right].alignment, metrics[left].alignment)
	})

	placement, ok := placeEpochFields(record, epoch, startOffset, maskSize, ordered, metrics)
	if !ok {
		return EpochLayout{}, []Diagnostic{newErrorDiagnostic(CodeLimit, record.Position, "record layout exceeds the wire size limit")}
	}

	endOffset := epochEndOffset(epoch, placement.cursor)
	if endOffset > placement.cursor {
		placement.pads = append(placement.pads, PadSpan{Offset: placement.cursor, Length: endOffset - placement.cursor})
	}

	return EpochLayout{
		Fields:            placement.fields,
		Pads:              placement.pads,
		Epoch:             epoch,
		StartOffset:       startOffset,
		EndOffset:         endOffset,
		BitmaskOffset:     placement.bitmaskOffset,
		BitmaskSize:       maskSize,
		BitmaskFieldCount: clampBitmaskCount(bitCount),
	}, diagnostics
}

// placeEpochFields assigns aligned field offsets and records interior padding.
//
// The presence mask precedes fields with the same alignment and follows fields with
// stricter alignment. If an offset exceeds the wire size limit, earlier fields retain
// their assigned layouts.
//
// Takes record (*RecordDeclaration) which receives the field layouts.
// Takes epoch (uint32) which identifies the layout epoch.
// Takes startOffset (uint32) which marks the start of the epoch.
// Takes maskSize (uint32) which gives the presence bitmask width in bytes.
// Takes ordered ([]int) which lists field indices in placement order.
// Takes metrics ([]fieldMetric) which supplies field sizes, alignments and presence
// requirements.
//
// Returns epochPlacement which records the placed fields, interior pads and offsets.
// Returns bool which reports whether all offsets fit.
func placeEpochFields(
	record *RecordDeclaration,
	epoch uint32,
	startOffset uint32,
	maskSize uint32,
	ordered []int,
	metrics []fieldMetric,
) (epochPlacement, bool) {
	placement := epochPlacement{
		fields:        make([]FieldLayout, 0, len(ordered)),
		pads:          make([]PadSpan, 0),
		bitmaskOffset: startOffset,
		cursor:        startOffset,
	}
	maskPending := maskSize > 0

	for _, fieldIndex := range ordered {
		metric := metrics[fieldIndex]
		if metric.alignment == 0 {
			continue
		}
		if maskPending && metric.alignment <= maskSize {
			if !placeEpochMask(&placement, maskSize) {
				return epochPlacement{}, false
			}
			maskPending = false
		}
		aligned, ok := placeAlignedSpan(&placement, metric.alignment, metric.size)
		if !ok {
			return epochPlacement{}, false
		}
		layout := makeFieldLayout(
			fieldIndex,
			aligned,
			metric.size,
			metric.alignment,
			epoch,
			metric.bitmaskBit,
			metric.needsBitmask,
		)
		record.Fields[fieldIndex].Layout = layout
		placement.fields = append(placement.fields, layout)
	}
	if maskPending && !placeEpochMask(&placement, maskSize) {
		return epochPlacement{}, false
	}
	return placement, true
}

// placeEpochMask records the aligned offset of the presence mask.
//
// Takes placement (*epochPlacement) which tracks the epoch cursor and padding spans.
// Takes maskSize (uint32) which gives the bitmask width and alignment in bytes.
//
// Returns bool which reports whether the bitmask fits within the wire size limit.
func placeEpochMask(placement *epochPlacement, maskSize uint32) bool {
	aligned, ok := placeAlignedSpan(placement, maskSize, maskSize)
	if !ok {
		return false
	}
	placement.bitmaskOffset = aligned
	return true
}

// placeAlignedSpan records alignment padding and advances the cursor past the item.
//
// Takes placement (*epochPlacement) which tracks the epoch cursor and padding spans.
// Takes alignment (uint32) which gives the required byte alignment.
// Takes size (uint32) which gives the item width in bytes.
//
// Returns uint32 which gives the aligned start offset or zero on failure.
// Returns bool which reports whether the item fits within the wire size limit.
func placeAlignedSpan(placement *epochPlacement, alignment, size uint32) (uint32, bool) {
	aligned, ok := checkedOffset(placement.cursor, alignment, size)
	if !ok {
		return 0, false
	}
	if aligned > placement.cursor {
		placement.pads = append(placement.pads, PadSpan{Offset: placement.cursor, Length: aligned - placement.cursor})
	}
	placement.cursor = aligned + size
	return aligned, true
}

// assignEpochBitmaskBits assigns presence bits in declaration order.
//
// Takes fieldIndices ([]int) which lists fields assigned to this epoch.
// Takes metrics ([]fieldMetric) which supplies field sizes, alignments and presence
// requirements.
//
// Returns int which counts fields requiring a bit.
func assignEpochBitmaskBits(fieldIndices []int, metrics []fieldMetric) int {
	bitCount := 0
	for _, fieldIndex := range fieldIndices {
		if !metrics[fieldIndex].needsBitmask {
			continue
		}
		if bitCount < MaxPresenceBitsPerEpoch {
			metrics[fieldIndex].bitmaskBit = uint8(bitCount)
		}
		bitCount++
	}
	return bitCount
}

// computeIntroducedEpochs finds the earliest epoch that can reach each record.
//
// A field can introduce its target only once both the field and its owner exist. Roots
// start at epoch zero unless a secondary root declares a later epoch with @since.
// Unreachable records receive epoch zero.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns error which reports cancellation and its cause.
func computeIntroducedEpochs(ctx context.Context, definition *Schema) error {
	buckets := seedRootEpochs(definition)
	for epoch := 0; epoch < len(buckets); epoch++ {
		for head := 0; head < len(buckets[epoch]); head++ {
			if err := context.Cause(ctx); err != nil {
				return err
			}
			record := &definition.Records[buckets[epoch][head]]
			if int(record.IntroducedEpoch) != epoch {
				continue
			}
			buckets = queueReachableRecords(definition, record, buckets)
		}
	}
	for index := range definition.Records {
		if definition.Records[index].IntroducedEpoch == math.MaxUint32 {
			definition.Records[index].IntroducedEpoch = 0
		}
	}
	return nil
}

// queueReachableRecords schedules each target whose earliest epoch has improved.
//
// Takes definition (*Schema) which supplies the schema.
// Takes record (*RecordDeclaration) which supplies the record declaration.
// Takes buckets ([][]int) which groups pending records by earliest reachable epoch.
//
// Returns [][]int which contains the updated epoch buckets.
func queueReachableRecords(definition *Schema, record *RecordDeclaration, buckets [][]int) [][]int {
	for fieldIndex := range record.Fields {
		field := &record.Fields[fieldIndex]
		candidate := max(record.IntroducedEpoch, field.Since)
		if candidate > MaxEpoch {
			continue
		}
		for target := range definition.FieldTargetRecords(field) {
			if candidate >= definition.Records[target].IntroducedEpoch {
				continue
			}
			definition.Records[target].IntroducedEpoch = candidate
			buckets = appendEpochBucket(buckets, candidate, target)
		}
	}
	return buckets
}

// seedRootEpochs marks every record unreached and queues each root at its epoch.
//
// Roots with a record-level @since above MaxEpoch stay unreached for vet to report.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns [][]int which groups the roots by the epoch that introduces them.
func seedRootEpochs(definition *Schema) [][]int {
	buckets := make([][]int, 1)
	for index := range definition.Records {
		record := &definition.Records[index]
		record.IntroducedEpoch = math.MaxUint32
		if record.IsRoot && record.Since <= MaxEpoch {
			record.IntroducedEpoch = record.Since
			buckets = appendEpochBucket(buckets, record.Since, index)
		}
	}
	return buckets
}

// appendEpochBucket queues recordIndex in the bucket for epoch, growing buckets first.
//
// Takes buckets ([][]int) which groups pending records by epoch.
// Takes epoch (uint32) which must not exceed MaxEpoch.
// Takes recordIndex (int) which selects the record to queue.
//
// Returns [][]int which contains the updated epoch buckets.
func appendEpochBucket(buckets [][]int, epoch uint32, recordIndex int) [][]int {
	if int(epoch) >= len(buckets) {
		buckets = append(buckets, make([][]int, int(epoch)+1-len(buckets))...)
	}
	buckets[epoch] = append(buckets[epoch], recordIndex)
	return buckets
}

// computeSlabUsage tracks string and blob references across epochs.
//
// Takes definition (*Schema) which supplies the schema.
func computeSlabUsage(definition *Schema) {
	for recordIndex := range definition.Records {
		record := &definition.Records[recordIndex]
		for fieldIndex := range record.Fields {
			recordFieldSlabUsage(definition, record, &record.Fields[fieldIndex])
		}
	}
}

// recordFieldSlabUsage updates schema string and blob slab flags for one record field.
//
// Takes definition (*Schema) which supplies the schema.
// Takes record (*RecordDeclaration) which supplies the record declaration.
// Takes field (*FieldDeclaration) which supplies the field declaration.
func recordFieldSlabUsage(definition *Schema, record *RecordDeclaration, field *FieldDeclaration) {
	effectiveEpoch := max(record.IntroducedEpoch, field.Since)
	usesString, usesBlob := fieldSlabUsage(definition, &field.Type)
	if usesString {
		definition.UsesStrings = true
		if effectiveEpoch == 0 {
			definition.Epoch0UsesStrings = true
		}
	}
	if usesBlob {
		definition.UsesBlobs = true
		if effectiveEpoch == 0 {
			definition.Epoch0UsesBlobs = true
		}
	}
}

// fieldSlabUsage checks whether a field or its union cases reference a slab.
//
// Takes definition (*Schema) which supplies the schema.
// Takes expression (*TypeExpression) which describes the type expression.
//
// Returns bool which reports whether a string slab is needed.
// Returns bool which reports whether a blob slab is needed.
func fieldSlabUsage(definition *Schema, expression *TypeExpression) (usesStrings, usesBlobs bool) {
	switch expression.Kind {
	case TypeString:
		return true, false
	case TypeBytes:
		return false, true
	case TypeSlice:
		if expression.Element == nil {
			return false, false
		}
		return fieldSlabUsage(definition, expression.Element)
	case TypeNamed:
		unionDeclaration, ok := definition.UnionByName(expression.Name)
		if !ok {
			return false, false
		}
		return unionSlabUsage(unionDeclaration)
	default:
		return false, false
	}
}

// unionSlabUsage reports whether any variant of unionDeclaration uses strings or blobs.
//
// Takes unionDeclaration (*UnionDeclaration) which supplies the union declaration.
//
// Returns bool which reports whether a string slab is needed.
// Returns bool which reports whether a blob slab is needed.
func unionSlabUsage(unionDeclaration *UnionDeclaration) (usesStrings, usesBlobs bool) {
	for index := range unionDeclaration.Variants {
		switch unionDeclaration.Variants[index].PayloadKind {
		case UnionPayloadString:
			usesStrings = true
		case UnionPayloadBytes:
			usesBlobs = true
		case UnionPayloadUnit, UnionPayloadScalar, UnionPayloadEnum, UnionPayloadRecord:
		}
	}
	return usesStrings, usesBlobs
}

// yieldFieldTargetRecords passes each record index that field references to yield.
//
// Takes definition (*Schema) which supplies the schema.
// Takes field (*FieldDeclaration) which supplies the field declaration.
// Takes yield (func(int) bool) which receives each record index.
//
// Returns bool which is false when yield asked to stop.
func yieldFieldTargetRecords(definition *Schema, field *FieldDeclaration, yield func(int) bool) bool {
	switch field.Type.Kind {
	case TypeNamed:
		return yieldNamedTargetRecords(definition, field.Type.Name, yield)
	case TypeSlice:
		element := field.Type.Element
		if element == nil || element.Kind != TypeNamed {
			return true
		}
		return yieldNamedTargetRecords(definition, element.Name, yield)
	case TypeMap:
		if recordIndex, ok := definition.recordIndex[field.DesugaredRecord]; ok {
			return yield(recordIndex)
		}
		return true
	default:
		return true
	}
}

// yieldNamedTargetRecords passes the record named name, or every record payload of the
// union named name, to yield.
//
// Takes definition (*Schema) which supplies the schema.
// Takes name (string) which names a record or a union.
// Takes yield (func(int) bool) which receives each record index.
//
// Returns bool which is false when yield asked to stop.
func yieldNamedTargetRecords(definition *Schema, name string, yield func(int) bool) bool {
	if recordIndex, ok := definition.recordIndex[name]; ok {
		return yield(recordIndex)
	}
	unionDeclaration, ok := definition.UnionByName(name)
	if !ok {
		return true
	}
	for index := range unionDeclaration.Variants {
		variant := &unionDeclaration.Variants[index]
		if variant.PayloadKind != UnionPayloadRecord || variant.Payload == nil {
			continue
		}
		recordIndex, ok := definition.recordIndex[variant.Payload.Name]
		if ok && !yield(recordIndex) {
			return false
		}
	}
	return true
}

// hasTypeName reports whether name is already declared in any top-level namespace.
//
// Takes definition (*Schema) which supplies the schema.
// Takes name (string) which identifies the declaration.
//
// Returns bool which reports whether any declaration uses the name.
func hasTypeName(definition *Schema, name string) bool {
	if _, ok := definition.enumIndex[name]; ok {
		return true
	}
	if _, ok := definition.structIndex[name]; ok {
		return true
	}
	if _, ok := definition.unionIndex[name]; ok {
		return true
	}
	_, ok := definition.recordIndex[name]
	return ok
}

// findFieldIndex returns the index of field name in fields, or -1 if absent.
//
// Takes fields ([]FieldDeclaration) which lists the fields in declaration order.
// Takes name (string) which names the field.
//
// Returns int which selects the first matching field or is negative if absent.
func findFieldIndex(fields []FieldDeclaration, name string) int {
	if name == "" {
		return -1
	}
	for index := range fields {
		if fields[index].Name == name {
			return index
		}
	}
	return -1
}

// bitmaskWidth returns the byte width (0, 1, 2, 4, or 8) for count presence bits.
//
// Takes count (int) which counts required presence bits.
//
// Returns uint32 which gives the required mask size in bytes.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures count <= 0 ==> result == 0 claim=P-SCHEMA-LAYOUT
//rocq:ensures count > 0 && count <= bitmaskBitsUint8 ==> result == scalarWidth1 claim=P-SCHEMA-LAYOUT
//rocq:ensures count > bitmaskBitsUint8 && count <= bitmaskBitsUint16 ==> result == scalarWidth2 claim=P-SCHEMA-LAYOUT
//rocq:ensures count > bitmaskBitsUint16 && count <= bitmaskBitsUint32 ==> result == scalarWidth4 claim=P-SCHEMA-LAYOUT
//rocq:ensures count > bitmaskBitsUint32 ==> result == scalarWidth8 claim=P-SCHEMA-LAYOUT
//rocq:proof rocq/proofs/schema/bitmaskWidth.v#bitmaskWidth_contract
func bitmaskWidth(count int) uint32 {
	switch {
	case count <= 0:
		return 0
	case count <= bitmaskBitsUint8:
		return scalarWidth1
	case count <= bitmaskBitsUint16:
		return scalarWidth2
	case count <= bitmaskBitsUint32:
		return scalarWidth4
	default:
		return scalarWidth8
	}
}

// clampBitmaskCount converts bitCount into a bounded uint8 in 0..MaxPresenceBitsPerEpoch.
//
// Takes bitCount (int) which counts fields requiring presence bits.
//
// Returns uint8 which gives the count limited to the supported mask width.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures result <= MaxPresenceBitsPerEpoch claim=P-SCHEMA-LAYOUT
//rocq:ensures bitCount <= 0 ==> result == 0 claim=P-SCHEMA-LAYOUT
//rocq:ensures bitCount >= MaxPresenceBitsPerEpoch ==> result == MaxPresenceBitsPerEpoch claim=P-SCHEMA-LAYOUT
//rocq:ensures bitCount > 0 && bitCount < MaxPresenceBitsPerEpoch ==> result == bitCount claim=P-SCHEMA-LAYOUT
//rocq:proof rocq/proofs/schema/clampBitmaskCount.v#clampBitmaskCount_contract
func clampBitmaskCount(bitCount int) uint8 {
	if bitCount <= 0 {
		return 0
	}
	if bitCount >= MaxPresenceBitsPerEpoch {
		return MaxPresenceBitsPerEpoch
	}
	return uint8(bitCount)
}

// checkedOffset ensures the aligned field and its end fit a signed 32-bit offset.
//
// Takes cursor (uint32) which marks the next available byte.
// Takes alignment (uint32) which specifies the required byte alignment.
// Takes size (uint32) which counts the field bytes.
//
// Returns uint32 which gives the aligned field position on success.
// Returns bool which reports whether the full field fits the wire offset range.
//
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures result.1 ==> result.0 >= cursor claim=P-SCHEMA-LAYOUT
//rocq:ensures result.1 ==> result.0 + size <= maximumWireSize claim=P-SCHEMA-LAYOUT
//rocq:proof rocq/proofs/schema/checkedOffset.v#checkedOffset_contract
func checkedOffset(cursor, alignment, size uint32) (uint32, bool) {
	if cursor > maximumWireSize || alignment == 0 || alignment > RecordAlignment || alignment&(alignment-1) != 0 {
		return 0, false
	}
	aligned := alignUp(cursor, alignment)
	if aligned > maximumWireSize || size > maximumWireSize-aligned {
		return 0, false
	}
	return aligned, true
}

// alignUp rounds value up to the next multiple of power-of-two alignment.
//
// Takes value (uint32) which supplies the unaligned offset.
// Takes alignment (uint32) which specifies the required byte alignment.
//
// Returns uint32 which gives the rounded byte offset.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:compiler-differential reference=noopt claim=P-SCHEMA-LAYOUT
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures alignment <= 1 ==> result == value claim=P-SCHEMA-LAYOUT
//rocq:ensures alignment > 1 && (alignment & (alignment - 1)) == 0 ==> (result & (alignment - 1)) == 0 claim=P-SCHEMA-LAYOUT
//rocq:ensures alignment > 1 && (alignment & (alignment - 1)) == 0 && value <= rocq.maxu(32) - (alignment - 1) ==> result >= value && result < value + alignment claim=P-SCHEMA-LAYOUT
//rocq:proof rocq/proofs/schema/alignUp.v#alignUp_contract
func alignUp(value, alignment uint32) uint32 {
	if alignment <= 1 {
		return value
	}
	mask := alignment - 1
	return (value + mask) &^ mask
}

// epochEndOffset rounds cursor up to RecordAlignment, ensuring epoch zero occupies at
// least one aligned record slot.
//
// Takes epoch (uint32) which identifies the layout epoch.
// Takes cursor (uint32) which marks the byte offset past the last placed item.
//
// Returns uint32 which gives the aligned end offset of the epoch.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:requires cursor <= maximumWireSize claim=P-SCHEMA-LAYOUT
//rocq:ensures (result & (RecordAlignment - 1)) == 0 claim=P-SCHEMA-LAYOUT
//rocq:ensures result >= cursor claim=P-SCHEMA-LAYOUT
//rocq:ensures epoch == 0 ==> result >= RecordAlignment claim=P-SCHEMA-LAYOUT
//rocq:proof rocq/proofs/schema/epochEndOffset.v#epochEndOffset_contract
func epochEndOffset(epoch, cursor uint32) uint32 {
	endOffset := alignUp(cursor, RecordAlignment)
	if epoch == 0 && endOffset == 0 {
		return RecordAlignment
	}
	return endOffset
}

// slabIntroducedEpoch returns 0 when used in epoch 0, or 1 when introduced later.
//
// Takes usedInEpoch0 (bool) which reports whether the slab is needed in epoch zero.
//
// Returns uint32 which gives zero for original slabs and one for later additions.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures usedInEpoch0 ==> result == 0 claim=P-SCHEMA-LAYOUT
//rocq:ensures !usedInEpoch0 ==> result == 1 claim=P-SCHEMA-LAYOUT
//rocq:proof rocq/proofs/schema/slabIntroducedEpoch.v#slabIntroducedEpoch_contract
func slabIntroducedEpoch(usedInEpoch0 bool) uint32 {
	if usedInEpoch0 {
		return 0
	}
	return 1
}

// makeFieldLayout constructs a FieldLayout whose BitmaskBit stays within
// MaxPresenceBitsPerEpoch.
//
// Takes fieldIndex (int) which selects the field in declaration order.
// Takes offset (uint32) which locates the field in bytes.
// Takes size (uint32) which counts the field bytes.
// Takes alignment (uint32) which specifies the required byte alignment.
// Takes epoch (uint32) which identifies the layout epoch.
// Takes bitmaskBit (uint8) which selects the presence bit.
// Takes hasBitmask (bool) which records whether the field uses a presence bit.
//
// Returns FieldLayout which describes the field placement and presence bit.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-LAYOUT
//rocq:ensures result.BitmaskBit < MaxPresenceBitsPerEpoch claim=P-SCHEMA-LAYOUT
//rocq:ensures bitmaskBit >= MaxPresenceBitsPerEpoch ==> !result.HasBitmask && result.BitmaskBit == 0 claim=P-SCHEMA-LAYOUT
//rocq:ensures bitmaskBit < MaxPresenceBitsPerEpoch ==> result.HasBitmask == hasBitmask && result.BitmaskBit == bitmaskBit claim=P-SCHEMA-LAYOUT
func makeFieldLayout(
	fieldIndex int,
	offset, size, alignment, epoch uint32,
	bitmaskBit uint8,
	hasBitmask bool,
) FieldLayout {
	if bitmaskBit >= MaxPresenceBitsPerEpoch {
		bitmaskBit = 0
		hasBitmask = false
	}
	return FieldLayout{
		FieldIndex: fieldIndex,
		Offset:     offset,
		Size:       size,
		Alignment:  alignment,
		Epoch:      epoch,
		BitmaskBit: bitmaskBit,
		HasBitmask: hasBitmask,
	}
}

// newErrorDiagnostic constructs a SeverityError Diagnostic.
//
// Takes code (string) which identifies the diagnostic.
// Takes position (Position) which locates the source of the finding.
// Takes message (string) which describes the problem.
//
// Returns Diagnostic which records the error and its source position.
func newErrorDiagnostic(code string, position Position, message string) Diagnostic {
	return Diagnostic{
		Code:     code,
		Message:  message,
		Position: position,
		Severity: SeverityError,
	}
}
