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

package periwinkleinstrument

import (
	"cmp"
	"errors"
	"go/ast"
	"go/token"
	"slices"
	"strings"
)

// extractTables walks all parsed files to extract every static descriptor table.
//
// Returns error which reports malformed or unreadable table literals.
func (e *tvASTExtractor) extractTables() error {
	for _, file := range e.files {
		if err := e.extractFileTables(file); err != nil {
			return err
		}
	}
	slices.SortFunc(e.tables.dagSpecs, func(left, right tvDAGSpec) int {
		return cmp.Compare(left.name, right.name)
	})
	slices.SortFunc(e.tables.treeSpecs, func(left, right tvTreeSpec) int {
		return cmp.Compare(left.name, right.name)
	})
	slices.SortFunc(e.tables.stringSpecs, func(left, right tvStringRecordSpec) int {
		return cmp.Compare(left.sectionID, right.sectionID)
	})
	slices.SortFunc(e.tables.partialConfigs, func(left, right tvPartialConfig) int {
		return cmp.Compare(left.name, right.name)
	})
	return nil
}

// extractFileTables extracts package-level descriptor vars and StringRecordSpec calls.
//
// Takes file (*ast.File) which supplies one parsed generated Go file.
//
// Returns error which reports malformed descriptor table syntax.
func (e *tvASTExtractor) extractFileTables(file *ast.File) error {
	for _, declaration := range file.Decls {
		switch typed := declaration.(type) {
		case *ast.GenDecl:
			if typed.Tok != token.VAR {
				continue
			}
			if err := e.extractVarTables(typed.Specs); err != nil {
				return err
			}
		case *ast.FuncDecl:
			e.extractStringRecordSpecs(typed)
		}
	}
	return nil
}

// extractVarTables inspects one var block for known descriptor table variables.
//
// Takes specifications ([]ast.Spec) which lists the var declarations.
//
// Returns error which reports malformed descriptor literal structure.
func (e *tvASTExtractor) extractVarTables(specifications []ast.Spec) error {
	for _, specification := range specifications {
		valueSpec, ok := specification.(*ast.ValueSpec)
		if !ok {
			continue
		}
		for index, identifier := range valueSpec.Names {
			if index >= len(valueSpec.Values) {
				continue
			}
			if err := e.extractNamedVar(identifier.Name, valueSpec.Values[index]); err != nil {
				return err
			}
		}
	}
	return nil
}

// extractNamedVar dispatches one package-level var to its table parser.
//
// Takes name (string) which names the Go variable.
// Takes value (ast.Expr) which holds its initialiser expression.
//
// Returns error which reports a malformed composite literal.
func (e *tvASTExtractor) extractNamedVar(name string, value ast.Expr) error {
	composite, ok := value.(*ast.CompositeLit)
	if !ok {
		return nil
	}
	switch {
	case name == tvVarSectionSpecs:
		specs, err := e.parseSectionSpecs(composite)
		if err != nil {
			return err
		}
		e.tables.sectionSpecs = specs
	case name == tvVarJSONSchema:
		parsed, err := e.parseJSONSchema(composite)
		if err != nil {
			return err
		}
		e.tables.jsonSchema = parsed
	case strings.HasPrefix(name, tvPrefixDAGSpec):
		parsed, err := e.parseDAGSpec(name, composite)
		if err != nil {
			return err
		}
		e.tables.dagSpecs = append(e.tables.dagSpecs, parsed)
	case strings.HasPrefix(name, tvPrefixTreeSpec):
		parsed, err := e.parseTreeSpec(name, composite)
		if err != nil {
			return err
		}
		e.tables.treeSpecs = append(e.tables.treeSpecs, parsed)
	case strings.HasPrefix(name, tvPrefixPartialConfig):
		parsed, err := e.parsePartialConfig(name, composite)
		if err != nil {
			return err
		}
		e.tables.partialConfigs = append(e.tables.partialConfigs, parsed)
	}
	return nil
}

// parseSectionSpecs parses pwkSectionSpecs = [...]wire.SectionSpec{...}.
//
// Takes composite (*ast.CompositeLit) which holds the array literal.
//
// Returns []tvSectionSpec which holds every parsed section descriptor.
// Returns error which reports an invalid element literal.
func (e *tvASTExtractor) parseSectionSpecs(composite *ast.CompositeLit) ([]tvSectionSpec, error) {
	return parseCompositeSlice(composite, "SectionSpec", e.parseSingleSectionSpec)
}

// parseSingleSectionSpec parses one wire.SectionSpec composite literal.
//
// Takes item (*ast.CompositeLit) which holds one section descriptor literal.
//
// Returns tvSectionSpec which contains the extracted fields.
// Returns error which reports a malformed integer or strides field.
func (e *tvASTExtractor) parseSingleSectionSpec(item *ast.CompositeLit) (tvSectionSpec, error) {
	var spec tvSectionSpec
	intTargets := map[string]*int64{
		"ID":     &spec.id,
		"Kind":   &spec.kind,
		"Stride": &spec.stride,
	}
	for _, field := range item.Elts {
		key, value, ok := keyedField(field)
		if !ok {
			continue
		}
		if destination, isInt := intTargets[key]; isInt {
			parsed, err := e.requireInt(value, "SectionSpec."+key)
			if err != nil {
				return tvSectionSpec{}, err
			}
			*destination = parsed
			continue
		}
		if key == "Strides" {
			list, err := e.parseIntSlice(value, "SectionSpec.Strides")
			if err != nil {
				return tvSectionSpec{}, err
			}
			spec.strides = list
		}
	}
	return spec, nil
}

// parseDAGSpec parses one wire.DAGSpec composite literal.
//
// Takes name (string) which names the Go variable.
// Takes composite (*ast.CompositeLit) which holds the DAGSpec literal.
//
// Returns tvDAGSpec which holds the parsed graph table.
// Returns error which reports malformed fields.
func (e *tvASTExtractor) parseDAGSpec(name string, composite *ast.CompositeLit) (tvDAGSpec, error) {
	spec := tvDAGSpec{
		name:            name,
		vertices:        nil,
		intermediates:   nil,
		externalSources: nil,
		edges:           nil,
		unionArms:       nil,
		anchorSectionID: 0,
		anchorIsRoot:    false,
	}
	for _, field := range composite.Elts {
		key, value, ok := keyedField(field)
		if !ok {
			continue
		}
		if err := e.applyDAGSpecField(&spec, key, value); err != nil {
			return tvDAGSpec{}, err
		}
	}
	return spec, nil
}

// applyDAGSpecField parses one named field of a wire.DAGSpec literal.
//
// Takes spec (*tvDAGSpec) which receives the parsed field.
// Takes key (string) which names the struct field.
// Takes value (ast.Expr) which holds the field expression.
//
// Returns error which reports a malformed field value.
func (e *tvASTExtractor) applyDAGSpecField(spec *tvDAGSpec, key string, value ast.Expr) error {
	switch key {
	case "Vertices":
		nodes, err := e.parseDAGNodeSlice(value)
		if err != nil {
			return err
		}
		spec.vertices = nodes
	case "Intermediates":
		nodes, err := e.parseDAGNodeSlice(value)
		if err != nil {
			return err
		}
		spec.intermediates = nodes
	case "ExternalSources":
		nodes, err := e.parseDAGNodeSlice(value)
		if err != nil {
			return err
		}
		spec.externalSources = nodes
	case "Edges":
		edges, err := e.parseDAGEdgeSlice(value)
		if err != nil {
			return err
		}
		spec.edges = edges
	case "UnionArms":
		arms, err := e.parseDAGUnionArmSlice(value)
		if err != nil {
			return err
		}
		spec.unionArms = arms
	case "AnchorSectionID":
		parsed, err := e.requireInt(value, "DAGSpec.AnchorSectionID")
		if err != nil {
			return err
		}
		spec.anchorSectionID = parsed
	case "AnchorIsRoot":
		spec.anchorIsRoot = evalBool(value)
	}
	return nil
}

// parseTreeSpec parses one wire.TreeSpec composite literal.
//
// Takes name (string) which names the Go variable.
// Takes composite (*ast.CompositeLit) which holds the TreeSpec literal.
//
// Returns tvTreeSpec which holds the parsed tree descriptor.
// Returns error which reports malformed fields.
func (e *tvASTExtractor) parseTreeSpec(name string, composite *ast.CompositeLit) (tvTreeSpec, error) {
	spec := tvTreeSpec{
		name:                   name,
		intermediates:          nil,
		intermediateSectionIDs: nil,
		edges:                  nil,
		unionArms:              nil,
		anchorSortKeyOffset:    0,
		anchorSortKeySize:      0,
		anchorSlot:             0,
		anchorSectionID:        0,
		anchorEdgeStart:        0,
		anchorEdgeCount:        0,
		anchorSortKeyKind:      0,
	}
	for _, field := range composite.Elts {
		key, value, ok := keyedField(field)
		if !ok {
			continue
		}
		if err := e.applyTreeSpecField(&spec, key, value); err != nil {
			return tvTreeSpec{}, err
		}
	}
	return spec, nil
}

// applyTreeSpecField parses one named field of a wire.TreeSpec literal.
//
// Takes spec (*tvTreeSpec) which receives the parsed field.
// Takes key (string) which names the struct field.
// Takes value (ast.Expr) which holds the field expression.
//
// Returns error which reports a malformed field value.
func (e *tvASTExtractor) applyTreeSpecField(spec *tvTreeSpec, key string, value ast.Expr) error {
	switch key {
	case "Intermediates":
		nodes, err := e.parseDAGNodeSlice(value)
		if err != nil {
			return err
		}
		spec.intermediates = nodes
	case "IntermediateSectionIDs":
		ids, err := e.parseIntSlice(value, "TreeSpec.IntermediateSectionIDs")
		if err != nil {
			return err
		}
		spec.intermediateSectionIDs = ids
	case "Edges":
		edges, err := e.parseDAGEdgeSlice(value)
		if err != nil {
			return err
		}
		spec.edges = edges
	case "UnionArms":
		arms, err := e.parseDAGUnionArmSlice(value)
		if err != nil {
			return err
		}
		spec.unionArms = arms
	default:
		return e.applyTreeSpecScalar(spec, key, value)
	}
	return nil
}

// applyTreeSpecScalar parses integer fields of a wire.TreeSpec literal.
//
// Takes spec (*tvTreeSpec) which receives the parsed integer field.
// Takes key (string) which names the struct field.
// Takes value (ast.Expr) which holds the integer expression.
//
// Returns error which reports an invalid integer expression.
func (e *tvASTExtractor) applyTreeSpecScalar(spec *tvTreeSpec, key string, value ast.Expr) error {
	targets := map[string]*int64{
		"AnchorSortKeyOffset": &spec.anchorSortKeyOffset,
		"AnchorSortKeySize":   &spec.anchorSortKeySize,
		"AnchorSlot":          &spec.anchorSlot,
		"AnchorSectionID":     &spec.anchorSectionID,
		"AnchorEdgeStart":     &spec.anchorEdgeStart,
		"AnchorEdgeCount":     &spec.anchorEdgeCount,
		"AnchorSortKeyKind":   &spec.anchorSortKeyKind,
	}
	destination, ok := targets[key]
	if !ok {
		return nil
	}
	parsed, err := e.requireInt(value, "TreeSpec."+key)
	if err != nil {
		return err
	}
	*destination = parsed
	return nil
}

// parseIntFields populates integer struct fields from keyed composite entries.
//
// Takes item (*ast.CompositeLit) which holds the struct composite literal.
// Takes prefix (string) which labels error messages with the struct type name.
// Takes targets (map[string]*int64) which maps Go field names to target pointers.
//
// Returns error which reports any unevaluable integer field.
func (e *tvASTExtractor) parseIntFields(
	item *ast.CompositeLit,
	prefix string,
	targets map[string]*int64,
) error {
	for _, field := range item.Elts {
		key, value, ok := keyedField(field)
		if !ok {
			continue
		}
		destination, found := targets[key]
		if !found {
			continue
		}
		parsed, err := e.requireInt(value, prefix+"."+key)
		if err != nil {
			return err
		}
		*destination = parsed
	}
	return nil
}

// parseDAGNodeSlice parses a []wire.DAGNodeSpec composite literal.
//
// Takes expression (ast.Expr) which holds the slice literal.
//
// Returns []tvDAGNode which holds every parsed node.
// Returns error which reports malformed elements.
func (e *tvASTExtractor) parseDAGNodeSlice(expression ast.Expr) ([]tvDAGNode, error) {
	return parseCompositeSlice(expression, "DAGNodeSpec", func(item *ast.CompositeLit) (tvDAGNode, error) {
		var node tvDAGNode
		err := e.parseIntFields(item, "DAGNodeSpec", map[string]*int64{
			"Slot":      &node.slot,
			"EdgeStart": &node.edgeStart,
			"EdgeCount": &node.edgeCount,
		})
		return node, err
	})
}

// parseDAGEdgeSlice parses a []wire.DAGEdgeSpec composite literal.
//
// Takes expression (ast.Expr) which holds the slice literal.
//
// Returns []tvDAGEdge which holds every parsed edge.
// Returns error which reports malformed elements.
func (e *tvASTExtractor) parseDAGEdgeSlice(expression ast.Expr) ([]tvDAGEdge, error) {
	return parseCompositeSlice(expression, "DAGEdgeSpec", func(item *ast.CompositeLit) (tvDAGEdge, error) {
		var edge tvDAGEdge
		err := e.parseIntFields(item, "DAGEdgeSpec", map[string]*int64{
			"FieldOffset":  &edge.fieldOffset,
			"MinStride":    &edge.minStride,
			"TargetSlot":   &edge.targetSlot,
			"ArmStart":     &edge.armStart,
			"ArmCount":     &edge.armCount,
			"TargetVertex": &edge.targetVertex,
			"TargetNode":   &edge.targetNode,
			"Kind":         &edge.kind,
		})
		return edge, err
	})
}

// parseDAGUnionArmSlice parses a []wire.DAGUnionArm composite literal.
//
// Takes expression (ast.Expr) which holds the slice literal.
//
// Returns []tvDAGUnionArm which holds every parsed arm.
// Returns error which reports malformed elements.
func (e *tvASTExtractor) parseDAGUnionArmSlice(expression ast.Expr) ([]tvDAGUnionArm, error) {
	return parseCompositeSlice(expression, "DAGUnionArm", func(item *ast.CompositeLit) (tvDAGUnionArm, error) {
		var arm tvDAGUnionArm
		err := e.parseIntFields(item, "DAGUnionArm", map[string]*int64{
			"TargetVertex": &arm.targetVertex,
			"TargetNode":   &arm.targetNode,
			"Tag":          &arm.tag,
		})
		return arm, err
	})
}

// extractStringRecordSpecs walks a function for wire.VerifyStringRecords1..4 calls.
//
// Takes function (*ast.FuncDecl) which may delegate to VerifyStringRecordsN.
func (e *tvASTExtractor) extractStringRecordSpecs(function *ast.FuncDecl) {
	if function.Body == nil {
		return
	}
	ast.Inspect(function.Body, func(node ast.Node) bool {
		call, ok := node.(*ast.CallExpr)
		if !ok || len(call.Args) < tvMinVerifyStringArgs {
			return true
		}
		count, matched := verifyStringRecordsArity(call.Fun)
		if !matched {
			return true
		}
		composite, ok := call.Args[tvVerifyStringSpecArg].(*ast.CompositeLit)
		if !ok {
			return true
		}
		spec, ok := e.parseStringRecordSpec(composite, count)
		if ok {
			e.tables.stringSpecs = append(e.tables.stringSpecs, spec)
		}
		return true
	})
}

// parseStringRecordSpec parses one wire.StringRecordSpec composite literal.
//
// Takes composite (*ast.CompositeLit) which holds the spec literal.
// Takes stringCount (int) which gives the arity from VerifyStringRecordsN.
//
// Returns tvStringRecordSpec which contains the extracted descriptor.
// Returns bool which reports whether parsing succeeded.
func (e *tvASTExtractor) parseStringRecordSpec(
	composite *ast.CompositeLit,
	stringCount int,
) (tvStringRecordSpec, bool) {
	var (
		spec       tvStringRecordSpec
		padOffsets []int64
		padLengths []int64
		padCount   int64
	)
	intTargets := map[string]*int64{
		"SectionID":   &spec.sectionID,
		"Stride":      &spec.stride,
		"BoundedMask": &spec.boundedMask,
		"PaddingMask": &spec.paddingMask,
		"PadCount":    &padCount,
	}
	sliceTargets := map[string]*[]int64{
		"StrOffsets": &spec.strOffsets,
		"PadOffsets": &padOffsets,
		"PadLengths": &padLengths,
	}
	for _, field := range composite.Elts {
		key, value, ok := keyedField(field)
		if !ok {
			continue
		}
		if !e.applyStringSpecField(key, value, intTargets, sliceTargets) {
			return tvStringRecordSpec{}, false
		}
	}
	if len(spec.strOffsets) > stringCount {
		spec.strOffsets = spec.strOffsets[:stringCount]
	}
	count := int(padCount)
	if count > 0 && count <= len(padOffsets) && count <= len(padLengths) {
		spec.padOffsets = padOffsets[:count]
		spec.padLengths = padLengths[:count]
	}
	return spec, true
}

// applyStringSpecField parses one field of a wire.StringRecordSpec literal.
//
// Takes key (string) which names the struct field.
// Takes value (ast.Expr) which holds the field value expression.
// Takes intTargets (map[string]*int64) which maps scalar field names to slots.
// Takes sliceTargets (map[string]*[]int64) which maps array field names to slots.
//
// Returns bool which reports whether parsing succeeded.
func (e *tvASTExtractor) applyStringSpecField(
	key string,
	value ast.Expr,
	intTargets map[string]*int64,
	sliceTargets map[string]*[]int64,
) bool {
	if destination, isInt := intTargets[key]; isInt {
		parsed, ok := e.evalInt(value)
		if !ok {
			return false
		}
		*destination = parsed
		return true
	}
	if destination, isSlice := sliceTargets[key]; isSlice {
		values, err := e.parseIntSlice(value, key)
		if err != nil {
			return false
		}
		*destination = values
	}
	return true
}

// parsePartialConfig parses one wire.PartialOpenConfig composite literal.
//
// Takes name (string) which names the Go variable.
// Takes composite (*ast.CompositeLit) which holds the PartialOpenConfig literal.
//
// Returns tvPartialConfig which holds the extracted partial configuration.
// Returns error which reports malformed fields.
func (e *tvASTExtractor) parsePartialConfig(
	name string,
	composite *ast.CompositeLit,
) (tvPartialConfig, error) {
	config := tvPartialConfig{
		name:              name,
		unreachableSlots:  nil,
		rootSectionID:     0,
		rootSlot:          0,
		stringSlot:        0,
		blobSlot:          0,
		requireSingleRoot: false,
	}
	for _, field := range composite.Elts {
		key, value, ok := keyedField(field)
		if !ok {
			continue
		}
		if err := e.applyPartialConfigField(&config, key, value); err != nil {
			return tvPartialConfig{}, err
		}
	}
	return config, nil
}

// applyPartialConfigField parses one field of wire.PartialOpenConfig.
//
// Takes config (*tvPartialConfig) which receives the parsed field.
// Takes key (string) which names the struct field.
// Takes value (ast.Expr) which holds the field expression.
//
// Returns error which reports an invalid field expression.
func (e *tvASTExtractor) applyPartialConfigField(
	config *tvPartialConfig,
	key string,
	value ast.Expr,
) error {
	switch key {
	case "UnreachableSlots":
		slots, err := e.parseIntSlice(value, "PartialOpenConfig.UnreachableSlots")
		if err != nil {
			return err
		}
		config.unreachableSlots = slots
	case "RootSectionID":
		parsed, err := e.requireInt(value, "PartialOpenConfig.RootSectionID")
		if err != nil {
			return err
		}
		config.rootSectionID = parsed
	case "RootSlot":
		parsed, err := e.requireInt(value, "PartialOpenConfig.RootSlot")
		if err != nil {
			return err
		}
		config.rootSlot = parsed
	case "StringSlot":
		parsed, err := e.requireInt(value, "PartialOpenConfig.StringSlot")
		if err != nil {
			return err
		}
		config.stringSlot = parsed
	case "BlobSlot":
		parsed, err := e.requireInt(value, "PartialOpenConfig.BlobSlot")
		if err != nil {
			return err
		}
		config.blobSlot = parsed
	case "RequireSingleRoot":
		config.requireSingleRoot = evalBool(value)
	}
	return nil
}

// parseJSONSchema parses var pwkJSONSchema = wire.JSONSchema{...}.
//
// Takes composite (*ast.CompositeLit) which holds the JSONSchema literal.
//
// Returns *tvJSONSchema which holds the extracted JSON schema descriptor.
// Returns error which reports malformed elements.
func (e *tvASTExtractor) parseJSONSchema(composite *ast.CompositeLit) (*tvJSONSchema, error) {
	schema := &tvJSONSchema{
		enumWidths: nil,
		records:    nil,
		structs:    nil,
		unions:     nil,
		types:      nil,
		enumCount:  0,
	}
	for _, field := range composite.Elts {
		key, value, ok := keyedField(field)
		if !ok {
			continue
		}
		if err := e.applyJSONSchemaField(schema, key, value); err != nil {
			return nil, err
		}
	}
	return schema, nil
}

// applyJSONSchemaField parses one top-level slice field of wire.JSONSchema.
//
// Takes schema (*tvJSONSchema) which receives the parsed slice.
// Takes key (string) which names the struct field.
// Takes value (ast.Expr) which holds the slice literal.
//
// Returns error which reports malformed elements.
func (e *tvASTExtractor) applyJSONSchemaField(
	schema *tvJSONSchema,
	key string,
	value ast.Expr,
) error {
	switch key {
	case "Records":
		records, err := e.parseJSONRecords(value)
		if err != nil {
			return err
		}
		schema.records = records
	case "Structs":
		structs, err := e.parseJSONStructs(value)
		if err != nil {
			return err
		}
		schema.structs = structs
	case "Unions":
		unions, err := e.parseJSONUnions(value)
		if err != nil {
			return err
		}
		schema.unions = unions
	case "Enums":
		widths, err := e.parseJSONEnumWidths(value)
		if err != nil {
			return err
		}
		schema.enumWidths = widths
		schema.enumCount = int64(len(widths))
	case "Types":
		types, err := e.parseJSONTypeSlice(value)
		if err != nil {
			return err
		}
		schema.types = types
	}
	return nil
}

// parseJSONRecords parses []wire.JSONRecordSpec.
//
// Takes expression (ast.Expr) which holds the slice literal.
//
// Returns []tvJSONRecord which holds every parsed record descriptor.
// Returns error which reports malformed elements.
func (e *tvASTExtractor) parseJSONRecords(expression ast.Expr) ([]tvJSONRecord, error) {
	return parseCompositeSlice(expression, "JSONRecordSpec", e.parseSingleJSONRecord)
}

// parseSingleJSONRecord parses one wire.JSONRecordSpec literal.
//
// Takes item (*ast.CompositeLit) which holds one record literal.
//
// Returns tvJSONRecord which contains the extracted record descriptor.
// Returns error which reports malformed fields.
func (e *tvASTExtractor) parseSingleJSONRecord(item *ast.CompositeLit) (tvJSONRecord, error) {
	var record tvJSONRecord
	for _, field := range item.Elts {
		key, value, ok := keyedField(field)
		if !ok {
			continue
		}
		switch key {
		case "Fields":
			fields, err := e.parseJSONFields(value)
			if err != nil {
				return tvJSONRecord{}, err
			}
			record.fields = fields
		case "Slot":
			parsed, err := e.requireInt(value, "JSONRecordSpec.Slot")
			if err != nil {
				return tvJSONRecord{}, err
			}
			record.slot = parsed
		case "Cycle":
			parsed, err := e.requireInt(value, "JSONRecordSpec.Cycle")
			if err != nil {
				return tvJSONRecord{}, err
			}
			record.cycle = parsed
		case "IsDepthNode":
			record.isDepthNode = evalBool(value)
		}
	}
	return record, nil
}

// parseJSONStructs parses []wire.JSONStructSpec.
//
// Takes expression (ast.Expr) which holds the slice literal.
//
// Returns []tvJSONStruct which holds every parsed inline struct descriptor.
// Returns error which reports malformed elements.
func (e *tvASTExtractor) parseJSONStructs(expression ast.Expr) ([]tvJSONStruct, error) {
	return parseCompositeSlice(expression, "JSONStructSpec", e.parseSingleJSONStruct)
}

// parseSingleJSONStruct parses one wire.JSONStructSpec literal.
//
// Takes item (*ast.CompositeLit) which holds one inline struct literal.
//
// Returns tvJSONStruct which contains the extracted struct descriptor.
// Returns error which reports malformed fields.
func (e *tvASTExtractor) parseSingleJSONStruct(item *ast.CompositeLit) (tvJSONStruct, error) {
	var parsedStruct tvJSONStruct
	for _, field := range item.Elts {
		key, value, ok := keyedField(field)
		if !ok {
			continue
		}
		switch key {
		case "Fields":
			fields, err := e.parseJSONFields(value)
			if err != nil {
				return tvJSONStruct{}, err
			}
			parsedStruct.fields = fields
		case "Size":
			parsed, err := e.requireInt(value, "JSONStructSpec.Size")
			if err != nil {
				return tvJSONStruct{}, err
			}
			parsedStruct.size = parsed
		}
	}
	return parsedStruct, nil
}

// parseJSONUnions parses []wire.JSONUnionSpec.
//
// Takes expression (ast.Expr) which holds the slice literal.
//
// Returns []tvJSONUnion which holds every parsed union descriptor.
// Returns error which reports malformed elements.
func (e *tvASTExtractor) parseJSONUnions(expression ast.Expr) ([]tvJSONUnion, error) {
	return parseCompositeSlice(expression, "JSONUnionSpec", e.parseSingleJSONUnion)
}

// parseSingleJSONUnion parses one wire.JSONUnionSpec literal.
//
// Takes item (*ast.CompositeLit) which holds one union literal.
//
// Returns tvJSONUnion which contains the extracted variants and cycle.
// Returns error which reports malformed fields.
func (e *tvASTExtractor) parseSingleJSONUnion(item *ast.CompositeLit) (tvJSONUnion, error) {
	var parsedUnion tvJSONUnion
	if err := e.parseIntFields(item, "JSONUnionSpec", map[string]*int64{
		"Cycle": &parsedUnion.cycle,
	}); err != nil {
		return tvJSONUnion{}, err
	}
	if value, found := findKeyedField(item, "Variants"); found {
		variants, err := e.parseJSONUnionVariants(value)
		if err != nil {
			return tvJSONUnion{}, err
		}
		parsedUnion.variants = variants
	}
	return parsedUnion, nil
}

// parseJSONUnionVariants parses []wire.JSONUnionVariantSpec.
//
// Takes expression (ast.Expr) which holds the slice literal.
//
// Returns []tvJSONUnionVariant which holds every parsed variant.
// Returns error which reports malformed elements.
func (e *tvASTExtractor) parseJSONUnionVariants(expression ast.Expr) ([]tvJSONUnionVariant, error) {
	return parseCompositeSlice(expression, "JSONUnionVariantSpec", func(item *ast.CompositeLit) (tvJSONUnionVariant, error) {
		var variant tvJSONUnionVariant
		if err := e.parseIntFields(item, "JSONUnionVariantSpec", map[string]*int64{
			"Tag": &variant.tag,
		}); err != nil {
			return tvJSONUnionVariant{}, err
		}
		if value, found := findKeyedField(item, "Payload"); found {
			payload, err := e.parseJSONType(value)
			if err != nil {
				return tvJSONUnionVariant{}, err
			}
			variant.payload = payload
		}
		return variant, nil
	})
}

// parseJSONEnumWidths extracts the underlying byte width of each JSONEnumSpec.
//
// Takes expression (ast.Expr) which holds []wire.JSONEnumSpec.
//
// Returns []int64 which holds the byte width of each enum's underlying integer.
// Returns error which reports malformed elements.
func (e *tvASTExtractor) parseJSONEnumWidths(expression ast.Expr) ([]int64, error) {
	return parseCompositeSlice(expression, "JSONEnumSpec", e.parseSingleJSONEnumWidth)
}

// parseSingleJSONEnumWidth extracts the byte width from one wire.JSONEnumSpec.
//
// Takes item (*ast.CompositeLit) which holds one enum descriptor literal.
//
// Returns int64 which gives the enum underlying scalar byte width.
// Returns error which reports a malformed Underlying field.
func (e *tvASTExtractor) parseSingleJSONEnumWidth(item *ast.CompositeLit) (int64, error) {
	width := tvWidthByte
	for _, field := range item.Elts {
		key, value, ok := keyedField(field)
		if !ok || key != "Underlying" {
			continue
		}
		kind, err := e.requireInt(value, "JSONEnumSpec.Underlying")
		if err != nil {
			return 0, err
		}
		width = jsonScalarWidth(kind)
	}
	return width, nil
}

// parseJSONFields parses []wire.JSONFieldSpec.
//
// Takes expression (ast.Expr) which holds the slice literal.
//
// Returns []tvJSONField which holds every parsed field descriptor.
// Returns error which reports malformed elements.
func (e *tvASTExtractor) parseJSONFields(expression ast.Expr) ([]tvJSONField, error) {
	return parseCompositeSlice(expression, "JSONFieldSpec", e.parseSingleJSONField)
}

// parseSingleJSONField parses one wire.JSONFieldSpec literal.
//
// Takes item (*ast.CompositeLit) which holds one field literal.
//
// Returns tvJSONField which contains the extracted field descriptor.
// Returns error which reports malformed fields.
func (e *tvASTExtractor) parseSingleJSONField(item *ast.CompositeLit) (tvJSONField, error) {
	var parsed tvJSONField
	intTargets := map[string]*int64{
		"Offset":        &parsed.offset,
		"EpochEnd":      &parsed.epochEnd,
		"BitmaskOffset": &parsed.bitmaskOffset,
		"BitmaskSize":   &parsed.bitmaskSize,
		"BitmaskBit":    &parsed.bitmaskBit,
	}
	for _, field := range item.Elts {
		key, value, ok := keyedField(field)
		if !ok {
			continue
		}
		if destination, isInt := intTargets[key]; isInt {
			number, err := e.requireInt(value, "JSONFieldSpec."+key)
			if err != nil {
				return tvJSONField{}, err
			}
			*destination = number
			continue
		}
		if err := e.applyJSONFieldSpecial(&parsed, key, value); err != nil {
			return tvJSONField{}, err
		}
	}
	return parsed, nil
}

// applyJSONFieldSpecial parses Name, Type and HasBitmask on JSONFieldSpec.
//
// Takes parsed (*tvJSONField) which receives the parsed field.
// Takes key (string) which names the struct field.
// Takes value (ast.Expr) which holds the field expression.
//
// Returns error which reports malformed Name or Type values.
func (e *tvASTExtractor) applyJSONFieldSpecial(
	parsed *tvJSONField,
	key string,
	value ast.Expr,
) error {
	switch key {
	case "Name":
		name, ok := evalString(value)
		if !ok {
			return errors.New("JSONFieldSpec.Name: expected string literal")
		}
		parsed.name = name
	case "Type":
		fieldType, err := e.parseJSONType(value)
		if err != nil {
			return err
		}
		parsed.fieldType = fieldType
	case "HasBitmask":
		parsed.hasBitmask = evalBool(value)
	}
	return nil
}

// parseJSONTypeSlice parses []wire.JSONTypeSpec.
//
// Takes expression (ast.Expr) which holds the slice literal.
//
// Returns []tvJSONType which holds every parsed type descriptor.
// Returns error which reports malformed elements.
func (e *tvASTExtractor) parseJSONTypeSlice(expression ast.Expr) ([]tvJSONType, error) {
	return parseCompositeSlice(expression, "JSONTypeSpec", e.parseJSONTypeComposite)
}

// parseJSONType parses one wire.JSONTypeSpec expression.
//
// Takes expression (ast.Expr) which holds the type literal.
//
// Returns tvJSONType which contains the extracted type descriptor.
// Returns error which reports malformed fields.
func (e *tvASTExtractor) parseJSONType(expression ast.Expr) (tvJSONType, error) {
	item, ok := expression.(*ast.CompositeLit)
	if !ok {
		return tvJSONType{}, errors.New("expected JSONTypeSpec composite literal")
	}
	return e.parseJSONTypeComposite(item)
}

// parseJSONTypeComposite parses one wire.JSONTypeSpec composite literal.
//
// Takes item (*ast.CompositeLit) which holds the type composite literal.
//
// Returns tvJSONType which contains the extracted type descriptor.
// Returns error which reports malformed fields.
func (e *tvASTExtractor) parseJSONTypeComposite(item *ast.CompositeLit) (tvJSONType, error) {
	var parsed tvJSONType
	intTargets := map[string]*int64{
		"Kind":        &parsed.kind,
		"ElemStride":  &parsed.elemStride,
		"ArrayLen":    &parsed.arrayLen,
		"TargetIndex": &parsed.targetIndex,
		"TargetSlot":  &parsed.targetSlot,
	}
	for _, field := range item.Elts {
		key, value, keyedOK := keyedField(field)
		if !keyedOK {
			continue
		}
		if destination, isInt := intTargets[key]; isInt {
			number, err := e.requireInt(value, "JSONTypeSpec."+key)
			if err != nil {
				return tvJSONType{}, err
			}
			*destination = number
			continue
		}
		switch key {
		case "Optional":
			parsed.optional = evalBool(value)
		case "IsRefVector":
			parsed.isRefVector = evalBool(value)
		}
	}
	return parsed, nil
}

// findKeyedField returns the expression assigned to want in a composite literal.
//
// Takes item (*ast.CompositeLit) which holds keyed struct fields.
// Takes want (string) which names the field key to locate.
//
// Returns ast.Expr which holds the field's value expression.
// Returns bool which reports whether want was present.
func findKeyedField(item *ast.CompositeLit, want string) (ast.Expr, bool) {
	for _, field := range item.Elts {
		key, value, ok := keyedField(field)
		if ok && key == want {
			return value, true
		}
	}
	return nil, false
}
