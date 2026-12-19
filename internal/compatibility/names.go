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
	"go/token"
	"strings"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// builtinValueTypeName is the schema keyword for the built-in dynamic value type.
	builtinValueTypeName = "value"

	// reusableScopeSize bounds the table cleared between generated types.
	reusableScopeSize = 128

	// recordSymbols counts the record type and both of its views.
	recordSymbols = 3

	// structSymbols counts the struct type and its view.
	structSymbols = 2

	// unionSymbols counts the union type, view, tag type and empty tag.
	unionSymbols = 4
)

// resetScope starts a fresh namespace without discarding earlier findings. Clearing a
// package-sized map for each small record would repeat work in proportion to the size of
// the entire schema.
//
// Takes fields (int) which counts declarations in the next scope.
func (t *symbolTable) resetScope(fields int) {
	if len(t.owners) > reusableScopeSize && len(t.owners) > fields {
		t.owners = make(map[string]string, fields)
		return
	}
	clear(t.owners)
}

// checkGeneratedNames checks the package and the methods of each generated view.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
//
// Returns error which reports cancellation and its cause.
func checkGeneratedNames(ctx context.Context, state *vetState) error {
	estimate := recordSymbols*len(state.recordNames) + structSymbols*len(state.structNames) + unionSymbols*len(state.unionNames)
	for index := range state.schema.Enums {
		estimate += len(state.schema.Enums[index].Values) + 1
	}
	table := symbolTable{
		diagnostics: nil,
		owners:      make(map[string]string, estimate),
		code:        schema.CodeNameCollision,
		limit:       state.limit,
	}
	declareRevisionSymbols(&table, state.schema, "")
	for index := range state.schema.Structs {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		declaration := &state.schema.Structs[index]
		table.resetScope(len(declaration.Fields))
		for fieldIndex := range declaration.Fields {
			field := &declaration.Fields[fieldIndex]
			declareField(state, &table, field.Name, field.Position)
		}
	}
	checkUnionNames(state, &table)
	for index := range state.schema.Records {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		record := &state.schema.Records[index]
		if record.Synthetic {
			continue
		}
		table.resetScope(len(record.Fields))
		checkViewNames(state, &table, record)
	}
	for _, diagnostic := range table.diagnostics {
		state.add(diagnostic.Code, diagnostic.Position, diagnostic.Message)
	}
	return nil
}

// checkUnionNames detects collisions between typed union accessors.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes table (*symbolTable) which tracks generated Go identifiers.
func checkUnionNames(state *vetState, table *symbolTable) {
	for index := range state.schema.Unions {
		declaration := &state.schema.Unions[index]
		table.resetScope(len(declaration.Variants))
		for variantIndex := range declaration.Variants {
			variant := &declaration.Variants[variantIndex]
			name := "As" + variant.Name
			table.declare(name, variant.Name, variant.Position)
			if variant.PayloadKind == schema.UnionPayloadString || variant.PayloadKind == schema.UnionPayloadBytes {
				table.declare(name+"Reference", variant.Name, variant.Position)
			}
			if variant.PayloadKind == schema.UnionPayloadString {
				table.declare(name+"Bytes", variant.Name, variant.Position)
				table.declare(name+"Pinned", variant.Name, variant.Position)
			}
		}
	}
}

// declareField checks that a schema field produces an exported Go name.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes name (string) which names the field.
// Takes position (schema.Position) which locates the declaration in the source.
//
// Returns string which contains the exported name or is empty for invalid input.
func declareField(state *vetState, table *symbolTable, name string, position schema.Position) string {
	exported := schema.ExportGoName(name)
	if !token.IsExported(exported) {
		state.add(schema.CodeNameCollision, position, fmt.Sprintf("field %q does not produce an exported Go identifier", name))
		return ""
	}
	table.declare(exported, name, position)
	return exported
}

// checkViewNames reserves live field names before choosing reference accessor names.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes record (*schema.RecordDeclaration) which supplies the record declaration.
func checkViewNames(state *vetState, table *symbolTable, record *schema.RecordDeclaration) {
	switch record.Name {
	case "RecordBytes", "StringBytes", "BlobBytes":
		state.add(schema.CodeNameCollision, record.Position, fmt.Sprintf("record %q collides with section method %sAt", record.Name, record.Name))
	}
	var rangeGetters map[string]bool
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated {
			continue
		}
		exported := declareField(state, table, field.Name, field.Position)
		if prefix, ok := strings.CutSuffix(exported, "Range"); ok && hasPartialGetter(state, field) {
			if rangeGetters == nil {
				rangeGetters = make(map[string]bool)
			}
			rangeGetters[prefix] = true
		}
	}
	if record.IsRoot {
		checkRootNames(state, table, record)
	}
	for index := range record.Fields {
		field := &record.Fields[index]
		if field.Deprecated {
			continue
		}
		checkAccessorNames(state, table, field, rangeGetters)
	}
}

// hasPartialGetter reports whether a partial view uses the field name unchanged.
//
// Takes state (*vetState) which indexes named types.
// Takes field (*schema.FieldDeclaration) which supplies a live record field.
//
// Returns bool which distinguishes direct getters from ranges and omitted fields.
func hasPartialGetter(state *vetState, field *schema.FieldDeclaration) bool {
	switch field.Type.Kind {
	case schema.TypeScalar, schema.TypeString, schema.TypeBytes:
		return true
	case schema.TypeNamed:
		_, enum := state.enums[field.Type.Name]
		_, record := state.recordNames[field.Type.Name]
		return enum || record
	case schema.TypeSlice, schema.TypeMap, schema.TypeArray, schema.TypeValue:
		return false
	}
	return false
}

// checkRootNames reserves the root slab, DAG and count methods.
//
// Vet reserves count methods even when generation omits the optional accessor family. DAG
// records always have a count method.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes record (*schema.RecordDeclaration) which supplies the record declaration.
func checkRootNames(state *vetState, table *symbolTable, record *schema.RecordDeclaration) {
	if state.schema.UsesBlobs {
		table.declare("BlobBytes", "blob slab", record.Position)
	}
	for index := range state.schema.Records {
		target := &state.schema.Records[index]
		if !schema.HasRecordCount(target) {
			continue
		}
		if target.Graph == schema.GraphDAG {
			table.declare(target.Name+"At", target.Name, target.Position)
			table.declare("Walk"+target.Name, target.Name, target.Position)
		}
		table.declare(schema.RecordCountName(target.Name), "the record count of "+target.Name, target.Position)
	}
	for index := range state.schema.Sections {
		section := &state.schema.Sections[index]
		name, ok := state.schema.ElementCountName(section)
		if !ok {
			continue
		}
		table.declare(name, "the element count of "+section.OwnerRecord+"."+section.OwnerField, ownerFieldPosition(state.schema, section))
	}
}

// ownerFieldPosition finds where the slice field that owns a vector section is declared.
//
// Takes definition (*schema.Schema) which holds the records.
// Takes section (*schema.ResolvedSection) which is the vector section.
//
// Returns schema.Position which locates the field, or its record when the field is not
// found.
func ownerFieldPosition(definition *schema.Schema, section *schema.ResolvedSection) schema.Position {
	owner, ok := definition.RecordByName(section.OwnerRecord)
	if !ok {
		return schema.Position{}
	}
	for index := range owner.Fields {
		if owner.Fields[index].Name == section.OwnerField {
			return owner.Fields[index].Position
		}
	}
	return owner.Position
}

// checkAccessorNames checks optional, reference and collection accessors.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes field (*schema.FieldDeclaration) which supplies the field declaration.
// Takes rangeGetters (map[string]bool) which records partial getters ending in Range.
func checkAccessorNames(state *vetState, table *symbolTable, field *schema.FieldDeclaration, rangeGetters map[string]bool) {
	name := schema.ExportGoName(field.Name)
	if field.Layout.HasBitmask || field.Type.Optional && field.Type.Kind == schema.TypeNamed {
		table.declare("Has"+name, field.Name, field.Position)
	}
	switch field.Type.Kind {
	case schema.TypeString, schema.TypeBytes:
		table.declare(name+field.ReferenceMethodSuffix(), field.Name, field.Position)
		if field.Type.Kind == schema.TypeString {
			table.declare(name+"Bytes", field.Name, field.Position)
			table.declare(name+"Pinned", field.Name, field.Position)
		}
	case schema.TypeNamed:
		if _, ok := state.unionNames[field.Type.Name]; ok {
			table.declare(name+"Tag", field.Name, field.Position)
			table.declare(name+"Payload", field.Name, field.Position)
		}
	case schema.TypeSlice, schema.TypeMap:
		if rangeGetters[name] {
			table.declare(name+"Range", field.Name, field.Position)
		}
		checkCollectionNames(state, table, field, name)
	case schema.TypeScalar, schema.TypeArray, schema.TypeValue:
	}
}

// checkCollectionNames checks indexing, iteration and sorted search methods.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes field (*schema.FieldDeclaration) which supplies the field declaration.
// Takes name (string) which supplies the exported field name.
func checkCollectionNames(state *vetState, table *symbolTable, field *schema.FieldDeclaration, name string) {
	table.declare(name+"Len", field.Name, field.Position)
	searchable := field.Type.Kind == schema.TypeMap
	byteKeys := searchable
	if searchable {
		checkMapNames(table, field, name)
	} else if element := field.Type.Element; element != nil {
		table.declare(name+"At", field.Name, field.Position)
		if element.Kind == schema.TypeString || element.Kind == schema.TypeBytes {
			table.declare(name+"ReferenceAt", field.Name, field.Position)
		}
		if element.Kind == schema.TypeString {
			table.declare(name+"BytesAt", field.Name, field.Position)
			table.declare(name+"PinnedAt", field.Name, field.Position)
		}
		if target, ok := state.schema.RecordByName(element.Name); ok && element.Kind == schema.TypeNamed {
			searchable = target.SortedBy != ""
			byteKeys = searchable && target.SortedByFieldIndex >= 0 && target.SortedByFieldIndex < len(target.Fields) &&
				target.Fields[target.SortedByFieldIndex].Type.Kind == schema.TypeString
		}
	}
	if searchable {
		table.declare(symbolPrefixFind+name, field.Name, field.Position)
		table.declare(symbolPrefixLowerBound+name, field.Name, field.Position)
	}
	if byteKeys {
		table.declare(symbolPrefixFind+name+"ByBytes", field.Name, field.Position)
		table.declare(symbolPrefixLowerBound+name+"ByBytes", field.Name, field.Position)
	}
}

// checkMapNames checks map key and value accessor names.
//
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes field (*schema.FieldDeclaration) which supplies the field declaration.
// Takes name (string) which supplies the exported field name.
func checkMapNames(table *symbolTable, field *schema.FieldDeclaration, name string) {
	for _, suffix := range []string{"KeyReferenceAt", "KeyBytesAt", "KeyAt", "KeyPinnedAt", "ValueAt"} {
		table.declare(name+suffix, field.Name, field.Position)
	}
	if field.Type.Value != nil && field.Type.Value.Kind == schema.TypeString {
		for _, suffix := range []string{"ValueReferenceAt", "ValueBytesAt", "ValuePinnedAt"} {
			table.declare(name+suffix, field.Name, field.Position)
		}
		table.declare(symbolPrefixFind+name+"Bytes", field.Name, field.Position)
		table.declare(symbolPrefixFind+name+"BytesByBytes", field.Name, field.Position)
	}
}

// isReservedDeclaration recognises type names and identifiers used by generated Go.
//
// A declaration may not take the name of a predeclared Go identifier, of a package that
// generated code imports without optional output, or of a scalar type.
//
// Takes name (string) which supplies a top-level schema declaration.
//
// Returns bool which reports whether the declaration would shadow a required name.
func isReservedDeclaration(name string) bool {
	if name == "" || name[0] < 'a' || name[0] > 'z' {
		return false
	}
	if name == "init" || isPredeclaredIdentifier(name) {
		return true
	}
	if imported, ok := schema.GeneratedGoImport(name); ok && !imported.Optional {
		return true
	}
	_, scalar := schema.ParseScalarKind(name)
	return scalar
}

// isPredeclaredIdentifier reports whether name is predeclared in the Go universe scope.
//
// Takes name (string) which supplies the identifier to check.
//
// Returns bool which is true for a predeclared type, constant, zero value or built-in
// function.
func isPredeclaredIdentifier(name string) bool {
	switch name {
	case "any", "bool", "byte", "comparable", "complex64", "complex128", "error", "float32", "float64",
		"int", "int8", "int16", "int32", "int64", "rune", "string", "uint", "uint8", "uint16", "uint32", "uint64", "uintptr",
		"true", "false", "iota", "nil",
		"append", "cap", "clear", "close", "complex", "copy", "delete", "imag", "len", "make", "max", "min", "new", "panic",
		"print", "println", "real", "recover":
		return true
	}
	return false
}
