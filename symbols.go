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

package periwinkle

import (
	"cmp"
	"slices"

	"piko.sh/periwinkle/internal/schema"
)

// DeclarationKind classifies a top-level declaration in a parsed schema.
type DeclarationKind uint8

const (
	// DeclarationRecord identifies a record declaration.
	DeclarationRecord DeclarationKind = iota

	// DeclarationStruct identifies an inline struct declaration.
	DeclarationStruct

	// DeclarationEnum identifies an enum declaration.
	DeclarationEnum

	// DeclarationUnion identifies a union declaration.
	DeclarationUnion
)

// Position locates a schema declaration or member in its source file using 1-based line
// and column numbers. Zero values indicate an unknown position.
type Position struct {
	// File names the source file when known.
	File string

	// Line gives the 1-based source line.
	Line int

	// Column gives the 1-based Unicode code point column.
	Column int
}

// MemberInfo describes one field, enum value or union variant within a declaration.
type MemberInfo struct {
	// Name holds the member identifier.
	Name string

	// TypeName holds the formatted member type or underlying enum value text.
	TypeName string

	// Position locates the member in its source file.
	Position Position
}

// DeclarationInfo describes a top-level schema declaration and its source location.
type DeclarationInfo struct {
	// Name holds the declaration identifier.
	Name string

	// Members lists fields, enum values or union variants in declaration order.
	Members []MemberInfo

	// Position locates the declaration in its source file.
	Position Position

	// Kind classifies the declaration as a record, struct, enum or union.
	Kind DeclarationKind

	// IsRoot marks a record declaration annotated with @root.
	IsRoot bool
}

// String returns the textual name of k.
//
// Returns string which names the declaration kind.
func (k DeclarationKind) String() string {
	switch k {
	case DeclarationRecord:
		return "record"
	case DeclarationStruct:
		return "struct"
	case DeclarationEnum:
		return "enum"
	case DeclarationUnion:
		return "union"
	default:
		return "unknown"
	}
}

// Declarations returns read-only symbol metadata for all user-declared types in source
// position order. Synthetic internal records (such as map entries) are excluded.
//
// Returns []DeclarationInfo which lists every declaration with its source position and
// members, or is nil for a nil or empty schema.
func (s *Schema) Declarations() []DeclarationInfo {
	if s == nil || s.definition == nil {
		return nil
	}
	definition := s.definition
	totalDeclarations, totalMembers := countUserDeclarations(definition)
	if totalDeclarations == 0 {
		return nil
	}
	result := make([]DeclarationInfo, 0, totalDeclarations)
	memberPool := make([]MemberInfo, 0, totalMembers)
	result, memberPool = appendEnumDeclarations(result, memberPool, definition.Enums)
	result, memberPool = appendStructDeclarations(result, memberPool, definition.Structs)
	result, memberPool = appendUnionDeclarations(result, memberPool, definition.Unions)
	result, _ = appendRecordDeclarations(result, memberPool, definition.Records)
	if len(result) == 0 {
		return nil
	}
	slices.SortStableFunc(result, compareDeclarationPosition)
	return result
}

// countUserDeclarations counts non-synthetic declarations and their total member count.
//
// Takes definition (*schema.Schema) which supplies parsed declarations.
//
// Returns declarationCount (int) which gives the number of top-level user declarations.
// Returns memberCount (int) which gives the combined number of members across them.
func countUserDeclarations(definition *schema.Schema) (declarationCount, memberCount int) {
	declarationCount = len(definition.Enums) + len(definition.Structs) + len(definition.Unions)
	for index := range definition.Enums {
		memberCount += len(definition.Enums[index].Values)
	}
	for index := range definition.Structs {
		memberCount += len(definition.Structs[index].Fields)
	}
	for index := range definition.Unions {
		memberCount += len(definition.Unions[index].Variants)
	}
	for index := range definition.Records {
		if definition.Records[index].Synthetic {
			continue
		}
		declarationCount++
		memberCount += len(definition.Records[index].Fields)
	}
	return declarationCount, memberCount
}

// appendEnumDeclarations converts enum declarations into DeclarationInfo entries.
//
// Takes result ([]DeclarationInfo) which accumulates converted declarations.
// Takes memberPool ([]MemberInfo) which holds the shared backing array for all members.
// Takes enums ([]schema.EnumDeclaration) which supplies parsed enum declarations.
//
// Returns []DeclarationInfo which includes the converted enum entries.
// Returns []MemberInfo which holds the updated shared member backing slice.
func appendEnumDeclarations(
	result []DeclarationInfo,
	memberPool []MemberInfo,
	enums []schema.EnumDeclaration,
) ([]DeclarationInfo, []MemberInfo) {
	for index := range enums {
		declaration := &enums[index]
		typeName := declaration.Underlying.String()
		start := len(memberPool)
		for valueIndex := range declaration.Values {
			item := &declaration.Values[valueIndex]
			memberPool = append(memberPool, MemberInfo{Name: item.Name, TypeName: typeName, Position: convertPosition(item.Position)})
		}
		members := memberPool[start:len(memberPool):len(memberPool)]
		result = appendDeclaration(result, declaration.Name, members, declaration.Position, DeclarationEnum, false)
	}
	return result, memberPool
}

// appendStructDeclarations converts struct declarations into DeclarationInfo entries.
//
// Takes result ([]DeclarationInfo) which accumulates converted declarations.
// Takes memberPool ([]MemberInfo) which holds the shared backing array for all members.
// Takes structs ([]schema.StructDeclaration) which supplies parsed struct declarations.
//
// Returns []DeclarationInfo which includes the converted struct entries.
// Returns []MemberInfo which holds the updated shared member backing slice.
func appendStructDeclarations(
	result []DeclarationInfo,
	memberPool []MemberInfo,
	structs []schema.StructDeclaration,
) ([]DeclarationInfo, []MemberInfo) {
	for index := range structs {
		declaration := &structs[index]
		start := len(memberPool)
		for fieldIndex := range declaration.Fields {
			field := &declaration.Fields[fieldIndex]
			memberPool = append(memberPool, MemberInfo{Name: field.Name, TypeName: field.Type.String(), Position: convertPosition(field.Position)})
		}
		members := memberPool[start:len(memberPool):len(memberPool)]
		result = appendDeclaration(result, declaration.Name, members, declaration.Position, DeclarationStruct, false)
	}
	return result, memberPool
}

// appendDeclaration appends one DeclarationInfo to result.
//
// Takes result ([]DeclarationInfo) which accumulates converted declarations.
// Takes name (string) which names the declaration.
// Takes members ([]MemberInfo) which lists its members.
// Takes position (schema.Position) which locates the declaration in source.
// Takes kind (DeclarationKind) which identifies the declaration kind.
// Takes isRoot (bool) which reports whether a record is marked @root.
//
// Returns []DeclarationInfo which includes the new entry.
func appendDeclaration(
	result []DeclarationInfo,
	name string,
	members []MemberInfo,
	position schema.Position,
	kind DeclarationKind,
	isRoot bool,
) []DeclarationInfo {
	return append(result, DeclarationInfo{
		Name:     name,
		Members:  members,
		Position: convertPosition(position),
		Kind:     kind,
		IsRoot:   isRoot,
	})
}

// appendUnionDeclarations converts union declarations into DeclarationInfo entries.
//
// Takes result ([]DeclarationInfo) which accumulates converted declarations.
// Takes memberPool ([]MemberInfo) which holds the shared backing array for all members.
// Takes unions ([]schema.UnionDeclaration) which supplies parsed union declarations.
//
// Returns []DeclarationInfo which includes the converted union entries.
// Returns []MemberInfo which holds the updated shared member backing slice.
func appendUnionDeclarations(
	result []DeclarationInfo,
	memberPool []MemberInfo,
	unions []schema.UnionDeclaration,
) ([]DeclarationInfo, []MemberInfo) {
	for index := range unions {
		declaration := &unions[index]
		start := len(memberPool)
		for variantIndex := range declaration.Variants {
			variant := &declaration.Variants[variantIndex]
			typeName := ""
			if variant.Payload != nil {
				typeName = variant.Payload.String()
			}
			memberPool = append(memberPool, MemberInfo{
				Name:     variant.Name,
				TypeName: typeName,
				Position: convertPosition(variant.Position),
			})
		}
		members := memberPool[start:len(memberPool):len(memberPool)]
		result = appendDeclaration(result, declaration.Name, members, declaration.Position, DeclarationUnion, false)
	}
	return result, memberPool
}

// appendRecordDeclarations converts user-declared records into DeclarationInfo entries.
//
// Takes result ([]DeclarationInfo) which accumulates converted declarations.
// Takes memberPool ([]MemberInfo) which holds the shared backing array for all members.
// Takes records ([]schema.RecordDeclaration) which supplies parsed record declarations.
//
// Returns []DeclarationInfo which includes all non-synthetic record entries.
// Returns []MemberInfo which holds the updated shared member backing slice.
func appendRecordDeclarations(
	result []DeclarationInfo,
	memberPool []MemberInfo,
	records []schema.RecordDeclaration,
) ([]DeclarationInfo, []MemberInfo) {
	for index := range records {
		declaration := &records[index]
		if declaration.Synthetic {
			continue
		}
		start := len(memberPool)
		for fieldIndex := range declaration.Fields {
			field := &declaration.Fields[fieldIndex]
			memberPool = append(memberPool, MemberInfo{
				Name:     field.Name,
				TypeName: field.Type.String(),
				Position: convertPosition(field.Position),
			})
		}
		members := memberPool[start:len(memberPool):len(memberPool)]
		result = appendDeclaration(result, declaration.Name, members, declaration.Position, DeclarationRecord, declaration.IsRoot)
	}
	return result, memberPool
}

// convertPosition copies an internal schema position into the exported Position type.
//
// Takes position (schema.Position) which holds the internal source location.
//
// Returns Position which holds the same filename, line and column.
func convertPosition(position schema.Position) Position {
	return Position{
		File:   position.File,
		Line:   position.Line,
		Column: position.Column,
	}
}

// compareDeclarationPosition orders declarations by file, line, column and then name.
//
// Takes left (DeclarationInfo) which supplies the first declaration.
// Takes right (DeclarationInfo) which supplies the second declaration.
//
// Returns int which is negative, zero or positive per cmp.Compare.
func compareDeclarationPosition(left, right DeclarationInfo) int {
	return cmp.Or(
		cmp.Compare(left.Position.File, right.Position.File),
		cmp.Compare(left.Position.Line, right.Position.Line),
		cmp.Compare(left.Position.Column, right.Position.Column),
		cmp.Compare(left.Name, right.Name),
	)
}
