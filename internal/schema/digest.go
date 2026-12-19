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
	"slices"
)

const (
	// digestShapeNone names a type without a digest node.
	digestShapeNone = "none"
)

// FieldDigestIDs computes logical digest IDs for the fields of a record.
//
// An explicit @field_id overrides the default ID. The default is the zero-based position
// in epoch order, with ties broken by declaration order. Deprecated fields and fields
// with explicit IDs still occupy positions. Vet reports duplicate IDs as P095.
//
// FieldDigestIDs panics if record is nil.
//
// Takes record (*RecordDeclaration) which must point to a record declaration.
//
// Returns []uint64 which lists the IDs in declaration order.
func FieldDigestIDs(record *RecordDeclaration) []uint64 {
	identifiers := make([]uint64, len(record.Fields))
	if fieldsSortedBySince(record.Fields) {
		for index := range record.Fields {
			field := &record.Fields[index]
			identifiers[index] = resolveFieldDigestID(field.HasFieldID, field.FieldID, index)
		}
		return identifiers
	}
	order := make([]int, len(record.Fields))
	for index := range order {
		order[index] = index
	}
	slices.SortStableFunc(order, func(left, right int) int {
		return cmp.Compare(record.Fields[left].Since, record.Fields[right].Since)
	})
	for rank, index := range order {
		field := &record.Fields[index]
		identifiers[index] = resolveFieldDigestID(field.HasFieldID, field.FieldID, rank)
	}
	return identifiers
}

// DigestNodeShape identifies the logical digest node for a type.
//
// A change in node shape makes a field ID incompatible across revisions. Types can share
// a shape even when their wire widths differ.
//
// Takes definition (*Schema) which resolves named types.
// Takes expression (*TypeExpression) which describes the type.
// Takes rawIEEE754 (bool) which reports @raw_ieee754 on the field.
//
// Returns string which names the shape, including nested element shapes, or "none" for an
// absent or unknown type.
func DigestNodeShape(definition *Schema, expression *TypeExpression, rawIEEE754 bool) string {
	if expression == nil {
		return digestShapeNone
	}
	switch expression.Kind {
	case TypeScalar:
		return scalarDigestShape(expression.Scalar, rawIEEE754)
	case TypeString:
		return "string"
	case TypeBytes:
		return "bytes"
	case TypeValue:
		return "value"
	case TypeArray:
		if expression.Element != nil && expression.Element.Kind == TypeScalar && expression.Element.Scalar == ScalarU8 {
			return "bytes"
		}
		return "list<" + DigestNodeShape(definition, expression.Element, rawIEEE754) + ">"
	case TypeSlice:
		return "list<" + DigestNodeShape(definition, expression.Element, rawIEEE754) + ">"
	case TypeMap:
		return "map<" + DigestNodeShape(definition, expression.Value, false) + ">"
	case TypeNamed:
		return namedDigestShape(definition, expression.Name)
	}
	return digestShapeNone
}

// IsDigestLinked reports whether a reference hashes as a link to the record digest.
//
// Links allow a record digest to be reused. Sharing a record or duplicating its contents
// produces the same digest.
//
// IsDigestLinked panics if record is nil.
//
// Takes record (*RecordDeclaration) which declares the record.
//
// Returns bool which is true for @dag and @shared records.
func IsDigestLinked(record *RecordDeclaration) bool {
	return record.Graph == GraphDAG || record.Graph == GraphShared
}

// fieldsSortedBySince checks the epoch order of the fields.
//
// Takes fields ([]FieldDeclaration) which lists the record's fields.
//
// Returns bool which reports whether the epochs are in non-decreasing order.
func fieldsSortedBySince(fields []FieldDeclaration) bool {
	for index := 1; index < len(fields); index++ {
		if fields[index].Since < fields[index-1].Since {
			return false
		}
	}
	return true
}

// scalarDigestShape selects the digest node for a scalar type.
//
// Takes kind (ScalarKind) which selects the scalar.
// Takes rawIEEE754 (bool) which keeps float bits.
//
// Returns string which names the scalar node or gives "none" for ScalarNone.
func scalarDigestShape(kind ScalarKind, rawIEEE754 bool) string {
	switch kind {
	case ScalarBool:
		return "bool"
	case ScalarF32:
		if rawIEEE754 {
			return "raw32"
		}
		return "float"
	case ScalarF64:
		if rawIEEE754 {
			return "raw64"
		}
		return "float"
	case ScalarNone:
		return digestShapeNone
	default:
		return "int"
	}
}

// namedDigestShape names the node of an enum, struct, union or record.
//
// Takes definition (*Schema) which declares the type.
// Takes name (string) which names the type.
//
// Returns string which is "int", "record", "tagged", "link" or "none".
func namedDigestShape(definition *Schema, name string) string {
	if _, ok := definition.EnumByName(name); ok {
		return "int"
	}
	if _, ok := definition.StructByName(name); ok {
		return "record"
	}
	if _, ok := definition.UnionByName(name); ok {
		return "tagged"
	}
	if record, ok := definition.RecordByName(name); ok {
		if IsDigestLinked(record) {
			return "link"
		}
		return "record"
	}
	return digestShapeNone
}

// resolveFieldDigestID selects the explicit @field_id override or falls back to the
// field's zero-based epoch rank.
//
// Takes hasExplicit (bool) which reports whether @field_id was declared.
// Takes explicitID (uint32) which holds the declared @field_id.
// Takes rank (int) which gives the field's zero-based position in epoch order.
//
// Returns uint64 which is the field's canonical digest identifier.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-DIGEST-EVOLVE
//rocq:ensures hasExplicit ==> result == uint64(explicitID) claim=P-DIGEST-EVOLVE
//rocq:ensures !hasExplicit && rank >= 0 ==> result == uint64(rank) claim=P-DIGEST-EVOLVE
//rocq:ensures !hasExplicit && rank < 0 ==> result == 0 claim=P-DIGEST-EVOLVE
//rocq:proof rocq/proofs/schema/resolveFieldDigestID.v#resolveFieldDigestID_contract
func resolveFieldDigestID(hasExplicit bool, explicitID uint32, rank int) uint64 {
	if hasExplicit {
		return uint64(explicitID)
	}
	if rank < 0 {
		return 0
	}
	return uint64(rank)
}
