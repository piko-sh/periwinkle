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
	"bytes"
	"context"
	"testing"

	"github.com/stretchr/testify/require"
)

//rocq:ensures result claim=P-SCHEMA-LAYOUT
func probeScalarKindRoundTrip(kind ScalarKind) bool {
	if kind.Size() != kind.Alignment() {
		return false
	}
	if kind.InlineUnionCapable() != (kind.Size() >= 1 && kind.Size() <= MaxInlineUnionPayloadBytes) {
		return false
	}
	goType := kind.GoType()
	parsed, ok := ParseScalarKind(goType)
	if kind >= ScalarBool && kind <= ScalarF64 {
		return ok && parsed == kind
	}
	return !ok && parsed == ScalarNone
}

//rocq:ensures result claim=P-SCHEMA-LAYOUT,P-SCHEMA-DIGEST
func probeResolveIdempotentAndAligned(
	fieldCount uint8,
	hasEpoch1 bool,
	optional bool,
	hasString bool,
	hasBlob bool,
) bool {
	count := int(fieldCount%6) + 1
	scalars := []ScalarKind{ScalarBool, ScalarU8, ScalarU16, ScalarU32, ScalarU64, ScalarF64}
	fields := make([]FieldDeclaration, 0, count+3)
	for index := range count {
		fields = append(fields, FieldDeclaration{
			Name: string([]byte{'f', byte('a' + index)}),
			Type: TypeExpression{
				Kind:     TypeScalar,
				Scalar:   scalars[index%len(scalars)],
				Optional: optional && index%2 == 0,
			},
			Since: 0,
		})
	}
	if hasString {
		fields = append(fields, FieldDeclaration{
			Name: "label",
			Type: TypeExpression{Kind: TypeString, Optional: optional},
		})
	}
	if hasBlob {
		fields = append(fields, FieldDeclaration{
			Name: "payload",
			Type: TypeExpression{Kind: TypeBytes},
		})
	}
	if hasEpoch1 {
		fields = append(fields, FieldDeclaration{
			Name:  "extra",
			Type:  TypeExpression{Kind: TypeScalar, Scalar: ScalarU32, Optional: optional},
			Since: 1,
		})
	}

	definition := &Schema{
		Name:    "probe",
		Package: "probe",
		Records: []RecordDeclaration{
			{
				Name:   "Root",
				IsRoot: true,
				Fields: fields,
			},
		},
	}

	firstDiagnostics := probeResolve(definition)
	if len(firstDiagnostics) != 0 {
		return false
	}
	record := definition.Records[0]
	if record.Epoch0Stride == 0 || record.Epoch0Stride%RecordAlignment != 0 {
		return false
	}
	if record.KnownStride == 0 || record.KnownStride%RecordAlignment != 0 {
		return false
	}
	for _, epoch := range record.Epochs {
		if epoch.EndOffset%RecordAlignment != 0 || epoch.EndOffset < epoch.StartOffset {
			return false
		}
		if epoch.BitmaskSize > 0 {
			if epoch.BitmaskOffset%epoch.BitmaskSize != 0 ||
				epoch.BitmaskOffset < epoch.StartOffset ||
				epoch.BitmaskOffset+epoch.BitmaskSize > epoch.EndOffset {
				return false
			}
		}
		previousEnd := epoch.StartOffset
		for _, fieldLayout := range epoch.Fields {
			if fieldLayout.Alignment == 0 || fieldLayout.Offset%fieldLayout.Alignment != 0 || fieldLayout.Offset < previousEnd {
				return false
			}
			if epoch.BitmaskSize > 0 &&
				fieldLayout.Offset < epoch.BitmaskOffset+epoch.BitmaskSize &&
				epoch.BitmaskOffset < fieldLayout.Offset+fieldLayout.Size {
				return false
			}
			previousEnd = fieldLayout.Offset + fieldLayout.Size
		}
		if previousEnd > epoch.EndOffset {
			return false
		}
	}
	seenIDs := make(map[uint16]bool, len(definition.Sections))
	for index, section := range definition.Sections {
		if section.SectionID == SectionIDReservedMax || seenIDs[section.SectionID] {
			return false
		}
		seenIDs[section.SectionID] = true
		if index > 0 && section.SectionID <= definition.Sections[index-1].SectionID {
			return false
		}
	}

	firstFingerprint := definition.Fingerprint
	firstCompatibilityID := definition.CompatibilityID
	firstCanonical := append([]byte(nil), definition.CanonicalASTBytes...)
	firstStride := record.KnownStride

	secondDiagnostics := probeResolve(definition)
	if len(secondDiagnostics) != 0 {
		return false
	}
	return definition.Fingerprint == firstFingerprint &&
		definition.CompatibilityID == firstCompatibilityID &&
		bytes.Equal(definition.CanonicalASTBytes, firstCanonical) &&
		definition.Records[0].KnownStride == firstStride
}

//rocq:ensures result claim=P-SCHEMA-SCC
func probeTarjanSCCRules(mode uint8) bool {
	hasCode := func(diagnostics []Diagnostic, code string) bool {
		for _, diagnostic := range diagnostics {
			if diagnostic.Code == code {
				return true
			}
		}
		return false
	}

	switch mode % 6 {
	case 0:
		definition := &Schema{
			Name:    "scc",
			Package: "scc",
			Records: []RecordDeclaration{
				{
					Name:   "Node",
					IsRoot: true,
					Graph:  GraphOwned,
					Fields: []FieldDeclaration{{Name: "next", Type: TypeExpression{Kind: TypeNamed, Name: "Node"}}},
				},
			},
		}
		return hasCode(probeResolve(definition), CodeUnannotatedCycle)
	case 1:
		definition := &Schema{
			Name:    "scc",
			Package: "scc",
			Records: []RecordDeclaration{
				{
					Name:   "Node",
					IsRoot: true,
					Graph:  GraphTree,
					Fields: []FieldDeclaration{{Name: "next", Type: TypeExpression{Kind: TypeNamed, Name: "Node"}}},
				},
			},
		}
		diagnostics := probeResolve(definition)
		return len(diagnostics) == 0 && definition.Records[0].InCyclicSCC && definition.Records[0].IsSCCAnchor
	case 2:
		definition := &Schema{
			Name:    "scc",
			Package: "scc",
			Records: []RecordDeclaration{
				{
					Name:   "Leaf",
					IsRoot: true,
					Graph:  GraphTree,
					Fields: []FieldDeclaration{{Name: "v", Type: TypeExpression{Kind: TypeScalar, Scalar: ScalarU32}}},
				},
			},
		}
		return hasCode(probeResolve(definition), CodeNonRecursiveGraphAttribute)
	case 3:
		definition := &Schema{
			Name:    "scc",
			Package: "scc",
			Records: []RecordDeclaration{
				{
					Name:   "A",
					IsRoot: true,
					Graph:  GraphTree,
					Fields: []FieldDeclaration{{Name: "b", Type: TypeExpression{Kind: TypeNamed, Name: "B"}}},
				},
				{
					Name:   "B",
					Graph:  GraphDAG,
					Fields: []FieldDeclaration{{Name: "a", Type: TypeExpression{Kind: TypeNamed, Name: "A"}}},
				},
			},
		}
		return hasCode(probeResolve(definition), CodeMultipleAnchors)
	case 4:
		definition := &Schema{
			Name:    "scc",
			Package: "scc",
			Records: []RecordDeclaration{
				{
					Name:   "A",
					IsRoot: true,
					Graph:  GraphTree,
					Fields: []FieldDeclaration{{Name: "b", Type: TypeExpression{Kind: TypeNamed, Name: "B"}}},
				},
				{
					Name:   "B",
					Graph:  GraphShared,
					Fields: []FieldDeclaration{{Name: "a", Type: TypeExpression{Kind: TypeNamed, Name: "A"}}},
				},
			},
		}
		return hasCode(probeResolve(definition), CodeSharedInTreeSCC)
	default:
		definition := &Schema{
			Name:    "scc",
			Package: "scc",
			Records: []RecordDeclaration{
				{
					Name:   "Root",
					IsRoot: true,
					Graph:  GraphOwned,
					Fields: []FieldDeclaration{
						{Name: "a", Type: TypeExpression{Kind: TypeNamed, Name: "A"}},
						{Name: "bypass", Type: TypeExpression{Kind: TypeNamed, Name: "B"}},
					},
				},
				{
					Name:   "A",
					Graph:  GraphTree,
					Fields: []FieldDeclaration{{Name: "b", Type: TypeExpression{Kind: TypeNamed, Name: "B"}}},
				},
				{
					Name:   "B",
					Graph:  GraphOwned,
					Fields: []FieldDeclaration{{Name: "a", Type: TypeExpression{Kind: TypeNamed, Name: "A"}}},
				},
			},
		}
		return hasCode(probeResolve(definition), CodeExternalSCCBypass)
	}
}

//rocq:ensures result claim=P-SCHEMA-DIGEST
func probeFingerprintDeterminismAndEvolution(commentA, commentB string, extraValue int16) bool {
	build := func(comment string, evolved bool) *Schema {
		enumValues := []EnumValue{{Name: "Zero", Value: 0}}
		fields := []FieldDeclaration{
			{Name: "id", Type: TypeExpression{Kind: TypeScalar, Scalar: ScalarU64}, Comment: comment},
			{Name: "kind", Type: TypeExpression{Kind: TypeNamed, Name: "Kind"}},
		}
		if evolved {
			enumValues = append(enumValues, EnumValue{Name: "Extra", Value: int64(extraValue) + 1})
			fields = append(fields, FieldDeclaration{
				Name:  "v2Field",
				Type:  TypeExpression{Kind: TypeScalar, Scalar: ScalarU32},
				Since: 1,
			})
		}
		return &Schema{
			Name:        "fp",
			Package:     "fp",
			FileComment: comment,
			Enums: []EnumDeclaration{
				{
					Name:       "Kind",
					Underlying: ScalarI32,
					Open:       true,
					Comment:    comment,
					Values:     enumValues,
				},
			},
			Records: []RecordDeclaration{
				{
					Name:    "Doc",
					IsRoot:  true,
					Comment: comment,
					Fields:  fields,
				},
			},
		}
	}

	original := build(commentA, false)
	changedComment := build(commentB, false)
	evolved := build(commentA, true)
	if len(probeResolve(original)) != 0 || len(probeResolve(changedComment)) != 0 || len(probeResolve(evolved)) != 0 {
		return false
	}
	if original.Fingerprint != changedComment.Fingerprint || original.CompatibilityID != changedComment.CompatibilityID {
		return false
	}
	if original.CompatibilityID != evolved.CompatibilityID || original.Fingerprint == evolved.Fingerprint {
		return false
	}
	return true
}

//rocq:ensures result claim=P-SCHEMA-DIGEST
func probeMultiRootDigest(secondSince uint8, promote bool) bool {
	record := func(name string, isRoot bool, since uint32) RecordDeclaration {
		return RecordDeclaration{
			Name:   name,
			IsRoot: isRoot,
			Since:  since,
			Fields: []FieldDeclaration{{Name: "id", Type: TypeExpression{Kind: TypeScalar, Scalar: ScalarU64}}},
		}
	}
	build := func(records ...RecordDeclaration) *Schema {
		return &Schema{Name: "multi", Package: "multi", Records: records}
	}
	since := uint32(secondSince%4) + 1
	single := build(record("Doc", true, 0))
	withRoot := build(record("Doc", true, 0), record("Ack", true, since))
	withEpochZeroRoot := build(record("Doc", true, 0), record("Ack", true, 0))
	if len(probeResolve(single)) != 0 || len(probeResolve(withRoot)) != 0 || len(probeResolve(withEpochZeroRoot)) != 0 {
		return false
	}
	if single.RootSectionID != withRoot.RootSectionID || len(withRoot.RootRecords()) != 2 {
		return false
	}
	if single.CompatibilityID != withRoot.CompatibilityID || single.Fingerprint == withRoot.Fingerprint {
		return false
	}
	if withEpochZeroRoot.CompatibilityID == single.CompatibilityID || withEpochZeroRoot.Fingerprint == withRoot.Fingerprint {
		return false
	}
	if !bytes.Contains(single.CanonicalASTBytes, []byte("Doc\x01")) {
		return false
	}
	if !promote {
		return true
	}
	loose := build(record("Doc", true, 0), record("Ack", false, 0))
	promoted := build(record("Doc", true, 0), record("Ack", true, 0))
	if len(probeResolve(loose)) != 0 || len(probeResolve(promoted)) != 0 {
		return false
	}
	return loose.Fingerprint != promoted.Fingerprint
}

func TestRocqProbes(t *testing.T) {
	t.Parallel()

	for kind := ScalarNone; kind <= ScalarF64+2; kind++ {
		require.True(t, probeScalarKindRoundTrip(kind))
	}
	require.True(t, probeResolveIdempotentAndAligned(3, true, true, true, true))
	require.True(t, probeResolveIdempotentAndAligned(0, false, false, false, false))
	for mode := range uint8(6) {
		require.True(t, probeTarjanSCCRules(mode))
	}
	require.True(t, probeFingerprintDeterminismAndEvolution("first", "second", 42))
	for secondSince := range uint8(4) {
		require.True(t, probeMultiRootDigest(secondSince, secondSince%2 == 0), "secondSince=%d", secondSince)
	}
}

func probeResolve(definition *Schema) []Diagnostic {
	diagnostics, err := ResolveContext(context.Background(), definition)
	if err != nil {
		return []Diagnostic{newErrorDiagnostic(CodeLimit, Position{}, err.Error())}
	}
	return diagnostics
}
