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
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func buildProbeValidSchema(variant uint8) *schema.Schema {
	base := &schema.Schema{
		Package: "probe_pwk",
		Name:    "probe",
		Enums: []schema.EnumDeclaration{
			{
				Name:       "Status",
				Underlying: schema.ScalarU8,
				Open:       true,
				Values: []schema.EnumValue{
					{Name: "Unknown", Value: 0},
					{Name: "Active", Value: 1},
					{Name: "Archived", Value: 2},
				},
			},
		},
		Structs: []schema.StructDeclaration{
			{
				Name: "Coord",
				Fields: []schema.StructField{
					{Name: "X", Type: schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarF32}},
					{Name: "Y", Type: schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarF32}},
				},
			},
		},
		Unions: []schema.UnionDeclaration{
			{
				Name: "Choice",
				Variants: []schema.UnionVariant{
					{Name: "Empty", Tag: 1},
					{Name: "Count", Tag: 2, Payload: &schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU32}},
					{Name: "Label", Tag: 3, Payload: &schema.TypeExpression{Kind: schema.TypeString}},
				},
			},
		},
		Records: []schema.RecordDeclaration{
			{
				Name:   "Root",
				IsRoot: true,
				Fields: []schema.FieldDeclaration{
					{Name: "ID", Type: schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU64}},
					{Name: "Title", Type: schema.TypeExpression{Kind: schema.TypeString}},
					{Name: "Status", Type: schema.TypeExpression{Kind: schema.TypeNamed, Name: "Status"}},
					{Name: "Pos", Type: schema.TypeExpression{Kind: schema.TypeNamed, Name: "Coord"}},
					{Name: "Pick", Type: schema.TypeExpression{Kind: schema.TypeNamed, Name: "Choice"}},
				},
			},
		},
	}

	switch variant % 3 {
	case 0:
		return base
	case 1:
		base.Records[0].Fields = append(base.Records[0].Fields, schema.FieldDeclaration{
			Name:  "Extra",
			Type:  schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU32},
			Since: 1,
		})
		return base
	default:
		base.Records = append(base.Records, schema.RecordDeclaration{
			Name:     "Entry",
			SortedBy: "Key",
			Fields: []schema.FieldDeclaration{
				{Name: "Key", Type: schema.TypeExpression{Kind: schema.TypeString}},
				{Name: "Weight", Type: schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU32}},
			},
		})
		base.Records[0].Fields = append(base.Records[0].Fields, schema.FieldDeclaration{
			Name: "Entries",
			Type: schema.TypeExpression{
				Kind:    schema.TypeSlice,
				Element: &schema.TypeExpression{Kind: schema.TypeNamed, Name: "Entry"},
			},
		})
		return base
	}
}

func buildProbeVetCase(pick uint8) *schema.Schema {
	switch pick % 8 {
	case 0:
		return nil
	case 1:
		return &schema.Schema{}
	case 2:
		return buildProbeValidSchema(0)
	case 3:
		definition := buildProbeValidSchema(1)
		definition.Records = append(definition.Records, schema.RecordDeclaration{Name: "SecondRoot", IsRoot: true})
		return definition
	case 4:
		return &schema.Schema{
			Package: "func",
			Name:    "1bad",
			Enums: []schema.EnumDeclaration{
				{
					Name:       "BadEnum",
					Underlying: schema.ScalarU8,
					Values: []schema.EnumValue{
						{Name: "Overflow", Value: 300},
						{Name: "Overflow", Value: 300},
					},
				},
			},
		}
	case 5:
		return &schema.Schema{
			Package: "cyc",
			Name:    "cyc",
			Structs: []schema.StructDeclaration{
				{
					Name: "A",
					Fields: []schema.StructField{
						{Name: "B", Type: schema.TypeExpression{Kind: schema.TypeNamed, Name: "B"}},
					},
				},
				{
					Name: "B",
					Fields: []schema.StructField{
						{Name: "A", Type: schema.TypeExpression{Kind: schema.TypeNamed, Name: "A"}},
					},
				},
			},
			Records: []schema.RecordDeclaration{
				{Name: "Root", IsRoot: true},
			},
		}
	case 6:
		return &schema.Schema{
			Package: "badunion",
			Name:    "badunion",
			Unions: []schema.UnionDeclaration{
				{
					Name: "U",
					Variants: []schema.UnionVariant{
						{Name: "Zero", Tag: 0},
						{Name: "Dup", Tag: 1},
						{Name: "Dup", Tag: 1},
					},
				},
			},
			Records: []schema.RecordDeclaration{
				{Name: "Root", IsRoot: true},
			},
		}
	default:
		definition := buildProbeValidSchema(2)
		definition.Records[0].Fields = append(definition.Records[0].Fields, schema.FieldDeclaration{
			Name:  "HugeEpoch",
			Type:  schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU8},
			Since: 10000,
		})
		return definition
	}
}

func diagnosticsEqual(left, right []schema.Diagnostic) bool {
	if len(left) != len(right) {
		return false
	}
	for index := range left {
		if left[index].Code != right[index].Code ||
			left[index].Message != right[index].Message ||
			left[index].Severity != right[index].Severity ||
			left[index].Position != right[index].Position {
			return false
		}
	}
	return true
}

//rocq:ensures result claim=P-COMPAT-VET
//rocq:cost meter(vet_diag) <= 20 claim=P-COMPAT-VET
func rhProbeVetDeterministic(pick uint8) bool {
	first := Vet(buildProbeVetCase(pick))
	second := Vet(buildProbeVetCase(pick))
	if !diagnosticsEqual(first, second) {
		return false
	}
	if pick%8 == 0 {
		return len(first) == 1 && first[0].Code == schema.CodeNilSchema
	}
	if pick%8 == 2 {
		return len(first) == 0
	}
	return true
}

//rocq:ensures result claim=P-COMPAT-EVOLVE
func rhProbeCheckCompatibilityReflexive(schemaPick, mutationPick uint8) bool {
	if len(Check(nil, nil)) == 0 {
		return false
	}

	left := buildProbeValidSchema(schemaPick)
	right := buildProbeValidSchema(schemaPick)
	if len(Check(left, right)) != 0 {
		return false
	}

	mutated := buildProbeValidSchema(schemaPick)
	switch mutationPick % 7 {
	case 0:
		mutated.Records[0].Fields[0].Type = schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarI32}
	case 1:
		mutated.Enums[0].Values = mutated.Enums[0].Values[:2]
	case 2:
		mutated.Enums[0].Open = false
	case 3:
		mutated.Records[0].Fields = mutated.Records[0].Fields[1:]
	case 4:
		mutated.Package = "renamed_pwk"
	case 5:
		mutated.Structs[0].Fields[0].Type = schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarF64}
	default:
		mutated.Unions[0].Variants = mutated.Unions[0].Variants[:2]
	}
	return len(Check(left, mutated)) > 0
}

//rocq:ensures result claim=P-COMPAT-VET
func rhProbeOptimalStructWireSize(pick uint8) bool {
	if optimalStructWireSize(nil) != 0 {
		return false
	}
	switch pick % 3 {
	case 0:
		fields := []schema.StructField{
			{Size: 1, Alignment: 1},
			{Size: 8, Alignment: 8},
			{Size: 1, Alignment: 1},
		}
		return optimalStructWireSize(fields) == 16
	case 1:
		fields := []schema.StructField{
			{Size: 4, Alignment: 4},
			{Size: 2, Alignment: 2},
			{Size: 1, Alignment: 1},
		}
		return optimalStructWireSize(fields) == 8
	default:
		fields := []schema.StructField{
			{Size: 1, Alignment: 1},
			{Size: 9, Alignment: 8},
			{Size: 1, Alignment: 1},
		}
		return optimalStructWireSize(fields) == 16
	}
}

func buildProbeMultiRootSchema(secondRoot, referenced bool, since uint32) *schema.Schema {
	idField := schema.FieldDeclaration{Name: "id", Type: schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU32}}
	second := schema.RecordDeclaration{Name: "Ack", IsRoot: secondRoot, Since: since, Fields: []schema.FieldDeclaration{idField}}
	if referenced {
		second.Fields = append(second.Fields, schema.FieldDeclaration{Name: "doc", Type: schema.TypeExpression{Kind: schema.TypeNamed, Name: "Doc", Optional: true}})
	}
	return &schema.Schema{
		Package: "probe_pwk",
		Name:    "probe",
		Records: []schema.RecordDeclaration{
			{Name: "Doc", IsRoot: true, Fields: []schema.FieldDeclaration{idField}},
			second,
		},
	}
}

//rocq:ensures result claim=P-COMPAT-VET,P-COMPAT-EVOLVE
func rhProbeMultiRootRules(pick uint8) bool {
	single := &schema.Schema{
		Package: "probe_pwk",
		Name:    "probe",
		Records: []schema.RecordDeclaration{{Name: "Doc", IsRoot: true, Fields: []schema.FieldDeclaration{
			{Name: "id", Type: schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU32}},
		}}},
	}
	switch pick % 5 {
	case 0:
		return len(Vet(buildProbeMultiRootSchema(true, false, 0))) == 0
	case 1:
		diagnostics := Vet(buildProbeMultiRootSchema(true, true, 0))
		return len(diagnostics) > 0 && diagnostics[0].Code == schema.CodeRootReferenced
	case 2:
		evolved := buildProbeMultiRootSchema(true, false, 1)
		return len(Vet(evolved)) == 0 && len(Check(single, evolved)) == 0
	case 3:
		errors := Check(single, buildProbeMultiRootSchema(true, false, 0))
		return hasCompatibilityCode(errors, schema.CodeRootSetChanged) && hasCompatibilityCode(errors, schema.CodeCompatibilityIDChanged)
	default:
		errors := Check(buildProbeMultiRootSchema(true, false, 1), single)
		return hasCompatibilityCode(errors, schema.CodeRootSetChanged)
	}
}

func hasCompatibilityCode(errors []CompatibilityError, code string) bool {
	for index := range errors {
		if errors[index].Code == code {
			return true
		}
	}
	return false
}

func generateEvolvedSchemaPair(basePick, mutationPick uint8) (*schema.Schema, *schema.Schema, bool) {
	oldSchema := buildProbeValidSchema(basePick)
	newSchema := buildProbeValidSchema(basePick)
	switch mutationPick % 4 {
	case 0:
		nextEpoch := uint32(1)
		if basePick%3 == 1 {
			nextEpoch = 2
		}
		newSchema.Records[0].Fields = append(newSchema.Records[0].Fields, schema.FieldDeclaration{
			Name:  "AddedNote",
			Type:  schema.TypeExpression{Kind: schema.TypeString},
			Since: nextEpoch,
		})
		return oldSchema, newSchema, true
	case 1:
		newSchema.Records[0].Fields[1].Deprecated = true
		return oldSchema, newSchema, true
	case 2:
		oldSchema.Records[0].Fields[1].Deprecated = true
		return oldSchema, newSchema, false
	default:
		newSchema.Records[0].Fields = append(newSchema.Records[0].Fields, schema.FieldDeclaration{
			Name:  "BreakingField",
			Type:  schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU32},
			Since: 0,
		})
		return oldSchema, newSchema, false
	}
}

//rocq:generator params=oldSchema,newSchema,wantCompatible generateEvolvedSchemaPair
//rocq:ensures result claim=P-COMPAT-EVOLVE
func rhProbeCoupledSchemaEvolution(oldSchema, newSchema *schema.Schema, wantCompatible bool) bool {
	if oldSchema == nil || newSchema == nil {
		return true
	}
	errs := Check(oldSchema, newSchema)
	if wantCompatible {
		return len(errs) == 0
	}
	return len(errs) > 0
}

func TestRocqProbesCompatibility(t *testing.T) {
	for pick := range uint8(3) {
		require.True(t, rhProbeOptimalStructWireSize(pick), "optimal pick=%d", pick)
	}
	for pick := range uint8(8) {
		require.True(t, rhProbeVetDeterministic(pick), "pick=%d", pick)
	}
	for pick := range uint8(5) {
		require.True(t, rhProbeMultiRootRules(pick), "multi-root pick=%d", pick)
	}
	for schemaPick := range uint8(3) {
		for mutationPick := range uint8(7) {
			require.True(t, rhProbeCheckCompatibilityReflexive(schemaPick, mutationPick),
				"schemaPick=%d mutationPick=%d", schemaPick, mutationPick)
		}
		for mutationPick := range uint8(4) {
			oldSchema, newSchema, wantCompat := generateEvolvedSchemaPair(schemaPick, mutationPick)
			require.True(t, rhProbeCoupledSchemaEvolution(oldSchema, newSchema, wantCompat),
				"coupled evolution schemaPick=%d mutationPick=%d", schemaPick, mutationPick)
		}
	}
}
