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
	"encoding/hex"
	"math"
	"math/rand/v2"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/wire"
)

func TestFingerprintsRefuseTypesDeeperThanTheLimit(t *testing.T) {
	t.Parallel()
	nested := TypeExpression{Kind: TypeScalar, Scalar: ScalarU8}
	for range 3 {
		element := nested
		nested = TypeExpression{Kind: TypeArray, ArrayLength: 1, Element: &element}
	}

	testCases := []struct {
		name  string
		depth int
		ok    bool
	}{
		{name: "limit below the nesting is refused", depth: 2},
		{name: "limit equal to the nesting is accepted", depth: 3, ok: true},
		{name: "limit above the nesting is accepted", depth: 4, ok: true},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			definition := &Schema{
				Records: []RecordDeclaration{{Name: "Root", IsRoot: true, Fields: []FieldDeclaration{{Name: "Value", Type: nested}}}},
				Limits:  WorkLimits{MaxTypeDepth: testCase.depth},
			}
			issue, ok := computeFingerprints(definition)
			require.Equal(t, testCase.ok, ok)
			if testCase.ok {
				require.NotZero(t, definition.Fingerprint)
				require.NotEmpty(t, definition.CanonicalASTBytes)
				return
			}
			require.Equal(t, CodeLimit, issue.Code)
			require.Zero(t, definition.Fingerprint)
			require.Zero(t, definition.CompatibilityID)
			require.Nil(t, definition.CanonicalASTBytes)
			require.Nil(t, definition.LineageASTBytes)
		})
	}
}

func TestLineageFingerprintRefusesStructsNestedDeeperThanTheLimit(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name  string
		depth int
		ok    bool
	}{
		{name: "limit below the nesting is refused", depth: 1},
		{name: "limit equal to the nesting is accepted", depth: 2, ok: true},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			definition := &Schema{
				Structs: []StructDeclaration{
					{Name: "Outer", Fields: []StructField{{Name: "Inner", Type: TypeExpression{Kind: TypeNamed, Name: "Inner"}}}},
					{Name: "Inner", Fields: []StructField{{Name: "Leaf", Type: TypeExpression{Kind: TypeScalar, Scalar: ScalarU8}}}},
				},
				Records: []RecordDeclaration{{Name: "Root", IsRoot: true, Fields: []FieldDeclaration{{Name: "Value", Type: TypeExpression{Kind: TypeNamed, Name: "Outer"}}}}},
				Limits:  WorkLimits{MaxTypeDepth: testCase.depth},
			}
			_, ok := computeFingerprints(definition)
			require.Equal(t, testCase.ok, ok)
		})
	}
}

func TestASTWriterWriteLengthFlagsOverflow(t *testing.T) {
	t.Parallel()

	var writer astWriter
	writer.writeLength(0)
	require.False(t, writer.overflow)
	require.Equal(t, []byte{0, 0, 0, 0}, writer.buffer)

	writer.writeLength(-1)
	require.False(t, writer.overflow)
	require.Equal(t, []byte{0, 0, 0, 0, 0, 0, 0, 0}, writer.buffer)

	writer.writeLength(42)
	require.False(t, writer.overflow)
	require.Equal(t, []byte{0, 0, 0, 0, 0, 0, 0, 0, 42, 0, 0, 0}, writer.buffer)

	if uint64(math.MaxInt) <= math.MaxUint32 {
		return
	}
	before := len(writer.buffer)
	overflowLength := uint64(math.MaxUint32) + 1
	writer.writeLength(int(overflowLength))
	require.True(t, writer.overflow)
	require.Len(t, writer.buffer, before)
}

func TestSchemaIdentityMatchesWireWithoutSalt(t *testing.T) {
	t.Parallel()
	random := rand.New(rand.NewPCG(1, 2))
	for size := range 300 {
		data := make([]byte, size)
		for index := range data {
			data[index] = byte(random.Uint32())
		}
		requireIdentityMatchesWire(t, data)
	}

	definition := &Schema{
		Name:    "probe",
		Package: "probe",
		Records: []RecordDeclaration{{Name: "Root", IsRoot: true, Fields: []FieldDeclaration{
			{Name: "Value", Type: TypeExpression{Kind: TypeScalar, Scalar: ScalarU32}},
			{Name: "Text", Type: TypeExpression{Kind: TypeString}},
		}}},
	}
	require.Empty(t, probeResolve(definition))
	require.Equal(t, wire.SaltedFingerprint(definition.CanonicalASTBytes, nil), definition.Fingerprint)
	require.Equal(t, wire.SaltedCompatibilityID(definition.LineageASTBytes, nil), definition.CompatibilityID)
	require.NotEqual(t, definition.Fingerprint, wire.SaltedFingerprint(definition.CanonicalASTBytes, []byte("salt")))
}

func TestValueSchemaIdentityGolden(t *testing.T) {
	t.Parallel()
	int64Type := TypeExpression{Kind: TypeScalar, Scalar: ScalarI64}
	definition := &Schema{
		Name:    "string_free_value_roots",
		Package: "string_free_value_roots",
		Emit:    &EmitConfig{VerifyOnEncodeDefault: true, HasVerifyOnEncodeDefault: true},
		Records: []RecordDeclaration{
			{Name: "TaskConfig", IsRoot: true, Fields: []FieldDeclaration{
				{Name: "TimeoutNanos", Type: int64Type},
				{Name: "MaxRetries", Type: int64Type},
				{Name: "Enabled", Type: TypeExpression{Kind: TypeScalar, Scalar: ScalarBool}},
			}},
			{Name: "TaskData", IsRoot: true, Fields: []FieldDeclaration{
				{Name: "Data", Type: TypeExpression{Kind: TypeValue, Optional: true}},
			}},
		},
	}
	require.Empty(t, probeResolve(definition), "the schema must resolve without findings")
	require.Equal(t, uint64(0x883f7811da8dd7b3), definition.CompatibilityID, "published frames carry this compatibility ID")
	require.Equal(t, "aa4bbb7fbdd1b608f7cdf75aaae45a62", hex.EncodeToString(definition.Fingerprint[:]), "published frames carry this fingerprint")
}

func FuzzSchemaIdentityMatchesWireWithoutSalt(f *testing.F) {
	f.Add([]byte{})
	f.Add([]byte("PWK canonical"))
	f.Fuzz(requireIdentityMatchesWire)
}

func requireIdentityMatchesWire(t *testing.T, data []byte) {
	t.Helper()
	require.Equal(t, wire.SaltedFingerprint(data, nil), fingerprintOf(data))
	require.Equal(t, wire.SaltedFingerprint(data, []byte{}), fingerprintOf(data))
	require.Equal(t, wire.SaltedCompatibilityID(data, nil), compatibilityIDOf(data))
	require.Equal(t, wire.SaltedCompatibilityID(data, []byte{}), compatibilityIDOf(data))
}

func TestCanonicalASTAppendsStructSortKeysAtTheEnd(t *testing.T) {
	t.Parallel()
	build := func(sortKeys ...string) *Schema {
		definition := &Schema{Name: "sample", Package: "sample", RootRecordIndex: -1}
		for index, key := range sortKeys {
			definition.Structs = append(definition.Structs, StructDeclaration{
				Name:     string(rune('B' - index)),
				SortedBy: key,
				Fields: []StructField{{
					Name: "A",
					Type: TypeExpression{Kind: TypeScalar, Scalar: ScalarU32},
				}},
				SortedByFieldIndex: -1,
			})
		}
		return definition
	}

	plain, ok := encodeCanonicalAST(build("", ""), DefaultMaxTypeDepth)
	require.True(t, ok)
	sorted, ok := encodeCanonicalAST(build("A", ""), DefaultMaxTypeDepth)
	require.True(t, ok)

	require.True(t, bytes.HasPrefix(sorted, plain), "struct sort keys must only add bytes after the rest of the encoding")
	writer := astWriter{buffer: nil, maximumDepth: DefaultMaxTypeDepth, overflow: false}
	writer.writeRaw(structSortKeysTag)
	writer.writeLength(1)
	writer.writeString("B")
	writer.writeString("A")
	require.Equal(t, writer.buffer, sorted[len(plain):])

	lineagePlain, ok := encodeLineageAST(build("", ""), DefaultMaxTypeDepth)
	require.True(t, ok)
	lineageSorted, ok := encodeLineageAST(build("A", ""), DefaultMaxTypeDepth)
	require.True(t, ok)
	require.True(t, bytes.HasPrefix(lineageSorted, lineagePlain))
}
