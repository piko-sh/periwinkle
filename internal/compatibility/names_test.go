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

package compatibility_test

import (
	"fmt"
	"go/token"
	"go/types"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	"piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

func TestSectionViewMethodNames(t *testing.T) {
	t.Parallel()
	for _, name := range []string{"RecordBytes", "StringBytes", "BlobBytes"} {
		candidate := minimalValidSchema()
		candidate.Records[0].Name = name
		issues := compatibility.Vet(candidate)
		require.Len(t, issues, 1, name)
		require.Equal(t, schema.CodeNameCollision, issues[0].Code)
		require.Contains(t, issues[0].Message, name+"At")
	}
}

func TestRootDirectoryNames(t *testing.T) {
	t.Parallel()
	for _, name := range []string{"RootDirectory", "OpenRootDirectory"} {
		candidate := minimalValidSchema()
		candidate.Records = append(candidate.Records, schema.RecordDeclaration{
			Name:   name,
			Fields: []schema.FieldDeclaration{{Name: "value", Type: scalarType(schema.ScalarU32)}},
		})
		issues := compatibility.Vet(candidate)
		require.True(t, hasDiagnosticCode(issues, schema.CodeNameCollision), name)
		require.Contains(t, fmt.Sprint(issues), "collides", name)
	}
}

func TestPartialViewMethodNames(t *testing.T) {
	t.Parallel()
	for _, collection := range []schema.TypeExpression{
		sliceType(scalarType(schema.ScalarU32)),
		mapType(stringType(), scalarType(schema.ScalarU32)),
	} {
		candidate := minimalValidSchema()
		candidate.Records[0].Fields = []schema.FieldDeclaration{
			{Name: "items_range", Type: scalarType(schema.ScalarU32)},
			{Name: "items", Type: collection},
		}
		issues := compatibility.Vet(candidate)
		require.Len(t, issues, 1)
		require.Equal(t, schema.CodeNameCollision, issues[0].Code)
		require.Contains(t, issues[0].Message, "ItemsRange")

		candidate = minimalValidSchema()
		candidate.Records[0].Fields = []schema.FieldDeclaration{
			{Name: "Items", Type: collection},
			{Name: "ItemsRange", Type: sliceType(scalarType(schema.ScalarU32))},
		}
		require.Empty(t, compatibility.Vet(candidate))
	}
}

func TestGeneratedPackageNames(t *testing.T) {
	t.Parallel()
	for _, name := range []string{"init", "wire", "binary", "slices", "len", "string", "int", "nil", "uint64", "false"} {
		candidate := minimalValidSchema()
		candidate.Records[0].Name = name
		require.True(t, hasDiagnosticCode(compatibility.Vet(candidate), schema.CodeNameCollision), name)
	}
	candidate := minimalValidSchema()
	candidate.Records[0].Name = "item"
	require.Empty(t, compatibility.Vet(candidate))
}

func TestVetReservesGeneratedViewMethods(t *testing.T) {
	t.Parallel()
	for name, body := range map[string]string{
		"DecodeInto": "@root\ntype Root record {\n\tDecodeInto uint32\n}\n",
		"FindItemsByBytes": "@sorted_by(Key)\ntype Item record {\n\tKey string\n}\n\n" +
			"@root\ntype Root record {\n\tItems []Item\n\tFindItemsByBytes uint32\n}\n",
		"LowerBoundTagsByBytes": "@root\ntype Root record {\n\tTags map[string]string\n\tLowerBoundTagsByBytes uint32\n}\n",
		"FindTagsBytesByBytes":  "@root\ntype Root record {\n\tTags map[string]string\n\tFindTagsBytesByBytes uint32\n}\n",
		"PickPayload":           "type Choice union {\n\tNumber uint32 = 1\n}\n\n@root\ntype Root record {\n\tPick Choice\n\tPickPayload uint32\n}\n",
	} {
		diagnostics := vetSource(t, "package sample\n\nschema sample\n\n"+body)
		require.True(t, hasDiagnosticCode(diagnostics, schema.CodeNameCollision), "%s: %v", name, diagnostics)
		require.Contains(t, fmt.Sprint(diagnostics), name)
	}
	numericKey := "@sorted_by(Key)\ntype Item record {\n\tKey uint32\n}\n\n@root\ntype Root record {\n\tItems []Item\n\tFindItemsByBytes uint32\n}\n"
	require.Empty(t, vetSource(t, "package sample\n\nschema sample\n\n"+numericKey))
}

func TestVetReservesPredeclaredAndImportedNames(t *testing.T) {
	t.Parallel()
	for _, name := range []string{"any", "comparable", "byte", "max", "new", "bytes", "iter", "strconv"} {
		diagnostics := vetSource(t, "package sample\n\nschema sample\n\ntype "+name+" struct {\n\tN uint16\n}\n\n@root\ntype Root record {\n\tA "+name+"\n}\n")
		require.True(t, hasDiagnosticCode(diagnostics, schema.CodeNameCollision), "%s: %v", name, diagnostics)
	}
	for _, name := range []string{"v", "hex", "testing", "output"} {
		require.Empty(t, vetSource(t, "package sample\n\nschema sample\n\ntype "+name+" enum uint8 {\n\tA = 0\n}\n\n@root\ntype Root record {\n\tB []"+name+"\n}\n"), name)
	}
}

func TestPredeclaredIdentifiersMatchGoUniverse(t *testing.T) {
	t.Parallel()
	for _, name := range types.Universe.Names() {
		if token.IsExported(name) {
			continue
		}
		diagnostics := vetSource(t, "package sample\n\nschema sample\n\ntype "+name+" struct {\n\tN uint16\n}\n\n@root\ntype Root record {\n\tA uint8\n}\n")
		require.True(t, hasDiagnosticCode(diagnostics, schema.CodeNameCollision), "%s: %v", name, diagnostics)
	}
}

func TestVetDeclaresSymbolsOfEveryRoot(t *testing.T) {
	t.Parallel()
	testCases := []struct{ name, roots string }{
		{"RootBuilder", "@root\ntype Root record {\n\tB RootBuilder\n}\n"},
		{"RootDecoder", "@root\ntype Root record {\n\tB RootDecoder\n}\n"},
		{"AckDirectory", "@root\ntype Root record {\n\tB AckDirectory\n}\n\n@root\n@since(1)\ntype Ack record {\n\tS string\n}\n"},
		{"AckEncoder", "@root\ntype Root record {\n\tB AckEncoder\n}\n\n@root\n@since(1)\ntype Ack record {\n\tS string\n}\n"},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			source := "package sample\n\nschema sample\n\ntype " + testCase.name + " record {\n\tX uint8\n}\n\n" + testCase.roots
			diagnostics := vetSource(t, source)
			require.True(t, hasDiagnosticCode(diagnostics, schema.CodeNameCollision), "%v", diagnostics)
		})
	}
}

func TestVetReservesCountAccessors(t *testing.T) {
	t.Parallel()
	testCases := []struct{ name, symbol, body string }{
		{"list count beside the list", "ItemCount", "type Item record {\n\tN uint8\n}\n\n@root\ntype Root record {\n\tItems []Item\n\tItemCount uint32\n}\n"},
		{"nested element count as a field", "ItemTagsElementCount", "type Item record {\n\tTags []string\n}\n\n@root\ntype Root record {\n\tItems []Item\n\tItemTagsElementCount uint32\n}\n"},
		{"nested element count from a record name", "ItemTagsElementCount", "type Item record {\n\tTags []string\n}\n\ntype ItemTagsElement record {\n\tN uint8\n}\n\n" +
			"@root\ntype Root record {\n\tItems []Item\n\tOthers []ItemTagsElement\n}\n"},
		{"two paths to one element count", "ItemTagsListElementCount", "type Item record {\n\tTagsList []string\n}\n\ntype ItemTags record {\n\tList []string\n}\n\n" +
			"@root\ntype Root record {\n\tItems []Item\n\tTags []ItemTags\n}\n"},
		{"dag record count", "NodeCount", "@dag\ntype Node record {\n\tN uint8\n}\n\n@root\ntype Root record {\n\tNodes []Node\n\tNodeCount uint32\n}\n"},
		{"tree record count", "NodeCount", "@root\n@tree\ntype Node record {\n\tChildren []Node\n\tNodeCount uint32\n}\n"},
		{"count used in another root", "ItemCount", "type Item record {\n\tN uint8\n}\n\n@root\ntype Root record {\n\tItems []Item\n}\n\n" +
			"@root\n@since(1)\ntype Ack record {\n\tItemCount uint32\n}\n"},
		{"root scalar list element count", "RootValuesElementCount", "@root\ntype Root record {\n\tValues []uint32\n\tRootValuesElementCount uint32\n}\n"},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			diagnostics := vetSource(t, "package sample\n\nschema sample\n\n"+testCase.body)
			require.True(t, hasDiagnosticCode(diagnostics, schema.CodeNameCollision), "%v", diagnostics)
			require.Contains(t, fmt.Sprint(diagnostics), `"`+testCase.symbol+`"`)
		})
	}
	for name, body := range map[string]string{
		"a direct root has no count": "@root\ntype Root record {\n\tRootCount uint32\n}\n",
		"a map entry has no element count": "@root\ntype Root record {\n\tLookup map[string][]uint32\n" +
			"\tMapRootLookupValueElementCount uint32\n}\n",
		"a record slice has no element count": "type Item record {\n\tN uint8\n}\n\n@root\ntype Root record {\n\tItems []Item\n" +
			"\tRootItemsElementCount uint32\n}\n",
	} {
		require.Empty(t, vetSource(t, "package sample\n\nschema sample\n\n"+body), name)
	}
}

func vetSource(t *testing.T, source string) []schema.Diagnostic {
	t.Helper()
	definition, err := parser.Parse("sample.pwk", []byte(source))
	require.NoError(t, err)
	return compatibility.Vet(definition)
}
