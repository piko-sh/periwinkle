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

package codegen

import (
	"maps"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	"piko.sh/periwinkle/internal/schema"
)

var (
	adversarialNameSchemas = map[string]string{
		"shadowedenums": `
package shadowedenums

schema shadowedenums

type outpu enum uint8 {
	z = 0
	t = 1
}

type valu enum uint8 {
	z = 0
	e = 1
}

type ke enum uint8 {
	x = 0
	y = 1
}

type recor enum int8 {
	m = -1
	d = 3
}

type Item record {
	A uint32
	O outpu = t @since(1)
	V valu = e @since(1)
}

@root
type R record {
	A uint32
	Items []Item
	O outpu = t @since(1)
	V valu = e @since(1)
	K ke = y @since(1)
	D recor = d @since(1)
	M map[string]valu
}
`,
		"lowerroot": `
package lowerroot

schema lowerroot

type kind enum uint8 {
	a = 0
	b = 1
}

type point struct {
	x uint32
	y kind
}

type payload union {
	none = 1
	num uint32 = 4
}

@shared
type entry record {
	label string
}

@root
type record record {
	v point
	k kind = b
	vs []point
	en []entry
	s string
	p payload
}
`,
		"builderstems": `
package builderstems

schema builderstems

type Entry record {
	A uint32
}

type Entrie record {
	B uint32
}

type Box record {
	C uint32
}

type Boxe record {
	D uint32
}

type Pair struct {
	A uint8
}

type pair struct {
	B uint8
}

type Pair2 struct {
	C uint8
}

@root
type R record {
	E []Entry
	F []Entrie
	G []Box
	H []Boxe
	P ?Pair
	Q ?pair
	S ?Pair2
}
`,
	}
)

func TestMemoisedSchemaFactsMatchAFullScan(t *testing.T) {
	t.Parallel()
	for _, name := range schemaFixtureNames(t) {
		definition := loadAndVetFixture(t, name)
		root, ok := definition.RootRecord()
		if !ok {
			continue
		}
		generator := newEmitter(definition, root, definition.Package, defaultSingleScope())
		for index := range definition.Unions {
			declaration := &definition.Unions[index]
			wantTrees, wantOutside := scanUnionSites(generator, declaration)
			for range 2 {
				trees, outside := generator.unionSites(declaration)
				require.Equal(t, wantTrees, trees, "%s: union %s", name, declaration.Name)
				require.Equal(t, wantOutside, outside, "%s: union %s", name, declaration.Name)
				require.Equal(t, scanUnionCycle(generator, declaration), generator.unionCycle(declaration), "%s: union %s", name, declaration.Name)
			}
		}
		want := make(map[string]bool)
		for index := range definition.Records {
			for _, field := range generator.byValueMapFields(&definition.Records[index]) {
				if target, found := generator.byValueMapRecord(field.Type.Value); found {
					want[target.Name] = true
				}
			}
		}
		require.Equal(t, want, generator.byValueMapValueRecords(), name)
		require.Equal(t, want, generator.byValueMapValueRecords(), name)
	}
}

func TestUnionSitesOfAnUnusedUnionAreEmpty(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, `
package unused_pwk

schema unused

type Spare union {
	Count uint32 = 1
}

@root
type Doc record {
	Name string
}
`)
	root, ok := definition.RootRecord()
	require.True(t, ok)
	generator := newEmitter(definition, root, definition.Package, defaultSingleScope())
	declaration, ok := definition.UnionByName("Spare")
	require.True(t, ok)
	trees, outside := generator.unionSites(declaration)
	require.Empty(t, trees)
	require.False(t, outside)
	require.Equal(t, -1, generator.unionCycle(declaration))
	require.Empty(t, generator.byValueMapValueRecords())
}

func scanUnionSites(generator *emitter, declaration *schema.UnionDeclaration) (trees []int, outside bool) {
	for recordIndex := range generator.schema.Records {
		record := &generator.schema.Records[recordIndex]
		for fieldIndex := range record.Fields {
			if fieldUnionName(&record.Fields[fieldIndex]) != declaration.Name {
				continue
			}
			component := generator.unionTreeComponent(record, declaration)
			if component < 0 {
				outside = true
			} else if !slices.Contains(trees, component) {
				trees = append(trees, component)
			}
		}
	}
	return trees, outside
}

func TestEnumDefaultsUseTypedLiterals(t *testing.T) {
	t.Parallel()
	files, err := generate(parseAndVetInline(t, adversarialNameSchemas["shadowedenums"]), Options{})
	require.NoError(t, err)
	source := string(files[0].Content)
	require.Contains(t, source, "pwkType_outpu(1)")
	require.Contains(t, source, "pwkType_recor(3)")
	require.NotContains(t, source, "!= outpu")
}

func TestGeneratedCodeCompilesForAdversarialNames(t *testing.T) {
	t.Parallel()
	moduleDirectory := createTempConsumerModule(t)
	for _, name := range slices.Sorted(maps.Keys(adversarialNameSchemas)) {
		definition := parseAndVetInline(t, adversarialNameSchemas[name])
		require.Empty(t, compatibility.VetDigest(definition), name)
		files, err := generate(definition, Options{EmitTests: true, EmitDigest: true, EmitJSONInspect: true})
		require.NoError(t, err, name)
		writeGeneratedPackage(t, moduleDirectory, name, files)
	}
	runGoCommand(t, moduleDirectory, "vet", "./...")
}

func TestVetRejectsNamesThatGeneratedCodeCannotCompile(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name   string
		source string
		code   string
	}{
		{"builtin enum constant", "type le enum uint8 {\n\tq = 0\n\tn = 1\n}\n", schema.CodeNameCollision},
		{"builtin append constant", "type ap enum uint8 {\n\tq = 0\n\tpend = 1\n}\n", schema.CodeNameCollision},
		{"keyword enum constant", "type fun enum uint8 {\n\tc = 0\n}\n", schema.CodeNameCollision},
		{"import enum constant", "type wir enum uint8 {\n\te = 0\n}\n", schema.CodeNameCollision},
		{"reserved alias", "type x struct {\n\tA uint8\n}\n\ntype pwkType_x struct {\n\tB uint8\n}\n", schema.CodeReservedPrefix},
		{"reserved internal name", "type pwkSlotCount struct {\n\tA uint8\n}\n", schema.CodeReservedPrefix},
		{"reserved enum constant", "type pw enum uint8 {\n\tkSlotCount = 0\n}\n", schema.CodeReservedPrefix},
		{"roots differing in case", "@root\ntype rec record {\n\tA uint32\n}\n\n@root\ntype Rec record {\n\tB uint32\n}\n", schema.CodeNameCollision},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			source := "package adversarial\n\nschema adversarial\n\n" + testCase.source
			if !strings.Contains(testCase.source, "@root") {
				source += "\n@root\ntype R record {\n\tA uint32\n}\n"
			}
			definition := parseInline(t, source)
			codes := make([]string, 0, 1)
			for _, diagnostic := range compatibility.Vet(definition) {
				codes = append(codes, diagnostic.Code)
			}
			require.Contains(t, codes, testCase.code)
		})
	}
}
