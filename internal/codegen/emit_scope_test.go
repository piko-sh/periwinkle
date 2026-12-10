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
	"strconv"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	pwkparser "piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

func loadSyntheticMultiRoot(t testing.TB, rootCount int) *schema.Schema {
	t.Helper()
	definition, diagnostics := pwkparser.Parse("synthetic.pwk", []byte(syntheticMultiRootSchema(rootCount)))
	require.Empty(t, diagnostics)
	require.Empty(t, compatibility.Vet(definition))
	return definition
}

func filteredScope(generator *emitter) (records, sections []int, verifyOrder []uint16, recordOrder, components []int) {
	definition := generator.schema
	for index := range definition.Records {
		if generator.recordInScope(&definition.Records[index]) {
			records = append(records, index)
		}
	}
	for index := range definition.Sections {
		if generator.sectionInScope(&definition.Sections[index]) {
			sections = append(sections, index)
		}
	}
	for _, sectionID := range definition.TopologicalVerifyOrder {
		if section, ok := definition.SectionByID(sectionID); ok && generator.sectionInScope(section) {
			verifyOrder = append(verifyOrder, sectionID)
		}
	}
	for _, recordIndex := range definition.TopologicalRecordOrder {
		if generator.recordInScope(&definition.Records[recordIndex]) {
			recordOrder = append(recordOrder, recordIndex)
		}
	}
	for index := range definition.SCCs {
		component := &definition.SCCs[index]
		if component.IsCyclic && generator.recordInScope(&definition.Records[component.AnchorRecord]) {
			components = append(components, index)
		}
	}
	return records, sections, verifyOrder, recordOrder, components
}

func assertScopedListsMatchFilters(t *testing.T, generator *emitter, label string) {
	t.Helper()
	records, sections, verifyOrder, recordOrder, components := filteredScope(generator)
	assert.Equal(t, records, nilIfEmpty(generator.scopedRecords()), "%s records", label)
	assert.Equal(t, sections, nilIfEmpty(generator.scopedSections()), "%s sections", label)
	assert.Equal(t, verifyOrder, nilIfEmpty(generator.scopedVerifyOrder()), "%s verify order", label)
	assert.Equal(t, recordOrder, nilIfEmpty(generator.scopedRecordOrder()), "%s record order", label)
	assert.Equal(t, components, nilIfEmpty(generator.scopedCyclicComponents()), "%s components", label)
}

func nilIfEmpty[T any](values []T) []T {
	if len(values) == 0 {
		return nil
	}
	return values
}

func TestScopedListsMatchScopeFilters(t *testing.T) {
	t.Parallel()
	definitions := map[string]*schema.Schema{
		multiRootTelemetryFixture: loadMultiRootFixture(t, multiRootTelemetryFixture),
		multiRootTemplateFixture:  loadMultiRootFixture(t, multiRootTemplateFixture),
		"synthetic":               loadSyntheticMultiRoot(t, 4),
		"template_ast.pwk":        loadAndVetFixture(t, "template_ast.pwk"),
	}
	for name, definition := range definitions {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			roots := definition.RootRecords()
			generator := newEmitter(definition, roots[0], "fixture", defaultSingleScope())
			assertScopedListsMatchFilters(t, generator, "before any root")
			for pass := range 3 {
				generator.forEachRoot(func() {
					assertScopedListsMatchFilters(t, generator, name+" pass "+strconv.Itoa(pass)+" root "+generator.root.Name)
				})
				assertScopedListsMatchFilters(t, generator, "after forEachRoot")
			}
		})
	}
}

func TestScopedStructsAndUnionsFollowTheRoot(t *testing.T) {
	t.Parallel()
	definition := loadSyntheticMultiRoot(t, 3)
	roots := definition.RootRecords()
	generator := newEmitter(definition, roots[0], "fixture", defaultSingleScope())
	assert.Len(t, generator.scopedStructs(), len(definition.Structs), "no root selected keeps every struct")
	assert.Len(t, generator.scopedUnions(), len(definition.Unions), "no root selected keeps every union")
	for range 2 {
		generator.forEachRoot(func() {
			suffix := generator.root.Name[len("Root"):]
			require.Len(t, generator.scopedStructs(), 1, generator.root.Name)
			require.Len(t, generator.scopedUnions(), 1, generator.root.Name)
			assert.Equal(t, "Point"+suffix, definition.Structs[generator.scopedStructs()[0]].Name)
			assert.Equal(t, "Choice"+suffix, definition.Unions[generator.scopedUnions()[0]].Name)
		})
	}
}

func TestReachGenerationOutlivesClearedStamp(t *testing.T) {
	t.Parallel()
	definition := loadSyntheticMultiRoot(t, 3)
	roots := definition.RootRecords()
	generator := newEmitter(definition, roots[0], "fixture", defaultSingleScope())
	var first [][]int
	generator.forEachRoot(func() {
		first = append(first, append([]int(nil), generator.scopedRecords()...))
	})
	var second [][]int
	generator.forEachRoot(func() {
		second = append(second, append([]int(nil), generator.scopedRecords()...))
	})
	assert.Equal(t, first, second, "a second pass over the roots reaches the same records")
	for index, records := range second {
		assert.Len(t, records, 4, "root %d reaches Common, its leaf, its item and itself", index)
	}
}
