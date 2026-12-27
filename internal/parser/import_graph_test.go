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

package parser

import (
	"context"
	"errors"
	"fmt"
	"slices"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

//rocq:ensures result claim=P-SCHEMA-IMPORTS
func probeImportPath(raw []byte) bool {
	path := string(raw)
	want := utf8.Valid(raw)
	for part := range strings.SplitSeq(path, "/") {
		if part == "" || part == "." || part == ".." {
			want = false
		}
	}
	for _, r := range path {
		if r < 32 || (r >= 127 && r <= 159) || strings.ContainsRune("\\:<>\"|?*", r) {
			want = false
		}
	}
	got, ok := ValidateImportPath(path)
	if !want {
		return !ok && got == ""
	}
	return ok && got == path && entryKey("././"+path) == path
}

func TestImportPathModel(t *testing.T) {
	t.Parallel()
	for character := range 256 {
		for _, path := range []string{"a/" + string(rune(character)) + "b", "lib/" + string([]byte{byte(character)}) + ".pwk"} {
			require.True(t, probeImportPath([]byte(path)), "path %q", path)
		}
	}
	for _, path := range []string{"", ".", "..", "lib/..", "x/y", "x//y", "./a", "/a", "foo/", "lib/./a", "a/.x", "β", "<entry>"} {
		assert.True(t, probeImportPath([]byte(path)), "path %q", path)
	}
}

const (
	importGraphSize = 4
)

type importGraphModel struct {
	keys     [importGraphSize]string
	distance [importGraphSize][importGraphSize]int
	modules  [importGraphSize]*parsedModule
	edges    [importGraphSize][]string
}

func importPaths(mask uint16, declarations uint8) importGraphModel {
	model := importGraphModel{keys: [importGraphSize]string{"a", "b", "c", "d"}}
	for i, key := range model.keys {
		module := newParsedModule(key, &schema.Schema{})
		if declarations&(1<<i) != 0 {
			module.declared["X"] = true
		}
		model.modules[i] = module
		for j, child := range model.keys {
			distance := importGraphSize + 1
			if mask&(1<<(i*importGraphSize+j)) != 0 {
				module.unaliased = append(module.unaliased, child)
				distance = 1
			}
			if i == j {
				distance = 0
			}
			model.distance[i][j] = distance
		}
		model.edges[i] = slices.Clone(module.unaliased)
		module.unaliased = append(module.unaliased, "reserved")
		module.unaliased = module.unaliased[:len(module.unaliased)-1]
	}
	for k := range importGraphSize {
		for i := range importGraphSize {
			for j := range importGraphSize {
				model.distance[i][j] = min(model.distance[i][j], model.distance[i][k]+model.distance[k][j])
			}
		}
	}
	return model
}

func (model *importGraphModel) nearest(index int) visibleLookup {
	best := importGraphSize + 1
	var candidates []string
	for i, module := range model.modules {
		distance := model.distance[index][i]
		if !module.declared["X"] || distance >= importGraphSize || distance > best {
			continue
		}
		if distance < best {
			candidates = candidates[:0]
			best = distance
		}
		candidates = append(candidates, module.key)
	}
	if len(candidates) == 0 {
		return visibleLookup{}
	}
	result := visibleLookup{origin: importOrigin{file: candidates[0], name: "X"}, found: len(candidates) == 1, ambiguous: len(candidates) > 1}
	if result.ambiguous {
		result.conflict = importOrigin{file: candidates[1], name: "X"}
	}
	return result
}

func checkImportGraph(mask uint16, declarations uint8) error {
	model := importPaths(mask, declarations)
	entry := model.modules[0]
	resolver := newImportResolver(entry, 0, ParseOptions{}.normalised())
	for _, module := range model.modules {
		resolver.modules[module.key] = module
	}
	resolver.indexModules(entry)
	resolver.markUnaliasedReachable(entry)
	if !slices.Equal(resolver.sortedKeys, model.keys[1:]) {
		return fmt.Errorf("sorted keys are %v, expected %v", resolver.sortedKeys, model.keys[1:])
	}
	for source, module := range model.modules {
		distances := resolver.unaliasedDistances(module)
		for target, key := range model.keys {
			distance := model.distance[source][target]
			want := source != target && distance < importGraphSize
			if got, ok := distances[key]; ok != want || (want && got != distance) {
				return fmt.Errorf("distance from %s to %s is %d (found=%t), expected %d (found=%t)", module.key, key, got, ok, distance, want)
			}
			if source == 0 && resolver.unaliasedReachable[key] != want {
				return fmt.Errorf("entry reaches %s is %t, expected %t", key, !want, want)
			}
		}
		if got, want := resolver.resolveVisible(module, "X"), model.nearest(source); got != want {
			return fmt.Errorf("lookup of X from %s is %+v, expected %+v", module.key, got, want)
		}
		if got := resolver.resolveVisible(module, "Missing"); got != (visibleLookup{}) {
			return fmt.Errorf("lookup of an undeclared name from %s is %+v", module.key, got)
		}
		if !slices.Equal(module.unaliased, model.edges[source]) {
			return fmt.Errorf("edges of %s changed to %v, expected %v", module.key, module.unaliased, model.edges[source])
		}
		if spare := module.unaliased[:len(module.unaliased)+1][len(module.unaliased)]; spare != "reserved" {
			return fmt.Errorf("spare capacity of %s was overwritten with %q", module.key, spare)
		}
	}
	return nil
}

//rocq:ensures result claim=P-SCHEMA-IMPORTS
func probeImportGraph(mask uint16, declarations uint8) bool {
	return checkImportGraph(mask, declarations) == nil
}

func TestImportGraphProbes(t *testing.T) {
	t.Parallel()
	for _, mask := range []uint16{0, 1, 0xffff, 0x8421, 0x1248, 0x0046, 0x0842, 0x1842, 0xbdef} {
		for declarations := range uint8(16) {
			require.NoError(t, checkImportGraph(mask, declarations), "edges=%04x declarations=%04b", mask, declarations)
		}
	}
	for mask := range uint16(4096) {
		edges := mask * 40503
		declarations := uint8(mask ^ (mask >> 4))
		if err := checkImportGraph(edges, declarations); err != nil {
			require.NoError(t, err, "edges=%04x declarations=%04b", edges, declarations)
		}
	}
}

//rocq:ensures result claim=P-SCHEMA-IMPORTS
func probeImportRename(reverse, collide bool) bool {
	target := &schema.Schema{Records: []schema.RecordDeclaration{{
		Name: "Root", IsRoot: true, Since: 3,
		Fields: []schema.FieldDeclaration{{Name: "Child", Type: schema.TypeExpression{Kind: schema.TypeNamed, Qualifier: "m", Name: "R"}}},
	}}}
	entry := newParsedModule("root", target)
	resolver := newImportResolver(entry, 10, ParseOptions{}.normalised())
	indices := []int{0, 1}
	if reverse {
		slices.Reverse(indices)
	}
	keys := [...]string{"alpha", "beta"}
	aliases := [...]string{"m", "n"}
	for _, i := range indices {
		if !collide && i == 1 {
			continue
		}
		child := newParsedModule(keys[i], generateImportSchema(15, ""))
		alias := aliases[i]
		if _, ok := entry.bindAlias(alias, child.key); !ok {
			return false
		}
		if previous, ok := entry.bindAlias(alias, "replacement"); ok || previous != child.key {
			return false
		}
		resolver.modules[child.key] = child
		resolver.preferredAlias[child.key] = alias
	}
	resolver.indexModules(entry)
	resolver.markUnaliasedReachable(entry)
	resolver.assignNames(entry)
	resolver.rewriteModuleTypes(entry)
	for _, key := range resolver.sortedKeys {
		resolver.rewriteModuleTypes(resolver.modules[key])
	}
	resolver.flattenInto(entry)
	count := 1
	if collide {
		count++
	}
	if len(resolver.diagnostics) != 0 || countSchemaDeclarations(target) != 4*count+1 || countSchemaFields(target) != 6*count+1 {
		return false
	}
	if len(target.Enums) != count || len(target.Unions) != count || len(target.Structs) != count || len(target.Records) != count+1 || len(target.Records[0].Fields) != 1 {
		return false
	}
	if !target.Records[0].IsRoot || target.Records[0].Since != 3 || schemaHasQualifiedType(target) {
		return false
	}
	for i := range count {
		prefix := ""
		if collide {
			prefix = []string{"M_", "N_"}[i]
		}
		if !validImportNames(target, i, prefix) {
			return false
		}
	}
	return target.Records[0].Fields[0].Type.Name == target.Records[1].Name
}

func validImportNames(target *schema.Schema, index int, prefix string) bool {
	e, s, u, r := target.Enums[index], target.Structs[index], target.Unions[index], target.Records[index+1]
	if e.Name != prefix+"E" || s.Name != prefix+"S" || u.Name != prefix+"U" || r.Name != prefix+"R" || r.IsRoot || r.Since != 0 {
		return false
	}
	if len(s.Fields) != 1 || len(r.Fields) != 1 || len(u.Variants) != 2 {
		return false
	}
	ref := u.Variants[1].Payload
	return s.Fields[0].Type.Name == e.Name && ref != nil && ref.Element != nil && ref.Element.Name == s.Name && r.Fields[0].Type.Name == u.Name
}

func TestImportRenamesAndRoots(t *testing.T) {
	t.Parallel()
	for _, reverse := range []bool{false, true} {
		for _, collide := range []bool{false, true} {
			require.True(t, probeImportRename(reverse, collide), "reverse=%t collisions=%t", reverse, collide)
		}
	}
}

//rocq:ensures result claim=P-SCHEMA-IMPORTS
func probeImportBudget(total uint8, alias bool) bool {
	ref := "import \"dep.pwk\"\n"
	if alias {
		ref = "import dep \"dep.pwk\"\n"
	}
	root := []byte("package p\nschema root\n" + ref)
	dep := []byte("package p\nschema dep\n")
	loader := &importBudgetFixture{files: map[string][]byte{"dep.pwk": dep}}
	options := ParseOptions{ImportLoader: loader, MaxSchemaBytes: len(root), MaxTotalSchemaBytes: len(root) + int(total)}
	result, err := ParseContext(context.Background(), "root.pwk", root, options)
	if total == 0 {
		return len(loader.trace) == 0 && result == nil && errors.Is(err, ErrLimitExceeded)
	}
	if !slices.Equal(loader.trace, []string{"dep.pwk"}) || !slices.Equal(loader.budgets, []int{min(int(total), len(root))}) {
		return false
	}
	if int(total) < len(dep) {
		return result == nil && errors.Is(err, ErrLimitExceeded)
	}
	return result != nil && err == nil
}

func TestImportBudgetProbes(t *testing.T) {
	t.Parallel()
	for _, alias := range []bool{false, true} {
		for total := range 256 {
			require.True(t, probeImportBudget(uint8(total), alias), "alias=%t remaining=%d", alias, total)
		}
	}
}

func TestImportGraphAllocations(t *testing.T) {
	path := "lib/" + strings.Repeat("module/", 128) + "dep.pwk"
	var name string
	var valid bool
	validation := testing.AllocsPerRun(31, func() { name, valid = ValidateImportPath(path) })
	require.Zero(t, validation, "path validation must not allocate")
	require.True(t, valid, "the path must be valid")
	require.Equal(t, path, name)
	prefix := testing.AllocsPerRun(31, func() { name = modulePathPrefix(path) })
	require.LessOrEqual(t, prefix, 1.0, "the module prefix must allocate at most once")
	require.True(t, strings.HasSuffix(name, "ModuleDep"), "module prefix %q", name)
	entry := newParsedModule("root", &schema.Schema{})
	resolver := newImportResolver(entry, 0, ParseOptions{}.normalised())
	last := entry
	for i := range MaximumImportDepth {
		key := fmt.Sprintf("m%d", i)
		resolver.modules[key] = newParsedModule(key, &schema.Schema{})
		last.unaliased = []string{key}
		last = resolver.modules[key]
	}
	var distances map[string]int
	allocs := testing.AllocsPerRun(31, func() {
		resolver.distances = make(map[string]map[string]int)
		distances = resolver.unaliasedDistances(entry)
	})
	require.Equal(t, MaximumImportDepth, distances[last.key], "depth of the last module")
	require.LessOrEqual(t, allocs, 24.0, "allocations of a distance traversal")
	cached := testing.AllocsPerRun(31, func() { distances = resolver.unaliasedDistances(entry) })
	require.Zero(t, cached, "a cached distance traversal must not allocate")
}

//rocq:ensures result claim=P-SCHEMA-IMPORTS
func probeImportDiagnostics(maximum, failures uint8) bool {
	limit := 1 + int(maximum%16)
	entry := newParsedModule("entry", &schema.Schema{})
	resolver := newImportResolver(entry, 0, ParseOptions{MaxDiagnostics: limit}.normalised())
	for i := range failures {
		resolver.report(schema.CodeInvalidImportPath, schema.Position{Line: int(i) + 1}, "invalid path")
	}
	if len(resolver.diagnostics) != min(limit+1, int(failures)) {
		return false
	}
	resolver.reportLimit(schema.Position{}, "exhausted")
	resolver.reportLimit(schema.Position{}, "later")
	if !resolver.limitExceeded || len(resolver.diagnostics) != min(limit+1, int(failures)+1) {
		return false
	}
	visible := schema.LimitDiagnostics(resolver.diagnostics, limit)
	if len(visible) != min(limit, int(failures)+1) {
		return false
	}
	if int(failures) < limit {
		return visible[len(visible)-1].Code == schema.CodeLimit && visible[len(visible)-1].Message == "exhausted"
	}
	return len(visible) == limit
}

func TestImportDiagnosticProbes(t *testing.T) {
	t.Parallel()
	for limit := range uint8(16) {
		for _, failures := range []uint8{0, 1, limit, limit + 1, limit + 2, 255} {
			require.True(t, probeImportDiagnostics(limit, failures), "maximum=%d failures=%d", limit+1, failures)
		}
	}
}

func flattenFixture(count int, spare bool) (*parsedModule, *importResolver) {
	initial := generateImportSchema(15, "")
	if spare {
		initial.Enums = slices.Grow(initial.Enums, count)
		initial.Structs = slices.Grow(initial.Structs, count)
		initial.Unions = slices.Grow(initial.Unions, count)
		initial.Records = slices.Grow(initial.Records, count)
	}
	entry := newParsedModule("entry", initial)
	resolver := newImportResolver(entry, 0, ParseOptions{}.normalised())
	for i := range count {
		key := fmt.Sprintf("%05d", i)
		imported := generateImportSchema(15, "")
		resolver.modules[key] = newParsedModule(key, imported)
		for _, name := range []string{"E", "S", "U", "R"} {
			resolver.originToFlat[importOrigin{file: key, name: name}] = name + key
		}
	}
	resolver.indexModules(entry)
	return entry, &resolver
}

func flattenedDeclarationsIntact(entry *parsedModule, resolver *importResolver) bool {
	target := entry.schema
	size := 1 + len(resolver.sortedKeys)
	if len(target.Enums) != size || len(target.Structs) != size || len(target.Unions) != size || len(target.Records) != size {
		return false
	}
	if target.Enums[0].Name != "E" || target.Structs[0].Name != "S" || target.Unions[0].Name != "U" ||
		target.Records[0].Name != "R" || !target.Records[0].IsRoot || target.Records[0].Since != 2 {
		return false
	}
	for i, key := range resolver.sortedKeys {
		index := i + 1
		if target.Enums[index].Name != "E"+key || target.Structs[index].Name != "S"+key ||
			target.Unions[index].Name != "U"+key || target.Records[index].Name != "R"+key ||
			target.Records[index].IsRoot || target.Records[index].Since != 0 {
			return false
		}
		original := resolver.modules[key].schema.Records[0]
		if original.Name != "R" || !original.IsRoot || original.Since != 2 {
			return false
		}
	}
	return true
}

//rocq:ensures result claim=P-SCHEMA-IMPORTS
func probeFlattenedDeclarations(count uint8, spare bool) bool {
	entry, resolver := flattenFixture(int(count%16), spare)
	resolver.flattenInto(entry)
	return flattenedDeclarationsIntact(entry, resolver)
}

func TestImportFlattenAllocations(t *testing.T) {
	for _, spare := range []bool{false, true} {
		for _, n := range []int{0, 1, 2, 8, 64, 256} {
			entry, resolver := flattenFixture(n, spare)
			prefix := *entry.schema
			allocs := testing.AllocsPerRun(19, func() {
				*entry.schema = prefix
				resolver.flattenInto(entry)
			})
			limit := 4.0
			if n == 0 || spare {
				limit = 0
			}
			require.LessOrEqual(t, allocs, limit, "allocations for imports=%d spare=%t", n, spare)
			require.True(t, flattenedDeclarationsIntact(entry, resolver), "declarations for imports=%d spare=%t", n, spare)
			require.True(t, probeFlattenedDeclarations(uint8(n%16), spare), "probe for imports=%d spare=%t", n, spare)
		}
	}
}
