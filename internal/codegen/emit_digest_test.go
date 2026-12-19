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
	"bytes"
	"cmp"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"maps"
	"math"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	pwkparser "piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

const (
	digestBaselinePath = "testdata/digest/off-baseline.txt"
	digestVectorsPath  = "testdata/digest/vectors.json"
)

var (
	digestOptionSets = []digestOptionSet{
		{name: "default", options: Options{}, lineage: true},
		{name: "tests-json", options: Options{EmitTests: true, EmitJSONInspect: true}, lineage: true},
		{name: "accessors-none", options: Options{OmitAccessors: AccessorsAll, OmitPartialViews: true}},
		{name: "no-encoder", options: Options{OmitEncoder: true}},
		{name: "no-views", options: Options{OmitViews: true}},
	}
	digestBaselineLineages = []string{
		"internal/codegen/testdata/lineages/charge_order",
		"internal/codegen/testdata/lineages/billing_event",
	}
	revisionFilePattern = regexp.MustCompile(`^v([0-9]+)(_[A-Za-z0-9_]+)?\.pwk$`)
)

type digestOptionSet struct {
	name    string
	options Options
	lineage bool
}

func digestBaselineSchemas(t *testing.T) []string {
	t.Helper()
	var paths []string
	for _, name := range schemaFixtureNames(t) {
		paths = append(paths, "internal/parser/testdata/schemas/"+name)
	}
	return append(paths,
		"internal/codegen/testdata/multiroot/telemetry_multiroot.pwk",
		"internal/codegen/testdata/multiroot/template_ast_multiroot.pwk",
		"internal/codegen/testdata/cyclicroot/outline.pwk",
		"internal/codegen/testdata/digest/kitchen.pwk",
		"internal/codegen/testdata/digest/evolution/r0.pwk",
		"internal/codegen/testdata/digest/evolution/r1.pwk",
		"internal/codegen/testdata/digest/evolution/r2.pwk",
		"internal/codegen/testdata/digest/evolution/renamed.pwk",
	)
}

func loadSchemaPath(t testing.TB, path string) *schema.Schema {
	t.Helper()
	source, err := os.ReadFile(filepath.Join(repositoryRoot(t), path))
	require.NoError(t, err)
	definition, diagnostics := pwkparser.Parse(filepath.Base(path), source)
	require.Empty(t, diagnostics, "parse failed for %s", path)
	require.Empty(t, compatibility.Vet(definition), "vet failed for %s", path)
	return definition
}

func loadLineagePath(t testing.TB, directory string) []schema.LineageRevision {
	t.Helper()
	entries, err := os.ReadDir(filepath.Join(repositoryRoot(t), directory))
	require.NoError(t, err)
	var revisions []schema.LineageRevision
	for _, entry := range entries {
		match := revisionFilePattern.FindStringSubmatch(entry.Name())
		if match == nil {
			continue
		}
		version, err := strconv.ParseUint(match[1], 10, 32)
		require.NoError(t, err)
		source, err := os.ReadFile(filepath.Join(repositoryRoot(t), directory, entry.Name()))
		require.NoError(t, err)
		definition, diagnostics := pwkparser.Parse(entry.Name(), source)
		require.Empty(t, diagnostics, "parse failed for %s", entry.Name())
		revisions = append(revisions, schema.LineageRevision{Version: uint32(version), Schema: definition})
	}
	require.NotEmpty(t, revisions)
	return revisions
}

func generateFixture(t *testing.T, target string, lineage bool, options Options) ([]GeneratedFile, error) {
	t.Helper()
	if lineage {
		return generateLineage(loadLineagePath(t, target), options)
	}
	return generate(loadSchemaPath(t, target), options)
}

func TestDigestOffMatchesBaseline(t *testing.T) {
	var lines []string
	record := func(set, target string, files []GeneratedFile, err error) {
		if err != nil {
			lines = append(lines, fmt.Sprintf("%s %s error", set, target))
			return
		}
		sorted := slices.Clone(files)
		slices.SortFunc(sorted, func(left, right GeneratedFile) int { return strings.Compare(left.Name, right.Name) })
		for _, file := range sorted {
			sum := sha256.Sum256(file.Content)
			lines = append(lines, fmt.Sprintf("%s %s %s %s", set, target, file.Name, hex.EncodeToString(sum[:])))
		}
	}
	for _, target := range digestBaselineSchemas(t) {
		for _, set := range digestOptionSets {
			files, err := generateFixture(t, target, false, set.options)
			record(set.name, target, files, err)
		}
	}
	for _, target := range digestBaselineLineages {
		for _, set := range digestOptionSets {
			if set.lineage {
				files, err := generateFixture(t, target, true, set.options)
				record(set.name, target, files, err)
			}
		}
	}
	existing, err := os.ReadFile(digestBaselinePath)
	require.NoError(t, err)
	var header, recorded []string
	for line := range strings.Lines(string(existing)) {
		line = strings.TrimSuffix(line, "\n")
		if strings.HasPrefix(line, "#") {
			header = append(header, line)
			continue
		}
		if line != "" {
			recorded = append(recorded, line)
		}
	}
	if *updateSizeBudget {
		content := strings.Join(append(header, lines...), "\n") + "\n"
		require.NoError(t, os.WriteFile(digestBaselinePath, []byte(content), 0o600))
		return
	}
	require.Equal(t, recorded, lines, "generated output with digests off differs from %s", digestBaselinePath)
}

func TestDigestOptionOnlyAddsFiles(t *testing.T) {
	check := func(target string, lineage bool, set digestOptionSet) {
		t.Helper()
		off, offErr := generateFixture(t, target, lineage, set.options)
		require.NoError(t, offErr, "%s %s", set.name, target)
		withDigest := set.options
		withDigest.EmitDigest = true
		on, onErr := generateFixture(t, target, lineage, withDigest)
		if set.options.OmitAccessors&AccessorBytes != 0 && !set.options.OmitViews {
			require.ErrorIs(t, onErr, ErrIncompatibleOptions, "%s %s", set.name, target)
			return
		}
		require.NoError(t, onErr, "%s %s", set.name, target)
		byName := make(map[string][]byte, len(on))
		for _, file := range on {
			byName[file.Name] = file.Content
		}
		for _, file := range off {
			content, ok := byName[file.Name]
			require.True(t, ok, "%s %s: %s missing with digests on", set.name, target, file.Name)
			require.True(t, bytes.Equal(file.Content, content), "%s %s: %s changed with digests on", set.name, target, file.Name)
			delete(byName, file.Name)
		}
		added := slices.Sorted(maps.Keys(byName))
		want := 1
		if set.options.EmitTests && !lineage {
			want = 2
		}
		require.Len(t, added, want, "%s %s: unexpected files %v", set.name, target, added)
		for _, name := range added {
			require.True(t, strings.HasSuffix(name, outputDigestFileExtension) || strings.HasSuffix(name, outputDigestTestFileExtension), name)
		}
	}
	for _, target := range digestBaselineSchemas(t) {
		for _, set := range digestOptionSets {
			check(target, false, set)
		}
	}
	for _, target := range digestBaselineLineages {
		for _, set := range digestOptionSets {
			if set.lineage {
				check(target, true, set)
			}
		}
	}
	for _, set := range digestOptionSets {
		if set.lineage {
			check("internal/codegen/testdata/digest/lineage", true, set)
		}
	}
}

func TestDigestFixturesAreCompatible(t *testing.T) {
	t.Parallel()
	revisions := []*schema.Schema{
		loadSchemaPath(t, "internal/codegen/testdata/digest/evolution/r0.pwk"),
		loadSchemaPath(t, "internal/codegen/testdata/digest/evolution/r1.pwk"),
		loadSchemaPath(t, "internal/codegen/testdata/digest/evolution/r2.pwk"),
	}
	for older := range revisions {
		for newer := older + 1; newer < len(revisions); newer++ {
			require.Empty(t, compatibility.Check(revisions[older], revisions[newer]), "r%d to r%d", older, newer)
		}
	}
	renamed := loadSchemaPath(t, "internal/codegen/testdata/digest/evolution/renamed.pwk")
	require.NotEmpty(t, compatibility.Check(revisions[0], renamed), "renames are not Check-compatible today")
	lineage := loadLineagePath(t, "internal/codegen/testdata/digest/lineage")
	require.Empty(t, compatibility.VetLineage(lineage, compatibility.WithLineageEmitDigest(true)))
}

func TestGeneratedDigestConsumers(t *testing.T) {
	moduleDirectory := createTempConsumerModule(t)
	options := Options{EmitTests: true, EmitDigest: true}
	write := func(definition *schema.Schema, packageName string) {
		t.Helper()
		packageOptions := options
		packageOptions.PackageOverride = packageName
		files, err := generate(definition, packageOptions)
		require.NoError(t, err, packageName)
		for _, file := range files {
			assertValidGeneratedFile(t, file)
		}
		writeGeneratedPackage(t, moduleDirectory, packageName, files)
	}
	write(loadSchemaPath(t, "internal/codegen/testdata/digest/kitchen.pwk"), "kitchen")
	for index := range 3 {
		write(loadSchemaPath(t, fmt.Sprintf("internal/codegen/testdata/digest/evolution/r%d.pwk", index)), fmt.Sprintf("evo%d", index))
	}
	write(loadSchemaPath(t, "internal/codegen/testdata/digest/evolution/renamed.pwk"), "evorenamed")
	write(loadSchemaPath(t, "internal/codegen/testdata/lineages/charge_order/v3.pwk"), "chargeorder")
	lineageOptions := options
	lineageOptions.PackageOverride = "ledger"
	files, err := generateLineage(loadLineagePath(t, "internal/codegen/testdata/digest/lineage"), lineageOptions)
	require.NoError(t, err)
	writeGeneratedPackage(t, moduleDirectory, "ledger", files)
	for _, name := range schemaFixtureNames(t) {
		definition := loadAndVetFixture(t, name)
		write(definition, "corpus_"+strings.TrimSuffix(name, ".pwk"))
	}
	for _, path := range []string{"internal/codegen/testdata/multiroot/telemetry_multiroot.pwk", "internal/codegen/testdata/cyclicroot/outline.pwk"} {
		write(loadSchemaPath(t, path), "corpus_"+strings.TrimSuffix(filepath.Base(path), ".pwk"))
	}
	consumer, err := os.ReadFile(filepath.Join("testdata", "digest", "digest_test.go.txt"))
	require.NoError(t, err)
	writeGeneratedPackage(t, moduleDirectory, "digesttest", []GeneratedFile{{Name: "digest_test.go", Content: consumer}})

	vectors, err := filepath.Abs(digestVectorsPath)
	require.NoError(t, err)
	t.Setenv("PWK_DIGEST_VECTORS", vectors)
	runGoCommand(t, moduleDirectory, "vet", "./...")
	runGoTest(t, moduleDirectory, "-count=1", "-run", "Digest", "./...")
	runGoTest(t, moduleDirectory, "-count=1", "./digesttest")
	if testing.Short() {
		return
	}
	runGoTest(t, moduleDirectory, "-tags", "safe", "-count=1", "-run", "Digest", "./...")
	runGoTest(t, moduleDirectory, "-tags", "safe", "-count=1", "./digesttest")
	for _, target := range []struct {
		directory string
		root      string
	}{
		{"./kitchen", "Kitchen"},
		{"./corpus_template_ast", "TemplateAST"},
		{"./corpus_bytecode", "CompiledFileSet"},
		{"./corpus_outline", "Node"},
	} {
		runGoCommand(t, moduleDirectory, "test", "-run", "^$", "-fuzz", "^Fuzz"+target.root+"DigestPaths$", "-fuzztime=2s", target.directory)
	}
}

func TestDigestVectorsMatchReferenceEncoder(t *testing.T) {
	t.Parallel()
	content, err := os.ReadFile(digestVectorsPath)
	require.NoError(t, err)
	var vectors []struct {
		Tree   any    `json:"tree"`
		Name   string `json:"name"`
		Domain string `json:"domain"`
		Node   string `json:"node"`
		Digest string `json:"digest"`
	}
	decoder := json.NewDecoder(bytes.NewReader(content))
	decoder.UseNumber()
	require.NoError(t, decoder.Decode(&vectors))
	require.NotEmpty(t, vectors)
	for _, vector := range vectors {
		node := referenceDigestNode(t, vector.Tree)
		root := binary.AppendUvarint([]byte("PWKD\x01R"), uint64(len(vector.Domain)))
		root = append(append(root, vector.Domain...), node...)
		sum := sha256.Sum256(root)
		assert.Equal(t, vector.Node, hex.EncodeToString(node), "%s node", vector.Name)
		assert.Equal(t, vector.Digest, hex.EncodeToString(sum[:]), "%s digest", vector.Name)
	}
}

func referenceDigestNode(t *testing.T, value any) []byte {
	t.Helper()
	node, ok := value.([]any)
	require.Truef(t, ok && len(node) > 0, "malformed node %v", value)
	kind, ok := node[0].(string)
	require.Truef(t, ok, "malformed node kind %v", node[0])
	if kind == "unit" {
		return []byte{0x01}
	}
	require.GreaterOrEqualf(t, len(node), 2, "%s node has no payload", kind)
	switch kind {
	case "bool":
		if node[1] == true {
			return []byte{0x03}
		}
		return []byte{0x02}
	case "int":
		text := fmt.Sprint(node[1])
		if magnitude, negative := strings.CutPrefix(text, "-"); negative {
			value, err := strconv.ParseUint(magnitude, 10, 64)
			require.NoError(t, err)
			return binary.AppendUvarint([]byte{0x05}, value-1)
		}
		value, err := strconv.ParseUint(text, 10, 64)
		require.NoError(t, err)
		return binary.AppendUvarint([]byte{0x04}, value)
	case "float":
		return binary.BigEndian.AppendUint64([]byte{0x06}, referenceFloatBits(t, fmt.Sprint(node[1])))
	case "raw32":
		value, err := strconv.ParseUint(strings.TrimPrefix(fmt.Sprint(node[1]), "0x"), 16, 32)
		require.NoError(t, err)
		return binary.BigEndian.AppendUint32([]byte{0x07}, uint32(value))
	case "raw64":
		value, err := strconv.ParseUint(strings.TrimPrefix(fmt.Sprint(node[1]), "0x"), 16, 64)
		require.NoError(t, err)
		return binary.BigEndian.AppendUint64([]byte{0x08}, value)
	case "string":
		text := fmt.Sprint(node[1])
		return append(binary.AppendUvarint([]byte{0x09}, uint64(len(text))), text...)
	case "bytes":
		data, err := hex.DecodeString(fmt.Sprint(node[1]))
		require.NoError(t, err)
		return append(binary.AppendUvarint([]byte{0x0A}, uint64(len(data))), data...)
	case "list":
		items, ok := node[1].([]any)
		require.True(t, ok, "malformed list")
		encoded := binary.AppendUvarint([]byte{0x0B}, uint64(len(items)))
		for _, item := range items {
			encoded = append(encoded, referenceDigestNode(t, item)...)
		}
		return encoded
	case "map", "record":
		return referenceDigestEntries(t, kind, node[1])
	case "tagged":
		require.Len(t, node, 3, "malformed tagged node")
		tag, err := strconv.ParseUint(fmt.Sprint(node[1]), 10, 64)
		require.NoError(t, err)
		return append(binary.AppendUvarint([]byte{0x10}, tag), referenceDigestNode(t, node[2])...)
	case "link":
		sum := sha256.Sum256(append([]byte("PWKD\x01L"), referenceDigestNode(t, node[1])...))
		return append([]byte{0x0E}, sum[:]...)
	}
	require.Failf(t, "unknown node kind", "%q", kind)
	return nil
}

func referenceDigestEntries(t *testing.T, kind string, payload any) []byte {
	t.Helper()
	pairs, ok := payload.([]any)
	require.Truef(t, ok, "malformed %s", kind)
	type entry struct {
		value      any
		key        []byte
		identifier uint64
	}
	entries := make([]entry, 0, len(pairs))
	for _, pair := range pairs {
		fields, ok := pair.([]any)
		require.Truef(t, ok && len(fields) == 2, "malformed %s entry %v", kind, pair)
		if kind == "map" {
			entries = append(entries, entry{value: fields[1], key: []byte(fmt.Sprint(fields[0])), identifier: 0})
			continue
		}
		identifier, err := strconv.ParseUint(fmt.Sprint(fields[0]), 10, 64)
		require.NoError(t, err)
		entries = append(entries, entry{value: fields[1], key: nil, identifier: identifier})
	}
	slices.SortFunc(entries, func(a, b entry) int {
		return cmp.Or(bytes.Compare(a.key, b.key), cmp.Compare(a.identifier, b.identifier))
	})
	encoded := []byte{0x0C}
	if kind == "record" {
		encoded[0] = 0x0F
	}
	encoded = binary.AppendUvarint(encoded, uint64(len(entries)))
	for index, current := range entries {
		if index > 0 {
			previous := entries[index-1]
			require.Falsef(t, bytes.Equal(previous.key, current.key) && previous.identifier == current.identifier,
				"duplicate %s key", kind)
		}
		if kind == "map" {
			encoded = append(binary.AppendUvarint(encoded, uint64(len(current.key))), current.key...)
		} else {
			encoded = binary.AppendUvarint(encoded, current.identifier)
		}
		encoded = append(encoded, referenceDigestNode(t, current.value)...)
	}
	return encoded
}

func referenceFloatBits(t *testing.T, text string) uint64 {
	t.Helper()
	const canonicalNaN = 0x7FF8000000000000
	var number float64
	switch text {
	case "nan":
		return canonicalNaN
	case "inf":
		number = math.Inf(1)
	case "-inf":
		number = math.Inf(-1)
	case "-0":
		return 0
	default:
		var err error
		number, err = strconv.ParseFloat(text, 64)
		require.NoError(t, err)
	}
	if math.IsNaN(number) {
		return canonicalNaN
	}
	if number == 0 {
		return 0
	}
	return math.Float64bits(number)
}

func TestDigestEdgeShapes(t *testing.T) {
	t.Parallel()
	var wide strings.Builder
	wide.WriteString("package wide\n\nschema wide\n\ntype Level enum uint32 {\n\tLow = 0\n\tHigh = 1\n}\n\n")
	wide.WriteString("type Inner struct {\n\tA uint32\n}\n\ntype Big struct {\n")
	kinds := [...]string{"uint32", "float32", "Level", "Inner", "[4]uint8"}
	for index := range 70 {
		fmt.Fprintf(&wide, "\tF%d %s\n", index, kinds[index%len(kinds)])
	}
	wide.WriteString("}\n")
	for _, count := range []int{9, 17, 40} {
		fmt.Fprintf(&wide, "\ntype Optional%d record {\n", count)
		for index := range count {
			fmt.Fprintf(&wide, "\tO%d ?uint8\n", index)
		}
		wide.WriteString("}\n")
	}
	wide.WriteString("\n@root\ntype R record {\n\tB Big\n\tBs []Big\n\tO9 Optional9\n\tO17 Optional17\n\tO40 Optional40\n}\n")
	sources := map[string]string{
		"fixedroot": `
package fixedroot

schema fixedroot

type Colour enum uint8 {
	Red = 1
	Green = 2
}

type P struct {
	Y float64
	X int32
	C Colour
}

@root
type R record {
	A uint32
	B float32
	C Colour
	D P
	E [3]uint16
	F bool = true
	G int64 = -5
}
`,
		"wide":      wide.String(),
		"lowerroot": adversarialNameSchemas["lowerroot"],
	}
	moduleDirectory := createTempConsumerModule(t)
	for _, name := range slices.Sorted(maps.Keys(sources)) {
		definition := parseAndVetInline(t, sources[name])
		require.Empty(t, compatibility.VetDigest(definition), name)
		files, err := generate(definition, Options{EmitTests: true, EmitDigest: true})
		require.NoError(t, err, name)
		writeGeneratedPackage(t, moduleDirectory, name, files)
	}
	output := runGoCommand(t, moduleDirectory, "test", "-count=1", "-v", "-run", "Digest", "./...")
	require.Contains(t, output, "--- PASS: TestRecordDigestZeroAlloc")
	require.Contains(t, output, "--- PASS: TestRDigestZeroAlloc")
}

func TestDigestOptionErrors(t *testing.T) {
	t.Parallel()
	collision := parseAndVetInline(t, `
package collide_pwk

schema collide

@root
type Root record {
	Digest string
}
`)
	_, err := generate(collision, Options{EmitDigest: true})
	require.ErrorIs(t, err, ErrIncompatibleOptions)
	_, err = generate(collision, Options{})
	require.NoError(t, err)

	plain := parseAndVetInline(t, `
package plain_pwk

schema plain

@root
type Root record {
	Name string
}
`)
	_, err = generate(plain, Options{EmitDigest: true, OmitAccessors: AccessorBytes})
	require.ErrorIs(t, err, ErrIncompatibleOptions)
	files, err := generate(plain, Options{EmitDigest: true, OmitViews: true})
	require.NoError(t, err)
	require.Len(t, files, 2)
	require.NotContains(t, string(files[1].Content), "DigestRootFrame")
}

func TestFieldDigestIDsFollowEpochOrder(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, `
package ids_pwk

schema ids

@root
type Root record {
	A string
	New string @since(1)
	B uint32
	Old uint8 @deprecated
	Pinned uint64 @since(1) @field_id(40)
}
`)
	root, ok := definition.RootRecord()
	require.True(t, ok)
	require.Equal(t, []uint64{0, 3, 1, 2, 40}, schema.FieldDigestIDs(root))
	fields := liveDigestFields(root)
	var names []string
	for _, field := range fields {
		names = append(names, field.field.Name)
	}
	require.Equal(t, []string{"A", "B", "New", "Pinned"}, names)
}

const (
	sortedPostingDigestTest = `package posting_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle/wire/digest"
)

func TestSortedStructDigests(t *testing.T) {
	input := samplePostingIndex()
	frame, err := EncodeIndex(nil, &input)
	if err != nil {
		t.Fatalf("EncodeIndex: %v", err)
	}
	view, err := OpenIndex(frame, nil)
	if err != nil {
		t.Fatalf("OpenIndex: %v", err)
	}
	valueDigest, err := input.Digest()
	if err != nil {
		t.Fatalf("value Digest: %v", err)
	}
	digester := digest.AcquireDigester()
	view.DigestTo(digester)
	viewDigest, err := digester.Sum()
	digest.ReleaseDigester(digester)
	if err != nil {
		t.Fatalf("view Digest: %v", err)
	}
	frameDigest, err := DigestIndexFrame(frame, nil, nil)
	if err != nil {
		t.Fatalf("frame Digest: %v", err)
	}
	if valueDigest != viewDigest || valueDigest != frameDigest {
		t.Fatalf("digest mismatch: value=%x view=%x frame=%x", valueDigest, viewDigest, frameDigest)
	}
	duplicate := Index{Term: "duplicate", Postings: []Posting{{DocID: 5}, {DocID: 5, Freq: 2}}}
	if _, err := duplicate.Digest(); !errors.Is(err, digest.ErrDuplicateKey) {
		t.Fatalf("duplicate key digest = %v, want ErrDuplicateKey", err)
	}
}
`
	dynamicValueDigestTest = `package dynval_pwk

import (
	"testing"

	"piko.sh/periwinkle/wire/digest"
)

func TestDynamicValueDigests(t *testing.T) {
	input := sampleEnvelope()
	frame, err := EncodeEnvelope(nil, &input)
	if err != nil {
		t.Fatalf("EncodeEnvelope: %v", err)
	}
	view, err := OpenEnvelope(frame, nil)
	if err != nil {
		t.Fatalf("OpenEnvelope: %v", err)
	}
	valueDigest, err := input.Digest()
	if err != nil {
		t.Fatalf("value Digest: %v", err)
	}
	digester := digest.AcquireDigester()
	view.DigestTo(digester)
	viewDigest, err := digester.Sum()
	digest.ReleaseDigester(digester)
	if err != nil {
		t.Fatalf("view Digest: %v", err)
	}
	frameDigest, err := DigestEnvelopeFrame(frame, nil, nil)
	if err != nil {
		t.Fatalf("frame Digest: %v", err)
	}
	if valueDigest != viewDigest || valueDigest != frameDigest {
		t.Fatalf("digest mismatch: value=%x view=%x frame=%x", valueDigest, viewDigest, frameDigest)
	}
}
`
)

func TestGeneratedDigestsOfSortedStructsAndDynamicValues(t *testing.T) {
	t.Parallel()
	directory := writeDynamicValuePackage(t, Options{EmitDigest: true}, "digest_runtime_test.go", dynamicValueDigestTest)

	postingFiles, err := generate(parseAndVetInline(t, sortedPostingSchema), Options{EmitDigest: true})
	require.NoError(t, err)
	postingDirectory := writeGeneratedPackage(t, directory, "posting", postingFiles)
	require.NoError(t, os.WriteFile(filepath.Join(postingDirectory, "posting_runtime_test.go"), []byte(sortedPostingRuntimeTest), 0o600))
	require.NoError(t, os.WriteFile(filepath.Join(postingDirectory, "digest_runtime_test.go"), []byte(sortedPostingDigestTest), 0o600))

	runGoTest(t, directory, "./...")
}
