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

package archtest_test

import (
	"bytes"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"go.yaml.in/yaml/v3"
)

const (
	repositoryRoot   = "../.."
	catalogueFile    = "hack/rocqhopper/claims.yaml"
	catalogueSchema  = "rh.catalogue/1"
	instrumentConfig = "rocqhopper.instruments.yaml"
	checkerRules     = "rocq/rules/*.v"
	rootPlaceholder  = "<Root>"
)

var (
	errMalformedCatalogue = errors.New("malformed claim catalogue")
	errMissingEvidence    = errors.New("cited evidence does not exist")
	sectionPattern        = regexp.MustCompile(`^P-[A-Z0-9]+$`)
	claimPattern          = regexp.MustCompile(`^P-[A-Z0-9]+(-[A-Z0-9]+)+$`)
	gradePattern          = regexp.MustCompile(`^[A-Z]$`)
	definitionPattern     = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9._-]*$`)
	testNamePattern       = regexp.MustCompile(`^(Test|Fuzz|Benchmark|Example)[A-Za-z0-9_]*$`)
	benchmarkPattern      = regexp.MustCompile(`^([A-Z][A-Za-z0-9]*)/([A-Za-z0-9_]+)$`)
	declarationPattern    = regexp.MustCompile(`(?m)((?:^//.*\n)*)^(?:func(?:[ \t]+\((?:[A-Za-z_][A-Za-z0-9_]*[ \t]+)?\*?([A-Za-z_][A-Za-z0-9_]*)\))?|type)[ \t]+([A-Za-z_][A-Za-z0-9_]*)`)
	directivePattern      = regexp.MustCompile(`//rocq:([^\n]*)`)
	checkerPattern        = regexp.MustCompile(`"(periwinkle/[a-z-]+)"`)
	makeTargetPattern     = regexp.MustCompile(`(?m)^([A-Za-z0-9_-]+):`)
)

type catalogue struct {
	Schema    string     `yaml:"schema"`
	Grades    []grade    `yaml:"grades"`
	Relations []relation `yaml:"relations"`
	Premises  []premise  `yaml:"premises"`
	Sections  []section  `yaml:"sections"`
}

type grade struct {
	ID      string `yaml:"id"`
	Meaning string `yaml:"meaning"`
}

type relation struct {
	ID         string `yaml:"id"`
	Definition string `yaml:"definition"`
}

type premise struct {
	ID    string `yaml:"id"`
	Scope string `yaml:"scope"`
	Owner string `yaml:"owner"`
}

type section struct {
	ID     string  `yaml:"id"`
	Title  string  `yaml:"title"`
	Claims []claim `yaml:"claims"`
}

type claim struct {
	ID        string   `yaml:"id"`
	Contract  string   `yaml:"contract"`
	Sources   []source `yaml:"sources"`
	Relations []string `yaml:"relations"`
	Premises  []string `yaml:"premises"`
	Grades    []string `yaml:"grades"`
	Evidence  evidence `yaml:"evidence"`
}

type source struct {
	File    string   `yaml:"file"`
	Text    string   `yaml:"text"`
	Symbols []string `yaml:"symbols"`
}

type evidence struct {
	Proofs         []string `yaml:"proofs"`
	Files          []string `yaml:"files"`
	Tests          []string `yaml:"tests"`
	GeneratedTests []string `yaml:"generated_tests"`
	Probes         []string `yaml:"probes"`
	Contracts      []string `yaml:"contracts"`
	Checks         []string `yaml:"checks"`
	Directives     []string `yaml:"directives"`
	Checkers       []string `yaml:"checkers"`
	Benchmarks     []string `yaml:"benchmarks"`
	Commands       []string `yaml:"commands"`
	Notes          []string `yaml:"notes"`
}

type repositoryIndex struct {
	tests        map[string]struct{}
	declarations map[string][]string
	contracts    map[string]struct{}
	templates    map[string]struct{}
	directives   []string
	instruments  map[string]struct{}
	checkers     map[string]struct{}
	makefile     string
	emitted      string
	root         string
	files        []string
}

func TestClaimsCiteExistingEvidence(t *testing.T) {
	t.Parallel()
	content, err := os.ReadFile(filepath.Join(repositoryRoot, filepath.FromSlash(catalogueFile)))
	require.NoError(t, err)
	parsed, err := decodeCatalogue(content)
	require.NoError(t, err)
	index := indexRepository(t, repositoryRoot, repositoryFiles(t, repositoryRoot))
	for _, family := range parsed.Sections {
		for _, entry := range family.Claims {
			assert.NoErrorf(t, index.check(&entry), "%s", entry.ID)
		}
	}
}

func TestDecodeCatalogueRejectsMalformedInput(t *testing.T) {
	t.Parallel()
	const valid = `schema: rh.catalogue/1
grades: [{id: T, meaning: Test.}]
relations: [{id: Eq, definition: Equal.}]
premises: [{id: E-GOTC, scope: Go compiler, owner: Go project}]
sections:
  - id: P-WIRE
    title: Wire framing
    claims:
      - id: P-WIRE-ALIGN
        sources: [{file: wire/header.go, symbols: [Align8]}]
        contract: Align8 rounds up.
        relations: [Eq]
        premises: [E-GOTC]
        grades: [T]
        evidence: {tests: [TestAlign8]}
`
	_, err := decodeCatalogue([]byte(valid))
	require.NoError(t, err)
	testCases := []struct {
		name string
		old  string
		new  string
	}{
		{name: "wrong schema", old: "rh.catalogue/1", new: "rh.catalogue/2"},
		{name: "unknown key", old: "        contract:", new: "        summary: x\n        contract:"},
		{name: "unknown evidence key", old: "{tests:", new: "{unit_tests:"},
		{name: "second document", old: "", new: "---\nschema: rh.catalogue/1\n"},
		{name: "lowercase grade", old: "{id: T,", new: "{id: t,"},
		{name: "duplicate grade", old: "{id: T, meaning: Test.}]", new: "{id: T, meaning: Test.}, {id: T, meaning: Again.}]"},
		{name: "premise without an owner", old: ", owner: Go project", new: ""},
		{name: "numbered section title", old: "title: Wire framing", new: "title: 1. Wire framing"},
		{name: "section without claims", old: "sections:\n", new: "sections:\n  - {id: P-SLAB, title: Slabs, claims: []}\n"},
		{name: "claim outside its section prefix", old: "id: P-WIRE-ALIGN", new: "id: P-SLAB-ALIGN"},
		{name: "claim identifier without the prefix", old: "id: P-WIRE-ALIGN", new: "id: WIRE-ALIGN"},
		{name: "duplicate claim", old: "        evidence: {tests: [TestAlign8]}\n", new: "        evidence: {tests: [TestAlign8]}\n" +
			"      - {id: P-WIRE-ALIGN, sources: [{text: x}], contract: x, relations: [Eq], premises: [E-GOTC], grades: [T], evidence: {notes: [x]}}\n"},
		{name: "no sources", old: "sources: [{file: wire/header.go, symbols: [Align8]}]", new: "sources: []"},
		{name: "source with file and text", old: "{file: wire/header.go,", new: "{file: wire/header.go, text: Header,"},
		{name: "source without file or text", old: "{file: wire/header.go, symbols: [Align8]}", new: "{symbols: [Align8]}"},
		{name: "symbols on a text source", old: "{file: wire/header.go,", new: "{text: Header,"},
		{name: "empty contract", old: "contract: Align8 rounds up.", new: "contract: \"  \""},
		{name: "undefined relation", old: "relations: [Eq]\n        premises", new: "relations: [Equal]\n        premises"},
		{name: "undefined premise", old: "premises: [E-GOTC]\n        grades", new: "premises: [E-ROCQ]\n        grades"},
		{name: "undefined grade", old: "grades: [T]", new: "grades: [K]"},
		{name: "no grades", old: "grades: [T]", new: "grades: []"},
		{name: "repeated grade", old: "grades: [T]", new: "grades: [T, T]"},
		{name: "no evidence", old: "{tests: [TestAlign8]}", new: "{}"},
		{name: "empty evidence item", old: "[TestAlign8]", new: "[\"\"]"},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			document := valid + testCase.new
			if testCase.old != "" {
				require.Contains(t, valid, testCase.old)
				document = strings.Replace(valid, testCase.old, testCase.new, 1)
			}
			_, err := decodeCatalogue([]byte(document))
			assert.ErrorIs(t, err, errMalformedCatalogue)
		})
	}
}

func TestClaimEvidenceResolution(t *testing.T) {
	t.Parallel()
	root := t.TempDir()
	files := map[string]string{
		"Makefile":                  "test-386:\n\t$(GO) test\nrh:\n\t$(PERIWINKLE_RH) check-generated\n",
		instrumentConfig:            "instruments:\n  periwinkle.wire-layout: {}\n",
		"rocq/rules/periwinkle.v":   `Definition rule := "periwinkle/generated-view-safety".`,
		"rocq/proofs/wire/Align8.v": "Theorem align8 : True.",
		"internal/codegen/emit.go":  "package codegen\n\nconst prefix, suffix = \"Fuzz\", \"CanonicalEncode\"\n",
		"internal/codegen/bench.go.txt": "package bench\n\nfunc BenchmarkEncode(b *testing.B) { b.Run(\"Warm\", nil) }\n" +
			"func TestCrossRootRejection(t *testing.T) {}\n",
		"wire/header.go": "package wire\n\nconst MaxWireBytesV1 = 8\n\ntype VerifyLimits struct{ Scratch []byte }\n\n" +
			"//rocq:allocates 0 claim=P-WIRE-ALIGN\nfunc Align8(size uint64) uint64 { return size }\n\n" +
			"func (l *VerifyLimits) Reset() {}\n",
		"wire/header_test.go": "package wire\n\nfunc TestAlign8(t *testing.T) {}\n\n//rocq:ensures result claim=P-WIRE-ALIGN\nfunc probeAlign8() bool { return true }\n\nfunc plainHelper() {}\n",
	}
	names := make([]string, 0, len(files))
	for name, content := range files {
		names = append(names, name)
		filename := filepath.Join(root, filepath.FromSlash(name))
		require.NoError(t, os.MkdirAll(filepath.Dir(filename), 0o700))
		require.NoError(t, os.WriteFile(filename, []byte(content), 0o600))
	}
	index := indexRepository(t, root, names)
	valid := claim{
		ID:        "P-WIRE-ALIGN",
		Contract:  "Holds.",
		Sources:   []source{{File: "wire/*.go", Text: "", Symbols: []string{"Align8", "MaxWireBytesV1", "VerifyLimits.Scratch", "VerifyLimits.Reset", "(*VerifyLimits).Reset", "Reset"}}},
		Relations: nil,
		Premises:  nil,
		Grades:    nil,
		Evidence: evidence{
			Proofs:         []string{"rocq/proofs/wire/*.v"},
			Files:          []string{"wire/header_test.go"},
			Tests:          []string{"TestAlign8"},
			GeneratedTests: []string{"Fuzz<Root>CanonicalEncode", "TestCrossRootRejection"},
			Probes:         []string{"probeAlign8"},
			Contracts:      []string{"Align8"},
			Checks:         []string{"periwinkle.wire-layout"},
			Directives:     []string{"allocates 0"},
			Checkers:       []string{"periwinkle/generated-view-safety"},
			Benchmarks:     []string{"Encode/Warm"},
			Commands:       []string{"make test-386", "periwinkle-rh check-generated"},
			Notes:          []string{"Anything."},
		},
	}
	require.NoError(t, index.check(&valid))

	testCases := []struct {
		mutate func(*claim)
		name   string
	}{
		{name: "missing source file", mutate: func(c *claim) { c.Sources[0].File = "wire/missing.go" }},
		{name: "escaping source path", mutate: func(c *claim) { c.Sources[0].File = "../wire/header.go" }},
		{name: "missing symbol", mutate: func(c *claim) { c.Sources[0].Symbols = []string{"Align16"} }},
		{name: "missing method", mutate: func(c *claim) { c.Sources[0].Symbols = []string{"VerifyLimits.Clear"} }},
		{name: "proof that is not a Rocq file", mutate: func(c *claim) { c.Evidence.Proofs = []string{"wire/header.go"} }},
		{name: "missing evidence file", mutate: func(c *claim) { c.Evidence.Files = []string{"wire/missing_test.go"} }},
		{name: "missing test", mutate: func(c *claim) { c.Evidence.Tests = []string{"TestMissing"} }},
		{name: "test name that is not a test", mutate: func(c *claim) { c.Evidence.Tests = []string{"probeAlign8"} }},
		{name: "generated test nothing emits", mutate: func(c *claim) { c.Evidence.GeneratedTests = []string{"Fuzz<Root>Missing"} }},
		{name: "missing probe", mutate: func(c *claim) { c.Evidence.Probes = []string{"rhProbeMissing"} }},
		{name: "probe without directives", mutate: func(c *claim) { c.Evidence.Probes = []string{"plainHelper"} }},
		{name: "unknown instrument", mutate: func(c *claim) { c.Evidence.Checks = []string{"periwinkle.missing"} }},
		{name: "contract without directives", mutate: func(c *claim) { c.Evidence.Contracts = []string{"plainHelper"} }},
		{name: "unused directive", mutate: func(c *claim) { c.Evidence.Directives = []string{"allocates 1"} }},
		{name: "directive as a check", mutate: func(c *claim) { c.Evidence.Checks = []string{"allocates 0"} }},
		{name: "directive written with its prefix", mutate: func(c *claim) { c.Evidence.Directives = []string{"rocq:allocates 0"} }},
		{name: "unknown checker", mutate: func(c *claim) { c.Evidence.Checkers = []string{"periwinkle/missing"} }},
		{name: "missing benchmark case", mutate: func(c *claim) { c.Evidence.Benchmarks = []string{"Encode/Cold"} }},
		{name: "missing make target", mutate: func(c *claim) { c.Evidence.Commands = []string{"make test-asm"} }},
		{name: "unknown command", mutate: func(c *claim) { c.Evidence.Commands = []string{"go test ./..."} }},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			entry := valid
			entry.Sources = slices.Clone(valid.Sources)
			testCase.mutate(&entry)
			assert.ErrorIs(t, index.check(&entry), errMissingEvidence)
		})
	}
}

func decodeCatalogue(content []byte) (*catalogue, error) {
	decoder := yaml.NewDecoder(bytes.NewReader(content))
	decoder.KnownFields(true)
	var parsed catalogue
	if err := decoder.Decode(&parsed); err != nil {
		return nil, fmt.Errorf("%w: %w", errMalformedCatalogue, err)
	}
	if err := decoder.Decode(new(catalogue)); !errors.Is(err, io.EOF) {
		return nil, fmt.Errorf("%w: more than one document", errMalformedCatalogue)
	}
	if parsed.Schema != catalogueSchema {
		return nil, fmt.Errorf("%w: schema %q, want %q", errMalformedCatalogue, parsed.Schema, catalogueSchema)
	}
	grades, relations, premises := make(map[string]struct{}), make(map[string]struct{}), make(map[string]struct{})
	for _, definition := range parsed.Grades {
		if err := define(grades, gradePattern, definition.ID, definition.Meaning); err != nil {
			return nil, err
		}
	}
	for _, definition := range parsed.Relations {
		if err := define(relations, definitionPattern, definition.ID, definition.Definition); err != nil {
			return nil, err
		}
	}
	for _, definition := range parsed.Premises {
		if err := define(premises, definitionPattern, definition.ID, definition.Scope, definition.Owner); err != nil {
			return nil, err
		}
	}
	sections, claims := make(map[string]struct{}), make(map[string]struct{})
	for _, family := range parsed.Sections {
		if err := define(sections, sectionPattern, family.ID, family.Title); err != nil {
			return nil, err
		}
		if title := family.Title; title[0] < 'A' || title[0] > 'Z' || len(family.Claims) == 0 {
			return nil, fmt.Errorf("%w: section %s needs an unnumbered title and claims", errMalformedCatalogue, family.ID)
		}
		for _, entry := range family.Claims {
			if !strings.HasPrefix(entry.ID, family.ID+"-") {
				return nil, fmt.Errorf("%w: claim %q is outside section %s", errMalformedCatalogue, entry.ID, family.ID)
			}
			if err := define(claims, claimPattern, entry.ID, entry.Contract); err != nil {
				return nil, err
			}
			if err := checkClaimShape(&entry, grades, relations, premises); err != nil {
				return nil, fmt.Errorf("%s: %w", entry.ID, err)
			}
		}
	}
	return &parsed, nil
}

func define(defined map[string]struct{}, pattern *regexp.Regexp, identifier string, texts ...string) error {
	if !pattern.MatchString(identifier) {
		return fmt.Errorf("%w: bad identifier %q", errMalformedCatalogue, identifier)
	}
	if _, duplicate := defined[identifier]; duplicate {
		return fmt.Errorf("%w: %s is defined twice", errMalformedCatalogue, identifier)
	}
	for _, text := range texts {
		if strings.TrimSpace(text) == "" {
			return fmt.Errorf("%w: %s has an empty field", errMalformedCatalogue, identifier)
		}
	}
	defined[identifier] = struct{}{}
	return nil
}

func checkClaimShape(entry *claim, grades, relations, premises map[string]struct{}) error {
	if len(entry.Sources) == 0 {
		return fmt.Errorf("%w: no sources", errMalformedCatalogue)
	}
	for _, cited := range entry.Sources {
		if (cited.File == "") == (cited.Text == "") || (cited.File == "" && len(cited.Symbols) > 0) {
			return fmt.Errorf("%w: a source needs exactly one of file or text, and symbols need a file", errMalformedCatalogue)
		}
	}
	for _, reference := range []struct {
		defined map[string]struct{}
		kind    string
		used    []string
	}{
		{defined: grades, kind: "grade", used: entry.Grades},
		{defined: relations, kind: "relation", used: entry.Relations},
		{defined: premises, kind: "premise", used: entry.Premises},
	} {
		if len(reference.used) == 0 {
			return fmt.Errorf("%w: no %s", errMalformedCatalogue, reference.kind)
		}
		seen := make(map[string]struct{}, len(reference.used))
		for _, name := range reference.used {
			if _, ok := reference.defined[name]; !ok {
				return fmt.Errorf("%w: undefined %s %q", errMalformedCatalogue, reference.kind, name)
			}
			if _, repeated := seen[name]; repeated {
				return fmt.Errorf("%w: repeated %s %q", errMalformedCatalogue, reference.kind, name)
			}
			seen[name] = struct{}{}
		}
	}
	items := entry.Evidence.all()
	if len(items) == 0 {
		return fmt.Errorf("%w: no evidence", errMalformedCatalogue)
	}
	if slices.ContainsFunc(items, func(item string) bool { return strings.TrimSpace(item) == "" }) {
		return fmt.Errorf("%w: empty evidence item", errMalformedCatalogue)
	}
	return nil
}

func (e *evidence) all() []string {
	return slices.Concat(e.Proofs, e.Files, e.Tests, e.GeneratedTests, e.Probes, e.Contracts, e.Checks, e.Directives, e.Checkers, e.Benchmarks,
		e.Commands, e.Notes)
}

func repositoryFiles(t *testing.T, root string) []string {
	t.Helper()
	command := exec.CommandContext(t.Context(), "git", "ls-files", "-z", "--cached", "--others", "--exclude-standard")
	command.Dir = root
	output, err := command.Output()
	require.NoError(t, err)
	var files []string
	for name := range strings.SplitSeq(strings.TrimSuffix(string(output), "\x00"), "\x00") {
		if _, err := os.Stat(filepath.Join(root, filepath.FromSlash(name))); err == nil {
			files = append(files, name)
		}
	}
	return files
}

func indexRepository(t *testing.T, root string, files []string) *repositoryIndex {
	t.Helper()
	index := &repositoryIndex{
		tests:        make(map[string]struct{}),
		declarations: make(map[string][]string),
		contracts:    make(map[string]struct{}),
		templates:    make(map[string]struct{}),
		directives:   nil,
		instruments:  make(map[string]struct{}),
		checkers:     make(map[string]struct{}),
		makefile:     "",
		emitted:      "",
		root:         root,
		files:        files,
	}
	var emitted strings.Builder
	for _, name := range files {
		isGo, isTemplate := strings.HasSuffix(name, ".go"), strings.HasSuffix(name, ".go.txt")
		isRule, _ := path.Match(checkerRules, name)
		if !isGo && !isTemplate && !isRule && !strings.HasSuffix(name, ".s") && name != "Makefile" && name != instrumentConfig {
			continue
		}
		content, err := os.ReadFile(filepath.Join(root, filepath.FromSlash(name)))
		require.NoError(t, err)
		switch {
		case name == "Makefile":
			index.makefile = string(content)
		case name == instrumentConfig:
			var config struct {
				Instruments map[string]any `yaml:"instruments"`
			}
			require.NoError(t, yaml.Unmarshal(content, &config))
			for instrument := range config.Instruments {
				index.instruments[instrument] = struct{}{}
			}
		case isRule:
			for _, match := range checkerPattern.FindAllSubmatch(content, -1) {
				index.checkers[string(match[1])] = struct{}{}
			}
		}
		for _, match := range directivePattern.FindAllSubmatch(content, -1) {
			index.directives = append(index.directives, string(match[1]))
		}
		for _, match := range declarationPattern.FindAllSubmatch(content, -1) {
			receiver := string(match[2])
			declared := string(match[3])
			index.declarations[declared] = append(index.declarations[declared], name)
			if isGo && bytes.Contains(match[1], []byte("//rocq:")) {
				index.contracts[declared] = struct{}{}
				if receiver != "" {
					index.contracts[receiver] = struct{}{}
					index.contracts[receiver+"."+declared] = struct{}{}
				}
			}
			switch {
			case isTemplate:
				index.templates[declared] = struct{}{}
			case isGo && strings.HasSuffix(name, "_test.go") && testNamePattern.MatchString(declared):
				index.tests[declared] = struct{}{}
			}
		}
		if isTemplate || (isGo && strings.HasPrefix(name, "internal/codegen/") && !strings.HasSuffix(name, "_test.go")) {
			emitted.Write(content)
		}
	}
	index.emitted = emitted.String()
	return index
}

func (r *repositoryIndex) check(entry *claim) error {
	for _, cited := range entry.Sources {
		if cited.File == "" {
			continue
		}
		matches, err := r.match(cited.File)
		if err != nil {
			return err
		}
		for _, symbol := range cited.Symbols {
			if err := r.resolveSymbol(symbol, matches); err != nil {
				return err
			}
		}
	}
	cited := &entry.Evidence
	for _, group := range []struct {
		resolve func(string) error
		items   []string
	}{
		{resolve: r.resolveProof, items: cited.Proofs},
		{resolve: func(name string) error { _, err := r.match(name); return err }, items: cited.Files},
		{resolve: known(r.tests, "test, fuzz, benchmark or example function"), items: cited.Tests},
		{resolve: r.resolveGeneratedTest, items: cited.GeneratedTests},
		{resolve: known(r.contracts, "probe with //rocq: directives"), items: cited.Probes},
		{resolve: known(r.contracts, "function or type with //rocq: directives"), items: cited.Contracts},
		{resolve: known(r.instruments, "RocqHopper instrument"), items: cited.Checks},
		{resolve: r.resolveDirective, items: cited.Directives},
		{resolve: known(r.checkers, "RocqHopper checker in "+checkerRules), items: cited.Checkers},
		{resolve: r.resolveBenchmark, items: cited.Benchmarks},
		{resolve: r.resolveCommand, items: cited.Commands},
	} {
		for _, item := range group.items {
			if err := group.resolve(item); err != nil {
				return err
			}
		}
	}
	return nil
}

func (r *repositoryIndex) match(pattern string) ([]string, error) {
	if path.IsAbs(pattern) || path.Clean(pattern) != pattern || strings.HasPrefix(pattern, "../") {
		return nil, fmt.Errorf("%w: %q is not a clean repository path", errMissingEvidence, pattern)
	}
	var matches []string
	for _, name := range r.files {
		matched, err := path.Match(pattern, name)
		if err != nil {
			return nil, fmt.Errorf("%w: bad pattern %q: %w", errMissingEvidence, pattern, err)
		}
		if matched {
			matches = append(matches, name)
		}
	}
	if len(matches) == 0 {
		return nil, fmt.Errorf("%w: no file matches %s", errMissingEvidence, pattern)
	}
	return matches, nil
}

func (r *repositoryIndex) resolveSymbol(symbol string, files []string) error {
	wanted := strings.NewReplacer("(*", "", ")", "").Replace(symbol)
	for _, name := range files {
		if !strings.HasSuffix(name, ".go") {
			continue
		}
		parsed, err := parser.ParseFile(token.NewFileSet(), filepath.Join(r.root, filepath.FromSlash(name)), nil, parser.SkipObjectResolution)
		if err != nil {
			return fmt.Errorf("%w: %s: %w", errMissingEvidence, name, err)
		}
		if slices.ContainsFunc(declaredNames(parsed), func(declared string) bool {
			return declared == wanted || (!strings.Contains(wanted, ".") && strings.HasSuffix(declared, "."+wanted))
		}) {
			return nil
		}
	}
	return fmt.Errorf("%w: %s is not declared in %v", errMissingEvidence, symbol, files)
}

func (r *repositoryIndex) resolveProof(pattern string) error {
	if !strings.HasSuffix(pattern, ".v") {
		return fmt.Errorf("%w: proof %s is not a Rocq file", errMissingEvidence, pattern)
	}
	_, err := r.match(pattern)
	return err
}

func (r *repositoryIndex) resolveGeneratedTest(name string) error {
	if _, ok := r.templates[name]; ok {
		return nil
	}
	if !strings.Contains(name, rootPlaceholder) {
		return fmt.Errorf("%w: no generator template declares %s", errMissingEvidence, name)
	}
	for _, placeholder := range []string{"{root}", "{test}"} {
		if strings.Contains(r.emitted, strings.ReplaceAll(name, rootPlaceholder, placeholder)) {
			return nil
		}
	}
	for fragment := range strings.SplitSeq(name, rootPlaceholder) {
		if fragment != "" && !strings.Contains(r.emitted, `"`+fragment) && !strings.Contains(r.emitted, fragment+`"`) {
			return fmt.Errorf("%w: no generator emits %s", errMissingEvidence, name)
		}
	}
	return nil
}

func (r *repositoryIndex) resolveDirective(text string) error {
	if slices.ContainsFunc(r.directives, func(directive string) bool {
		return directive == text || strings.HasPrefix(directive, text+" ") || (strings.HasSuffix(text, "=") && strings.HasPrefix(directive, text))
	}) {
		return nil
	}
	return fmt.Errorf("%w: no //rocq:%s directive", errMissingEvidence, text)
}

func (r *repositoryIndex) resolveBenchmark(name string) error {
	match := benchmarkPattern.FindStringSubmatch(name)
	if match == nil {
		return fmt.Errorf("%w: benchmark %q is not Name/case", errMissingEvidence, name)
	}
	for _, file := range r.declarations["Benchmark"+match[1]] {
		content, err := os.ReadFile(filepath.Join(r.root, filepath.FromSlash(file)))
		if err == nil && bytes.Contains(content, []byte(`"`+match[2]+`"`)) {
			return nil
		}
	}
	return fmt.Errorf("%w: no benchmark %s", errMissingEvidence, name)
}

func (r *repositoryIndex) resolveCommand(command string) error {
	if target, ok := strings.CutPrefix(command, "make "); ok {
		for _, match := range makeTargetPattern.FindAllStringSubmatch(r.makefile, -1) {
			if match[1] == target {
				return nil
			}
		}
	}
	if subcommand, ok := strings.CutPrefix(command, "periwinkle-rh "); ok && strings.Contains(r.makefile, "$(PERIWINKLE_RH) "+subcommand) {
		return nil
	}
	return fmt.Errorf("%w: the Makefile does not run %q", errMissingEvidence, command)
}

func known[V any](names map[string]V, what string) func(string) error {
	return func(name string) error {
		if _, ok := names[name]; !ok {
			return fmt.Errorf("%w: no %s %s", errMissingEvidence, what, name)
		}
		return nil
	}
}

func declaredNames(file *ast.File) []string {
	var names []string
	for _, declaration := range file.Decls {
		switch declaration := declaration.(type) {
		case *ast.FuncDecl:
			name := declaration.Name.Name
			if declaration.Recv != nil && len(declaration.Recv.List) == 1 {
				name = receiverName(declaration.Recv.List[0].Type) + "." + name
			}
			names = append(names, name)
		case *ast.GenDecl:
			for _, specification := range declaration.Specs {
				names = append(names, specificationNames(specification)...)
			}
		}
	}
	return names
}

func specificationNames(specification ast.Spec) []string {
	var names []string
	switch specification := specification.(type) {
	case *ast.TypeSpec:
		names = append(names, specification.Name.Name)
		if structure, ok := specification.Type.(*ast.StructType); ok {
			for _, field := range structure.Fields.List {
				for _, fieldName := range field.Names {
					names = append(names, specification.Name.Name+"."+fieldName.Name)
				}
			}
		}
	case *ast.ValueSpec:
		for _, name := range specification.Names {
			names = append(names, name.Name)
		}
	}
	return names
}

func receiverName(expression ast.Expr) string {
	switch expression := expression.(type) {
	case *ast.StarExpr:
		return receiverName(expression.X)
	case *ast.IndexExpr:
		return receiverName(expression.X)
	case *ast.IndexListExpr:
		return receiverName(expression.X)
	case *ast.Ident:
		return expression.Name
	}
	return ""
}
