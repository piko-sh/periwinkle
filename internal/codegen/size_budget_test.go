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
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
	"go.yaml.in/yaml/v3"
)

const (
	sizeBudgetPath          = "testdata/size-budget.yaml"
	sizeBudgetStaleFraction = 0.05
)

var (
	updateSizeBudget = flag.Bool("update", false, "regenerate testdata/size-budget.yaml")
)

type generatedFileSize struct {
	Lines int `yaml:"lines"`
	Bytes int `yaml:"bytes"`
}

type sizeBudget struct {
	Fixtures map[string]map[string]generatedFileSize `yaml:"fixtures"`
	Note     string                                  `yaml:"note"`
}

func measureFixtureSizes(t *testing.T) sizeBudget {
	t.Helper()
	budget := sizeBudget{
		Note:     "Generated sizes with default options. go test ./internal/codegen -run TestGeneratedSizeBudget -update rewrites this file.",
		Fixtures: make(map[string]map[string]generatedFileSize),
	}
	for _, name := range schemaFixtureNames(t) {
		files, err := generate(loadAndVetFixture(t, name), Options{})
		require.NoError(t, err, "Generate failed for %s", name)
		sizes := make(map[string]generatedFileSize, len(files))
		for _, file := range files {
			sizes[file.Name] = generatedFileSize{Lines: bytes.Count(file.Content, []byte("\n")), Bytes: len(file.Content)}
		}
		budget.Fixtures[name] = sizes
	}
	return budget
}

func TestGeneratedSizeBudget(t *testing.T) {
	measured := measureFixtureSizes(t)
	if *updateSizeBudget {
		encoded, err := yaml.Marshal(measured)
		require.NoError(t, err)
		require.NoError(t, os.WriteFile(sizeBudgetPath, encoded, 0o600))
		return
	}

	encoded, err := os.ReadFile(filepath.Clean(sizeBudgetPath))
	require.NoError(t, err, "missing %s; run go test ./internal/codegen -run TestGeneratedSizeBudget -update", sizeBudgetPath)
	var committed sizeBudget
	require.NoError(t, yaml.Unmarshal(encoded, &committed))

	var failures []string
	for fixture, files := range measured.Fixtures {
		committedFiles, ok := committed.Fixtures[fixture]
		if !ok {
			failures = append(failures, fixture+": no budget recorded")
			continue
		}
		for name, size := range files {
			limit, found := committedFiles[name]
			if !found {
				failures = append(failures, fixture+"/"+name+": no budget recorded")
				continue
			}
			failures = append(failures, compareGeneratedSize(fixture+"/"+name, size, limit)...)
		}
	}
	for fixture := range committed.Fixtures {
		if _, ok := measured.Fixtures[fixture]; !ok {
			failures = append(failures, fixture+": budget recorded for a fixture that no longer exists")
		}
	}
	require.Empty(t, failures, "generated sizes differ from %s; if the change is intended, run go test ./internal/codegen -run TestGeneratedSizeBudget -update\n%s",
		sizeBudgetPath, strings.Join(failures, "\n"))
}

func compareGeneratedSize(name string, size, limit generatedFileSize) []string {
	var failures []string
	check := func(unit string, measured, budget int) {
		switch {
		case measured > budget:
			failures = append(failures, fmt.Sprintf("%s: %d %s exceeds the budget of %d", name, measured, unit, budget))
		case float64(measured) < float64(budget)*(1-sizeBudgetStaleFraction):
			failures = append(failures, fmt.Sprintf("%s: %d %s is more than 5%% below the budget of %d, so the budget is stale", name, measured, unit, budget))
		}
	}
	check("lines", size.Lines, limit.Lines)
	check("bytes", size.Bytes, limit.Bytes)
	return failures
}
