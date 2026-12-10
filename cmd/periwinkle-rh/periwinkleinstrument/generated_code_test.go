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

package periwinkleinstrument_test

import (
	"bytes"
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"

	"rocqhopper.sh/rocqhopper/kit/fact"
	"rocqhopper.sh/rocqhopper/kit/instrument"
	"rocqhopper.sh/rocqhopper/kit/instrument/instrumenttest"

	"piko.sh/periwinkle/cmd/periwinkle-rh/periwinkleinstrument"
)

func TestStagedCorpusOwnership(t *testing.T) {
	t.Parallel()
	root, directory := fixtureTree(t), t.TempDir()
	writeFixtureFile(t, directory, "keep", "unchanged")
	first, err := periwinkleinstrument.StageGeneratedCorpus(t.Context(), root, directory, true)
	require.NoError(t, err)
	second, err := periwinkleinstrument.StageGeneratedCorpus(t.Context(), root, directory, false)
	require.NoError(t, err)
	require.NotEqual(t, first.Dir, second.Dir)
	require.FileExists(t, filepath.Join(first.Dir, "go.mod"))
	firstDirectory := first.Dir
	first.Dir = directory
	require.NoError(t, first.Close())
	require.NoError(t, first.Close())
	require.NoDirExists(t, firstDirectory)
	require.FileExists(t, filepath.Join(second.Dir, "go.mod"))
	require.NoError(t, second.Close())
	require.FileExists(t, filepath.Join(directory, "keep"))
}

func TestStagedCorpusRefusesReplacedDirectory(t *testing.T) {
	t.Parallel()
	parent := t.TempDir()
	stage, err := periwinkleinstrument.StageGeneratedCorpus(t.Context(), fixtureTree(t), parent, false)
	require.NoError(t, err)
	require.NoError(t, os.Rename(stage.Dir, filepath.Join(parent, "moved")))
	writeFixtureFile(t, stage.Dir, "keep", "unchanged")
	require.ErrorContains(t, stage.Close(), "replaced")
	require.FileExists(t, filepath.Join(stage.Dir, "keep"))
}

func TestStagedCorpusFailures(t *testing.T) {
	t.Parallel()
	root, parent := fixtureTree(t), t.TempDir()
	writeFixtureFile(t, root, "internal/parser/testdata/schemas/lineage_fixture.pwk", "invalid")
	_, err := periwinkleinstrument.StageGeneratedCorpus(t.Context(), root, parent, true)
	require.ErrorContains(t, err, "invalid staged package")
	entries, err := os.ReadDir(parent)
	require.NoError(t, err)
	require.Empty(t, entries)
	ctx, cancel := context.WithCancelCause(t.Context())
	reason := errors.New("stop now")
	cancel(reason)
	_, err = periwinkleinstrument.StageGeneratedCorpus(ctx, root, parent, false)
	require.ErrorIs(t, err, reason)
	for _, subject := range []instrument.Instrument{
		periwinkleinstrument.GeneratedCode{}, periwinkleinstrument.WireLayout{},
		periwinkleinstrument.LineageOracle{}, periwinkleinstrument.SchemaCorpus{}, periwinkleinstrument.DependencyClosure{},
	} {
		require.False(t, subject.Supports(ctx, instrument.Tree{Root: root}).OK)
		_, err = subject.Run(ctx, nil)
		require.ErrorIs(t, err, reason)
		_, err = subject.Run(t.Context(), nil)
		require.Error(t, err)
	}
}

func TestGeneratedCodeConformanceAndNegativeControls(t *testing.T) {
	t.Parallel()
	repositoryRoot, err := filepath.Abs(filepath.Join("..", "..", ".."))
	require.NoError(t, err)

	baselines, err := periwinkleinstrument.RecordBaselines(t.Context(), repositoryRoot, "deadbeef", "test")
	require.NoError(t, err)
	factBytes, err := periwinkleinstrument.EncodeGeneratedBudgetsFact(baselines.GeneratedBudgets)
	require.NoError(t, err)

	instrumenttest.Run(t, periwinkleinstrument.GeneratedCode{}, instrumenttest.Fixture{
		Tree: instrument.Tree{Root: repositoryRoot},
		Facts: map[string][]byte{
			periwinkleinstrument.GeneratedBudgetsFactKey: factBytes,
		},
	})

	baselines.GeneratedBudgets.Packages[0].GeneratedSHA256 = "stale"
	staleBytes, err := periwinkleinstrument.EncodeGeneratedBudgetsFact(baselines.GeneratedBudgets)
	require.NoError(t, err)
	subject := periwinkleinstrument.GeneratedCode{}
	result, err := subject.Run(t.Context(), &instrument.Inputs{
		Tree:    instrument.Tree{Root: repositoryRoot},
		Shape:   "periwinkle-generated",
		Command: exec.CommandContext,
		Facts: map[string]fact.Resolved{
			periwinkleinstrument.GeneratedBudgetsFactKey: {
				Key:    periwinkleinstrument.GeneratedBudgetsFactKey,
				Origin: fact.OriginFlag,
				Bytes:  staleBytes,
			},
		},
	})
	require.NoError(t, err)
	require.Equal(t, instrument.StatusRefuted, result.Status)
	codes := make(map[string]int)
	for index := range result.Findings {
		codes[result.Findings[index].Code]++
	}
	require.Equal(t, 1, codes["budget-drift"])

	var textOutput bytes.Buffer
	require.NoError(t, subject.RenderText(&textOutput, result, instrument.RenderOptions{Verbose: true}))
	require.Contains(t, textOutput.String(), "periwinkle.generated-code:")
}
