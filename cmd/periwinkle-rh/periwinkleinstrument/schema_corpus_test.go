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
	"testing"

	"github.com/stretchr/testify/require"

	"rocqhopper.sh/rocqhopper/kit/fact"
	"rocqhopper.sh/rocqhopper/kit/instrument"
	"rocqhopper.sh/rocqhopper/kit/instrument/instrumenttest"

	"piko.sh/periwinkle/cmd/periwinkle-rh/periwinkleinstrument"
)

func TestSchemaCorpusConformance(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)
	baselines, err := periwinkleinstrument.RecordBaselines(t.Context(), root, "deadbeef", "test")
	require.NoError(t, err)
	factBytes, err := periwinkleinstrument.EncodeSchemaCorpusFact(baselines.SchemaCorpus)
	require.NoError(t, err)

	instrumenttest.Run(t, periwinkleinstrument.SchemaCorpus{}, instrumenttest.Fixture{
		Tree: instrument.Tree{Root: root},
		Facts: map[string][]byte{
			periwinkleinstrument.SchemaCorpusFactKey: factBytes,
		},
	})
}

func TestSchemaCorpusDetectsDriftAndErrors(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)

	baselines, err := periwinkleinstrument.RecordBaselines(t.Context(), root, "deadbeef", "test")
	require.NoError(t, err)
	baselineBytes, err := periwinkleinstrument.EncodeSchemaCorpusFact(baselines.SchemaCorpus)
	require.NoError(t, err)

	writeFixtureFile(t, root, "internal/parser/testdata/schemas/broken.pwk", "not valid pwk\n")
	writeFixtureFile(t, root, "internal/parser/testdata/schemas/no_root.pwk", `package no_root_pwk

schema no_root

type Orphan record {
	ID uint64
}
`)

	subject := periwinkleinstrument.SchemaCorpus{}
	result, err := subject.Run(t.Context(), &instrument.Inputs{
		Tree:  instrument.Tree{Root: root},
		Shape: "periwinkle-corpus",
		Facts: map[string]fact.Resolved{
			periwinkleinstrument.SchemaCorpusFactKey: {
				Key:    periwinkleinstrument.SchemaCorpusFactKey,
				Origin: fact.OriginFlag,
				Bytes:  baselineBytes,
			},
		},
	})
	require.NoError(t, err)
	require.Equal(t, instrument.StatusRefuted, result.Status)

	codes := make(map[string]int)
	for index := range result.Findings {
		codes[result.Findings[index].Code]++
	}
	require.Equal(t, 1, codes["schema-parse-failed"])
	require.Equal(t, 1, codes["vet-diagnostic"])
	require.Equal(t, 1, codes["codegen-failed"])

	var textOutput bytes.Buffer
	require.NoError(t, subject.RenderText(&textOutput, result, instrument.RenderOptions{Verbose: true}))
	require.Contains(t, textOutput.String(), "periwinkle.schema-corpus:")
}

func TestSchemaCorpusSupportsRejectsNonPeriwinkleTree(t *testing.T) {
	t.Parallel()
	support := (periwinkleinstrument.SchemaCorpus{}).Supports(t.Context(), instrument.Tree{Root: t.TempDir()})
	require.False(t, support.OK)
	require.NotEmpty(t, support.Reason)
}

func TestSchemaCorpusIncludesAdditionalFixtureDirectories(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)

	writeFixtureFile(t, root, "internal/codegen/testdata/multiroot/extra_multi.pwk", `package extra_multi_pwk

schema extra_multi

@root
type First record {
	ID uint64
}

@root
type Second record {
	Name string
}
`)
	writeFixtureFile(t, root, "internal/codegen/testdata/digest/extra_digest.pwk", `package extra_digest_pwk

schema extra_digest

@root
type Item record {
	ID uint64
}
`)
	writeFixtureFile(t, root, "internal/codegen/testdata/cyclicroot/extra_cyclic.pwk", `package extra_cyclic_pwk

schema extra_cyclic

@root
@tree
type Node record {
	ID       uint64
	Children []Node
}
`)

	result, err := (periwinkleinstrument.SchemaCorpus{}).Run(t.Context(), &instrument.Inputs{
		Tree:  instrument.Tree{Root: root},
		Shape: "periwinkle-corpus",
	})
	require.NoError(t, err)
	require.Equal(t, instrument.StatusMeasured, result.Status, "unexpected findings: %+v", result.Findings)
	payload, ok := result.Payload.(*periwinkleinstrument.PayloadSchemaCorpus)
	require.True(t, ok)
	require.Equal(t, 4, payload.FixtureCount)
	var labels []string
	for _, entry := range payload.Entries {
		labels = append(labels, entry.File)
	}
	require.Equal(t, []string{
		"cyclicroot/extra_cyclic.pwk",
		"digest/extra_digest.pwk",
		"multiroot/extra_multi.pwk",
		"sample.pwk",
	}, labels)
}
