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

func TestLineageOracleConformance(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)
	baselines, err := periwinkleinstrument.RecordBaselines(t.Context(), root, "deadbeef", "test")
	require.NoError(t, err)
	factBytes, err := periwinkleinstrument.EncodeLineageCorpusFact(baselines.LineageCorpus)
	require.NoError(t, err)

	instrumenttest.Run(t, periwinkleinstrument.LineageOracle{}, instrumenttest.Fixture{
		Tree: instrument.Tree{Root: root},
		Facts: map[string][]byte{
			periwinkleinstrument.LineageCorpusFactKey: factBytes,
		},
	})
}

func TestLineageOracleDetectsFactDrift(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)
	baselines, err := periwinkleinstrument.RecordBaselines(t.Context(), root, "deadbeef", "test")
	require.NoError(t, err)
	baselines.LineageCorpus.GeneratedSHA256 = "0000000000000000000000000000000000000000000000000000000000000000"
	factBytes, err := periwinkleinstrument.EncodeLineageCorpusFact(baselines.LineageCorpus)
	require.NoError(t, err)

	subject := periwinkleinstrument.LineageOracle{}
	result, err := subject.Run(t.Context(), &instrument.Inputs{
		Tree:  instrument.Tree{Root: root},
		Shape: "periwinkle-lineage",
		Facts: map[string]fact.Resolved{
			periwinkleinstrument.LineageCorpusFactKey: {
				Key:    periwinkleinstrument.LineageCorpusFactKey,
				Origin: fact.OriginFlag,
				Bytes:  factBytes,
			},
		},
	})
	require.NoError(t, err)
	require.Equal(t, instrument.StatusRefuted, result.Status)
	require.NotEmpty(t, result.Findings)
	require.Equal(t, "lineage-fact-drift", result.Findings[0].Code)

	var textOutput bytes.Buffer
	require.NoError(t, subject.RenderText(&textOutput, result, instrument.RenderOptions{Verbose: true}))
	require.Contains(t, textOutput.String(), "periwinkle.lineage-oracle:")
}

func TestLineageOracleDiscoversRepositoryLineageFixtures(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)
	writeFixtureFile(t, root, "internal/codegen/testdata/lineages/sample/v1_init.pwk", `package sample_pwk

schema sample

@root
type Sample record {
	ID uint64
}
`)
	writeFixtureFile(t, root, "internal/codegen/testdata/lineages/sample/v2_retype.pwk", `package sample_pwk

schema sample

@root
type Sample record {
	ID int64
}
`)
	writeFixtureFile(t, root, "internal/codegen/testdata/digest/lineage/v1.pwk", `package ledger_pwk

schema ledger

@root
type Entry record {
	ID   string
	Memo string
}
`)
	writeFixtureFile(t, root, "internal/codegen/testdata/digest/lineage/v2.pwk", `package ledger_pwk

schema ledger

@root
type Entry record {
	ID   string
	Note string @field_id(1) @renamed_from(Memo)
}
`)

	result, err := (periwinkleinstrument.LineageOracle{}).Run(t.Context(), &instrument.Inputs{
		Tree:  instrument.Tree{Root: root},
		Shape: "periwinkle-lineage",
	})
	require.NoError(t, err)
	require.Equal(t, instrument.StatusMeasured, result.Status, "unexpected findings: %+v", result.Findings)
	payload, ok := result.Payload.(*periwinkleinstrument.PayloadLineageOracle)
	require.True(t, ok)
	require.Equal(t, 2, payload.FixtureLineages)
}
