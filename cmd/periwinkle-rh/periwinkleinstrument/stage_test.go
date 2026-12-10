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

package periwinkleinstrument

import (
	"testing"

	"github.com/stretchr/testify/require"
	"piko.sh/safedisk"

	"piko.sh/periwinkle"
)

func TestStagingLimitsBeforePublication(t *testing.T) {
	t.Parallel()
	const source = "package sample\nschema sample\n@root\ntype Item record {\nID uint64\n}\n"
	directory := t.TempDir()
	root, err := OpenDirectory(directory, safedisk.ModeReadWrite)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })
	require.NoError(t, root.WriteFile("sample.pwk", []byte(source), 0o600))
	writer := &stageWriter{root: root, sourceLeft: maxTotalBytes, outputLeft: 1, filesLeft: maxSourceFiles}
	_, err = stageSingleCorpusFixture(t.Context(), root, writer, "sample.pwk", true)
	require.ErrorIs(t, err, periwinkle.ErrGeneratedOutputLimit)
	_, err = stageLineageFixture(t.Context(), writer, true)
	require.ErrorIs(t, err, periwinkle.ErrGeneratedOutputLimit)
	writer.outputLeft = 0
	_, err = stageSingleCorpusFixture(t.Context(), root, writer, "sample.pwk", false)
	require.ErrorIs(t, err, errBudget)
	_, err = stageLineageFixture(t.Context(), writer, false)
	require.ErrorIs(t, err, errBudget)
	entries, err := root.ReadDir(".")
	require.NoError(t, err)
	require.Len(t, entries, 1)
	require.Equal(t, "sample.pwk", entries[0].Name())
}
