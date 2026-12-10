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

//go:build unix

package periwinkleinstrument_test

import (
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/cmd/periwinkle-rh/periwinkleinstrument"
)

func TestStableStageAllowsOneRunAtATime(t *testing.T) {
	t.Parallel()
	root, directory := fixtureTree(t), t.TempDir()
	first, err := periwinkleinstrument.StageGeneratedCorpusStable(t.Context(), root, directory, false)
	require.NoError(t, err)
	_, err = periwinkleinstrument.StageGeneratedCorpusStable(t.Context(), root, directory, false)
	require.ErrorIs(t, err, periwinkleinstrument.ErrStageBusy)
	require.FileExists(t, filepath.Join(first.Dir, "go.mod"), "a refused run leaves the stage alone")
	require.NoError(t, first.Close())
	require.NoError(t, first.Close())
	require.FileExists(t, filepath.Join(first.Dir, "go.mod"), "Close keeps a stable stage")

	second, err := periwinkleinstrument.StageGeneratedCorpusStable(t.Context(), root, directory, false)
	require.NoError(t, err)
	require.Equal(t, first.Dir, second.Dir)
	require.NoError(t, second.Close())
}
