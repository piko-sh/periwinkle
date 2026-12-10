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

package schema

import (
	"testing"

	"github.com/stretchr/testify/require"
)

func TestGeneratedGoImportTableConsistency(t *testing.T) {
	t.Parallel()
	require.Equal(t, len(generatedGoImports), GeneratedGoImportCount)
	for expectedIndex, expected := range generatedGoImports {
		index, found := GeneratedGoImportIndex(expected.Name)
		require.True(t, found, expected.Name)
		require.Equal(t, expectedIndex, index, expected.Name)
		require.Equal(t, expected, GeneratedGoImportByIndex(index))
		got, ok := GeneratedGoImport(expected.Name)
		require.True(t, ok, expected.Name)
		require.Equal(t, expected, got)
	}
	index, found := GeneratedGoImportIndex("unknown")
	require.False(t, found)
	require.Equal(t, -1, index)
	_, ok := GeneratedGoImport("unknown")
	require.False(t, ok)
}
