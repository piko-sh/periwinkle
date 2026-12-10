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
	"encoding/json"
	"testing"

	"github.com/stretchr/testify/require"

	"rocqhopper.sh/rocqhopper/kit/instrument"

	"piko.sh/periwinkle/cmd/periwinkle-rh/periwinkleinstrument"
)

func TestBuildInventoryJSONAndText(t *testing.T) {
	t.Parallel()
	root := fixtureTree(t)

	report, err := periwinkleinstrument.BuildInventory(t.Context(), root, "")
	require.NoError(t, err)
	require.Equal(t, periwinkleinstrument.InventoryReportSchema, report.Schema)
	require.Equal(t, 1, report.TotalDirectives)
	require.Equal(t, 1, report.DirectivesByVerb["ensures"])
	require.Len(t, report.Instruments, 4)
	for index := range report.Instruments {
		require.Equal(t, string(instrument.StatusMeasured), report.Instruments[index].Status)
		require.Zero(t, report.Instruments[index].Findings)
	}

	var jsonBuffer bytes.Buffer
	require.NoError(t, report.WriteJSON(&jsonBuffer))
	var decoded periwinkleinstrument.InventoryReport
	require.NoError(t, json.Unmarshal(jsonBuffer.Bytes(), &decoded))
	require.Equal(t, report.TotalExported, decoded.TotalExported)

	var textBuffer bytes.Buffer
	require.NoError(t, report.WriteText(&textBuffer))
	require.Contains(t, textBuffer.String(), "Periwinkle mechanisation inventory")
	require.Contains(t, textBuffer.String(), "//rocq:ensures")
	require.Contains(t, textBuffer.String(), "periwinkle.wire-layout")
	require.Contains(t, textBuffer.String(), "periwinkle.schema-corpus")
	require.Contains(t, textBuffer.String(), "periwinkle.dependency-closure")
	require.Contains(t, textBuffer.String(), "periwinkle.lineage-oracle")
}
