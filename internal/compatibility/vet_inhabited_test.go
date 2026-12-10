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

package compatibility_test

import (
	"testing"

	"github.com/stretchr/testify/require"
	"piko.sh/periwinkle/internal/schema"
)

func TestVetRejectsRecordsWithNoFiniteValue(t *testing.T) {
	t.Parallel()
	const header = "package sample\n\nschema sample\n\n"
	for name, body := range map[string]string{
		"self":  "@dag\ntype Node record {\n\tNext Node\n}\n\n@root\ntype Root record {\n\tHead Node\n}\n",
		"pair":  "@tree\ntype A record {\n\tB B\n}\n\ntype B record {\n\tA A\n}\n\n@root\ntype Root record {\n\tHead ?A\n}\n",
		"union": "type Choice union {\n\tNode Node = 1\n}\n\n@tree\ntype Node record {\n\tNext Choice\n}\n\n@root\ntype Root record {\n\tHead ?Node\n}\n",
	} {
		diagnostics := vetSource(t, header+body)
		require.True(t, hasDiagnosticCode(diagnostics, schema.CodeUninhabitedRecord), "%s: %v", name, diagnostics)
	}
	for name, body := range map[string]string{
		"optional": "@dag\ntype Node record {\n\tNext ?Node\n}\n\n@root\ntype Root record {\n\tHead Node\n}\n",
		"slice":    "@tree\ntype Node record {\n\tChildren []Node\n}\n\n@root\ntype Root record {\n\tHead Node\n}\n",
		"union":    "type Choice union {\n\tNode Node = 1\n\tStop uint8 = 2\n}\n\n@tree\ntype Node record {\n\tNext Choice\n}\n\n@root\ntype Root record {\n\tHead Node\n}\n",
	} {
		require.Empty(t, vetSource(t, header+body), name)
	}
}
