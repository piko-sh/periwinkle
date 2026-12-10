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

package wire

import (
	"testing"

	"github.com/stretchr/testify/assert"
)

func TestVerifyPhaseString(t *testing.T) {
	t.Parallel()

	cases := []struct {
		want  string
		phase VerifyPhase
	}{
		{phase: PhaseHeader, want: "header"},
		{phase: PhaseChecksum, want: "checksum"},
		{phase: PhaseDirectory, want: "directory"},
		{phase: PhaseSlabs, want: "slabs"},
		{phase: PhaseRecords, want: "records"},
		{phase: PhaseOrphanStrings, want: "orphan_strings"},
		{phase: VerifyPhase(99), want: "unknown"},
	}
	for _, testCase := range cases {
		assert.Equal(t, testCase.want, testCase.phase.String())
	}

	diagnostic := VerifyDiagnostic{
		Message:     "bad offset",
		ByteOffset:  48,
		RecordIndex: 3,
		SectionID:   2,
		Phase:       PhaseDirectory,
	}
	assert.Equal(t, "bad offset", diagnostic.Message)
	assert.Equal(t, uint64(48), diagnostic.ByteOffset)
	assert.Equal(t, uint32(3), diagnostic.RecordIndex)
	assert.Equal(t, uint16(2), diagnostic.SectionID)
	assert.Equal(t, PhaseDirectory, diagnostic.Phase)
}
