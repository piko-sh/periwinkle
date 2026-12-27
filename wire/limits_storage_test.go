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
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"testing"
)

func TestLimitsStorage(t *testing.T) {
	normal := DefaultVerifyLimits()
	raw := VerifyLimits{MaxDepth: 7}
	var storage VerifyLimits
	var observed *VerifyLimits
	for _, tc := range []struct {
		name        string
		limits      *VerifyLimits
		dst         *VerifyLimits
		allocations float64
	}{
		{"default fresh", nil, nil, 1},
		{"default supplied", nil, &storage, 0},
		{"normal fresh", &normal, nil, 0},
		{"normal supplied", &normal, &storage, 0},
		{"raw fresh", &raw, nil, 1},
		{"raw supplied", &raw, &storage, 0},
	} {
		allocations := testing.AllocsPerRun(256, func() { observed = ResolveVerifyLimits(tc.limits, tc.dst) })
		t.Logf("%s %.0f", tc.name, allocations)
		require.NotNil(t, observed)
		require.NotSame(t, &standardVerifyLimits, observed)
		if tc.limits == &normal {
			require.Same(t, &normal, observed)
		} else if tc.dst != nil {
			require.Same(t, tc.dst, observed)
		}
		if tc.limits == &raw {
			require.Equal(t, uint32(7), observed.MaxDepth)
			require.Zero(t, raw.MaxBytes)
		} else {
			require.Equal(t, normal, *observed)
		}
		assert.Equal(t, tc.allocations, allocations, "wrong allocation count for %s", tc.name)
	}
}
