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

package wire_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"piko.sh/periwinkle/wire"
)

func TestMatchLineageRevision(t *testing.T) {
	t.Parallel()

	fpLo := []uint64{0x3001, 0x2001, 0x1001}
	fpHi := []uint64{0x3002, 0x2002, 0x1002}
	compatIDs := []uint64{0x30, 0x20, 0x10}

	t.Run("empty_and_mismatched_lengths", func(t *testing.T) {
		t.Parallel()
		assert.Equal(t, -1, wire.MatchLineageRevision(true, false, 0x3001, 0x3002, 0x30, nil, nil, nil))
		assert.Equal(t, -1, wire.MatchLineageRevision(false, false, 0, 0, 0x30, nil, nil, nil))
		assert.Equal(t, -1, wire.MatchLineageRevision(true, false, 0x3001, 0x3002, 0x30, fpLo[:2], fpHi, compatIDs))
		assert.Equal(t, -1, wire.MatchLineageRevision(true, false, 0x3001, 0x3002, 0x30, fpLo, fpHi[:2], compatIDs))
		assert.Equal(t, -1, wire.MatchLineageRevision(true, false, 0x3001, 0x3002, 0x30, fpLo, fpHi, compatIDs[:2]))
	})

	t.Run("tier1_exact_match_newest_first", func(t *testing.T) {
		t.Parallel()
		assert.Equal(t, 0, wire.MatchLineageRevision(true, true, 0x3001, 0x3002, 0x30, fpLo, fpHi, compatIDs))
		assert.Equal(t, 1, wire.MatchLineageRevision(true, true, 0x2001, 0x2002, 0x20, fpLo, fpHi, compatIDs))
		assert.Equal(t, 2, wire.MatchLineageRevision(true, false, 0x1001, 0x1002, 0x10, fpLo, fpHi, compatIDs))
	})

	t.Run("tier1_anti_downgrade_lock", func(t *testing.T) {
		t.Parallel()
		assert.Equal(t, -1, wire.MatchLineageRevision(true, false, 0x3001, 0x3002, 0x10, fpLo, fpHi, compatIDs))
		assert.Equal(t, -1, wire.MatchLineageRevision(true, true, 0x3001, 0x3002, 0x10, fpLo, fpHi, compatIDs))
		dupLo := []uint64{0x3001, 0x3001}
		dupHi := []uint64{0x3002, 0x3002}
		dupCompat := []uint64{0x30, 0x10}
		assert.Equal(t, -1, wire.MatchLineageRevision(true, false, 0x3001, 0x3002, 0x10, dupLo, dupHi, dupCompat))
	})

	t.Run("strict_gate_and_compatible_fallback", func(t *testing.T) {
		t.Parallel()
		assert.Equal(t, -1, wire.MatchLineageRevision(true, true, 0x3001, 0x9999, 0x20, fpLo, fpHi, compatIDs))
		assert.Equal(t, 1, wire.MatchLineageRevision(true, false, 0x3001, 0x9999, 0x20, fpLo, fpHi, compatIDs))
		assert.Equal(t, -1, wire.MatchLineageRevision(true, false, 0x9999, 0x9999, 0x99, fpLo, fpHi, compatIDs))
	})

	t.Run("short_header_skips_tier1", func(t *testing.T) {
		t.Parallel()
		assert.Equal(t, 0, wire.MatchLineageRevision(false, true, 0, 0, 0x30, fpLo, fpHi, compatIDs))
		assert.Equal(t, 2, wire.MatchLineageRevision(false, true, 0x3001, 0x3002, 0x10, fpLo, fpHi, compatIDs))
		assert.Equal(t, -1, wire.MatchLineageRevision(false, false, 0, 0, 0x99, fpLo, fpHi, compatIDs))
	})

	t.Run("tier2_prefers_newest_duplicate_compat_id", func(t *testing.T) {
		t.Parallel()
		sharedCompat := []uint64{0x20, 0x20, 0x10}
		assert.Equal(t, 0, wire.MatchLineageRevision(true, false, 0x9999, 0x9999, 0x20, fpLo, fpHi, sharedCompat))
		assert.Equal(t, 0, wire.MatchLineageRevision(false, false, 0, 0, 0x20, fpLo, fpHi, sharedCompat))
	})
}

func TestMatchLineageRevisionZeroAllocs(t *testing.T) {
	fpLo := []uint64{0x3001, 0x2001, 0x1001}
	fpHi := []uint64{0x3002, 0x2002, 0x1002}
	compatIDs := []uint64{0x30, 0x20, 0x10}

	allocs := testing.AllocsPerRun(100, func() {
		assert.Equal(t, 1, wire.MatchLineageRevision(true, false, 0x2001, 0x2002, 0x20, fpLo, fpHi, compatIDs))
	})
	assert.Zero(t, allocs)
}
