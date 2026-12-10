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

//go:build !safe && !purego && !race && !asan && !msan && amd64

package zstd

import (
	"testing"

	"github.com/stretchr/testify/assert"
)

func TestSIMDDispatchRequiresCPUAndOSSupportAndHonoursGODEBUG(t *testing.T) {
	t.Parallel()

	const all = avx2Flag | avx512Flag | avx512BWFlag
	testCases := []struct {
		name      string
		settings  string
		features  uint32
		state     uint32
		isDarwin  bool
		wantAVX2  bool
		want512BW bool
	}{
		{"all features", "", all, avx512State, false, true, true},
		{"no AVX2", "", avx512Flag | avx512BWFlag, avx512State, false, false, false},
		{"no XMM state", "", all, avx512State &^ 0x02, false, false, false},
		{"no YMM state", "", all, avx512State &^ 0x04, false, false, false},
		{"no AVX-512F", "", avx2Flag | avx512BWFlag, avx512State, false, true, false},
		{"no AVX-512BW", "", avx2Flag | avx512Flag, avx512State, false, true, false},
		{"no opmask state", "", all, avx512State &^ 0x20, false, true, false},
		{"no upper ZMM state", "", all, avx512State &^ 0x40, false, true, false},
		{"no high ZMM registers", "", all, avx512State &^ 0x80, false, true, false},
		{"AVX-512BW disabled", "cpu.avx512bw=off", all, avx512State, false, true, false},
		{"AVX-512F disabled", "cpu.avx512f=off", all, avx512State, false, true, false},
		{"AVX2 disabled", "cpu.avx2=off", all, avx512State, false, false, false},
		{"AVX disabled", "cpu.avx=off", all, avx512State, false, false, false},
		{"all disabled", "cpu.all=off", all, avx512State, false, false, false},
		{"comma-separated settings", "cpu.avx512f=on,cpu.avx512bw=off", all, avx512State, false, true, false},
		{"darwin skips AVX-512BW", "", all, avx512State, true, true, false},
		{"darwin skips AVX-512BW even when requested", "cpu.avx512bw=on", all, avx512State, true, true, false},
		{"darwin respects AVX2 disable", "cpu.avx2=off", all, avx512State, true, false, false},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			assert.Equal(t, testCase.wantAVX2, avx2Enabled(testCase.features, testCase.state, testCase.settings), "avx2Enabled")
			assert.Equal(t, testCase.want512BW, avx512BWEnabled(testCase.features, testCase.state, testCase.settings, testCase.isDarwin), "avx512BWEnabled")
		})
	}
}
