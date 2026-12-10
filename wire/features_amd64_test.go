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

package wire

import (
	"testing"

	"github.com/stretchr/testify/assert"
)

func TestVectorCPUDispatch(t *testing.T) {
	t.Parallel()

	const both = avx2Flag | avx512Flag
	testCases := []struct {
		name     string
		settings string
		want     int
		features uint32
		state    uint32
		isDarwin bool
	}{
		{"no AVX2", "", 0, avx512Flag, avx512State, false},
		{"no XMM state", "", 0, both, avx512State &^ 0x02, false},
		{"no YMM state", "", 0, both, avx512State &^ 0x04, false},
		{"no AVX-512", "", 32, avx2Flag, avx512State, false},
		{"no opmask state", "", 32, both, avx512State &^ 0x20, false},
		{"no upper ZMM state", "", 32, both, avx512State &^ 0x40, false},
		{"no high ZMM registers", "", 32, both, avx512State &^ 0x80, false},
		{"all features", "", 64, both, avx512State, false},
		{"AVX-512 disabled", "cpu.avx512f=off", 32, both, avx512State, false},
		{"AVX2 disabled", "cpu.avx2=off", 0, both, avx512State, false},
		{"AVX disabled", "cpu.avx=off", 0, both, avx512State, false},
		{"all disabled", "cpu.all=off", 0, both, avx512State, false},
		{"comma-separated settings", "cpu.avx512f=off,cpu.avx2=off", 0, both, avx512State, false},
		{"cannot enable missing hardware", "cpu.avx512f=on", 32, avx2Flag, avxState, false},
		{"darwin skips AVX-512", "", 32, both, avx512State, true},
		{"darwin skips AVX-512 even when requested", "cpu.avx512f=on", 32, both, avx512State, true},
		{"darwin respects AVX2 disable", "cpu.avx2=off", 0, both, avx512State, true},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			assert.Equal(t, testCase.want, selectWordVectorWidth(testCase.features, testCase.state, testCase.settings, testCase.isDarwin))
		})
	}
}

func TestVectorAVX512BWDispatch(t *testing.T) {
	t.Parallel()

	const all = avx2Flag | avx512Flag | avx512BWFlag
	testCases := []struct {
		name     string
		settings string
		features uint32
		state    uint32
		isDarwin bool
		want     bool
	}{
		{"all features", "", all, avx512State, false, true},
		{"missing AVX-512BW", "", avx2Flag | avx512Flag, avx512State, false, false},
		{"missing AVX-512F", "", avx2Flag | avx512BWFlag, avx512State, false, false},
		{"missing AVX2", "", avx512Flag | avx512BWFlag, avx512State, false, false},
		{"missing opmask state", "", all, avx512State &^ 0x20, false, false},
		{"missing upper ZMM state", "", all, avx512State &^ 0x40, false, false},
		{"missing high ZMM registers", "", all, avx512State &^ 0x80, false, false},
		{"AVX-512BW disabled", "cpu.avx512bw=off", all, avx512State, false, false},
		{"AVX-512F disabled", "cpu.avx512f=off", all, avx512State, false, false},
		{"AVX2 disabled", "cpu.avx2=off", all, avx512State, false, false},
		{"AVX disabled", "cpu.avx=off", all, avx512State, false, false},
		{"all disabled", "cpu.all=off", all, avx512State, false, false},
		{"comma-separated disable", "cpu.avx512f=on,cpu.avx512bw=off", all, avx512State, false, false},
		{"darwin skips AVX-512BW", "", all, avx512State, true, false},
		{"darwin skips even with override", "cpu.avx512bw=on", all, avx512State, true, false},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			assert.Equal(t, testCase.want, selectWordAVX512BW(testCase.features, testCase.state, testCase.settings, testCase.isDarwin))
		})
	}
}
