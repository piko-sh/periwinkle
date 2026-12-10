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
	"os"
	"runtime"
	"strings"
)

const (
	// avx2Flag selects AVX2 in CPUID leaf 7 EBX.
	avx2Flag = 1 << 5

	// avx512Flag selects AVX-512 Foundation in CPUID leaf 7 EBX.
	avx512Flag = 1 << 16

	// avx512BWFlag selects AVX-512 Byte and Word instructions in CPUID leaf 7 EBX.
	avx512BWFlag = 1 << 30

	// avxState requires the OS to preserve XMM and YMM registers.
	avxState = 0x06

	// avx512State also requires opmask and upper ZMM register state.
	avx512State = avxState | 0xe0
)

var (
	// useAVX2 enables AVX2 when both hardware and software settings allow it. useAVX512BW
	// enables AVX-512BW when hardware, OS state and GODEBUG allow it.
	useAVX2, useAVX512BW = detectSIMDFeatures()
)

// detectSIMDFeatures checks CPUID, XCR0, OS and GODEBUG overrides for AVX2 and AVX-512BW.
//
// Returns hasAVX2 (bool) which reports whether the codec may use AVX2.
// Returns hasAVX512BW (bool) which reports whether the codec may use AVX-512BW.
func detectSIMDFeatures() (hasAVX2, hasAVX512BW bool) {
	features, state := transposeCPUFeatures()
	settings := os.Getenv("GODEBUG")
	isDarwin := runtime.GOOS == "darwin"
	return avx2Enabled(features, state, settings),
		avx512BWEnabled(features, state, settings, isDarwin)
}

// avx2Enabled reports whether CPU features, OS state and GODEBUG permit AVX2.
//
// Takes features (uint32) which holds EBX from CPUID leaf 7, subleaf 0.
// Takes state (uint32) which holds the low 32 bits of XCR0.
// Takes settings (string) which supplies comma-separated GODEBUG overrides.
//
// Returns bool which is true when AVX2 is available and not disabled.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func avx2Enabled(features, state uint32, settings string) bool {
	if features&avx2Flag == 0 || state&avxState != avxState {
		return false
	}
	for setting := range strings.SplitSeq(settings, ",") {
		switch setting {
		case "cpu.all=off", "cpu.avx=off", "cpu.avx2=off":
			return false
		}
	}
	return true
}

// avx512BWEnabled reports whether CPU features, OS state, platform and GODEBUG permit
// AVX-512BW byte and word kernels.
//
// Darwin enables AVX-512 register state lazily on fault, so macOS stays on AVX2.
//
// Takes features (uint32) which holds EBX from CPUID leaf 7, subleaf 0.
// Takes state (uint32) which holds the low 32 bits of XCR0.
// Takes settings (string) which supplies comma-separated GODEBUG overrides.
// Takes isDarwin (bool) which disables AVX-512 when true.
//
// Returns bool which is true when AVX-512BW kernels are safe to call.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func avx512BWEnabled(features, state uint32, settings string, isDarwin bool) bool {
	if isDarwin || !avx2Enabled(features, state, settings) {
		return false
	}
	if features&avx512Flag == 0 || features&avx512BWFlag == 0 || state&avx512State != avx512State {
		return false
	}
	for setting := range strings.SplitSeq(settings, ",") {
		switch setting {
		case "cpu.avx512f=off", "cpu.avx512bw=off":
			return false
		}
	}
	return true
}

// transposeCPUFeatures reads the feature and register state bits needed for AVX dispatch.
//
// Both results are zero if CPUID leaf 7, OSXSAVE or AVX is unavailable.
//
// Returns features (uint32) which holds EBX from CPUID leaf 7, subleaf 0.
// Returns state (uint32) which holds the low bits of XCR0.
func transposeCPUFeatures() (features, state uint32)
