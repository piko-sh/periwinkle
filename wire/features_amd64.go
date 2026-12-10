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
	"os"
	"runtime"
	"strings"
)

const (
	// avx2Width gives the byte width of a YMM register.
	avx2Width = 32

	// avx512Width gives the byte width of a ZMM register.
	avx512Width = 64

	// minWideVectorBytes limits the wider reduction to tables that fill many vectors.
	minWideVectorBytes = 4096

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
	// wordVectorWidth selects the supported register width in bytes at startup. wordAVX512BW
	// records whether AVX-512F and AVX-512BW are available at startup.
	wordVectorWidth, wordAVX512BW = detectWordVectorFeatures()
)

// detectWordVectorFeatures selects AVX kernels supported by the processor and operating
// system.
//
// Only cpu.* settings in the GODEBUG environment variable can disable these kernels. The
// selection ignores //go:debug directives and go.mod godebug lines.
//
// Returns int which gives the AVX-512F or AVX2 register width in bytes, or zero.
// Returns bool which reports whether AVX-512BW kernels are enabled.
func detectWordVectorFeatures() (int, bool) {
	features, state := wordCPUFeatures()
	settings := os.Getenv("GODEBUG")
	isDarwin := runtime.GOOS == "darwin"
	return selectWordVectorWidth(features, state, settings, isDarwin),
		selectWordAVX512BW(features, state, settings, isDarwin)
}

// selectWordAVX512BW reports whether AVX-512F, AVX-512BW, OS ZMM state and GODEBUG permit
// AVX-512BW byte and word kernels.
//
// Darwin enables AVX-512 register state lazily on fault, so macOS stays on AVX2.
//
// Takes features (uint32) which holds the CPU feature bits from CPUID leaf 7 EBX.
// Takes state (uint32) which lists the register sets enabled by the OS in XCR0.
// Takes settings (string) which supplies CPU overrides from GODEBUG.
// Takes isDarwin (bool) which disables AVX-512 when true.
//
// Returns bool which is true when AVX-512BW kernels are safe to call.
func selectWordAVX512BW(features, state uint32, settings string, isDarwin bool) bool {
	if isDarwin || selectWordVectorWidth(features, state, settings, isDarwin) < avx512Width {
		return false
	}
	if features&avx512BWFlag == 0 {
		return false
	}
	for setting := range strings.SplitSeq(settings, ",") {
		if setting == "cpu.avx512bw=off" {
			return false
		}
	}
	return true
}

// selectWordVectorWidth requires both CPU and OS support for the selected width.
//
// Darwin enables AVX-512 register state lazily on fault, so macOS stays on AVX2.
//
// Takes features (uint32) which holds the CPU feature bits from CPUID.
// Takes state (uint32) which lists the register sets enabled by the OS.
// Takes settings (string) which supplies CPU overrides from GODEBUG.
// Takes isDarwin (bool) which disables AVX-512 when true.
//
// Returns int which gives the register width in bytes or zero for the Go path.
func selectWordVectorWidth(features, state uint32, settings string, isDarwin bool) int {
	if features&avx2Flag == 0 || state&avxState != avxState {
		return 0
	}
	for setting := range strings.SplitSeq(settings, ",") {
		switch setting {
		case "cpu.all=off", "cpu.avx=off", "cpu.avx2=off":
			return 0
		case "cpu.avx512f=off":
			features &^= avx512Flag
		}
	}
	if !isDarwin && features&avx512Flag != 0 && state&avx512State == avx512State {
		return avx512Width
	}
	return avx2Width
}

// wordCPUFeatures reads the CPU feature and register state bits for vector checks.
//
// Both results are zero if the CPU lacks leaf 7, AVX or OSXSAVE.
//
// Returns features (uint32) which holds EBX from CPUID leaf 7, subleaf zero.
// Returns state (uint32) which holds the low bits of XCR0.
func wordCPUFeatures() (features, state uint32)
