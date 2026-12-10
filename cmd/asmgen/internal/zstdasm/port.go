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

package zstdasm

import (
	"piko.sh/asmgen"

	"piko.sh/periwinkle/cmd/asmgen/internal/asmarch"
)

const (
	// zstdOutputDir names the zstd package directory relative to the repository root.
	zstdOutputDir = "zstd"
)

var (
	// deltaSignature lays out func(data []byte).
	deltaSignature = asmarch.MustSignature(
		[]asmgen.Parameter{
			{Name: "data", Kind: asmgen.ParameterSlice},
		},
		nil,
	)

	// transposeSignature lays out func(output, input []byte, rows, columns int).
	transposeSignature = asmarch.MustSignature(
		[]asmgen.Parameter{
			{Name: "output", Kind: asmgen.ParameterSlice},
			{Name: "input", Kind: asmgen.ParameterSlice},
			{Name: "rows", Kind: asmgen.ParameterWord},
			{Name: "columns", Kind: asmgen.ParameterWord},
		},
		nil,
	)

	_ Port = (*amd64Adapter)(nil)

	_ Port = (*arm64Adapter)(nil)

	_ asmgen.HandlerValidator = (*amd64Adapter)(nil)

	_ asmgen.HandlerValidator = (*arm64Adapter)(nil)
)

// Port extends asmgen.ArchitecturePort with the kernel emitters for package zstd.
type Port interface {
	asmgen.ArchitecturePort

	// EmitCPUFeatures emits the CPUID and XGETBV capability query.
	//
	// Takes e (*asmgen.Emitter) which receives the instructions.
	EmitCPUFeatures(e *asmgen.Emitter)

	// EmitDeltaEncode emits the in-place wrapping byte difference kernel.
	//
	// Takes e (*asmgen.Emitter) which receives the instructions.
	// Takes lanes (int) which selects the vector lane width.
	EmitDeltaEncode(e *asmgen.Emitter, lanes int)

	// EmitDeltaDecode emits the in-place wrapping byte prefix-sum kernel.
	//
	// Takes e (*asmgen.Emitter) which receives the instructions.
	// Takes lanes (int) which selects the vector lane width.
	EmitDeltaDecode(e *asmgen.Emitter, lanes int)

	// EmitTranspose16x16 emits the full 16x16 byte tile transposition kernel.
	//
	// Takes e (*asmgen.Emitter) which receives the instructions.
	EmitTranspose16x16(e *asmgen.Emitter)

	// EmitTranspose16x8 emits the 16-row by 8-column strip transposition kernel.
	//
	// Takes e (*asmgen.Emitter) which receives the instructions.
	EmitTranspose16x8(e *asmgen.Emitter)

	// EmitTranspose8x16 emits the 8-row by 16-column strip transposition kernel.
	//
	// Takes e (*asmgen.Emitter) which receives the instructions.
	EmitTranspose8x16(e *asmgen.Emitter)

	// EmitTranspose32x16AVX512 emits the AVX-512BW 32x16 tile transposition kernel.
	//
	// Takes e (*asmgen.Emitter) which receives the instructions.
	EmitTranspose32x16AVX512(e *asmgen.Emitter)

	// EmitTranspose16x32AVX512 emits the AVX-512BW 16x32 strip transposition kernel.
	//
	// Takes e (*asmgen.Emitter) which receives the instructions.
	EmitTranspose16x32AVX512(e *asmgen.Emitter)
}

// amd64Adapter implements Port and asmgen.HandlerValidator for amd64 zstd kernels.
type amd64Adapter struct {
	asmarch.AMD64Base
}

// EmitCPUFeatures emits the amd64 CPUID and XGETBV capability probe.
//
// Takes e (*asmgen.Emitter) which receives the query instructions.
func (a *amd64Adapter) EmitCPUFeatures(e *asmgen.Emitter) {
	asmarch.EmitCPUFeatures(e, a.AMD64Arch)
}

// EmitDeltaEncode emits the AVX2 or AVX-512BW in-place byte delta encoder.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes lanes (int) which is 8 for AVX2 or 16 for AVX-512.
func (a *amd64Adapter) EmitDeltaEncode(e *asmgen.Emitter, lanes int) {
	if lanes == asmarch.AVX512Lanes {
		emitDeltaEncodeAVX512(e, a.AMD64Arch)
		return
	}
	emitDeltaEncodeAVX2(e, a.AMD64Arch)
}

// EmitDeltaDecode emits the AVX2 or AVX-512BW in-place byte delta decoder.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes lanes (int) which is 8 for AVX2 or 16 for AVX-512.
func (a *amd64Adapter) EmitDeltaDecode(e *asmgen.Emitter, lanes int) {
	if lanes == asmarch.AVX512Lanes {
		emitDeltaDecodeAVX512(e, a.AMD64Arch)
		return
	}
	emitDeltaDecodeAVX2(e, a.AMD64Arch)
}

// EmitTranspose16x16 emits the AVX2 16x16 tile transpose kernel.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
func (a *amd64Adapter) EmitTranspose16x16(e *asmgen.Emitter) {
	emitTranspose16x16AVX2(e, a.AMD64Arch)
}

// EmitTranspose16x8 emits the AVX2 16x8 strip transpose kernel.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
func (a *amd64Adapter) EmitTranspose16x8(e *asmgen.Emitter) {
	emitTranspose16x8AVX2(e, a.AMD64Arch)
}

// EmitTranspose8x16 emits the AVX2 8x16 strip transpose kernel.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
func (a *amd64Adapter) EmitTranspose8x16(e *asmgen.Emitter) {
	emitTranspose8x16AVX2(e, a.AMD64Arch)
}

// EmitTranspose32x16AVX512 emits the AVX-512BW 32x16 tile transpose kernel.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
func (a *amd64Adapter) EmitTranspose32x16AVX512(e *asmgen.Emitter) {
	emitTranspose32x16AVX512(e, a.AMD64Arch)
}

// EmitTranspose16x32AVX512 emits the AVX-512BW 16x32 strip transpose kernel.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
func (a *amd64Adapter) EmitTranspose16x32AVX512(e *asmgen.Emitter) {
	emitTranspose16x32AVX512(e, a.AMD64Arch)
}

// arm64Adapter implements Port and asmgen.HandlerValidator for arm64 zstd kernels.
type arm64Adapter struct {
	asmarch.ARM64Base
}

// EmitCPUFeatures records a failure because arm64 does not emit CPUID probes.
//
// Takes e (*asmgen.Emitter) which records the failure.
func (*arm64Adapter) EmitCPUFeatures(e *asmgen.Emitter) {
	e.Fail("%w: arm64 does not emit CPUID probes", asmarch.ErrUnsupportedArchitecture)
}

// EmitDeltaEncode emits the NEON in-place byte delta encoder.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes lanes (int) which must be asmarch.NEONLanes.
func (a *arm64Adapter) EmitDeltaEncode(e *asmgen.Emitter, lanes int) {
	if lanes != asmarch.NEONLanes {
		e.Fail("%w: arm64 delta encode expects %d lanes, got %d", asmarch.ErrUnsupportedArchitecture, asmarch.NEONLanes, lanes)
		return
	}
	emitDeltaEncodeNEON(e, a.ARM64Arch)
}

// EmitDeltaDecode emits the NEON in-place byte delta decoder.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes lanes (int) which must be asmarch.NEONLanes.
func (a *arm64Adapter) EmitDeltaDecode(e *asmgen.Emitter, lanes int) {
	if lanes != asmarch.NEONLanes {
		e.Fail("%w: arm64 delta decode expects %d lanes, got %d", asmarch.ErrUnsupportedArchitecture, asmarch.NEONLanes, lanes)
		return
	}
	emitDeltaDecodeNEON(e, a.ARM64Arch)
}

// EmitTranspose16x16 emits the NEON 16x16 tile transpose kernel.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
func (a *arm64Adapter) EmitTranspose16x16(e *asmgen.Emitter) {
	emitTranspose16x16NEON(e, a.ARM64Arch)
}

// EmitTranspose16x8 records a failure because arm64 uses the Go fallback for strips.
//
// Takes e (*asmgen.Emitter) which records the failure.
func (*arm64Adapter) EmitTranspose16x8(e *asmgen.Emitter) {
	e.Fail("%w: arm64 does not emit transpose16x8", asmarch.ErrUnsupportedArchitecture)
}

// EmitTranspose8x16 records a failure because arm64 uses the Go fallback for strips.
//
// Takes e (*asmgen.Emitter) which records the failure.
func (*arm64Adapter) EmitTranspose8x16(e *asmgen.Emitter) {
	e.Fail("%w: arm64 does not emit transpose8x16", asmarch.ErrUnsupportedArchitecture)
}

// EmitTranspose32x16AVX512 records a failure because AVX-512 is amd64-only.
//
// Takes e (*asmgen.Emitter) which records the failure.
func (*arm64Adapter) EmitTranspose32x16AVX512(e *asmgen.Emitter) {
	e.Fail("%w: arm64 does not emit transpose32x16AVX512", asmarch.ErrUnsupportedArchitecture)
}

// EmitTranspose16x32AVX512 records a failure because AVX-512 is amd64-only.
//
// Takes e (*asmgen.Emitter) which records the failure.
func (*arm64Adapter) EmitTranspose16x32AVX512(e *asmgen.Emitter) {
	e.Fail("%w: arm64 does not emit transpose16x32AVX512", asmarch.ErrUnsupportedArchitecture)
}

// Architectures returns the target architecture adapters for zstd assembly generation.
//
// Returns []Port containing the amd64 and arm64 zstd adapters.
func Architectures() []Port {
	return []Port{
		&amd64Adapter{AMD64Base: asmarch.NewAMD64Base()},
		&arm64Adapter{ARM64Base: asmarch.NewARM64Base()},
	}
}

// FileGroups defines every assembly file generated for package zstd.
//
// Returns []asmgen.FileGroup[Port] in deterministic output order.
func FileGroups() []asmgen.FileGroup[Port] {
	return []asmgen.FileGroup[Port]{
		featuresFileGroup(),
		deltaFileGroup(),
		transposeFileGroup(),
	}
}
