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

package asmarch

import (
	"errors"

	"piko.sh/asmgen"
	"piko.sh/asmgen/asmamd64"
	coreamd64 "piko.sh/asmgen/asmgen_arch_amd64"
	corearm64 "piko.sh/asmgen/asmgen_arch_arm64"
)

const (
	// NativeConstraint excludes assembly from safe and instrumented builds.
	NativeConstraint = "!safe && !purego && !race && !asan && !msan"

	// NoSplit marks leaf handlers that run without a stack growth check.
	NoSplit = "NOSPLIT"

	// PostIncrementSuffix marks ARM64 post-indexed loads and stores.
	PostIncrementSuffix = ".P"

	// WordBytes gives the byte width of one uint32 word.
	WordBytes = 4

	// AVX2Lanes counts the uint32 lanes in a YMM register.
	AVX2Lanes = 8

	// AVX512Lanes counts the uint32 lanes in a ZMM register.
	AVX512Lanes = 16

	// NEONLanes counts the uint32 lanes in a NEON vector register.
	NEONLanes = 4

	// mnemonicWidth aligns the first operand after each instruction.
	mnemonicWidth = 14

	// includeTextFlag names the Go assembler flag definitions header.
	includeTextFlag = "textflag.h"
)

var (
	// ErrUnsupportedArchitecture reports a handler emitted against the wrong adapter.
	ErrUnsupportedArchitecture = errors.New("unsupported architecture for kernel")

	// StandardIncludes holds the header included by every generated assembly file.
	StandardIncludes = []string{includeTextFlag}

	// OnlyAMD64 restricts a handler definition to amd64 files.
	OnlyAMD64 = []asmgen.Architecture{asmgen.ArchitectureAMD64}

	// OnlyARM64 restricts a handler definition to arm64 files.
	OnlyARM64 = []asmgen.Architecture{asmgen.ArchitectureARM64}

	// CPUFeaturesSignature lays out func() (features, state uint32).
	CPUFeaturesSignature = MustSignature(
		nil,
		[]asmgen.Parameter{
			{Name: "features", Kind: asmgen.ParameterWord32},
			{Name: "state", Kind: asmgen.ParameterWord32},
		},
	)
)

// AMD64Base embeds the core amd64 architecture port and validates amd64 handler bodies.
type AMD64Base struct {
	*coreamd64.AMD64Arch
}

// NewAMD64Base creates an AMD64Base backed by the core amd64 architecture port.
//
// Returns AMD64Base ready to embed in a package-specific amd64 adapter.
func NewAMD64Base() AMD64Base {
	return AMD64Base{AMD64Arch: coreamd64.New()}
}

// ARM64Base embeds the core arm64 architecture port and validates arm64 handler bodies.
type ARM64Base struct {
	*corearm64.ARM64Arch
}

// NewARM64Base creates an ARM64Base backed by the core arm64 architecture port.
//
// Returns ARM64Base ready to embed in a package-specific arm64 adapter.
func NewARM64Base() ARM64Base {
	return ARM64Base{ARM64Arch: corearm64.New()}
}

// EmitOp emits one tab-indented instruction whose operands align at mnemonicWidth.
//
// Takes e (*asmgen.Emitter) which receives the instruction.
// Takes mnemonic (string) which names the instruction.
// Takes operands (string) which supplies the operand text, or empty for none.
func EmitOp(e *asmgen.Emitter, mnemonic string, operands string) {
	e.Columned(mnemonicWidth, mnemonic, operands)
}

// EmitCPUFeatures emits the shared CPUID and XGETBV query for AVX dispatch on amd64.
//
// Takes e (*asmgen.Emitter) which receives the query instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func EmitCPUFeatures(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	EmitOp(e, asmamd64.OperationBitwiseExclusiveOr32Bits, "AX, AX")
	EmitOp(e, asmamd64.OperationCPUIdentification, "")
	EmitOp(e, asmamd64.OperationCompare32Bits, "AX, $7")
	EmitOp(e, asmamd64.OperationJumpIfBelow, "unavailable")
	EmitOp(e, asmamd64.OperationMove32Bits, "$1, AX")
	EmitOp(e, asmamd64.OperationCPUIdentification, "")
	e.IndentedComment("Require both OSXSAVE and AVX before reading XCR0.")
	EmitOp(e, asmamd64.OperationBitwiseAnd32Bits, "$0x18000000, CX")
	EmitOp(e, asmamd64.OperationCompare32Bits, "CX, $0x18000000")
	EmitOp(e, asmamd64.OperationJumpIfNotEqual, "unavailable")
	EmitOp(e, asmamd64.OperationMove32Bits, "$7, AX")
	EmitOp(e, asmamd64.OperationBitwiseExclusiveOr32Bits, "CX, CX")
	EmitOp(e, asmamd64.OperationCPUIdentification, "")
	EmitOp(e, asmamd64.OperationBitwiseExclusiveOr32Bits, "CX, CX")
	EmitOp(e, asmamd64.OperationExtendedGetControlRegister, "")
	EmitOp(e, asmamd64.OperationJump, "store")

	e.Label("unavailable")
	EmitOp(e, asmamd64.OperationBitwiseExclusiveOr32Bits, "BX, BX")
	EmitOp(e, asmamd64.OperationBitwiseExclusiveOr32Bits, "AX, AX")
	e.Label("store")
	EmitOp(e, asmamd64.OperationMove32Bits, "BX, "+SlotOperand(e, CPUFeaturesSignature, "features"))
	EmitOp(e, asmamd64.OperationMove32Bits, "AX, "+SlotOperand(e, CPUFeaturesSignature, "state"))
	arch.Return(e)
}
