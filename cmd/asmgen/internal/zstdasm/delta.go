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
	"fmt"

	"piko.sh/asmgen"
	"piko.sh/asmgen/asmamd64"
	"piko.sh/asmgen/asmarm64"
	coreamd64 "piko.sh/asmgen/asmgen_arch_amd64"
	corearm64 "piko.sh/asmgen/asmgen_arch_arm64"

	"piko.sh/periwinkle/cmd/asmgen/internal/asmarch"
)

const (
	// deltaBaseName names the generated delta encoding assembly files.
	deltaBaseName = "asm_delta"

	// deltaLoop64 labels the 64-byte AVX-512 delta loop.
	deltaLoop64 = "loop64"

	// deltaLoop32 labels the 32-byte AVX2 delta loop.
	deltaLoop32 = "loop32"

	// deltaTail16 labels the 16-byte AVX delta tail path.
	deltaTail16 = "tail16"

	// deltaLoop16 labels the 16-byte NEON delta loop.
	deltaLoop16 = "loop16"

	// deltaDone labels the exit block of each delta kernel.
	deltaDone = "done"

	// deltaAVX512StepBytes is the 64-byte AVX-512 vector width for delta loops.
	deltaAVX512StepBytes = 64

	// deltaAVX2StepBytes is the 32-byte AVX2 vector width for delta loops.
	deltaAVX2StepBytes = 32

	// deltaBlockBytes is the 16-byte minimum vector block for delta kernels.
	deltaBlockBytes = 16

	// deltaPrevExtractIndex selects the last byte of the previous 16-byte lane.
	deltaPrevExtractIndex = 15

	// deltaNEONMaxShift is the largest doubling shift in the 16-byte prefix sum.
	deltaNEONMaxShift = 8

	// fmtCompareCXImm formats a 64-bit comparison of CX against a byte-count immediate.
	fmtCompareCXImm = "CX, $%d"
)

var (
	// deltaContract states the in-place Go ABI0 contract for all zstd delta kernels.
	deltaContract = asmarch.RocqContract{
		Premises:   nil,
		Writes:     "range(data_base, data_len)",
		Alias:      "inplace(data_base, data_len)",
		Terminates: true,
	}

	// deltaPrefixShifts lists the Hillis-Steele byte shift distances for a 16-byte lane.
	deltaPrefixShifts = [...]int{1, 2, 4, deltaNEONMaxShift}
)

// deltaFileGroup defines zstd/asm_delta_amd64.s and zstd/asm_delta_arm64.s.
//
// Returns asmgen.FileGroup[Port] holding the six delta kernels.
func deltaFileGroup() asmgen.FileGroup[Port] {
	frameSize := asmarch.MustFrameSize(deltaSignature, 0)
	return asmgen.FileGroup[Port]{
		BaseName:        deltaBaseName,
		OutputDir:       zstdOutputDir,
		BuildConstraint: asmarch.NativeConstraint,
		Includes:        asmarch.StandardIncludes,
		Handlers: []asmgen.HandlerDefinition[Port]{
			asmarch.KernelHandler("deltaEncodeAVX2", "deltaEncodeAVX2 replaces bytes in place with wrapping byte differences.", frameSize, asmarch.OnlyAMD64, deltaContract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitDeltaEncode(e, asmarch.AVX2Lanes) }),
			asmarch.KernelHandler("deltaDecodeAVX2", "deltaDecodeAVX2 restores the original bytes with wrapping prefix sums.", frameSize, asmarch.OnlyAMD64, deltaContract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitDeltaDecode(e, asmarch.AVX2Lanes) }),
			asmarch.KernelHandler("deltaEncodeAVX512", "deltaEncodeAVX512 replaces bytes in place with wrapping byte differences in 64-byte blocks.", frameSize, asmarch.OnlyAMD64, deltaContract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitDeltaEncode(e, asmarch.AVX512Lanes) }),
			asmarch.KernelHandler("deltaDecodeAVX512", "deltaDecodeAVX512 restores the original bytes with wrapping prefix sums in 64-byte blocks.", frameSize, asmarch.OnlyAMD64, deltaContract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitDeltaDecode(e, asmarch.AVX512Lanes) }),
			asmarch.KernelHandler("deltaEncodeNEON", "deltaEncodeNEON replaces bytes in place with wrapping byte differences.", frameSize, asmarch.OnlyARM64, deltaContract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitDeltaEncode(e, asmarch.NEONLanes) }),
			asmarch.KernelHandler("deltaDecodeNEON", "deltaDecodeNEON restores the original bytes with wrapping prefix sums.", frameSize, asmarch.OnlyARM64, deltaContract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitDeltaDecode(e, asmarch.NEONLanes) }),
		},
	}
}

// emitDeltaEncodeAVX2 emits the AVX2 in-place wrapping byte difference kernel.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitDeltaEncodeAVX2(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	emitDeltaPrologueAMD64(e)
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseXorPacked, "Y2, Y2, Y2")
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, fmt.Sprintf(fmtCompareCXImm, deltaAVX2StepBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfBelow, deltaTail16)

	e.Label(deltaLoop32)
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "(SI), Y0")
	asmarch.EmitOp(e, asmarch.OperationVexPermute2Integer128, "$0x21, Y0, Y2, Y1")
	asmarch.EmitOp(e, asmarch.OperationVexAlignRightPacked, fmt.Sprintf("$%d, Y1, Y0, Y1", deltaPrevExtractIndex))
	asmarch.EmitOp(e, asmamd64.OperationVexSubtractPackedBytes, "Y1, Y0, Y3")
	asmarch.EmitOp(e, asmarch.OperationVexMoveAlignedInteger, "Y0, Y2")
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "Y3, (SI)")
	emitDeltaLoopFooterAMD64(e)

	e.Label(deltaTail16)
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, fmt.Sprintf(fmtCompareCXImm, deltaBlockBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfBelow, deltaDone)
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "(SI), X0")
	asmarch.EmitOp(e, asmamd64.OperationVexExtractInteger128, "$1, Y2, X1")
	asmarch.EmitOp(e, asmarch.OperationVexAlignRightPacked, fmt.Sprintf("$%d, X1, X0, X1", deltaPrevExtractIndex))
	asmarch.EmitOp(e, asmamd64.OperationVexSubtractPackedBytes, "X1, X0, X3")
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "X3, (SI)")

	emitDeltaEpilogueAMD64(e, arch)
}

// emitDeltaDecodeAVX2 emits the AVX2 in-place wrapping prefix-sum kernel.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitDeltaDecodeAVX2(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	emitDeltaPrologueAMD64(e)
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseXorPacked, "Y4, Y4, Y4")
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseXorPacked, "Y6, Y6, Y6")
	asmarch.EmitOp(e, asmamd64.OperationMove32Bits, "$0x0f0f0f0f, AX")
	asmarch.EmitOp(e, asmamd64.OperationVexMove32Bits, "AX, X5")
	asmarch.EmitOp(e, asmamd64.OperationVexBroadcastDoubleword, "X5, Y5")
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, fmt.Sprintf(fmtCompareCXImm, deltaAVX2StepBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfBelow, deltaTail16)

	e.Label(deltaLoop32)
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "(SI), Y0")
	emitAVX2PrefixSum(e, "Y0", "Y1")
	asmarch.EmitOp(e, asmamd64.OperationVexShufflePackedBytes, "X5, X0, X1")
	asmarch.EmitOp(e, asmamd64.OperationVexInsertInteger128, "$1, X1, Y6, Y1")
	asmarch.EmitOp(e, asmamd64.OperationVexAddPackedBytes, "Y1, Y0, Y0")
	asmarch.EmitOp(e, asmamd64.OperationVexAddPackedBytes, "Y4, Y0, Y0")
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "Y0, (SI)")
	asmarch.EmitOp(e, asmamd64.OperationVexShufflePackedBytes, "Y5, Y0, Y4")
	asmarch.EmitOp(e, asmarch.OperationVexPermute2Integer128, "$0x11, Y4, Y4, Y4")
	emitDeltaLoopFooterAMD64(e)

	e.Label(deltaTail16)
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, fmt.Sprintf(fmtCompareCXImm, deltaBlockBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfBelow, deltaDone)
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "(SI), X0")
	emitAVX2PrefixSum(e, "X0", "X1")
	asmarch.EmitOp(e, asmamd64.OperationVexAddPackedBytes, "X4, X0, X0")
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "X0, (SI)")

	emitDeltaEpilogueAMD64(e, arch)
}

// emitDeltaEncodeAVX512 emits the AVX-512BW in-place wrapping byte difference kernel.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitDeltaEncodeAVX512(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	emitDeltaPrologueAMD64(e)
	asmarch.EmitOp(e, asmamd64.OperationEvexBitwiseXorPackedDoublewords, "Z2, Z2, Z2")
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, fmt.Sprintf(fmtCompareCXImm, deltaAVX512StepBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfBelow, deltaDone)

	e.Label(deltaLoop64)
	asmarch.EmitOp(e, asmarch.OperationEvexMoveUnalignedBytes, "(SI), Z0")
	asmarch.EmitOp(e, asmarch.OperationEvexAlignDoublewords, "$12, Z2, Z0, Z1")
	asmarch.EmitOp(e, asmarch.OperationVexAlignRightPacked, fmt.Sprintf("$%d, Z1, Z0, Z1", deltaPrevExtractIndex))
	asmarch.EmitOp(e, asmamd64.OperationVexSubtractPackedBytes, "Z1, Z0, Z3")
	asmarch.EmitOp(e, asmarch.OperationEvexMoveAlignedQuadwords, "Z0, Z2")
	asmarch.EmitOp(e, asmarch.OperationEvexMoveUnalignedBytes, "Z3, (SI)")
	emitDeltaLoopFooterStepAMD64(e, deltaAVX512StepBytes, deltaLoop64)

	emitDeltaEpilogueAMD64(e, arch)
}

// emitDeltaDecodeAVX512 emits the AVX-512BW in-place wrapping prefix-sum kernel.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitDeltaDecodeAVX512(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	emitDeltaPrologueAMD64(e)
	asmarch.EmitOp(e, asmamd64.OperationEvexBitwiseXorPackedDoublewords, "Z4, Z4, Z4")
	asmarch.EmitOp(e, asmamd64.OperationEvexBitwiseXorPackedDoublewords, "Z6, Z6, Z6")
	asmarch.EmitOp(e, asmamd64.OperationMove32Bits, "$0x0f0f0f0f, AX")
	asmarch.EmitOp(e, asmamd64.OperationVexMove32Bits, "AX, X5")
	asmarch.EmitOp(e, asmamd64.OperationVexBroadcastDoubleword, "X5, Z5")
	asmarch.EmitOp(e, asmamd64.OperationMove32Bits, "$15, AX")
	asmarch.EmitOp(e, asmamd64.OperationVexMove32Bits, "AX, X8")
	asmarch.EmitOp(e, asmamd64.OperationVexBroadcastDoubleword, "X8, Z8")
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, fmt.Sprintf(fmtCompareCXImm, deltaAVX512StepBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfBelow, deltaDone)

	e.Label(deltaLoop64)
	asmarch.EmitOp(e, asmarch.OperationEvexMoveUnalignedBytes, "(SI), Z0")
	emitAVX2PrefixSum(e, "Z0", "Z1")
	asmarch.EmitOp(e, asmamd64.OperationVexShufflePackedBytes, "Z5, Z0, Z1")
	asmarch.EmitOp(e, asmarch.OperationEvexAlignDoublewords, "$12, Z6, Z1, Z2")
	asmarch.EmitOp(e, asmarch.OperationEvexAlignDoublewords, "$8, Z6, Z1, Z3")
	asmarch.EmitOp(e, asmarch.OperationEvexAlignDoublewords, "$4, Z6, Z1, Z7")
	asmarch.EmitOp(e, asmamd64.OperationVexAddPackedBytes, "Z2, Z0, Z0")
	asmarch.EmitOp(e, asmamd64.OperationVexAddPackedBytes, "Z3, Z7, Z7")
	asmarch.EmitOp(e, asmamd64.OperationVexAddPackedBytes, "Z7, Z0, Z0")
	asmarch.EmitOp(e, asmamd64.OperationVexShufflePackedBytes, "Z5, Z0, Z1")
	asmarch.EmitOp(e, asmamd64.OperationVexPermuteDoublewords, "Z1, Z8, Z1")
	asmarch.EmitOp(e, asmamd64.OperationVexAddPackedBytes, "Z4, Z0, Z0")
	asmarch.EmitOp(e, asmarch.OperationEvexMoveUnalignedBytes, "Z0, (SI)")
	asmarch.EmitOp(e, asmamd64.OperationVexAddPackedBytes, "Z1, Z4, Z4")
	emitDeltaLoopFooterStepAMD64(e, deltaAVX512StepBytes, deltaLoop64)

	emitDeltaEpilogueAMD64(e, arch)
}

// emitDeltaPrologueAMD64 loads the data slice base and length into SI and CX.
//
// Takes e (*asmgen.Emitter) which receives the argument loads.
func emitDeltaPrologueAMD64(e *asmgen.Emitter) {
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, deltaSignature, "data_base")+", SI")
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, deltaSignature, "data_len")+", CX")
}

// emitDeltaLoopFooterAMD64 advances SI and CX by 32 bytes and loops while CX >= 32.
//
// Takes e (*asmgen.Emitter) which receives the loop control instructions.
func emitDeltaLoopFooterAMD64(e *asmgen.Emitter) {
	emitDeltaLoopFooterStepAMD64(e, deltaAVX2StepBytes, deltaLoop32)
}

// emitDeltaLoopFooterStepAMD64 advances SI and CX by step bytes and loops to label.
//
// Takes e (*asmgen.Emitter) which receives the loop control instructions.
// Takes step (int) which gives the vector step size in bytes.
// Takes label (string) which names the loop head label.
func emitDeltaLoopFooterStepAMD64(e *asmgen.Emitter, step int, label string) {
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, fmt.Sprintf("$%d, SI", step))
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, fmt.Sprintf("$%d, CX", step))
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, fmt.Sprintf(fmtCompareCXImm, step))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfAboveOrEqual, label)
}

// emitDeltaEpilogueAMD64 clears upper YMM state and returns from an AVX2 delta kernel.
//
// Takes e (*asmgen.Emitter) which receives the epilogue instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitDeltaEpilogueAMD64(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	e.Label(deltaDone)
	asmarch.EmitOp(e, asmamd64.OperationVexZeroUpper, "")
	arch.Return(e)
}

// emitAVX2PrefixSum computes a 16-byte in-lane wrapping byte prefix sum in dst using tmp.
//
// Takes e (*asmgen.Emitter) which receives the shift and add instructions.
// Takes dst (string) which names the accumulator register (X0 or Y0).
// Takes tmp (string) which names the scratch register (X1 or Y1).
func emitAVX2PrefixSum(e *asmgen.Emitter, dst string, tmp string) {
	for _, shift := range deltaPrefixShifts {
		asmarch.EmitOp(e, asmarch.OperationVexShiftLeftLogicalDoubleQuadword, fmt.Sprintf("$%d, %s, %s", shift, dst, tmp))
		asmarch.EmitOp(e, asmamd64.OperationVexAddPackedBytes, fmt.Sprintf("%s, %s, %s", tmp, dst, dst))
	}
}

// emitDeltaEncodeNEON emits the NEON in-place wrapping byte difference kernel.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes arch (*corearm64.ARM64Arch) which supplies the arm64 return instruction.
func emitDeltaEncodeNEON(e *asmgen.Emitter, arch *corearm64.ARM64Arch) {
	emitDeltaPrologueNEON(e)
	asmarch.EmitOp(e, asmarm64.OperationVectorMoveImmediate, "$0, V2.B16")

	e.Label(deltaLoop16)
	asmarch.EmitOp(e, asmarm64.OperationVectorLoadSingle, "(R0), [V0.B16]")
	asmarch.EmitOp(e, asmarm64.OperationVectorExtract, fmt.Sprintf("$%d, V0.B16, V2.B16, V1.B16", deltaPrevExtractIndex))
	asmarch.EmitOp(e, asmarm64.OperationVectorSubtract, "V1.B16, V0.B16, V3.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseOr, "V0.B16, V0.B16, V2.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorStoreSingle+asmarch.PostIncrementSuffix, fmt.Sprintf("[V3.B16], %d(R0)", deltaBlockBytes))
	emitDeltaFooterNEON(e, arch)
}

// emitDeltaDecodeNEON emits the NEON in-place wrapping prefix-sum kernel.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes arch (*corearm64.ARM64Arch) which supplies the arm64 return instruction.
func emitDeltaDecodeNEON(e *asmgen.Emitter, arch *corearm64.ARM64Arch) {
	emitDeltaPrologueNEON(e)
	asmarch.EmitOp(e, asmarm64.OperationVectorMoveImmediate, "$0, V3.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorMoveImmediate, "$0, V4.B16")

	e.Label(deltaLoop16)
	asmarch.EmitOp(e, asmarm64.OperationVectorLoadSingle, "(R0), [V0.B16]")
	for _, shift := range deltaPrefixShifts {
		extract := deltaBlockBytes - shift
		asmarch.EmitOp(e, asmarm64.OperationVectorExtract, fmt.Sprintf("$%d, V0.B16, V4.B16, V1.B16", extract))
		asmarch.EmitOp(e, asmarm64.OperationVectorAdd, "V1.B16, V0.B16, V0.B16")
	}
	asmarch.EmitOp(e, asmarm64.OperationVectorAdd, "V3.B16, V0.B16, V0.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorStoreSingle+asmarch.PostIncrementSuffix, fmt.Sprintf("[V0.B16], %d(R0)", deltaBlockBytes))
	asmarch.EmitOp(e, asmarm64.OperationVectorDuplicate, fmt.Sprintf("V0.B[%d], V3.B16", deltaPrevExtractIndex))
	emitDeltaFooterNEON(e, arch)
}

// emitDeltaPrologueNEON loads the data slice into R0 and R1 and exits if len < 16.
//
// Takes e (*asmgen.Emitter) which receives the prologue instructions.
func emitDeltaPrologueNEON(e *asmgen.Emitter) {
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, asmarch.SlotOperand(e, deltaSignature, "data_base")+", R0")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, asmarch.SlotOperand(e, deltaSignature, "data_len")+", R1")
	asmarch.EmitOp(e, asmarm64.OperationCompare, fmt.Sprintf("$%d, R1", deltaBlockBytes))
	asmarch.EmitOp(e, asmarm64.OperationBranchIfLower, deltaDone)
}

// emitDeltaFooterNEON decrements R1 by 16, loops while R1 >= 16 and returns.
//
// Takes e (*asmgen.Emitter) which receives the footer instructions.
// Takes arch (*corearm64.ARM64Arch) which supplies the arm64 return instruction.
func emitDeltaFooterNEON(e *asmgen.Emitter, arch *corearm64.ARM64Arch) {
	asmarch.EmitOp(e, asmarm64.OperationSubtract, fmt.Sprintf("$%d, R1", deltaBlockBytes))
	asmarch.EmitOp(e, asmarm64.OperationCompare, fmt.Sprintf("$%d, R1", deltaBlockBytes))
	asmarch.EmitOp(e, asmarm64.OperationBranchIfHigherOrSame, deltaLoop16)
	e.Label(deltaDone)
	arch.Return(e)
}
