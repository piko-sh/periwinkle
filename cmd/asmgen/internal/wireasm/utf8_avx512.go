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

package wireasm

import (
	"fmt"

	"piko.sh/asmgen"
	"piko.sh/asmgen/asmamd64"
	coreamd64 "piko.sh/asmgen/asmgen_arch_amd64"

	"piko.sh/periwinkle/cmd/asmgen/internal/asmarch"
)

const (
	// utf8AVX512Locals reserves 64 stack bytes for the padded AVX-512 tail buffer.
	utf8AVX512Locals = 64

	// utf8TailCopy32 gives the 32-byte tail copy width.
	utf8TailCopy32 = 32

	// argCX64 compares CX against a 64-byte AVX-512 vector width.
	argCX64 = "CX, $64"

	// argCX128 compares CX against a 128-byte unrolled AVX-512 ASCII block.
	argCX128 = "CX, $128"

	// regZ16 names the constant-zero ZMM register in utf8ValidateAVX512.
	regZ16 = "Z16"
)

var (
	// utf8Incomplete64Words flags trailing lead bytes in a 64-byte AVX-512 chunk.
	utf8Incomplete64Words = []uint64{
		0xffffffffffffffff,
		0xffffffffffffffff,
		0xffffffffffffffff,
		0xffffffffffffffff,
		0xffffffffffffffff,
		0xffffffffffffffff,
		0xffffffffffffffff,
		0xbfdfefffffffffff,
	}
)

// emitUTF8ValidateAVX512 emits the AVX-512BW ASCII fast path and 64-byte Keiser-Lemire
// UTF-8 validation loop.
//
// Takes e (*asmgen.Emitter) which receives the instructions and the 64-byte table.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitUTF8ValidateAVX512(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, utf8ValidateSignature, "data_base")+", SI")
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, utf8ValidateSignature, "data_len")+", CX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(SI)(CX*1), R8")
	asmarch.EmitOp(e, asmamd64.OperationEvexBitwiseXorPackedDoublewords, "Z16, Z16, Z16")

	emitUTF8ASCIIFastAVX512(e, arch)
	emitUTF8LoopAVX512(e)
	emitUTF8TailAVX512(e, arch)

	e.Blank()
	e.DataTable("utf8Incomplete64<>", utf8ReadOnlyFlags, utf8Incomplete64Words)
}

// emitUTF8ASCIIFastAVX512 emits the 128-byte and 64-byte pure-ASCII fast path on
// AVX-512BW.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitUTF8ASCIIFastAVX512(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, argCX128)
	asmarch.EmitOp(e, asmamd64.OperationJumpIfBelow, "ascii64_check")

	e.Label("ascii128_loop")
	asmarch.EmitOp(e, asmarch.OperationEvexMoveUnalignedBytes, "0(SI), Z0")
	asmarch.EmitOp(e, asmarch.OperationEvexMoveUnalignedBytes, "64(SI), Z1")
	asmarch.EmitOp(e, asmarch.OperationEvexBitwiseOrPackedDoublewords, "Z1, Z0, Z2")
	emitAVX512BranchIfNonASCII(e, "Z2", regZ16, utf8LabelInit)
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "$128, SI")
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, "$128, CX")
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, argCX128)
	asmarch.EmitOp(e, asmamd64.OperationJumpIfAboveOrEqual, "ascii128_loop")

	e.Label("ascii64_check")
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, argCX64)
	asmarch.EmitOp(e, asmamd64.OperationJumpIfBelow, utf8LabelASCIITailCheck)
	asmarch.EmitOp(e, asmarch.OperationEvexMoveUnalignedBytes, "0(SI), Z0")
	emitAVX512BranchIfNonASCII(e, "Z0", regZ16, utf8LabelInit)
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "$64, SI")
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, "$64, CX")

	e.Label(utf8LabelASCIITailCheck)
	asmarch.EmitOp(e, asmamd64.OperationTest64Bits, "CX, CX")
	asmarch.EmitOp(e, asmamd64.OperationJumpIfZero, "done_all_ascii")
	e.IndentedComment("The caller passes at least 64 bytes, so -64(R8) stays in bounds.")
	asmarch.EmitOp(e, asmarch.OperationEvexMoveUnalignedBytes, "-64(R8), Z0")
	emitAVX512BranchIfNonASCII(e, "Z0", regZ16, utf8LabelInit)

	e.Label("done_all_ascii")
	asmarch.EmitOp(e, asmamd64.OperationMove8Bits, "$1, "+asmarch.SlotOperand(e, utf8ValidateSignature, slotValid))
	asmarch.EmitOp(e, asmamd64.OperationMove8Bits, "$1, "+asmarch.SlotOperand(e, utf8ValidateSignature, slotAllASCII))
	asmarch.EmitOp(e, asmamd64.OperationVexZeroUpper, "")
	arch.Return(e)
}

// emitAVX512BranchIfNonASCII emits a branch for any non-ASCII byte in a ZMM register.
//
// Takes e (*asmgen.Emitter) which receives the check instructions.
// Takes register (string) which names the ZMM register to inspect.
// Takes zeroRegister (string) which names a ZMM register holding all zeros.
// Takes target (string) which names the branch label for non-ASCII data.
func emitAVX512BranchIfNonASCII(e *asmgen.Emitter, register, zeroRegister, target string) {
	asmarch.EmitOp(e, asmamd64.OperationVexCompareGreaterSignedPackedBytes, fmt.Sprintf("%s, %s, K1", register, zeroRegister))
	asmarch.EmitOp(e, asmarch.OperationEvexOrTestOpmask64Bits, "K1, K1")
	asmarch.EmitOp(e, asmamd64.OperationJumpIfNotZero, target)
}

// emitUTF8LoopAVX512 emits the AVX-512BW table setup and 64-byte UTF-8 loop.
//
// Takes e (*asmgen.Emitter) which receives the validation instructions.
func emitUTF8LoopAVX512(e *asmgen.Emitter) {
	emitUTF8InitAVX512(e)

	e.Label(utf8LabelLoop)
	asmarch.EmitOp(e, asmarch.OperationEvexMoveUnalignedBytes, "0(SI), Z0")
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "$64, SI")
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, "$64, CX")
	emitAVX512BranchIfNonASCII(e, "Z0", regZ16, utf8LabelChunkCheck)
	asmarch.EmitOp(e, asmarch.OperationEvexBitwiseOrPackedDoublewords, "Z2, Z3, Z3")
	asmarch.EmitOp(e, asmarch.OperationEvexMoveAlignedQuadwords, "Z0, Z1")
	asmarch.EmitOp(e, asmamd64.OperationEvexBitwiseXorPackedDoublewords, "Z2, Z2, Z2")
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, argCX64)
	asmarch.EmitOp(e, asmamd64.OperationJumpIfAboveOrEqual, utf8LabelLoop)
	asmarch.EmitOp(e, asmamd64.OperationJump, utf8LabelTailCheck)

	e.Label(utf8LabelChunkCheck)
	asmarch.EmitOp(e, asmarch.OperationEvexAlignDoublewords, "$12, Z1, Z0, Z4")
	asmarch.EmitOp(e, asmarch.OperationVexAlignRightPacked, "$15, Z4, Z0, Z5")
	asmarch.EmitOp(e, asmamd64.OperationVexShiftRightLogicalPackedWords, "$4, Z5, Z6")
	asmarch.EmitOp(e, asmarch.OperationEvexBitwiseAndPackedDoublewords, "Z11, Z6, Z6")
	asmarch.EmitOp(e, asmamd64.OperationVexShufflePackedBytes, "Z6, Z8, Z6")
	asmarch.EmitOp(e, asmarch.OperationEvexBitwiseAndPackedDoublewords, "Z11, Z5, Z5")
	asmarch.EmitOp(e, asmamd64.OperationVexShufflePackedBytes, "Z5, Z9, Z5")
	asmarch.EmitOp(e, asmarch.OperationEvexBitwiseAndPackedDoublewords, "Z5, Z6, Z6")
	asmarch.EmitOp(e, asmamd64.OperationVexShiftRightLogicalPackedWords, "$4, Z0, Z5")
	asmarch.EmitOp(e, asmarch.OperationEvexBitwiseAndPackedDoublewords, "Z11, Z5, Z5")
	asmarch.EmitOp(e, asmamd64.OperationVexShufflePackedBytes, "Z5, Z10, Z5")
	asmarch.EmitOp(e, asmarch.OperationEvexBitwiseAndPackedDoublewords, "Z5, Z6, Z6")
	asmarch.EmitOp(e, asmarch.OperationVexAlignRightPacked, "$14, Z4, Z0, Z5")
	asmarch.EmitOp(e, asmarch.OperationVexAlignRightPacked, "$13, Z4, Z0, Z7")
	asmarch.EmitOp(e, asmarch.OperationVexSubtractUnsignedSaturatePackedBytes, "Z12, Z5, Z5")
	asmarch.EmitOp(e, asmarch.OperationVexSubtractUnsignedSaturatePackedBytes, "Z13, Z7, Z7")
	asmarch.EmitOp(e, asmarch.OperationEvexBitwiseOrPackedDoublewords, "Z7, Z5, Z5")
	asmarch.EmitOp(e, asmamd64.OperationVexCompareGreaterSignedPackedBytes, "Z16, Z5, K1")
	asmarch.EmitOp(e, asmarch.OperationEvexBlendMaskedBytes, "Z15, Z16, K1, Z5")
	asmarch.EmitOp(e, asmamd64.OperationEvexBitwiseXorPackedDoublewords, "Z5, Z6, Z6")
	asmarch.EmitOp(e, asmarch.OperationEvexBitwiseOrPackedDoublewords, "Z6, Z3, Z3")
	asmarch.EmitOp(e, asmarch.OperationEvexMoveAlignedQuadwords, "Z0, Z1")
	asmarch.EmitOp(e, asmarch.OperationVexSubtractUnsignedSaturatePackedBytes, "Z14, Z0, Z2")
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, argCX64)
	asmarch.EmitOp(e, asmamd64.OperationJumpIfAboveOrEqual, utf8LabelLoop)
}

// emitUTF8InitAVX512 emits the AVX-512BW lookup-table loads and state reset for UTF-8.
//
// Takes e (*asmgen.Emitter) which receives the initialisation instructions.
func emitUTF8InitAVX512(e *asmgen.Emitter) {
	emitUTF8InitAMD64(e, utf8InitAMD64Spec{
		prefix:           "Z",
		xorOp:            asmamd64.OperationEvexBitwiseXorPackedDoublewords,
		broadcastOp:      asmarch.OperationEvexBroadcastInteger32x4,
		incompleteLoad:   asmarch.OperationEvexMoveUnalignedBytes,
		incompleteSymbol: "utf8Incomplete64<>",
		cmpCX:            argCX64,
	})
}

// emitUTF8TailAVX512 emits the zero-padded 64-byte tail handler and result reduction.
//
// Takes e (*asmgen.Emitter) which receives the tail and epilogue instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitUTF8TailAVX512(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	e.Label(utf8LabelTailCheck)
	asmarch.EmitOp(e, asmamd64.OperationTest64Bits, "CX, CX")
	asmarch.EmitOp(e, asmamd64.OperationJumpIfZero, utf8LabelDone)

	e.Label(utf8LabelTail)
	asmarch.EmitOp(e, asmarch.OperationEvexMoveUnalignedBytes, "Z16, 0(SP)")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "0(SP), DI")
	emitUTF8TailCopyStepsAMD64(e, []amd64TailCopyStep{
		{"", "tail_copy_16", asmamd64.OperationVexMoveUnalignedInteger, "Y4", utf8TailCopy32, true},
		{"tail_copy_16", "tail_copy_8", asmamd64.OperationVexMoveUnalignedInteger, "X4", utf8TailCopy16, true},
		{"tail_copy_8", utf8LabelTailCopy4, asmamd64.OperationMove64Bits, regAX, utf8TailCopy8, true},
		{utf8LabelTailCopy4, utf8LabelTailCopy2, asmamd64.OperationMove32Bits, regAX, utf8TailCopy4, true},
		{utf8LabelTailCopy2, utf8LabelTailCopy1, asmamd64.OperationMove16Bits, regAX, 2, true},
		{utf8LabelTailCopy1, utf8LabelTailRun, asmamd64.OperationMove8Bits, regAX, 1, false},
	})
	e.Label(utf8LabelTailRun)
	asmarch.EmitOp(e, asmarch.OperationEvexMoveUnalignedBytes, "0(SP), Z0")
	asmarch.EmitOp(e, asmamd64.OperationBitwiseXor64Bits, "CX, CX")
	asmarch.EmitOp(e, asmamd64.OperationJump, utf8LabelChunkCheck)

	e.Label(utf8LabelDone)
	asmarch.EmitOp(e, asmarch.OperationEvexBitwiseOrPackedDoublewords, "Z2, Z3, Z3")
	asmarch.EmitOp(e, asmarch.OperationEvexCompareUnsignedPackedBytes, "$4, Z16, Z3, K1")
	asmarch.EmitOp(e, asmarch.OperationEvexOrTestOpmask64Bits, "K1, K1")
	asmarch.EmitOp(e, asmamd64.OperationSetIfEqual, asmarch.SlotOperand(e, utf8ValidateSignature, slotValid))
	asmarch.EmitOp(e, asmamd64.OperationMove8Bits, "$0, "+asmarch.SlotOperand(e, utf8ValidateSignature, slotAllASCII))
	asmarch.EmitOp(e, asmamd64.OperationVexZeroUpper, "")
	arch.Return(e)
}
