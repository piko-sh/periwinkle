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
	// wordMasksBaseName names the generated word-mask assembly files.
	wordMasksBaseName = "asm_word_masks"

	// vectorsPerBlock counts the independent maxima in the scan loop.
	vectorsPerBlock = 3

	// wordMaskBits counts the word positions in each returned mask.
	wordMaskBits = vectorsPerBlock * asmarch.AVX2Lanes
)

// wordMasksFileGroup defines wire/asm_word_masks_{amd64,arm64}.s.
//
// Returns asmgen.FileGroup[Port] holding the word-mask kernels.
func wordMasksFileGroup() asmgen.FileGroup[Port] {
	frameSize := asmarch.MustFrameSize(wordMasksSignature, 0)
	contract := asmarch.RocqContract{
		Premises:   []string{"table_no_wrap table_base + table_len >= table_base"},
		Writes:     asmarch.WritesNone,
		Alias:      "",
		Terminates: true,
	}
	return asmgen.FileGroup[Port]{
		BaseName:        wordMasksBaseName,
		OutputDir:       wireOutputDir,
		BuildConstraint: asmarch.NativeConstraint,
		Includes:        asmarch.StandardIncludes,
		Handlers: []asmgen.HandlerDefinition[Port]{
			asmarch.KernelHandler("wordMasksAVX2", "wordMasksAVX2 checks bounds and zero words across full 96-byte blocks.", frameSize, asmarch.OnlyAMD64, contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitWordMasks(e, asmarch.AVX2Lanes) }),
			asmarch.KernelHandler("wordMasksAVX512", "wordMasksAVX512 checks bounds and zero words across full 192-byte blocks.", frameSize, asmarch.OnlyAMD64, contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitWordMasks(e, asmarch.AVX512Lanes) }),
			asmarch.KernelHandler("wordMasksNEON", "wordMasksNEON checks bounds and zero words across full 96-byte blocks.", frameSize, asmarch.OnlyARM64, contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitWordMasks(e, asmarch.NEONLanes) }),
		},
	}
}

// emitWordMasksAVX emits the AVX2 or AVX-512 block-prefix word mask scan.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
// Takes lanes (int) which is 8 for AVX2 or 16 for AVX-512.
func emitWordMasksAVX(e *asmgen.Emitter, arch *coreamd64.AMD64Arch, lanes int) {
	vectorPrefix, xor := "Y", asmamd64.OperationVexBitwiseXorPacked
	if lanes == asmarch.AVX512Lanes {
		vectorPrefix, xor = "Z", asmamd64.OperationEvexBitwiseXorPackedDoublewords
	}
	vectorBytes := asmarch.WordBytes * lanes
	blockBytes := vectorsPerBlock * vectorBytes

	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, wordMasksSignature, "table_base")+", SI")
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, wordMasksSignature, "table_len")+", CX")
	for _, suffix := range [...]string{"0", "1", "2", "4"} {
		vector := vectorPrefix + suffix
		asmarch.EmitOp(e, xor, fmt.Sprintf("%s, %s, %s", vector, vector, vector))
	}
	asmarch.EmitOp(e, asmamd64.OperationMove32Bits, asmarch.SlotOperand(e, wordMasksSignature, "limit")+", DX")
	asmarch.EmitOp(e, asmamd64.OperationVexMove32Bits, "DX, X3")
	asmarch.EmitOp(e, asmamd64.OperationVexBroadcastDoubleword, "X3, "+vectorPrefix+"3")
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, fmt.Sprintf("CX, $%d", blockBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfBelow, "compare")

	e.Label("loop")
	for index := range vectorsPerBlock {
		vector := fmt.Sprintf("%s%d", vectorPrefix, index)
		asmarch.EmitOp(e, asmamd64.OperationVexMaximumUnsignedPackedDoublewords,
			fmt.Sprintf("%d(SI), %s, %s", vectorBytes*index, vector, vector))
	}
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, fmt.Sprintf("$%d, SI", blockBytes))
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, fmt.Sprintf("$%d, CX", blockBytes))
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, fmt.Sprintf("CX, $%d", blockBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfAboveOrEqual, "loop")

	emitComparisons(e, vectorPrefix, lanes)
	asmarch.EmitOp(e, asmamd64.OperationVexZeroUpper, "")
	asmarch.EmitOp(e, asmamd64.OperationMove32Bits, "AX, "+asmarch.SlotOperand(e, wordMasksSignature, "within"))
	asmarch.EmitOp(e, asmamd64.OperationMove32Bits, "BX, "+asmarch.SlotOperand(e, wordMasksSignature, "zero"))
	arch.Return(e)
}

// emitComparisons packs the per-lane bounds and zero checks into two masks.
//
// Takes e (*asmgen.Emitter) which receives the comparisons.
// Takes vectorPrefix (string) which selects YMM or ZMM registers.
// Takes lanes (int) which counts the words in each register.
func emitComparisons(e *asmgen.Emitter, vectorPrefix string, lanes int) {
	e.Label("compare")
	for index := vectorsPerBlock - 1; index >= 0; index-- {
		vector := fmt.Sprintf("%s%d", vectorPrefix, index)
		within, zero := "AX", "BX"
		if index < vectorsPerBlock-1 {
			within, zero = "R8", "R9"
		}
		if lanes == asmarch.AVX512Lanes {
			asmarch.EmitOp(e, asmamd64.OperationEvexCompareUnsignedPackedDoublewords, "$2, Z3, "+vector+", K1")
			asmarch.EmitOp(e, asmamd64.OperationEvexCompareUnsignedPackedDoublewords, "$0, Z4, "+vector+", K2")
			asmarch.EmitOp(e, asmamd64.OperationMoveOpmask16Bits, "K1, "+within)
			asmarch.EmitOp(e, asmamd64.OperationMoveOpmask16Bits, "K2, "+zero)
		} else {
			asmarch.EmitOp(e, asmamd64.OperationVexMinimumUnsignedPackedDoublewords, vector+", Y3, Y5")
			asmarch.EmitOp(e, asmamd64.OperationVexCompareEqualPackedDoublewords, vector+", Y5, Y5")
			asmarch.EmitOp(e, asmamd64.OperationVexCompareEqualPackedDoublewords, vector+", Y4, Y6")
			asmarch.EmitOp(e, asmamd64.OperationVexMoveMaskPackedSingles, "Y5, "+within)
			asmarch.EmitOp(e, asmamd64.OperationVexMoveMaskPackedSingles, "Y6, "+zero)
		}
		if index < vectorsPerBlock-1 {
			asmarch.EmitOp(e, asmamd64.OperationShiftLeft64Bits, fmt.Sprintf("$%d, AX", lanes))
			asmarch.EmitOp(e, asmamd64.OperationBitwiseOr64Bits, "R8, AX")
			asmarch.EmitOp(e, asmamd64.OperationShiftLeft64Bits, fmt.Sprintf("$%d, BX", lanes))
			asmarch.EmitOp(e, asmamd64.OperationBitwiseOr64Bits, "R9, BX")
		}
	}
	if lanes == asmarch.AVX512Lanes {
		e.IndentedComment("Each bit must pass in both 24-word halves of the block.")
		for _, pair := range [][2]string{{"AX", "R8"}, {"BX", "R9"}} {
			mask, upper := pair[0], pair[1]
			asmarch.EmitOp(e, asmamd64.OperationMove64Bits, mask+", "+upper)
			asmarch.EmitOp(e, asmamd64.OperationShiftRight64Bits, fmt.Sprintf("$%d, %s", wordMaskBits, upper))
			asmarch.EmitOp(e, asmamd64.OperationBitwiseAnd32Bits, upper+", "+mask)
			asmarch.EmitOp(e, asmamd64.OperationBitwiseAnd32Bits, fmt.Sprintf("$%#x, %s", (1<<wordMaskBits)-1, mask))
		}
	}
}
