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
	// transposeBaseName names the generated matrix transpose assembly files.
	transposeBaseName = "asm_transpose"

	// transposeTileBytes is the 16-byte side length of a full SIMD transpose tile.
	transposeTileBytes = 16

	// transposeHalfTile is the 8-row or 8-column count of a half tile.
	transposeHalfTile = 8

	// transposeQuadGroups counts the four pairs per 8-register AVX2 unpack stage.
	transposeQuadGroups = 4

	// transposeWordGroups counts the two 4-register groups in the AVX2 word unpack stage.
	transposeWordGroups = 2

	// transposeTileShift is log2(16), scaling row or column strides by one full tile.
	transposeTileShift = 4

	// transposeRowLoop labels the outer row-tile loop.
	transposeRowLoop = "rowLoop"

	// transposeColLoop labels the inner column-tile loop.
	transposeColLoop = "colLoop"

	// transposeDone labels the return block of each transpose kernel.
	transposeDone = "done"

	// transposePermuteImm swaps the middle two 64-bit quadwords in a YMM register.
	transposePermuteImm = "$0xD8"

	// premiseRowsMin requires at least eight rows for 8x16 strips.
	premiseRowsMin = "rows_min rows >= 8"

	// premiseRowsBound caps rows to keep 64-bit stride arithmetic well within v1 wire limits.
	premiseRowsBound = "rows_bound rows <= 0x10000000"

	// premiseColsMin requires at least eight columns for 16x8 strips.
	premiseColsMin = "cols_min columns >= 8"

	// premiseColsBound caps columns to keep stride arithmetic within 16 bits.
	premiseColsBound = "cols_bound columns <= 0x10000"

	// premiseOutputFits requires output_len to cover the full transposed matrix.
	premiseOutputFits = "output_fits output_len >= rows * columns"

	// premiseInputFits requires input_len to cover the full input matrix.
	premiseInputFits = "input_fits input_len >= rows * columns"

	// premiseOutputStrip16x8 requires output_len to cover an 8-column strip of all rows.
	premiseOutputStrip16x8 = "output_fits output_len >= 8 * rows"

	// premiseOutputStrip8x16 requires output_len to cover an 8-row strip across columns.
	premiseOutputStrip8x16 = "output_fits output_len >= (columns - 1) * rows + 8"

	// premiseInputStrip8x16 requires input_len to cover 8 full rows.
	premiseInputStrip8x16 = "input_fits input_len >= 8 * columns"

	// premiseOutputStrip16x32 requires output_len to cover a 16-row strip across columns.
	premiseOutputStrip16x32 = "output_fits output_len >= (columns - 1) * rows + 16"

	// premiseInputStrip16x32 requires input_len to cover 16 full rows.
	premiseInputStrip16x32 = "input_fits input_len >= 16 * columns"

	// premiseOutputNoWrap guarantees the output slice address does not wrap.
	premiseOutputNoWrap = "output_no_wrap output_base + output_len >= output_base"

	// premiseInputNoWrap guarantees the input slice address does not wrap.
	premiseInputNoWrap = "input_no_wrap input_base + input_len >= input_base"

	// transposeWrites names the output slice written by every transpose kernel.
	transposeWrites = "range(output_base, output_len)"

	// transposeAlias requires output and input buffers to be disjoint.
	transposeAlias = "disjoint(output_base, output_len, input_base, input_len)"

	// argAdvanceRowAX advances the amd64 row pointer AX by column stride R9.
	argAdvanceRowAX = "R9, AX"

	// fmtVectorTriple formats a three-operand XMM or YMM unpack instruction.
	fmtVectorTriple = "%s%d, %s%d, %s%d"

	// fmtYMMTriple formats a three-operand YMM unpack instruction.
	fmtYMMTriple = "Y%d, Y%d, Y%d"
)

// neonZipStage describes one radix-2 VZIP1/VZIP2 pass of the 16x16 NEON transpose.
type neonZipStage struct {
	// arrangement names the NEON lane view ("B16", "H8", "S4" or "D2").
	arrangement string

	// stride gives the register index distance between paired inputs.
	stride int

	// sourceBase is the first input vector register index (0 or 16).
	sourceBase int

	// destBase is the first output vector register index (16 or 0).
	destBase int
}

var (
	// transpose16x16Contract states the Go ABI0 contract for 16x16 tile transposes.
	transpose16x16Contract = asmarch.RocqContract{
		Premises:   []string{premiseRowsBound, premiseColsBound, premiseOutputFits, premiseInputFits, premiseOutputNoWrap, premiseInputNoWrap},
		Writes:     transposeWrites,
		Alias:      transposeAlias,
		Terminates: true,
	}

	// transpose16x8Contract states the Go ABI0 contract for 16x8 strip transposes.
	transpose16x8Contract = asmarch.RocqContract{
		Premises:   []string{premiseRowsBound, premiseColsMin, premiseColsBound, premiseOutputStrip16x8, premiseOutputNoWrap, premiseInputNoWrap},
		Writes:     transposeWrites,
		Alias:      transposeAlias,
		Terminates: true,
	}

	// transpose16x32Contract states the Go ABI0 contract for 16x32 strip transposes.
	transpose16x32Contract = asmarch.RocqContract{
		Premises:   []string{premiseRowsMin16, premiseRowsBound, premiseColsBound, premiseOutputStrip16x32, premiseInputStrip16x32, premiseOutputNoWrap, premiseInputNoWrap},
		Writes:     transposeWrites,
		Alias:      transposeAlias,
		Terminates: true,
	}

	// transpose8x16Contract states the Go ABI0 contract for 8x16 strip transposes.
	transpose8x16Contract = asmarch.RocqContract{
		Premises:   []string{premiseRowsMin, premiseRowsBound, premiseColsBound, premiseOutputStrip8x16, premiseInputStrip8x16, premiseOutputNoWrap, premiseInputNoWrap},
		Writes:     transposeWrites,
		Alias:      transposeAlias,
		Terminates: true,
	}

	// neonTransposeStages lists the four radix-2 zip passes for a 16x16 byte tile.
	neonTransposeStages = [...]neonZipStage{
		{arrangement: "B16", stride: 1, sourceBase: 0, destBase: transposeTileBytes},
		{arrangement: "H8", stride: 2, sourceBase: transposeTileBytes, destBase: 0},
		{arrangement: "S4", stride: transposeQuadGroups, sourceBase: 0, destBase: transposeTileBytes},
		{arrangement: "D2", stride: transposeHalfTile, sourceBase: transposeTileBytes, destBase: 0},
	}
)

// transposeFileGroup defines zstd/asm_transpose_amd64.s and zstd/asm_transpose_arm64.s.
//
// Returns asmgen.FileGroup[Port] holding the transpose kernels.
func transposeFileGroup() asmgen.FileGroup[Port] {
	tileFrame := asmarch.MustFrameSize(transposeSignature, 0)
	return asmgen.FileGroup[Port]{
		BaseName:        transposeBaseName,
		OutputDir:       zstdOutputDir,
		BuildConstraint: asmarch.NativeConstraint,
		Includes:        asmarch.StandardIncludes,
		Handlers: []asmgen.HandlerDefinition[Port]{
			asmarch.KernelHandler("transpose16x16AVX2", "transpose16x16AVX2 transposes all full 16x16 byte tiles using AVX2 registers.", tileFrame, asmarch.OnlyAMD64, transpose16x16Contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitTranspose16x16(e) }),
			asmarch.KernelHandler("transpose16x8AVX2", "transpose16x8AVX2 transposes one 8-column strip in 16-row blocks.", tileFrame, asmarch.OnlyAMD64, transpose16x8Contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitTranspose16x8(e) }),
			asmarch.KernelHandler("transpose8x16AVX2", "transpose8x16AVX2 transposes one 8-row strip in 16-column blocks.", tileFrame, asmarch.OnlyAMD64, transpose8x16Contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitTranspose8x16(e) }),
			asmarch.KernelHandler(
				"transpose32x16AVX512",
				"transpose32x16AVX512 transposes all full 32x16 byte tiles using AVX-512BW registers.",
				tileFrame, asmarch.OnlyAMD64, transpose16x16Contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitTranspose32x16AVX512(e) },
			),
			asmarch.KernelHandler(
				"transpose16x32AVX512",
				"transpose16x32AVX512 transposes one 16-row strip in 32-column blocks using AVX-512BW registers.",
				tileFrame, asmarch.OnlyAMD64, transpose16x32Contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitTranspose16x32AVX512(e) },
			),
			asmarch.KernelHandler("transpose16x16NEON", "transpose16x16NEON transposes all full 16x16 byte tiles using NEON registers.", tileFrame, asmarch.OnlyARM64, transpose16x16Contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitTranspose16x16(e) }),
		},
	}
}

// emitTranspose16x16AVX2 emits the AVX2 kernel for all full 16x16 byte tiles.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitTranspose16x16AVX2(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	emitTransposePrologueAMD64(e)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R8, R10")
	asmarch.EmitOp(e, asmamd64.OperationBitwiseAnd64Bits, fmt.Sprintf("$-%d, R10", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfZero, transposeDone)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R9, R11")
	asmarch.EmitOp(e, asmamd64.OperationBitwiseAnd64Bits, fmt.Sprintf("$-%d, R11", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfZero, transposeDone)

	e.Label(transposeRowLoop)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R11, R12")
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "SI, R13")
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "DI, R15")

	e.Label(transposeColLoop)
	e.IndentedComment("Each Y register pairs row k with row k+8 in separate 128-bit lanes.")
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R13, AX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(AX)(R9*8), BX")
	for index := range transposeHalfTile {
		asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, fmt.Sprintf("(AX), X%d", index))
		asmarch.EmitOp(e, asmamd64.OperationVexInsertInteger128, fmt.Sprintf("$1, (BX), Y%d, Y%d", index, index))
		if index < transposeHalfTile-1 {
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, argAdvanceRowAX)
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R9, BX")
		}
	}

	emitAVX2UnpackFull(e, "Y")

	e.Blank()
	e.IndentedComment("Swapping the middle 64-bit words joins the two halves of each column.")
	emitAVX2PermuteColumns(e, transposeHalfTile)

	e.Blank()
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R15, DX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(DX)(R8*1), CX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(R8)(R8*1), AX")
	emitAVX2StorePairs(e, transposeHalfTile, "AX")

	e.Blank()
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, fmt.Sprintf("$%d, R13", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R8, AX")
	asmarch.EmitOp(e, asmamd64.OperationShiftLeft64Bits, fmt.Sprintf("$%d, AX", transposeTileShift))
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "AX, R15")
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, fmt.Sprintf("$%d, R12", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfNotZero, transposeColLoop)

	e.Blank()
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R9, AX")
	asmarch.EmitOp(e, asmamd64.OperationShiftLeft64Bits, fmt.Sprintf("$%d, AX", transposeTileShift))
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "AX, SI")
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, fmt.Sprintf("$%d, DI", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, fmt.Sprintf("$%d, R10", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfNotZero, transposeRowLoop)

	emitTransposeEpilogueAMD64(e, arch)
}

// emitTranspose16x8AVX2 emits the AVX2 kernel for an 8-column strip in 16-row blocks.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitTranspose16x8AVX2(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	emitTransposePrologueAMD64(e)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R8, R10")
	asmarch.EmitOp(e, asmamd64.OperationBitwiseAnd64Bits, fmt.Sprintf("$-%d, R10", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfZero, transposeDone)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R9, R11")
	asmarch.EmitOp(e, asmamd64.OperationShiftLeft64Bits, fmt.Sprintf("$%d, R11", transposeTileShift))
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(R8)(R8*1), R12")

	e.Label(transposeRowLoop)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "SI, AX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(AX)(R9*8), BX")
	for index := range transposeHalfTile {
		asmarch.EmitOp(e, asmarch.OperationVexMove64Bits, fmt.Sprintf("(AX), X%d", index))
		asmarch.EmitOp(e, asmarch.OperationVexMove64Bits, "(BX), X8")
		asmarch.EmitOp(e, asmamd64.OperationVexInsertInteger128, fmt.Sprintf("$1, X8, Y%d, Y%d", index, index))
		if index < transposeHalfTile-1 {
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, argAdvanceRowAX)
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R9, BX")
		}
	}

	emitAVX2UnpackHalf(e)

	e.Blank()
	emitAVX2PermuteColumns(e, transposeQuadGroups)

	e.Blank()
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "DI, DX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(DX)(R8*1), CX")
	emitAVX2StorePairs(e, transposeQuadGroups, "R12")

	e.Blank()
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R11, SI")
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, fmt.Sprintf("$%d, DI", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, fmt.Sprintf("$%d, R10", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfNotZero, transposeRowLoop)

	emitTransposeEpilogueAMD64(e, arch)
}

// emitTranspose8x16AVX2 emits the AVX2 kernel for an 8-row strip in 16-column blocks.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitTranspose8x16AVX2(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	emitTransposePrologueAMD64(e)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R9, R10")
	asmarch.EmitOp(e, asmamd64.OperationBitwiseAnd64Bits, fmt.Sprintf("$-%d, R10", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfZero, transposeDone)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R8, R11")
	asmarch.EmitOp(e, asmamd64.OperationShiftLeft64Bits, fmt.Sprintf("$%d, R11", transposeTileShift))
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(R8)(R8*1), R12")

	e.Label(transposeColLoop)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "SI, AX")
	for index := range transposeHalfTile {
		asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, fmt.Sprintf("(AX), X%d", index))
		if index < transposeHalfTile-1 {
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, argAdvanceRowAX)
		}
	}

	emitAVX2UnpackFull(e, "X")

	e.Blank()
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "DI, DX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(DX)(R8*1), CX")
	for index := range transposeHalfTile {
		reg := transposeHalfTile + index
		asmarch.EmitOp(e, asmarch.OperationVexMove64Bits, fmt.Sprintf("X%d, (DX)", reg))
		asmarch.EmitOp(e, asmarch.OperationVexUnpackHighPackedQuadwords, fmt.Sprintf("X%d, X%d, X0", reg, reg))
		asmarch.EmitOp(e, asmarch.OperationVexMove64Bits, "X0, (CX)")
		if index < transposeHalfTile-1 {
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R12, DX")
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R12, CX")
		}
	}

	e.Blank()
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, fmt.Sprintf("$%d, SI", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R11, DI")
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, fmt.Sprintf("$%d, R10", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfNotZero, transposeColLoop)

	emitTransposeEpilogueAMD64(e, arch)
}

// emitTransposePrologueAMD64 loads output_base, input_base, rows and columns into DI, SI,
// R8 and R9.
//
// Takes e (*asmgen.Emitter) which receives the argument loads.
func emitTransposePrologueAMD64(e *asmgen.Emitter) {
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, transposeSignature, "output_base")+", DI")
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, transposeSignature, "input_base")+", SI")
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, transposeSignature, "rows")+", R8")
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, transposeSignature, "columns")+", R9")
}

// emitTransposeEpilogueAMD64 emits the done label, VZEROUPPER and RET on amd64.
//
// Takes e (*asmgen.Emitter) which receives the epilogue instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitTransposeEpilogueAMD64(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	e.Label(transposeDone)
	asmarch.EmitOp(e, asmamd64.OperationVexZeroUpper, "")
	arch.Return(e)
}

// emitAVX2UnpackFull emits the three-stage byte, word and dword unpack butterfly on
// registers 0..7 -> 8..15 using either "Y" (16x16) or "X" (8x16) registers.
//
// Takes e (*asmgen.Emitter) which receives the unpack instructions.
// Takes prefix (string) which selects "Y" or "X" registers.
func emitAVX2UnpackFull(e *asmgen.Emitter, prefix string) {
	e.Blank()
	for index := range transposeQuadGroups {
		low := 2 * index
		high := low + 1
		dst := transposeHalfTile + 2*index
		asmarch.EmitOp(e, asmarch.OperationVexUnpackLowPackedBytes, fmt.Sprintf(fmtVectorTriple, prefix, high, prefix, low, prefix, dst))
		asmarch.EmitOp(e, asmarch.OperationVexUnpackHighPackedBytes, fmt.Sprintf(fmtVectorTriple, prefix, high, prefix, low, prefix, dst+1))
	}

	e.Blank()
	for group := range transposeWordGroups {
		base := transposeHalfTile + transposeQuadGroups*group
		for pair := range transposeWordGroups {
			low := base + pair
			high := base + transposeWordGroups + pair
			dst := transposeQuadGroups*group + 2*pair
			asmarch.EmitOp(e, asmarch.OperationVexUnpackLowPackedWords, fmt.Sprintf(fmtVectorTriple, prefix, high, prefix, low, prefix, dst))
			asmarch.EmitOp(e, asmarch.OperationVexUnpackHighPackedWords, fmt.Sprintf(fmtVectorTriple, prefix, high, prefix, low, prefix, dst+1))
		}
	}

	e.Blank()
	for index := range transposeQuadGroups {
		dst := transposeHalfTile + 2*index
		asmarch.EmitOp(e, asmarch.OperationVexUnpackLowPackedDoublewords, fmt.Sprintf(fmtVectorTriple, prefix, index+transposeQuadGroups, prefix, index, prefix, dst))
		asmarch.EmitOp(e, asmarch.OperationVexUnpackHighPackedDoublewords, fmt.Sprintf(fmtVectorTriple, prefix, index+transposeQuadGroups, prefix, index, prefix, dst+1))
	}
}

// emitAVX2UnpackHalf emits the low-half byte, word and dword unpack stages for 16x8
// strips, leaving the four partially transposed YMM vectors in Y8..Y11.
//
// Takes e (*asmgen.Emitter) which receives the unpack instructions.
func emitAVX2UnpackHalf(e *asmgen.Emitter) {
	e.Blank()
	for index := range transposeQuadGroups {
		low := 2 * index
		asmarch.EmitOp(e, asmarch.OperationVexUnpackLowPackedBytes, fmt.Sprintf(fmtYMMTriple, low+1, low, transposeHalfTile+2*index))
	}

	e.Blank()
	for group := range transposeWordGroups {
		low := transposeHalfTile + transposeQuadGroups*group
		high := low + transposeWordGroups
		dst := transposeQuadGroups * group
		asmarch.EmitOp(e, asmarch.OperationVexUnpackLowPackedWords, fmt.Sprintf(fmtYMMTriple, high, low, dst))
		asmarch.EmitOp(e, asmarch.OperationVexUnpackHighPackedWords, fmt.Sprintf(fmtYMMTriple, high, low, dst+1))
	}

	e.Blank()
	for index := range transposeWordGroups {
		dst := transposeHalfTile + 2*index
		asmarch.EmitOp(e, asmarch.OperationVexUnpackLowPackedDoublewords, fmt.Sprintf(fmtYMMTriple, index+transposeQuadGroups, index, dst))
		asmarch.EmitOp(e, asmarch.OperationVexUnpackHighPackedDoublewords, fmt.Sprintf(fmtYMMTriple, index+transposeQuadGroups, index, dst+1))
	}
}

// emitAVX2PermuteColumns joins the two 8-byte halves of each column via VPERMQ $0xD8.
//
// Takes e (*asmgen.Emitter) which receives the permute instructions.
// Takes count (int) which is 8 for 16x16 tiles or 4 for 16x8 strips.
func emitAVX2PermuteColumns(e *asmgen.Emitter, count int) {
	for index := range count {
		asmarch.EmitOp(e, asmamd64.OperationVexPermuteQuadwords,
			fmt.Sprintf("%s, Y%d, Y%d", transposePermuteImm, transposeHalfTile+index, index))
	}
}

// emitAVX2StorePairs writes count YMM registers as pairs of 16-byte output rows.
//
// Takes e (*asmgen.Emitter) which receives the store instructions.
// Takes count (int) which counts the YMM registers to store.
// Takes strideReg (string) which holds 2*rows for advancing DX and CX.
func emitAVX2StorePairs(e *asmgen.Emitter, count int, strideReg string) {
	for index := range count {
		asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, fmt.Sprintf("X%d, (DX)", index))
		asmarch.EmitOp(e, asmamd64.OperationVexExtractInteger128, fmt.Sprintf("$1, Y%d, (CX)", index))
		if index < count-1 {
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, strideReg+", DX")
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, strideReg+", CX")
		}
	}
}

// emitTranspose16x16NEON emits the ARM64 NEON kernel for all full 16x16 byte tiles.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes arch (*corearm64.ARM64Arch) which supplies the arm64 return instruction.
func emitTranspose16x16NEON(e *asmgen.Emitter, arch *corearm64.ARM64Arch) {
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, asmarch.SlotOperand(e, transposeSignature, "output_base")+", R0")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, asmarch.SlotOperand(e, transposeSignature, "input_base")+", R1")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, asmarch.SlotOperand(e, transposeSignature, "rows")+", R2")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, asmarch.SlotOperand(e, transposeSignature, "columns")+", R3")
	asmarch.EmitOp(e, asmarm64.OperationBitwiseAnd, fmt.Sprintf("$-%d, R2, R4", transposeTileBytes))
	asmarch.EmitOp(e, asmarm64.OperationCompareAndBranchIfZero, "R4, "+transposeDone)
	asmarch.EmitOp(e, asmarm64.OperationBitwiseAnd, fmt.Sprintf("$-%d, R3, R5", transposeTileBytes))
	asmarch.EmitOp(e, asmarm64.OperationCompareAndBranchIfZero, "R5, "+transposeDone)
	asmarch.EmitOp(e, asmarm64.OperationLogicalShiftLeft, fmt.Sprintf("$%d, R2, R10", transposeTileShift))
	asmarch.EmitOp(e, asmarm64.OperationLogicalShiftLeft, fmt.Sprintf("$%d, R3, R11", transposeTileShift))

	e.Label(transposeRowLoop)
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "R5, R6")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "R1, R7")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "R0, R8")

	e.Label(transposeColLoop)
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "R7, R9")
	emitNEONStridedTileIO(e, true, "R3")

	for _, stage := range neonTransposeStages {
		e.Blank()
		emitNEONZipStage(e, stage)
	}

	e.Blank()
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "R8, R9")
	emitNEONStridedTileIO(e, false, "R2")

	e.Blank()
	asmarch.EmitOp(e, asmarm64.OperationAdd, fmt.Sprintf("$%d, R7", transposeTileBytes))
	asmarch.EmitOp(e, asmarm64.OperationAdd, "R10, R8")
	asmarch.EmitOp(e, asmarm64.OperationSubtract, fmt.Sprintf("$%d, R6", transposeTileBytes))
	asmarch.EmitOp(e, asmarm64.OperationCompareAndBranchIfNotZero, "R6, "+transposeColLoop)

	e.Blank()
	asmarch.EmitOp(e, asmarm64.OperationAdd, "R11, R1")
	asmarch.EmitOp(e, asmarm64.OperationAdd, fmt.Sprintf("$%d, R0", transposeTileBytes))
	asmarch.EmitOp(e, asmarm64.OperationSubtract, fmt.Sprintf("$%d, R4", transposeTileBytes))
	asmarch.EmitOp(e, asmarm64.OperationCompareAndBranchIfNotZero, "R4, "+transposeRowLoop)

	e.Label(transposeDone)
	arch.Return(e)
}

// emitNEONStridedTileIO loads or stores V0..V15 through R9 with stride strideReg.
//
// Takes e (*asmgen.Emitter) which receives the vector memory instructions.
// Takes load (bool) which selects VLD1 when true or VST1 when false.
// Takes strideReg (string) which names the row-stride register (R3 or R2).
func emitNEONStridedTileIO(e *asmgen.Emitter, load bool, strideReg string) {
	for index := range transposeTileBytes {
		if load {
			asmarch.EmitOp(e, asmarm64.OperationVectorLoadSingle, fmt.Sprintf("(R9), [V%d.B16]", index))
		} else {
			asmarch.EmitOp(e, asmarm64.OperationVectorStoreSingle, fmt.Sprintf("[V%d.B16], (R9)", index))
		}
		if index < transposeTileBytes-1 {
			asmarch.EmitOp(e, asmarm64.OperationAdd, strideReg+", R9")
		}
	}
}

// emitNEONZipStage emits one radix-2 VZIP1/VZIP2 pass across all 16 NEON registers.
//
// Takes e (*asmgen.Emitter) which receives the zip instructions.
// Takes stage (neonZipStage) which specifies the lane arrangement, stride and banks.
func emitNEONZipStage(e *asmgen.Emitter, stage neonZipStage) {
	blockSize := 2 * stage.stride
	for block := 0; block < transposeTileBytes; block += blockSize {
		for offset := range stage.stride {
			first := stage.sourceBase + block + offset
			second := first + stage.stride
			dst := stage.destBase + block + 2*offset
			asmarch.EmitOp(e, asmarm64.OperationVectorZipLow,
				fmt.Sprintf("V%d.%s, V%d.%s, V%d.%s", second, stage.arrangement, first, stage.arrangement, dst, stage.arrangement))
			asmarch.EmitOp(e, asmarm64.OperationVectorZipHigh,
				fmt.Sprintf("V%d.%s, V%d.%s, V%d.%s", second, stage.arrangement, first, stage.arrangement, dst+1, stage.arrangement))
		}
	}
}
