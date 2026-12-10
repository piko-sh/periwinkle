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
	coreamd64 "piko.sh/asmgen/asmgen_arch_amd64"

	"piko.sh/periwinkle/cmd/asmgen/internal/asmarch"
)

const (
	// transposeWideTileBytes is the 32-byte dimension of an AVX-512 tile.
	transposeWideTileBytes = 32

	// transposeWideTileShift is log2(32), scaling strides by 32 rows or columns.
	transposeWideTileShift = 5

	// transposeReadOnlyFlags marks read-only permutation index tables.
	transposeReadOnlyFlags = "RODATA|NOPTR"

	// premiseRowsMin16 requires at least sixteen rows for 16x32 strips.
	premiseRowsMin16 = "rows_min rows >= 16"
)

var (
	// transposePerm32x16Words gathers four 8-byte row quarters per column into two YMM
	// halves.
	transposePerm32x16Words = []uint64{0, 2, 4, 6, 1, 3, 5, 7}

	// transposePerm16x32Words joins 8-byte row halves for four columns across ZMM lanes.
	transposePerm16x32Words = []uint64{0, 4, 1, 5, 2, 6, 3, 7}
)

// emitTranspose32x16AVX512 emits the AVX-512BW kernel for all full 32x16 byte tiles.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitTranspose32x16AVX512(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	emitTransposePrologueAMD64(e)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R8, R10")
	asmarch.EmitOp(e, asmamd64.OperationBitwiseAnd64Bits, fmt.Sprintf("$-%d, R10", transposeWideTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfZero, transposeDone)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R9, R11")
	asmarch.EmitOp(e, asmamd64.OperationBitwiseAnd64Bits, fmt.Sprintf("$-%d, R11", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfZero, transposeDone)
	asmarch.EmitOp(e, asmarch.OperationEvexMoveUnalignedQuadwords, "transposePerm32x16<>(SB), Z16")

	e.Label(transposeRowLoop)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R11, R12")
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "SI, R13")
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "DI, R15")

	e.Label(transposeColLoop)
	e.IndentedComment("Each Z register holds rows k, k+8, k+16 and k+24 in four 128-bit lanes.")
	emitAVX512LoadFourRowBands(e, "R13")
	emitAVX2UnpackFull(e, "Z")

	e.Blank()
	emitAVX512PermuteColumns(e, transposeHalfTile, "Z16")

	e.Blank()
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R15, DX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(DX)(R8*1), CX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(R8)(R8*1), AX")
	emitAVX512StorePairs32(e, transposeHalfTile, "AX")

	e.Blank()
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, fmt.Sprintf("$%d, R13", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R8, AX")
	asmarch.EmitOp(e, asmamd64.OperationShiftLeft64Bits, fmt.Sprintf("$%d, AX", transposeTileShift))
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "AX, R15")
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, fmt.Sprintf("$%d, R12", transposeTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfNotZero, transposeColLoop)

	e.Blank()
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R9, AX")
	asmarch.EmitOp(e, asmamd64.OperationShiftLeft64Bits, fmt.Sprintf("$%d, AX", transposeWideTileShift))
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "AX, SI")
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, fmt.Sprintf("$%d, DI", transposeWideTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, fmt.Sprintf("$%d, R10", transposeWideTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfNotZero, transposeRowLoop)

	emitTransposeEpilogueAMD64(e, arch)

	e.Blank()
	e.DataTable("transposePerm32x16<>", transposeReadOnlyFlags, transposePerm32x16Words)
}

// emitTranspose16x32AVX512 emits the AVX-512BW kernel for a 16-row strip in 32-column
// blocks.
//
// Takes e (*asmgen.Emitter) which receives the instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitTranspose16x32AVX512(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	emitTransposePrologueAMD64(e)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R9, R10")
	asmarch.EmitOp(e, asmamd64.OperationBitwiseAnd64Bits, fmt.Sprintf("$-%d, R10", transposeWideTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfZero, transposeDone)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R8, R11")
	asmarch.EmitOp(e, asmamd64.OperationShiftLeft64Bits, fmt.Sprintf("$%d, R11", transposeWideTileShift))
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "R8, R12")
	asmarch.EmitOp(e, asmamd64.OperationShiftLeft64Bits, fmt.Sprintf("$%d, R12", transposeTileShift))
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(R8)(R8*1), R14")
	asmarch.EmitOp(e, asmarch.OperationEvexMoveUnalignedQuadwords, "transposePerm16x32<>(SB), Z16")

	e.Label(transposeColLoop)
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "SI, AX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(AX)(R9*8), BX")
	for index := range transposeHalfTile {
		asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, fmt.Sprintf("(AX), Y%d", index))
		asmarch.EmitOp(e, asmarch.OperationEvexInsertInteger64x4, fmt.Sprintf("$1, (BX), Z%d, Z%d", index, index))
		if index < transposeHalfTile-1 {
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, argAdvanceRowAX)
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R9, BX")
		}
	}
	emitAVX2UnpackFull(e, "Z")

	e.Blank()
	emitAVX512PermuteColumns(e, transposeHalfTile, "Z16")

	e.Blank()
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, "DI, DX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(DX)(R8*1), CX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(DX)(R12*1), AX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(CX)(R12*1), BX")
	for index := range transposeHalfTile {
		asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, fmt.Sprintf("X%d, (DX)", index))
		asmarch.EmitOp(e, asmarch.OperationEvexExtractInteger32x4, fmt.Sprintf("$1, Z%d, (CX)", index))
		asmarch.EmitOp(e, asmarch.OperationEvexExtractInteger32x4, fmt.Sprintf("$2, Z%d, (AX)", index))
		asmarch.EmitOp(e, asmarch.OperationEvexExtractInteger32x4, fmt.Sprintf("$3, Z%d, (BX)", index))
		if index < transposeHalfTile-1 {
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R14, DX")
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R14, CX")
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R14, AX")
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R14, BX")
		}
	}

	e.Blank()
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, fmt.Sprintf("$%d, SI", transposeWideTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R11, DI")
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, fmt.Sprintf("$%d, R10", transposeWideTileBytes))
	asmarch.EmitOp(e, asmamd64.OperationJumpIfNotZero, transposeColLoop)

	emitTransposeEpilogueAMD64(e, arch)

	e.Blank()
	e.DataTable("transposePerm16x32<>", transposeReadOnlyFlags, transposePerm16x32Words)
}

// emitAVX512LoadFourRowBands loads four 8-row bands of 16 bytes into Z0..Z7 from baseReg.
//
// Takes e (*asmgen.Emitter) which receives the load instructions.
// Takes baseReg (string) which holds the pointer to row 0.
func emitAVX512LoadFourRowBands(e *asmgen.Emitter, baseReg string) {
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, baseReg+", AX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(AX)(R9*8), BX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(BX)(R9*8), CX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(CX)(R9*8), DX")
	for index := range transposeHalfTile {
		asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, fmt.Sprintf("(AX), X%d", index))
		asmarch.EmitOp(e, asmamd64.OperationVexInsertInteger128, fmt.Sprintf("$1, (BX), Y%d, Y%d", index, index))
		asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "(CX), X9")
		asmarch.EmitOp(e, asmamd64.OperationVexInsertInteger128, "$1, (DX), Y9, Y9")
		asmarch.EmitOp(e, asmarch.OperationEvexInsertInteger64x4, fmt.Sprintf("$1, Y9, Z%d, Z%d", index, index))
		if index < transposeHalfTile-1 {
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, argAdvanceRowAX)
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R9, BX")
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R9, CX")
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "R9, DX")
		}
	}
}

// emitAVX512PermuteColumns reorders 64-bit quadwords in Z8..Z(8+count-1) via indexReg.
//
// Takes e (*asmgen.Emitter) which receives the permute instructions.
// Takes count (int) which is 8 for 16-column tiles.
// Takes indexReg (string) which names the ZMM register holding quadword indices.
func emitAVX512PermuteColumns(e *asmgen.Emitter, count int, indexReg string) {
	for index := range count {
		asmarch.EmitOp(e, asmamd64.OperationVexPermuteQuadwords,
			fmt.Sprintf("Z%d, %s, Z%d", transposeHalfTile+index, indexReg, index))
	}
}

// emitAVX512StorePairs32 writes count ZMM registers as pairs of 32-byte output rows.
//
// Takes e (*asmgen.Emitter) which receives the store instructions.
// Takes count (int) which counts the ZMM registers to store.
// Takes strideReg (string) which holds 2*rows for advancing DX and CX.
func emitAVX512StorePairs32(e *asmgen.Emitter, count int, strideReg string) {
	for index := range count {
		asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, fmt.Sprintf("Y%d, (DX)", index))
		asmarch.EmitOp(e, asmarch.OperationEvexExtractInteger64x4, fmt.Sprintf("$1, Z%d, (CX)", index))
		if index < count-1 {
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, strideReg+", DX")
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, strideReg+", CX")
		}
	}
}
