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
	"piko.sh/asmgen/asmarm64"
	corearm64 "piko.sh/asmgen/asmgen_arch_arm64"

	"piko.sh/periwinkle/cmd/asmgen/internal/asmarch"
)

const (
	// neonVectors counts the independent maxima in a 96-byte block.
	neonVectors = wordMaskBits / asmarch.NEONLanes

	// neonLoadStart identifies the first temporary register for each block.
	neonLoadStart = 16
)

// emitWordMasksNEON reduces each word position to its unsigned maximum across complete
// blocks.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes arch (*corearm64.ARM64Arch) which supplies the arm64 return instruction.
func emitWordMasksNEON(e *asmgen.Emitter, arch *corearm64.ARM64Arch) {
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, asmarch.SlotOperand(e, wordMasksSignature, "table_base")+", R0")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, asmarch.SlotOperand(e, wordMasksSignature, "table_len")+", R1")
	asmarch.EmitOp(e, asmarm64.OperationMove32BitsUnsigned, asmarch.SlotOperand(e, wordMasksSignature, "limit")+", R2")
	asmarch.EmitOp(e, asmarm64.OperationVectorDuplicate, "R2, V6.S4")
	for index := range neonVectors {
		asmarch.EmitOp(e, asmarm64.OperationVectorMoveImmediate, fmt.Sprintf("$0, V%d.B16", index))
	}
	asmarch.EmitOp(e, asmarm64.OperationCompare, "$96, R1")
	asmarch.EmitOp(e, asmarm64.OperationBranchIfLower, "compare")
	e.Label("loop")
	asmarch.EmitOp(e, asmarm64.OperationVectorLoadSingle+asmarch.PostIncrementSuffix, "48(R0), [V16.S4, V17.S4, V18.S4]")
	asmarch.EmitOp(e, asmarm64.OperationVectorLoadSingle+asmarch.PostIncrementSuffix, "48(R0), [V19.S4, V20.S4, V21.S4]")
	for index := range neonVectors {
		asmarch.EmitOp(e, asmarm64.OperationVectorUnsignedMaximum,
			fmt.Sprintf("V%d.S4, V%d.S4, V%d.S4", neonLoadStart+index, index, index))
	}
	asmarch.EmitOp(e, asmarm64.OperationSubtract, "$96, R1")
	asmarch.EmitOp(e, asmarm64.OperationCompare, "$96, R1")
	asmarch.EmitOp(e, asmarm64.OperationBranchIfHigherOrSame, "loop")

	e.Label("compare")
	e.IndentedComment("Each lane contributes one distinct bit to the 24-bit mask.")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "$0x0000000200000001, R3")
	asmarch.EmitOp(e, asmarm64.OperationVectorMove, "R3, V7.D[0]")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "$0x0000000800000004, R3")
	asmarch.EmitOp(e, asmarm64.OperationVectorMove, "R3, V7.D[1]")
	for index := range neonVectors {
		within := neonLoadStart + index
		asmarch.EmitOp(e, asmarm64.OperationVectorCompareUnsignedHigherOrSame, fmt.Sprintf("V%d.S4, V6.S4, V%d.S4", index, within))
		asmarch.EmitOp(e, asmarm64.OperationVectorCompareEqual, fmt.Sprintf("$0, V%d.S4, V%d.S4", index, index))
		asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseAnd, fmt.Sprintf("V7.B16, V%d.B16, V%d.B16", within, within))
		asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseAnd, fmt.Sprintf("V7.B16, V%d.B16, V%d.B16", index, index))
		if index < neonVectors-1 {
			asmarch.EmitOp(e, asmarm64.OperationVectorShiftLeftImmediate, "$4, V7.S4, V7.S4")
		}
	}
	emitNEONMask(e, neonLoadStart, asmarch.SlotOperand(e, wordMasksSignature, "within"))
	emitNEONMask(e, 0, asmarch.SlotOperand(e, wordMasksSignature, "zero"))
	arch.Return(e)
}

// emitNEONMask combines the disjoint bits from six vectors into one result.
//
// Takes e (*asmgen.Emitter) which receives the reduction instructions.
// Takes first (int) which identifies the first vector register.
// Takes result (string) which names the return slot.
func emitNEONMask(e *asmgen.Emitter, first int, result string) {
	for distance := 1; distance < neonVectors; distance *= 2 {
		for index := first; index+distance < first+neonVectors; index += distance * 2 {
			asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseOr,
				fmt.Sprintf("V%d.B16, V%d.B16, V%d.B16", index+distance, index, index))
		}
	}
	asmarch.EmitOp(e, asmarm64.OperationVectorAddAcross, fmt.Sprintf("V%d.S4, V%d", first, first))
	asmarch.EmitOp(e, asmarm64.OperationVectorMove, fmt.Sprintf("V%d.S[0], R3", first))
	asmarch.EmitOp(e, asmarm64.OperationMove32Bits, "R3, "+result)
}
