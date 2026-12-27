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
	"piko.sh/asmgen/asmarm64"
	coreamd64 "piko.sh/asmgen/asmgen_arch_amd64"
	corearm64 "piko.sh/asmgen/asmgen_arch_arm64"

	"piko.sh/periwinkle/cmd/asmgen/internal/asmarch"
)

const (
	// blobOffsetsBaseName names the generated blob offset assembly files.
	blobOffsetsBaseName = "asm_blob_offsets"

	// blobOffset16Bytes gives the byte width of one 16-bit slab offset.
	blobOffset16Bytes = 2

	// blobOffsetLoop labels the scan of adjacent offset pairs.
	blobOffsetLoop = "loop"

	// blobOffsetInvalid labels the return after a failed offset check.
	blobOffsetInvalid = "invalid"

	// blobOffsetMaxOperands names the AVX2 upper-bound comparison registers.
	blobOffsetMaxOperands = "Y2, Y4, Y4"
)

// blobOffsetAMD64Spec parameterises the 16-bit and 32-bit amd64 offset scanners.
type blobOffsetAMD64Spec struct {
	// broadcast broadcasts the entry length limit into Y2 or Z2.
	broadcast string

	// evexLoad loads one 512-bit vector of offsets.
	evexLoad string

	// sub subtracts adjacent offset vectors.
	sub string

	// evexCmp compares unsigned offsets or lengths into an opmask.
	evexCmp string

	// evexOrTest checks whether either opmask recorded a failure.
	evexOrTest string

	// cmpEqual compares packed lanes for equality on AVX2.
	cmpEqual string

	// shiftLeft builds the sign-bit mask on AVX2.
	shiftLeft string

	// shiftBits gives the sign-bit position (15 or 31).
	shiftBits string

	// cmpGreater performs signed greater-than comparison on AVX2.
	cmpGreater string

	// maxUnsigned computes the unsigned lane-wise maximum on AVX2.
	maxUnsigned string

	// moveMask extracts comparison mask bits into DX on AVX2.
	moveMask string

	// allPassMask gives the expected DX mask when every lane passed on AVX2.
	allPassMask string

	// stepBytes gives the byte width of one offset (2 or 4).
	stepBytes int
}

var (
	// blobOffsets16AMD64Spec configures the 16-bit amd64 offset scanner.
	blobOffsets16AMD64Spec = blobOffsetAMD64Spec{
		broadcast:   asmamd64.OperationVexBroadcastWord,
		evexLoad:    asmarch.OperationEvexMoveUnalignedWords,
		sub:         asmamd64.OperationVexSubtractPackedWords,
		evexCmp:     asmarch.OperationEvexCompareUnsignedPackedWords,
		evexOrTest:  asmarch.OperationEvexOrTestOpmask32Bits,
		cmpEqual:    asmamd64.OperationVexCompareEqualPackedWords,
		shiftLeft:   asmamd64.OperationVexShiftLeftPackedWords,
		shiftBits:   "$15",
		cmpGreater:  asmamd64.OperationVexCompareGreaterSignedPackedWords,
		maxUnsigned: asmamd64.OperationVexMaximumUnsignedPackedWords,
		moveMask:    asmamd64.OperationVexMoveMaskPackedBytes,
		allPassMask: "$-1",
		stepBytes:   blobOffset16Bytes,
	}

	// blobOffsets32AMD64Spec configures the 32-bit amd64 offset scanner.
	blobOffsets32AMD64Spec = blobOffsetAMD64Spec{
		broadcast:   asmamd64.OperationVexBroadcastDoubleword,
		evexLoad:    asmarch.OperationEvexMoveUnalignedDoublewords,
		sub:         asmamd64.OperationVexSubtractPackedDoublewords,
		evexCmp:     asmamd64.OperationEvexCompareUnsignedPackedDoublewords,
		evexOrTest:  asmarch.OperationEvexOrTestOpmask16Bits,
		cmpEqual:    asmamd64.OperationVexCompareEqualPackedDoublewords,
		shiftLeft:   asmamd64.OperationVexShiftLeftPackedDoublewords,
		shiftBits:   "$31",
		cmpGreater:  asmamd64.OperationVexCompareGreaterSignedPackedDoublewords,
		maxUnsigned: asmamd64.OperationVexMaximumUnsignedPackedDoublewords,
		moveMask:    asmamd64.OperationVexMoveMaskPackedSingles,
		allPassMask: "$255",
		stepBytes:   asmarch.WordBytes,
	}
)

// blobOffsetsFileGroup defines wire/asm_blob_offsets_{amd64,arm64}.s.
//
// Returns asmgen.FileGroup[Port] holding the 32-bit and 16-bit offset scanners.
func blobOffsetsFileGroup() asmgen.FileGroup[Port] {
	frameSize := asmarch.MustFrameSize(blobOffsetsSignature, 0)
	contract := asmarch.RocqContract{
		Premises:   []string{"offsets_no_wrap offsets_base + offsets_len >= offsets_base"},
		Writes:     asmarch.WritesNone,
		Alias:      "",
		Terminates: true,
	}
	return asmgen.FileGroup[Port]{
		BaseName:        blobOffsetsBaseName,
		OutputDir:       wireOutputDir,
		BuildConstraint: asmarch.NativeConstraint,
		Includes:        asmarch.StandardIncludes,
		Handlers: []asmgen.HandlerDefinition[Port]{
			asmarch.KernelHandler(
				"blobOffsetsAVX2",
				"blobOffsetsAVX2 checks offset order and entry lengths in eight lanes.",
				frameSize, asmarch.OnlyAMD64, contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitBlobOffsets(e, asmarch.AVX2Lanes) },
			),
			asmarch.KernelHandler(
				"blobOffsetsAVX512",
				"blobOffsetsAVX512 checks offset order and entry lengths in sixteen lanes.",
				frameSize, asmarch.OnlyAMD64, contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitBlobOffsets(e, asmarch.AVX512Lanes) },
			),
			asmarch.KernelHandler(
				"blobOffsetsNEON",
				"blobOffsetsNEON checks offset order and entry lengths in eight lanes.",
				frameSize, asmarch.OnlyARM64, contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitBlobOffsets(e, asmarch.NEONLanes) },
			),
			asmarch.KernelHandler(
				"blobOffsets16AVX2",
				"blobOffsets16AVX2 checks 16-bit offset order and entry lengths in sixteen lanes.",
				frameSize, asmarch.OnlyAMD64, contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitBlobOffsets16(e, asmarch.AVX2Lanes) },
			),
			asmarch.KernelHandler(
				"blobOffsets16AVX512",
				"blobOffsets16AVX512 checks 16-bit offset order and entry lengths in thirty-two lanes.",
				frameSize, asmarch.OnlyAMD64, contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitBlobOffsets16(e, asmarch.AVX512Lanes) },
			),
			asmarch.KernelHandler(
				"blobOffsets16NEON",
				"blobOffsets16NEON checks 16-bit offset order and entry lengths in sixteen lanes.",
				frameSize, asmarch.OnlyARM64, contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitBlobOffsets16(e, asmarch.NEONLanes) },
			),
		},
	}
}

// emitBlobOffsets16AMD64 emits an AVX2 or AVX-512BW scan of adjacent 16-bit offset pairs.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
// Takes lanes (int) which selects AVX2 (8) or AVX-512 (16) register width.
func emitBlobOffsets16AMD64(e *asmgen.Emitter, arch *coreamd64.AMD64Arch, lanes int) {
	emitBlobOffsetsWidthAMD64(e, arch, lanes, blobOffsets16AMD64Spec)
}

// emitBlobOffsetsAMD64 emits an AVX2 or AVX-512 scan of adjacent 32-bit offset pairs.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
// Takes lanes (int) which counts the uint32 lanes in the selected register.
func emitBlobOffsetsAMD64(e *asmgen.Emitter, arch *coreamd64.AMD64Arch, lanes int) {
	emitBlobOffsetsWidthAMD64(e, arch, lanes, blobOffsets32AMD64Spec)
}

// emitBlobOffsetsWidthAMD64 emits an AVX2 or AVX-512 offset scan configured by spec.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
// Takes lanes (int) which selects AVX2 (8) or AVX-512 (16) register width.
// Takes spec (blobOffsetAMD64Spec) which supplies the width-specific mnemonics.
func emitBlobOffsetsWidthAMD64(e *asmgen.Emitter, arch *coreamd64.AMD64Arch, lanes int, spec blobOffsetAMD64Spec) {
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, blobOffsetsSignature, "offsets_base")+", SI")
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, blobOffsetsSignature, "offsets_len")+", CX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, fmt.Sprintf("-%d(SI)(CX*1), CX", spec.stepBytes))
	asmarch.EmitOp(e, asmamd64.OperationMove32Bits, asmarch.SlotOperand(e, blobOffsetsSignature, "maxEntryBytes")+", DX")
	asmarch.EmitOp(e, asmamd64.OperationVexMove32Bits, "DX, X2")
	if lanes == asmarch.AVX512Lanes {
		asmarch.EmitOp(e, spec.broadcast, "X2, Z2")
		e.Label(blobOffsetLoop)
		asmarch.EmitOp(e, spec.evexLoad, "(SI), Z0")
		asmarch.EmitOp(e, spec.evexLoad, fmt.Sprintf("%d(SI), Z1", spec.stepBytes))
		asmarch.EmitOp(e, spec.sub, "Z0, Z1, Z3")
		asmarch.EmitOp(e, spec.evexCmp, "$5, Z1, Z0, K1")
		asmarch.EmitOp(e, spec.evexCmp, "$6, Z2, Z3, K2")
		asmarch.EmitOp(e, spec.evexOrTest, "K1, K2")
		asmarch.EmitOp(e, asmamd64.OperationJumpIfNotZero, blobOffsetInvalid)
	} else {
		asmarch.EmitOp(e, spec.broadcast, "X2, Y2")
		asmarch.EmitOp(e, spec.cmpEqual, "Y3, Y3, Y3")
		asmarch.EmitOp(e, spec.shiftLeft, spec.shiftBits+", Y3, Y3")
		e.Label(blobOffsetLoop)
		asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "(SI), Y0")
		asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, fmt.Sprintf("%d(SI), Y1", spec.stepBytes))
		asmarch.EmitOp(e, spec.sub, "Y0, Y1, Y4")
		asmarch.EmitOp(e, asmamd64.OperationVexBitwiseXorPacked, "Y3, Y0, Y0")
		asmarch.EmitOp(e, asmamd64.OperationVexBitwiseXorPacked, "Y3, Y1, Y1")
		asmarch.EmitOp(e, spec.cmpGreater, "Y0, Y1, Y1")
		asmarch.EmitOp(e, spec.maxUnsigned, blobOffsetMaxOperands)
		asmarch.EmitOp(e, spec.cmpEqual, blobOffsetMaxOperands)
		asmarch.EmitOp(e, asmamd64.OperationVexBitwiseAndPacked, "Y4, Y1, Y1")
		asmarch.EmitOp(e, spec.moveMask, "Y1, DX")
		asmarch.EmitOp(e, asmamd64.OperationCompare32Bits, "DX, "+spec.allPassMask)
		asmarch.EmitOp(e, asmamd64.OperationJumpIfNotEqual, blobOffsetInvalid)
	}
	emitBlobOffsetsEpilogueAMD64(e, arch, asmarch.WordBytes*lanes)
}

// emitBlobOffsetsEpilogueAMD64 advances SI, loops and stores the valid result on amd64.
//
// Takes e (*asmgen.Emitter) which receives the loop footer and exits.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
// Takes stepBytes (int) which is the number of bytes checked per iteration.
func emitBlobOffsetsEpilogueAMD64(e *asmgen.Emitter, arch *coreamd64.AMD64Arch, stepBytes int) {
	validSlot := asmarch.SlotOperand(e, blobOffsetsSignature, "valid")
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, fmt.Sprintf("$%d, SI", stepBytes))
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, "SI, CX")
	asmarch.EmitOp(e, asmamd64.OperationJumpIfBelow, blobOffsetLoop)
	asmarch.EmitOp(e, asmamd64.OperationMove8Bits, "$1, "+validSlot)
	asmarch.EmitOp(e, asmamd64.OperationVexZeroUpper, "")
	arch.Return(e)

	e.Label(blobOffsetInvalid)
	asmarch.EmitOp(e, asmamd64.OperationMove8Bits, "$0, "+validSlot)
	asmarch.EmitOp(e, asmamd64.OperationVexZeroUpper, "")
	arch.Return(e)
}

// emitBlobOffsetsNEON emits a scan of adjacent offset pairs in two NEON registers.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes arch (*corearm64.ARM64Arch) which supplies the arm64 return instruction.
// Takes step (int) which gives the byte width of one offset (2 or 4).
// Takes lane (string) which selects the NEON lane arrangement ("H8" or "S4").
func emitBlobOffsetsNEON(e *asmgen.Emitter, arch *corearm64.ARM64Arch, step int, lane string) {
	validSlot := asmarch.SlotOperand(e, blobOffsetsSignature, "valid")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, asmarch.SlotOperand(e, blobOffsetsSignature, "offsets_base")+", R0")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, asmarch.SlotOperand(e, blobOffsetsSignature, "offsets_len")+", R1")
	asmarch.EmitOp(e, asmarm64.OperationAdd, "R0, R1")
	asmarch.EmitOp(e, asmarm64.OperationSubtract, fmt.Sprintf("$%d, R1", step))
	asmarch.EmitOp(e, asmarm64.OperationAdd, fmt.Sprintf("$%d, R0, R4", step))
	asmarch.EmitOp(e, asmarm64.OperationMove32BitsUnsigned, asmarch.SlotOperand(e, blobOffsetsSignature, "maxEntryBytes")+", R2")
	asmarch.EmitOp(e, asmarm64.OperationVectorDuplicate, "R2, V4."+lane)

	e.Label(blobOffsetLoop)
	asmarch.EmitOp(e, asmarm64.OperationVectorLoadSingle+asmarch.PostIncrementSuffix, fmt.Sprintf("32(R0), [V0.%s, V1.%s]", lane, lane))
	asmarch.EmitOp(e, asmarm64.OperationVectorLoadSingle+asmarch.PostIncrementSuffix, fmt.Sprintf("32(R4), [V2.%s, V3.%s]", lane, lane))
	asmarch.EmitOp(e, asmarm64.OperationVectorCompareUnsignedHigherOrSame, fmt.Sprintf("V2.%s, V0.%s, V5.%s", lane, lane, lane))
	asmarch.EmitOp(e, asmarm64.OperationVectorCompareUnsignedHigherOrSame, fmt.Sprintf("V3.%s, V1.%s, V6.%s", lane, lane, lane))
	asmarch.EmitOp(e, asmarm64.OperationVectorSubtract, fmt.Sprintf("V0.%s, V2.%s, V2.%s", lane, lane, lane))
	asmarch.EmitOp(e, asmarm64.OperationVectorSubtract, fmt.Sprintf("V1.%s, V3.%s, V3.%s", lane, lane, lane))
	asmarch.EmitOp(e, asmarm64.OperationVectorCompareUnsignedHigher, fmt.Sprintf("V4.%s, V2.%s, V2.%s", lane, lane, lane))
	asmarch.EmitOp(e, asmarm64.OperationVectorCompareUnsignedHigher, fmt.Sprintf("V4.%s, V3.%s, V3.%s", lane, lane, lane))
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseOr, "V6.B16, V5.B16, V5.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseOr, "V3.B16, V2.B16, V2.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseOr, "V2.B16, V5.B16, V5.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorUnsignedMaximumAcross, "V5.S4, V5")
	asmarch.EmitOp(e, asmarm64.OperationVectorMove, "V5.S[0], R5")
	asmarch.EmitOp(e, asmarch.OperationArm64CompareAndBranchIfNotZero32Bits, "R5, "+blobOffsetInvalid)
	asmarch.EmitOp(e, asmarm64.OperationCompare, "R1, R0")
	asmarch.EmitOp(e, asmarm64.OperationBranchIfLower, blobOffsetLoop)
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "$1, R5")
	asmarch.EmitOp(e, asmarm64.OperationMove8Bits, "R5, "+validSlot)
	arch.Return(e)

	e.Label(blobOffsetInvalid)
	asmarch.EmitOp(e, asmarm64.OperationMove8Bits, "ZR, "+validSlot)
	arch.Return(e)
}
