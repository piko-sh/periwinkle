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
	// utf8BaseName names the generated UTF-8 validation assembly files.
	utf8BaseName = "asm_utf8"

	// utf8AVX2Locals reserves 32 stack bytes for the padded AVX2 tail buffer.
	utf8AVX2Locals = 32

	// utf8NEONLocals reserves 16 stack bytes for the padded NEON tail buffer.
	utf8NEONLocals = 16

	// utf8ReadOnlyFlags marks read-only lookup tables without pointers.
	utf8ReadOnlyFlags = "RODATA|NOPTR"

	// utf8NEONTableWords counts the 64-bit words across the four packed NEON tables.
	utf8NEONTableWords = 8

	// utf8LabelASCIITailCheck labels the overlapping ASCII tail check.
	utf8LabelASCIITailCheck = "ascii_tail_check"

	// utf8LabelInit marks the switch from ASCII scanning to UTF-8 validation.
	utf8LabelInit = "utf8_init"

	// utf8LabelLoop labels the full-vector UTF-8 validation loop.
	utf8LabelLoop = "utf8_loop"

	// utf8LabelChunkCheck labels the lookup-table validation step for one vector.
	utf8LabelChunkCheck = "utf8_chunk_check"

	// utf8LabelTailCheck labels the check for trailing bytes after full vectors.
	utf8LabelTailCheck = "utf8_tail_check"

	// utf8LabelTail labels the zero-padded tail copy path.
	utf8LabelTail = "utf8_tail"

	// utf8LabelDone labels the final error reduction and return.
	utf8LabelDone = "utf8_done"

	// utf8LabelTailCopy4 labels the four-byte tail copy step.
	utf8LabelTailCopy4 = "tail_copy_4"

	// utf8LabelTailCopy2 labels the two-byte tail copy step.
	utf8LabelTailCopy2 = "tail_copy_2"

	// utf8LabelTailCopy1 labels the one-byte tail copy step.
	utf8LabelTailCopy1 = "tail_copy_1"

	// utf8LabelTailRun labels the execution of the padded tail chunk.
	utf8LabelTailRun = "tail_run"

	// utf8TailCopy16 gives the 16-byte tail copy width.
	utf8TailCopy16 = 16

	// utf8TailCopy8 gives the 8-byte tail copy width.
	utf8TailCopy8 = 8

	// utf8TailCopy4 gives the 4-byte tail copy width.
	utf8TailCopy4 = 4

	// utf8TailBit8 selects bit 3 (value 8) in the arm64 tail length register.
	utf8TailBit8 = 3

	// regAX names the amd64 accumulator register.
	regAX = "AX"

	// argCX32 compares CX against a 32-byte AVX2 vector width.
	argCX32 = "CX, $32"

	// argR116 compares or subtracts a 16-byte NEON vector width on R1.
	argR116 = "$16, R1"

	// slotValid names the boolean UTF-8 validity return slot.
	slotValid = "valid"

	// slotAllASCII names the boolean ASCII-only return slot.
	slotAllASCII = "allASCII"
)

// amd64TailCopyStep describes one conditional power-of-two tail copy step on amd64.
type amd64TailCopyStep struct {
	// label names the entry label for this copy step, or empty for the first step.
	label string

	// nextLabel names the label branched to when size is clear in CX.
	nextLabel string

	// move names the amd64 load and store mnemonic.
	move string

	// reg names the scratch register carrying the copied bytes.
	reg string

	// size gives the byte count copied in this step.
	size int

	// advance reports whether SI and DI advance after this step.
	advance bool
}

// utf8InitAMD64Spec configures the shared AVX2 and AVX-512 UTF-8 table setup.
type utf8InitAMD64Spec struct {
	// prefix selects "Y" or "Z" vector registers.
	prefix string

	// xorOp zeroes the state vectors.
	xorOp string

	// broadcastOp broadcasts 16-byte RODATA tables across all 128-bit lanes.
	broadcastOp string

	// incompleteLoad loads the full-vector incomplete-rune threshold table.
	incompleteLoad string

	// incompleteSymbol names the 32-byte or 64-byte incomplete-rune table.
	incompleteSymbol string

	// cmpCX holds the vector-width comparison operand against CX.
	cmpCX string
}

// neonTailCopyStep describes one conditional power-of-two tail copy step on arm64.
type neonTailCopyStep struct {
	// label names the entry label for this copy step, or empty for the first step.
	label string

	// nextLabel names the label branched to when bit is clear in R1.
	nextLabel string

	// load names the arm64 load mnemonic.
	load string

	// store names the arm64 store mnemonic.
	store string

	// loadArg supplies the source and destination operands for load.
	loadArg string

	// storeArg supplies the source and destination operands for store.
	storeArg string

	// bit selects the length bit tested in R1.
	bit int
}

var (
	// utf8Byte1HighWords maps the previous byte's high nibble to validation flags.
	utf8Byte1HighWords = []uint64{
		0x0202020202020202,
		0x4915012180808080,
	}

	// utf8Byte1LowWords maps the previous byte's low nibble to validation flags.
	utf8Byte1LowWords = []uint64{
		0xcbcbcb8b8383a3e7,
		0xcbcbdbcbcbcbcbcb,
	}

	// utf8Byte2HighWords maps the current byte's high nibble to validation flags.
	utf8Byte2HighWords = []uint64{
		0x0101010101010101,
		0x01010101babaaee6,
	}

	// utf8Incomplete32Words flags trailing lead bytes in a 32-byte AVX2 chunk.
	utf8Incomplete32Words = []uint64{
		0xffffffffffffffff,
		0xffffffffffffffff,
		0xffffffffffffffff,
		0xbfdfefffffffffff,
	}

	// utf8Incomplete16Words flags trailing lead bytes in a 16-byte NEON chunk.
	utf8Incomplete16Words = []uint64{
		0xffffffffffffffff,
		0xbfdfefffffffffff,
	}

	// utf8Mask0FWords repeats 0x0F across 16 bytes for nibble masking.
	utf8Mask0FWords = []uint64{
		0x0f0f0f0f0f0f0f0f,
		0x0f0f0f0f0f0f0f0f,
	}

	// utf8SubDFWords repeats 0xDF across 16 bytes to detect bytes >= 0xE0.
	utf8SubDFWords = []uint64{
		0xdfdfdfdfdfdfdfdf,
		0xdfdfdfdfdfdfdfdf,
	}

	// utf8SubEFWords repeats 0xEF across 16 bytes to detect bytes >= 0xF0.
	utf8SubEFWords = []uint64{
		0xefefefefefefefef,
		0xefefefefefefefef,
	}

	// utf8Mask80Words selects the high bit of each byte in a 16-byte vector.
	utf8Mask80Words = []uint64{
		0x8080808080808080,
		0x8080808080808080,
	}

	// utf8NEONTailSteps lists the binary-decomposed copy steps for a 1..15 byte tail.
	utf8NEONTailSteps = [...]neonTailCopyStep{
		{
			label:     "",
			nextLabel: utf8LabelTailCopy4,
			load:      asmarm64.OperationMove64Bits + asmarch.PostIncrementSuffix,
			store:     asmarm64.OperationMove64Bits + asmarch.PostIncrementSuffix,
			loadArg:   "8(R0), R4",
			storeArg:  "R4, 8(R7)",
			bit:       utf8TailBit8,
		},
		{
			label:     utf8LabelTailCopy4,
			nextLabel: utf8LabelTailCopy2,
			load:      asmarm64.OperationMove32BitsUnsigned + asmarch.PostIncrementSuffix,
			store:     asmarm64.OperationMove32Bits + asmarch.PostIncrementSuffix,
			loadArg:   "4(R0), R4",
			storeArg:  "R4, 4(R7)",
			bit:       2,
		},
		{
			label:     utf8LabelTailCopy2,
			nextLabel: utf8LabelTailCopy1,
			load:      asmarm64.OperationMove16BitsUnsigned + asmarch.PostIncrementSuffix,
			store:     asmarm64.OperationMove16Bits + asmarch.PostIncrementSuffix,
			loadArg:   "2(R0), R4",
			storeArg:  "R4, 2(R7)",
			bit:       1,
		},
		{
			label:     utf8LabelTailCopy1,
			nextLabel: utf8LabelTailRun,
			load:      asmarm64.OperationMove8BitsUnsigned,
			store:     asmarm64.OperationMove8Bits,
			loadArg:   "(R0), R4",
			storeArg:  "R4, (R7)",
			bit:       0,
		},
	}
)

// utf8FileGroup defines wire/asm_utf8_{amd64,arm64}.s.
//
// Returns asmgen.FileGroup[Port] holding the UTF-8 validators.
func utf8FileGroup() asmgen.FileGroup[Port] {
	avx2Contract := asmarch.RocqContract{
		Premises:   []string{"data_min data_len >= 32", "data_no_wrap data_base + data_len >= data_base"},
		Writes:     asmarch.WritesNone,
		Alias:      "",
		Terminates: true,
	}
	avx512Contract := asmarch.RocqContract{
		Premises:   []string{"data_min data_len >= 64", "data_no_wrap data_base + data_len >= data_base"},
		Writes:     asmarch.WritesNone,
		Alias:      "",
		Terminates: true,
	}
	neonContract := asmarch.RocqContract{
		Premises:   []string{"data_min data_len >= 16", "data_no_wrap data_base + data_len >= data_base"},
		Writes:     asmarch.WritesNone,
		Alias:      "",
		Terminates: true,
	}
	return asmgen.FileGroup[Port]{
		BaseName:        utf8BaseName,
		OutputDir:       wireOutputDir,
		BuildConstraint: asmarch.NativeConstraint,
		Includes:        asmarch.StandardIncludes,
		Handlers: []asmgen.HandlerDefinition[Port]{
			asmarch.KernelHandler("utf8ValidateAVX2", "utf8ValidateAVX2 validates UTF-8 bytes and reports whether all bytes are ASCII.",
				asmarch.MustFrameSize(utf8ValidateSignature, utf8AVX2Locals), asmarch.OnlyAMD64, avx2Contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitUTF8Validate(e, asmarch.AVX2Lanes) }),
			asmarch.KernelHandler("utf8ValidateAVX512", "utf8ValidateAVX512 validates UTF-8 bytes in 64-byte chunks and reports whether all bytes are ASCII.",
				asmarch.MustFrameSize(utf8ValidateSignature, utf8AVX512Locals), asmarch.OnlyAMD64, avx512Contract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitUTF8Validate(e, asmarch.AVX512Lanes) }),
			asmarch.KernelHandler("utf8ValidateNEON", "utf8ValidateNEON validates UTF-8 bytes and reports whether all bytes are ASCII.",
				asmarch.MustFrameSize(utf8ValidateSignature, utf8NEONLocals), asmarch.OnlyARM64, neonContract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitUTF8Validate(e, asmarch.NEONLanes) }),
		},
	}
}

// emitUTF8ValidateAVX2 emits the AVX2 ASCII fast path and Keiser-Lemire UTF-8 loop.
//
// Takes e (*asmgen.Emitter) which receives the instructions and lookup tables.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitUTF8ValidateAVX2(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, utf8ValidateSignature, "data_base")+", SI")
	asmarch.EmitOp(e, asmamd64.OperationMove64Bits, asmarch.SlotOperand(e, utf8ValidateSignature, "data_len")+", CX")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "(SI)(CX*1), R8")

	emitUTF8ASCIIFastAVX2(e, arch)
	emitUTF8LoopAVX2(e)
	emitUTF8TailAVX2(e, arch)

	for _, table := range []struct {
		symbol string
		words  []uint64
	}{
		{"utf8Byte1High<>", utf8Byte1HighWords},
		{"utf8Byte1Low<>", utf8Byte1LowWords},
		{"utf8Byte2High<>", utf8Byte2HighWords},
		{"utf8Mask0F<>", utf8Mask0FWords},
		{"utf8SubDF<>", utf8SubDFWords},
		{"utf8SubEF<>", utf8SubEFWords},
		{"utf8Mask80<>", utf8Mask80Words},
		{"utf8Incomplete32<>", utf8Incomplete32Words},
	} {
		e.Blank()
		e.DataTable(table.symbol, utf8ReadOnlyFlags, table.words)
	}
}

// emitUTF8ASCIIFastAVX2 emits the 64-byte and 32-byte pure-ASCII fast path on AVX2.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitUTF8ASCIIFastAVX2(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, "CX, $64")
	asmarch.EmitOp(e, asmamd64.OperationJumpIfBelow, "ascii32_check")

	e.Label("ascii64_loop")
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "0(SI), Y0")
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "32(SI), Y1")
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseOrPacked, "Y1, Y0, Y2")
	emitAVX2BranchIfNonASCII(e, "Y2", utf8LabelInit)
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "$64, SI")
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, "$64, CX")
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, "CX, $64")
	asmarch.EmitOp(e, asmamd64.OperationJumpIfAboveOrEqual, "ascii64_loop")

	e.Label("ascii32_check")
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, argCX32)
	asmarch.EmitOp(e, asmamd64.OperationJumpIfBelow, utf8LabelASCIITailCheck)
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "0(SI), Y0")
	emitAVX2BranchIfNonASCII(e, "Y0", utf8LabelInit)
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "$32, SI")
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, "$32, CX")

	e.Label(utf8LabelASCIITailCheck)
	asmarch.EmitOp(e, asmamd64.OperationTest64Bits, "CX, CX")
	asmarch.EmitOp(e, asmamd64.OperationJumpIfZero, "done_all_ascii")
	e.IndentedComment("The caller passes at least 32 bytes, so -32(R8) stays in bounds.")
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "-32(R8), Y0")
	emitAVX2BranchIfNonASCII(e, "Y0", utf8LabelInit)

	e.Label("done_all_ascii")
	asmarch.EmitOp(e, asmamd64.OperationMove8Bits, "$1, "+asmarch.SlotOperand(e, utf8ValidateSignature, slotValid))
	asmarch.EmitOp(e, asmamd64.OperationMove8Bits, "$1, "+asmarch.SlotOperand(e, utf8ValidateSignature, slotAllASCII))
	asmarch.EmitOp(e, asmamd64.OperationVexZeroUpper, "")
	arch.Return(e)
}

// emitAVX2BranchIfNonASCII emits a branch for any non-ASCII byte in a YMM register.
//
// Takes e (*asmgen.Emitter) which receives the check instructions.
// Takes register (string) which names the YMM register to inspect.
// Takes target (string) which names the branch label for non-ASCII data.
func emitAVX2BranchIfNonASCII(e *asmgen.Emitter, register, target string) {
	asmarch.EmitOp(e, asmamd64.OperationVexMoveMaskPackedBytes, register+", AX")
	asmarch.EmitOp(e, asmarch.OperationTest32Bits, "AX, AX")
	asmarch.EmitOp(e, asmamd64.OperationJumpIfNotZero, target)
}

// emitUTF8LoopAVX2 emits the AVX2 Keiser-Lemire table setup and 32-byte UTF-8 loop.
//
// Takes e (*asmgen.Emitter) which receives the validation instructions.
func emitUTF8LoopAVX2(e *asmgen.Emitter) {
	emitUTF8InitAVX2(e)

	e.Label(utf8LabelLoop)
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "0(SI), Y0")
	asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, "$32, SI")
	asmarch.EmitOp(e, asmamd64.OperationSubtract64Bits, "$32, CX")
	emitAVX2BranchIfNonASCII(e, "Y0", utf8LabelChunkCheck)
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseOrPacked, "Y2, Y3, Y3")
	asmarch.EmitOp(e, asmarch.OperationVexMoveAlignedInteger, "Y0, Y1")
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseXorPacked, "Y2, Y2, Y2")
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, argCX32)
	asmarch.EmitOp(e, asmamd64.OperationJumpIfAboveOrEqual, utf8LabelLoop)
	asmarch.EmitOp(e, asmamd64.OperationJump, utf8LabelTailCheck)

	e.Label(utf8LabelChunkCheck)
	asmarch.EmitOp(e, asmarch.OperationVexPermute2Integer128, "$0x21, Y0, Y1, Y4")
	asmarch.EmitOp(e, asmarch.OperationVexAlignRightPacked, "$15, Y4, Y0, Y5")
	asmarch.EmitOp(e, asmamd64.OperationVexShiftRightLogicalPackedWords, "$4, Y5, Y6")
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseAndPacked, "Y11, Y6, Y6")
	asmarch.EmitOp(e, asmamd64.OperationVexShufflePackedBytes, "Y6, Y8, Y6")
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseAndPacked, "Y11, Y5, Y5")
	asmarch.EmitOp(e, asmamd64.OperationVexShufflePackedBytes, "Y5, Y9, Y5")
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseAndPacked, "Y5, Y6, Y6")
	asmarch.EmitOp(e, asmamd64.OperationVexShiftRightLogicalPackedWords, "$4, Y0, Y5")
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseAndPacked, "Y11, Y5, Y5")
	asmarch.EmitOp(e, asmamd64.OperationVexShufflePackedBytes, "Y5, Y10, Y5")
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseAndPacked, "Y5, Y6, Y6")
	asmarch.EmitOp(e, asmarch.OperationVexAlignRightPacked, "$14, Y4, Y0, Y5")
	asmarch.EmitOp(e, asmarch.OperationVexAlignRightPacked, "$13, Y4, Y0, Y7")
	asmarch.EmitOp(e, asmarch.OperationVexSubtractUnsignedSaturatePackedBytes, "Y12, Y5, Y5")
	asmarch.EmitOp(e, asmarch.OperationVexSubtractUnsignedSaturatePackedBytes, "Y13, Y7, Y7")
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseOrPacked, "Y7, Y5, Y5")
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseXorPacked, "Y4, Y4, Y4")
	asmarch.EmitOp(e, asmamd64.OperationVexCompareGreaterSignedPackedBytes, "Y4, Y5, Y5")
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseAndPacked, "Y15, Y5, Y5")
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseXorPacked, "Y5, Y6, Y6")
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseOrPacked, "Y6, Y3, Y3")
	asmarch.EmitOp(e, asmarch.OperationVexMoveAlignedInteger, "Y0, Y1")
	asmarch.EmitOp(e, asmarch.OperationVexSubtractUnsignedSaturatePackedBytes, "Y14, Y0, Y2")
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, argCX32)
	asmarch.EmitOp(e, asmamd64.OperationJumpIfAboveOrEqual, utf8LabelLoop)
}

// emitUTF8InitAVX2 emits the AVX2 lookup-table loads and state reset for UTF-8 checks.
//
// Takes e (*asmgen.Emitter) which receives the initialisation instructions.
func emitUTF8InitAVX2(e *asmgen.Emitter) {
	emitUTF8InitAMD64(e, utf8InitAMD64Spec{
		prefix:           "Y",
		xorOp:            asmamd64.OperationVexBitwiseXorPacked,
		broadcastOp:      asmamd64.OperationVexBroadcastInteger128,
		incompleteLoad:   asmamd64.OperationVexMoveUnalignedInteger,
		incompleteSymbol: "utf8Incomplete32<>",
		cmpCX:            argCX32,
	})
}

// emitUTF8InitAMD64 emits lookup-table loads and state reset for AVX2 or AVX-512 UTF-8.
//
// Takes e (*asmgen.Emitter) which receives the initialisation instructions.
// Takes spec (utf8InitAMD64Spec) which supplies the register width and mnemonics.
func emitUTF8InitAMD64(e *asmgen.Emitter, spec utf8InitAMD64Spec) {
	e.Label(utf8LabelInit)
	for _, index := range [...]string{"1", "2", "3"} {
		register := spec.prefix + index
		asmarch.EmitOp(e, spec.xorOp, fmt.Sprintf("%s, %s, %s", register, register, register))
	}
	for _, entry := range [...]struct {
		load   string
		symbol string
		target string
	}{
		{spec.broadcastOp, "utf8Byte1High<>", "8"},
		{spec.broadcastOp, "utf8Byte1Low<>", "9"},
		{spec.broadcastOp, "utf8Byte2High<>", "10"},
		{spec.broadcastOp, "utf8Mask0F<>", "11"},
		{spec.broadcastOp, "utf8SubDF<>", "12"},
		{spec.broadcastOp, "utf8SubEF<>", "13"},
		{spec.incompleteLoad, spec.incompleteSymbol, "14"},
		{spec.broadcastOp, "utf8Mask80<>", "15"},
	} {
		asmarch.EmitOp(e, entry.load, fmt.Sprintf("%s(SB), %s%s", entry.symbol, spec.prefix, entry.target))
	}
	asmarch.EmitOp(e, asmamd64.OperationCompare64Bits, spec.cmpCX)
	asmarch.EmitOp(e, asmamd64.OperationJumpIfBelow, utf8LabelTail)
}

// emitUTF8TailCopyStepsAMD64 emits binary-decomposed copy steps from SI into DI.
//
// Takes e (*asmgen.Emitter) which receives the copy instructions.
// Takes steps ([]amd64TailCopyStep) which lists each power-of-two copy step.
func emitUTF8TailCopyStepsAMD64(e *asmgen.Emitter, steps []amd64TailCopyStep) {
	for _, step := range steps {
		if step.label != "" {
			e.Label(step.label)
		}
		asmarch.EmitOp(e, asmamd64.OperationTest64Bits, fmt.Sprintf("$%d, CX", step.size))
		asmarch.EmitOp(e, asmamd64.OperationJumpIfZero, step.nextLabel)
		asmarch.EmitOp(e, step.move, "0(SI), "+step.reg)
		asmarch.EmitOp(e, step.move, step.reg+", 0(DI)")
		if step.advance {
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, fmt.Sprintf("$%d, SI", step.size))
			asmarch.EmitOp(e, asmamd64.OperationAdd64Bits, fmt.Sprintf("$%d, DI", step.size))
		}
	}
}

// emitUTF8TailAVX2 emits the zero-padded tail handler and final result reduction on AVX2.
//
// Takes e (*asmgen.Emitter) which receives the tail and epilogue instructions.
// Takes arch (*coreamd64.AMD64Arch) which supplies the amd64 return instruction.
func emitUTF8TailAVX2(e *asmgen.Emitter, arch *coreamd64.AMD64Arch) {
	e.Label(utf8LabelTailCheck)
	asmarch.EmitOp(e, asmamd64.OperationTest64Bits, "CX, CX")
	asmarch.EmitOp(e, asmamd64.OperationJumpIfZero, utf8LabelDone)

	e.Label(utf8LabelTail)
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseXorPacked, "Y4, Y4, Y4")
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "Y4, 0(SP)")
	asmarch.EmitOp(e, asmamd64.OperationLoadEffectiveAddress64Bits, "0(SP), DI")
	emitUTF8TailCopyStepsAMD64(e, []amd64TailCopyStep{
		{"", "tail_copy_8", asmamd64.OperationVexMoveUnalignedInteger, "X4", utf8TailCopy16, true},
		{"tail_copy_8", utf8LabelTailCopy4, asmamd64.OperationMove64Bits, regAX, utf8TailCopy8, true},
		{utf8LabelTailCopy4, utf8LabelTailCopy2, asmamd64.OperationMove32Bits, regAX, utf8TailCopy4, true},
		{utf8LabelTailCopy2, utf8LabelTailCopy1, asmamd64.OperationMove16Bits, regAX, 2, true},
		{utf8LabelTailCopy1, utf8LabelTailRun, asmamd64.OperationMove8Bits, regAX, 1, false},
	})
	e.Label(utf8LabelTailRun)
	asmarch.EmitOp(e, asmamd64.OperationVexMoveUnalignedInteger, "0(SP), Y0")
	asmarch.EmitOp(e, asmamd64.OperationBitwiseXor64Bits, "CX, CX")
	asmarch.EmitOp(e, asmamd64.OperationJump, utf8LabelChunkCheck)

	e.Label(utf8LabelDone)
	asmarch.EmitOp(e, asmamd64.OperationVexBitwiseOrPacked, "Y2, Y3, Y3")
	asmarch.EmitOp(e, asmamd64.OperationVexTestPacked, "Y3, Y3")
	asmarch.EmitOp(e, asmamd64.OperationSetIfEqual, asmarch.SlotOperand(e, utf8ValidateSignature, slotValid))
	asmarch.EmitOp(e, asmamd64.OperationMove8Bits, "$0, "+asmarch.SlotOperand(e, utf8ValidateSignature, slotAllASCII))
	asmarch.EmitOp(e, asmamd64.OperationVexZeroUpper, "")
	arch.Return(e)
}

// emitUTF8ValidateNEON emits the ARM64 NEON ASCII fast path and Keiser-Lemire UTF-8 loop.
//
// Takes e (*asmgen.Emitter) which receives the instructions and lookup tables.
// Takes arch (*corearm64.ARM64Arch) which supplies the arm64 return instruction.
func emitUTF8ValidateNEON(e *asmgen.Emitter, arch *corearm64.ARM64Arch) {
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, asmarch.SlotOperand(e, utf8ValidateSignature, "data_base")+", R0")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, asmarch.SlotOperand(e, utf8ValidateSignature, "data_len")+", R1")
	asmarch.EmitOp(e, asmarm64.OperationAdd, "R1, R0, R2")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "$0x8080808080808080, R6")

	emitUTF8ASCIIFastNEON(e, arch)
	emitUTF8LoopNEON(e)
	emitUTF8TailNEON(e, arch)

	tables := make([]uint64, 0, utf8NEONTableWords)
	tables = append(tables, utf8Byte1HighWords...)
	tables = append(tables, utf8Byte1LowWords...)
	tables = append(tables, utf8Byte2HighWords...)
	tables = append(tables, utf8Incomplete16Words...)
	e.Blank()
	e.DataTable("utf8TablesNEON<>", utf8ReadOnlyFlags, tables)
}

// emitUTF8ASCIIFastNEON emits the 32-byte and 16-byte pure-ASCII fast path on NEON.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes arch (*corearm64.ARM64Arch) which supplies the arm64 return instruction.
func emitUTF8ASCIIFastNEON(e *asmgen.Emitter, arch *corearm64.ARM64Arch) {
	asmarch.EmitOp(e, asmarm64.OperationCompare, "$32, R1")
	asmarch.EmitOp(e, asmarm64.OperationBranchIfLower, "ascii16_check")

	e.Label("ascii32_loop")
	asmarch.EmitOp(e, asmarm64.OperationVectorLoadSingle, "(R0), [V0.B16, V1.B16]")
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseOr, "V1.B16, V0.B16, V2.B16")
	emitNEONBranchIfNonASCII(e, "V2", utf8LabelInit)
	asmarch.EmitOp(e, asmarm64.OperationAdd, "$32, R0")
	asmarch.EmitOp(e, asmarm64.OperationSubtract, "$32, R1")
	asmarch.EmitOp(e, asmarm64.OperationCompare, "$32, R1")
	asmarch.EmitOp(e, asmarm64.OperationBranchIfHigherOrSame, "ascii32_loop")

	e.Label("ascii16_check")
	asmarch.EmitOp(e, asmarm64.OperationCompare, argR116)
	asmarch.EmitOp(e, asmarm64.OperationBranchIfLower, utf8LabelASCIITailCheck)
	asmarch.EmitOp(e, asmarm64.OperationVectorLoadSingle, "(R0), [V0.B16]")
	emitNEONBranchIfNonASCII(e, "V0", utf8LabelInit)
	asmarch.EmitOp(e, asmarm64.OperationAdd, "$16, R0")
	asmarch.EmitOp(e, asmarm64.OperationSubtract, argR116)

	e.Label(utf8LabelASCIITailCheck)
	asmarch.EmitOp(e, asmarm64.OperationCompareAndBranchIfZero, "R1, done_all_ascii")
	e.IndentedComment("The caller passes at least 16 bytes, so R2-16 stays in bounds.")
	asmarch.EmitOp(e, asmarm64.OperationSubtract, "$16, R2, R3")
	asmarch.EmitOp(e, asmarm64.OperationVectorLoadSingle, "(R3), [V0.B16]")
	emitNEONBranchIfNonASCII(e, "V0", utf8LabelInit)

	e.Label("done_all_ascii")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "$1, R4")
	asmarch.EmitOp(e, asmarm64.OperationMove8Bits, "R4, "+asmarch.SlotOperand(e, utf8ValidateSignature, slotValid))
	asmarch.EmitOp(e, asmarm64.OperationMove8Bits, "R4, "+asmarch.SlotOperand(e, utf8ValidateSignature, slotAllASCII))
	arch.Return(e)
}

// emitNEONBranchIfNonASCII emits a branch for any non-ASCII byte in a NEON register.
//
// Takes e (*asmgen.Emitter) which receives the check instructions.
// Takes register (string) which names the NEON vector register to inspect.
// Takes target (string) which names the branch label for non-ASCII data.
func emitNEONBranchIfNonASCII(e *asmgen.Emitter, register, target string) {
	asmarch.EmitOp(e, asmarm64.OperationVectorMove, register+".D[0], R4")
	asmarch.EmitOp(e, asmarm64.OperationVectorMove, register+".D[1], R5")
	asmarch.EmitOp(e, asmarm64.OperationBitwiseOr, "R5, R4, R4")
	asmarch.EmitOp(e, asmarch.OperationArm64Test, "R6, R4")
	asmarch.EmitOp(e, asmarm64.OperationBranchIfNotEqual, target)
}

// emitUTF8LoopNEON emits the NEON Keiser-Lemire table setup and 16-byte UTF-8 loop.
//
// Takes e (*asmgen.Emitter) which receives the validation instructions.
func emitUTF8LoopNEON(e *asmgen.Emitter) {
	e.Label(utf8LabelInit)
	for _, operand := range [...]string{"$0, V1.B16", "$0, V2.B16", "$0, V3.B16"} {
		asmarch.EmitOp(e, asmarm64.OperationVectorMoveImmediate, operand)
	}
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "$utf8TablesNEON<>(SB), R7")
	asmarch.EmitOp(e, asmarm64.OperationVectorLoadSingle, "(R7), [V8.B16, V9.B16, V10.B16, V11.B16]")
	for _, operand := range [...]string{"$0xe0, V12.B16", "$0xf0, V13.B16", "$0x0f, V14.B16", "$0x80, V15.B16"} {
		asmarch.EmitOp(e, asmarm64.OperationVectorMoveImmediate, operand)
	}
	asmarch.EmitOp(e, asmarm64.OperationCompare, argR116)
	asmarch.EmitOp(e, asmarm64.OperationBranchIfLower, utf8LabelTail)

	e.Label(utf8LabelLoop)
	asmarch.EmitOp(e, asmarm64.OperationVectorLoadSingle+asmarch.PostIncrementSuffix, "16(R0), [V0.B16]")
	asmarch.EmitOp(e, asmarm64.OperationSubtract, argR116)
	emitNEONBranchIfNonASCII(e, "V0", utf8LabelChunkCheck)
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseOr, "V2.B16, V3.B16, V3.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseOr, "V0.B16, V0.B16, V1.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorMoveImmediate, "$0, V2.B16")
	asmarch.EmitOp(e, asmarm64.OperationCompare, argR116)
	asmarch.EmitOp(e, asmarm64.OperationBranchIfHigherOrSame, utf8LabelLoop)
	asmarch.EmitOp(e, asmarm64.OperationBranch, utf8LabelTailCheck)

	e.Label(utf8LabelChunkCheck)
	asmarch.EmitOp(e, asmarm64.OperationVectorExtract, "$15, V0.B16, V1.B16, V5.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorUnsignedShiftRightImmediate, "$4, V5.B16, V6.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorTableLookup, "V6.B16, [V8.B16], V6.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseAnd, "V14.B16, V5.B16, V5.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorTableLookup, "V5.B16, [V9.B16], V5.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseAnd, "V5.B16, V6.B16, V6.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorUnsignedShiftRightImmediate, "$4, V0.B16, V5.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorTableLookup, "V5.B16, [V10.B16], V5.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseAnd, "V5.B16, V6.B16, V6.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorExtract, "$14, V0.B16, V1.B16, V5.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorExtract, "$13, V0.B16, V1.B16, V7.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorCompareUnsignedHigherOrSame, "V12.B16, V5.B16, V5.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorCompareUnsignedHigherOrSame, "V13.B16, V7.B16, V7.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseOr, "V7.B16, V5.B16, V5.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseAnd, "V15.B16, V5.B16, V5.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorExclusiveOr, "V5.B16, V6.B16, V6.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseOr, "V6.B16, V3.B16, V3.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseOr, "V0.B16, V0.B16, V1.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorCompareUnsignedHigher, "V11.B16, V0.B16, V2.B16")
	asmarch.EmitOp(e, asmarm64.OperationCompare, argR116)
	asmarch.EmitOp(e, asmarm64.OperationBranchIfHigherOrSame, utf8LabelLoop)
}

// emitUTF8TailNEON emits the zero-padded tail handler and final result reduction on NEON.
//
// Takes e (*asmgen.Emitter) which receives the tail and epilogue instructions.
// Takes arch (*corearm64.ARM64Arch) which supplies the arm64 return instruction.
func emitUTF8TailNEON(e *asmgen.Emitter, arch *corearm64.ARM64Arch) {
	e.Label(utf8LabelTailCheck)
	asmarch.EmitOp(e, asmarm64.OperationCompareAndBranchIfZero, "R1, "+utf8LabelDone)

	e.Label(utf8LabelTail)
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "$buf-16(SP), R3")
	asmarch.EmitOp(e, asmarm64.OperationVectorMoveImmediate, "$0, V4.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorStoreSingle, "[V4.B16], (R3)")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "R3, R7")
	for _, step := range utf8NEONTailSteps {
		if step.label != "" {
			e.Label(step.label)
		}
		asmarch.EmitOp(e, asmarm64.OperationTestBitAndBranchIfZero, fmt.Sprintf("$%d, R1, %s", step.bit, step.nextLabel))
		asmarch.EmitOp(e, step.load, step.loadArg)
		asmarch.EmitOp(e, step.store, step.storeArg)
	}
	e.Label(utf8LabelTailRun)
	asmarch.EmitOp(e, asmarm64.OperationVectorLoadSingle, "(R3), [V0.B16]")
	asmarch.EmitOp(e, asmarm64.OperationMove64Bits, "ZR, R1")
	asmarch.EmitOp(e, asmarm64.OperationBranch, utf8LabelChunkCheck)

	e.Label(utf8LabelDone)
	asmarch.EmitOp(e, asmarm64.OperationVectorBitwiseOr, "V2.B16, V3.B16, V3.B16")
	asmarch.EmitOp(e, asmarm64.OperationVectorMove, "V3.D[0], R4")
	asmarch.EmitOp(e, asmarm64.OperationVectorMove, "V3.D[1], R5")
	asmarch.EmitOp(e, asmarm64.OperationBitwiseOr, "R5, R4, R4")
	asmarch.EmitOp(e, asmarm64.OperationCompare, "$0, R4")
	asmarch.EmitOp(e, asmarm64.OperationConditionalSet, "EQ, R4")
	asmarch.EmitOp(e, asmarm64.OperationMove8Bits, "R4, "+asmarch.SlotOperand(e, utf8ValidateSignature, slotValid))
	asmarch.EmitOp(e, asmarm64.OperationMove8Bits, "ZR, "+asmarch.SlotOperand(e, utf8ValidateSignature, slotAllASCII))
	arch.Return(e)
}
