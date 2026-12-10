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

const (
	// OperationTest32Bits is the 32-bit amd64 TESTL mnemonic.
	OperationTest32Bits = "TESTL"

	// OperationVexMove64Bits is the VEX 64-bit integer register or memory move VMOVQ.
	OperationVexMove64Bits = "VMOVQ"

	// OperationVexMoveAlignedInteger is the VEX aligned packed integer move VMOVDQA.
	OperationVexMoveAlignedInteger = "VMOVDQA"

	// OperationEvexMoveUnalignedBytes is the AVX-512BW unaligned byte move VMOVDQU8.
	OperationEvexMoveUnalignedBytes = "VMOVDQU8"

	// OperationEvexMoveUnalignedWords is the AVX-512BW unaligned 16-bit move VMOVDQU16.
	OperationEvexMoveUnalignedWords = "VMOVDQU16"

	// OperationEvexMoveUnalignedDoublewords is the AVX-512 unaligned 32-bit move VMOVDQU32.
	OperationEvexMoveUnalignedDoublewords = "VMOVDQU32"

	// OperationEvexMoveUnalignedQuadwords is the AVX-512 unaligned 64-bit move VMOVDQU64.
	OperationEvexMoveUnalignedQuadwords = "VMOVDQU64"

	// OperationEvexMoveAlignedQuadwords is the AVX-512 aligned 64-bit move VMOVDQA64.
	OperationEvexMoveAlignedQuadwords = "VMOVDQA64"

	// OperationEvexBitwiseAndPackedDoublewords is the AVX-512 32-bit packed AND VPANDD.
	OperationEvexBitwiseAndPackedDoublewords = "VPANDD"

	// OperationEvexBitwiseOrPackedDoublewords is the AVX-512 32-bit packed OR VPORD.
	OperationEvexBitwiseOrPackedDoublewords = "VPORD"

	// OperationEvexCompareUnsignedPackedBytes is the AVX-512BW unsigned byte compare
	// VPCMPUB.
	OperationEvexCompareUnsignedPackedBytes = "VPCMPUB"

	// OperationEvexCompareUnsignedPackedWords is the AVX-512BW unsigned 16-bit compare
	// VPCMPUW.
	OperationEvexCompareUnsignedPackedWords = "VPCMPUW"

	// OperationEvexOrTestOpmask16Bits is the AVX-512 16-bit mask OR-and-test KORTESTW.
	OperationEvexOrTestOpmask16Bits = "KORTESTW"

	// OperationEvexOrTestOpmask32Bits is the AVX-512BW 32-bit mask OR-and-test KORTESTD.
	OperationEvexOrTestOpmask32Bits = "KORTESTD"

	// OperationEvexOrTestOpmask64Bits is the AVX-512BW 64-bit mask OR-and-test KORTESTQ.
	OperationEvexOrTestOpmask64Bits = "KORTESTQ"

	// OperationEvexAlignDoublewords concatenates and shifts 32-bit lanes across ZMM
	// registers.
	OperationEvexAlignDoublewords = "VALIGND"

	// OperationEvexBroadcastInteger32x4 broadcasts 128 bits from memory to all ZMM lanes.
	OperationEvexBroadcastInteger32x4 = "VBROADCASTI32X4"

	// OperationEvexBlendMaskedBytes blends byte lanes of two ZMM registers under an opmask.
	OperationEvexBlendMaskedBytes = "VPBLENDMB"

	// OperationEvexInsertInteger64x4 inserts a 256-bit lane into a ZMM register.
	OperationEvexInsertInteger64x4 = "VINSERTI64X4"

	// OperationEvexExtractInteger32x4 extracts a 128-bit lane from a ZMM register.
	OperationEvexExtractInteger32x4 = "VEXTRACTI32X4"

	// OperationEvexExtractInteger64x4 extracts a 256-bit lane from a ZMM register.
	OperationEvexExtractInteger64x4 = "VEXTRACTI64X4"

	// OperationVexSubtractUnsignedSaturatePackedBytes is the VEX saturating byte subtract
	// VPSUBUSB.
	OperationVexSubtractUnsignedSaturatePackedBytes = "VPSUBUSB"

	// OperationVexShiftLeftLogicalDoubleQuadword shifts each 128-bit lane left by bytes with
	// VPSLLDQ.
	OperationVexShiftLeftLogicalDoubleQuadword = "VPSLLDQ"

	// OperationVexPermute2Integer128 permutes 128-bit lanes across two YMM registers.
	OperationVexPermute2Integer128 = "VPERM2I128"

	// OperationVexAlignRightPacked concatenates and right-shifts byte pairs with VPALIGNR.
	OperationVexAlignRightPacked = "VPALIGNR"

	// OperationVexUnpackLowPackedBytes interleaves low bytes in each 128-bit lane with
	// VPUNPCKLBW.
	OperationVexUnpackLowPackedBytes = "VPUNPCKLBW"

	// OperationVexUnpackHighPackedBytes interleaves high bytes in each 128-bit lane with
	// VPUNPCKHBW.
	OperationVexUnpackHighPackedBytes = "VPUNPCKHBW"

	// OperationVexUnpackLowPackedWords interleaves low 16-bit words with VPUNPCKLWD.
	OperationVexUnpackLowPackedWords = "VPUNPCKLWD"

	// OperationVexUnpackHighPackedWords interleaves high 16-bit words with VPUNPCKHWD.
	OperationVexUnpackHighPackedWords = "VPUNPCKHWD"

	// OperationVexUnpackLowPackedDoublewords interleaves low 32-bit words with VPUNPCKLDQ.
	OperationVexUnpackLowPackedDoublewords = "VPUNPCKLDQ"

	// OperationVexUnpackHighPackedDoublewords interleaves high 32-bit words with VPUNPCKHDQ.
	OperationVexUnpackHighPackedDoublewords = "VPUNPCKHDQ"

	// OperationVexUnpackHighPackedQuadwords interleaves high 64-bit quadwords with
	// VPUNPCKHQDQ.
	OperationVexUnpackHighPackedQuadwords = "VPUNPCKHQDQ"

	// OperationArm64Test sets flags from a 64-bit bitwise AND on arm64.
	OperationArm64Test = "TST"

	// OperationArm64CompareAndBranchIfNotZero32Bits branches when a 32-bit register is
	// non-zero.
	OperationArm64CompareAndBranchIfNotZero32Bits = "CBNZW"
)
