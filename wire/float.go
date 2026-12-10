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

package wire

import (
	"math"
)

const (
	// canonicalNaN32Bits is the single canonical quiet NaN bit pattern for float32.
	canonicalNaN32Bits uint32 = 0x7FC00000

	// canonicalNaN64Bits is the single canonical quiet NaN bit pattern for float64.
	canonicalNaN64Bits uint64 = 0x7FF8000000000000

	// negativeZero32Bits is the IEEE 754 negative zero bit pattern for float32.
	negativeZero32Bits uint32 = 0x80000000

	// negativeZero64Bits is the IEEE 754 negative zero bit pattern for float64.
	negativeZero64Bits uint64 = 0x8000000000000000

	// exponentMask32 selects the exponent bits of a float32.
	exponentMask32 uint32 = 0x7F800000

	// fractionMask32 selects the fraction bits of a float32.
	fractionMask32 uint32 = 0x007FFFFF

	// exponentMask64 selects the exponent bits of a float64.
	exponentMask64 uint64 = 0x7FF0000000000000

	// fractionMask64 selects the fraction bits of a float64.
	fractionMask64 uint64 = 0x000FFFFFFFFFFFFF
)

// CanonicalF32Bits maps negative zero to positive zero and every NaN to
// canonicalNaN32Bits.
//
// Takes value (float32) which supplies the number to encode.
//
// Returns uint32 which preserves all other bit patterns.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:compiler-differential reference=noopt claim=P-WIRE-FLOAT
//rocq:nopanic claim=P-WIRE-FLOAT
//rocq:ensures result != negativeZero32Bits claim=P-WIRE-FLOAT
//rocq:ensures isnan(value) ==> result == canonicalNaN32Bits claim=P-WIRE-FLOAT
//rocq:ensures !isnan(value) && value == tofloat32(0.0) ==> result == 0 claim=P-WIRE-FLOAT
func CanonicalF32Bits(value float32) uint32 {
	return canonicalF32Raw(math.Float32bits(value))
}

// CanonicalF64Bits maps negative zero to positive zero and every NaN to
// canonicalNaN64Bits.
//
// Takes value (float64) which supplies the number to encode.
//
// Returns uint64 which preserves all other bit patterns.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:compiler-differential reference=noopt claim=P-WIRE-FLOAT
//rocq:nopanic claim=P-WIRE-FLOAT
//rocq:ensures result != negativeZero64Bits claim=P-WIRE-FLOAT
//rocq:ensures isnan(value) ==> result == canonicalNaN64Bits claim=P-WIRE-FLOAT
//rocq:ensures !isnan(value) && value == 0.0 ==> result == 0 claim=P-WIRE-FLOAT
func CanonicalF64Bits(value float64) uint64 {
	return canonicalF64Raw(math.Float64bits(value))
}

// IsCanonicalF32Bits reports whether raw is a canonical Periwinkle float32 bit pattern.
//
// Takes raw (uint32) which supplies the IEEE 754 bits to check.
//
// Returns bool which is false for negative zero and any NaN other than
// canonicalNaN32Bits.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:compiler-differential reference=noopt claim=P-WIRE-FLOAT
//rocq:nopanic claim=P-WIRE-FLOAT
//rocq:ensures raw == negativeZero32Bits ==> !result claim=P-WIRE-FLOAT
//rocq:ensures raw == canonicalNaN32Bits ==> result claim=P-WIRE-FLOAT
//rocq:ensures raw == 0 ==> result claim=P-WIRE-FLOAT
//rocq:ensures (raw & exponentMask32) == exponentMask32 && (raw & fractionMask32) != 0 ==> result == (raw == canonicalNaN32Bits) claim=P-WIRE-FLOAT
//rocq:proof rocq/proofs/wire/IsCanonicalF32Bits.v#IsCanonicalF32Bits_contract
func IsCanonicalF32Bits(raw uint32) bool {
	return canonicalF32Raw(raw) == raw
}

// IsCanonicalF64Bits reports whether raw is a canonical Periwinkle float64 bit pattern.
//
// Takes raw (uint64) which supplies the IEEE 754 bits to check.
//
// Returns bool which is false for negative zero and any NaN other than
// canonicalNaN64Bits.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:compiler-differential reference=noopt claim=P-WIRE-FLOAT
//rocq:nopanic claim=P-WIRE-FLOAT
//rocq:ensures raw == negativeZero64Bits ==> !result claim=P-WIRE-FLOAT
//rocq:ensures raw == canonicalNaN64Bits ==> result claim=P-WIRE-FLOAT
//rocq:ensures raw == 0 ==> result claim=P-WIRE-FLOAT
//rocq:ensures (raw & exponentMask64) == exponentMask64 && (raw & fractionMask64) != 0 ==> result == (raw == canonicalNaN64Bits) claim=P-WIRE-FLOAT
//rocq:proof rocq/proofs/wire/IsCanonicalF64Bits.v#IsCanonicalF64Bits_contract
func IsCanonicalF64Bits(raw uint64) bool {
	return canonicalF64Raw(raw) == raw
}

// canonicalF32Raw maps negative zero to positive zero and every NaN to
// canonicalNaN32Bits.
//
// Takes raw (uint32) which supplies the original IEEE 754 bits.
//
// Returns uint32 which preserves all other bit patterns.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:compiler-differential reference=noopt claim=P-WIRE-FLOAT
//rocq:idempotent claim=P-WIRE-FLOAT
//rocq:nopanic claim=P-WIRE-FLOAT
//rocq:ensures result != negativeZero32Bits claim=P-WIRE-FLOAT
//rocq:ensures raw == negativeZero32Bits ==> result == 0 claim=P-WIRE-FLOAT
//rocq:ensures (raw & exponentMask32) == exponentMask32 && (raw & fractionMask32) != 0 ==> result == canonicalNaN32Bits claim=P-WIRE-FLOAT
//rocq:ensures raw != negativeZero32Bits && ((raw & exponentMask32) != exponentMask32 || (raw & fractionMask32) == 0) ==> result == raw claim=P-WIRE-FLOAT
//rocq:proof rocq/proofs/wire/canonicalF32Raw.v#canonicalF32Raw_contract
func canonicalF32Raw(raw uint32) uint32 {
	if raw == negativeZero32Bits {
		return 0
	}
	if raw&exponentMask32 == exponentMask32 && raw&fractionMask32 != 0 {
		return canonicalNaN32Bits
	}
	return raw
}

// canonicalF64Raw maps negative zero to positive zero and every NaN to
// canonicalNaN64Bits.
//
// Takes raw (uint64) which supplies the original IEEE 754 bits.
//
// Returns uint64 which preserves all other bit patterns.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:compiler-differential reference=noopt claim=P-WIRE-FLOAT
//rocq:idempotent claim=P-WIRE-FLOAT
//rocq:nopanic claim=P-WIRE-FLOAT
//rocq:ensures result != negativeZero64Bits claim=P-WIRE-FLOAT
//rocq:ensures raw == negativeZero64Bits ==> result == 0 claim=P-WIRE-FLOAT
//rocq:ensures (raw & exponentMask64) == exponentMask64 && (raw & fractionMask64) != 0 ==> result == canonicalNaN64Bits claim=P-WIRE-FLOAT
//rocq:ensures raw != negativeZero64Bits && ((raw & exponentMask64) != exponentMask64 || (raw & fractionMask64) == 0) ==> result == raw claim=P-WIRE-FLOAT
//rocq:proof rocq/proofs/wire/canonicalF64Raw.v#canonicalF64Raw_contract
func canonicalF64Raw(raw uint64) uint64 {
	if raw == negativeZero64Bits {
		return 0
	}
	if raw&exponentMask64 == exponentMask64 && raw&fractionMask64 != 0 {
		return canonicalNaN64Bits
	}
	return raw
}
