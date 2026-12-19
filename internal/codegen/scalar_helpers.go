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

package codegen

import (
	"go/ast"
	"go/token"
	"math"

	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

// signedBits returns the zero-extended two's complement wire bit pattern for value.
//
// Takes value (int64) which holds the signed integer or enum value.
// Takes kind (schema.ScalarKind) which selects the wire width.
//
// Returns uint64 which holds value's masked wire bits.
func signedBits(value int64, kind schema.ScalarKind) uint64 {
	return maskScalarBits(uint64(value), kind) //nolint:gosec // G115: intentional two's complement wire bit pattern
}

// maskScalarBits zero-extends raw scalar bits to the wire width of kind.
//
// Takes bits (uint64) which holds the raw integer bit pattern.
// Takes kind (schema.ScalarKind) which selects the wire width.
//
// Returns uint64 which holds bits masked to the wire width of kind.
func maskScalarBits(bits uint64, kind schema.ScalarKind) uint64 {
	const (
		mask8  uint64 = 0xff
		mask16 uint64 = 0xffff
		mask32 uint64 = 0xffffffff
	)
	switch kind {
	case schema.ScalarBool, schema.ScalarU8, schema.ScalarI8:
		return bits & mask8
	case schema.ScalarU16, schema.ScalarI16:
		return bits & mask16
	case schema.ScalarU32, schema.ScalarI32, schema.ScalarF32:
		return bits & mask32
	case schema.ScalarU64, schema.ScalarI64, schema.ScalarF64, schema.ScalarNone:
		return bits
	}
	return bits
}

// floatDefaultBits encodes a floating-point schema default as raw IEEE 754 bits.
//
// Takes kind (schema.ScalarKind) which selects float32 or float64.
// Takes value (float64) which supplies the default value.
// Takes rawIEEE (bool) which preserves raw NaN/negative-zero bit patterns.
//
// Returns uint64 which holds the wire bit pattern of value.
func floatDefaultBits(kind schema.ScalarKind, value float64, rawIEEE bool) uint64 {
	if kind == schema.ScalarF32 {
		if rawIEEE {
			return uint64(math.Float32bits(float32(value)))
		}
		return uint64(wire.CanonicalF32Bits(float32(value)))
	}
	if rawIEEE {
		return math.Float64bits(value)
	}
	return wire.CanonicalF64Bits(value)
}

// signedInteger builds a signed integer literal AST expression (supporting negative
// values via unary minus).
//
// Takes value (int) which supplies the signed integer.
//
// Returns ast.Expr which represents value in Go syntax.
func signedInteger(value int) ast.Expr {
	if value < 0 {
		return unary(token.SUB, integer(-value))
	}
	return integer(value)
}
