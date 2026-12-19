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

package schema

import (
	"strings"
)

const (
	// emitAccessorFamilyCount counts the optional accessor families.
	emitAccessorFamilyCount = 5

	// emitValueNone names the none keyword for emit options.
	emitValueNone = "none"

	// emitValueAll names the all keyword for emit accessors.
	emitValueAll = "all"

	// emitValueFull names the full keyword for the decode option.
	emitValueFull = "full"

	// emitValueRoot names the root keyword for the decode option.
	emitValueRoot = "root"
)

// EmitDecodeMode selects how much owned decoding code a schema's emit block requests.
type EmitDecodeMode uint8

const (
	// EmitDecodeDefault leaves the decode mode unset so generator defaults apply.
	EmitDecodeDefault EmitDecodeMode = iota

	// EmitDecodeNone omits Decode, DecodeInto and the reusable decoder.
	EmitDecodeNone

	// EmitDecodeRoot emits root Decode, DecodeInto and Decoder without child decoders.
	EmitDecodeRoot

	// EmitDecodeFull emits root and child decoders.
	EmitDecodeFull
)

// EmitAccessors selects optional view accessor families in a schema's emit block.
type EmitAccessors uint8

const (
	// EmitAccessorPinned selects Pinned string accessors.
	EmitAccessorPinned EmitAccessors = 1 << iota

	// EmitAccessorBytes selects borrowed Bytes string accessors.
	EmitAccessorBytes

	// EmitAccessorReference selects exported raw string and blob reference accessors.
	EmitAccessorReference

	// EmitAccessorIter selects iter.Seq and iter.Seq2 accessors on slices and maps.
	EmitAccessorIter

	// EmitAccessorCounts selects record and vector count accessors on root views.
	EmitAccessorCounts

	// EmitAccessorsAll selects every optional accessor family.
	EmitAccessorsAll = EmitAccessorPinned | EmitAccessorBytes | EmitAccessorReference | EmitAccessorIter | EmitAccessorCounts
)

// String returns the canonical .pwk keyword for m.
//
// Returns string which names the decode mode or reports an unknown value.
func (m EmitDecodeMode) String() string {
	switch m {
	case EmitDecodeDefault:
		return ""
	case EmitDecodeNone:
		return emitValueNone
	case EmitDecodeRoot:
		return emitValueRoot
	case EmitDecodeFull:
		return emitValueFull
	default:
		return labelUnknown
	}
}

// String formats a as a canonical .pwk accessors value.
//
// Returns string which is "none", "all" or a comma-space separated list in canonical
// order.
func (a EmitAccessors) String() string {
	masked := a & EmitAccessorsAll
	if masked == 0 {
		return emitValueNone
	}
	if masked == EmitAccessorsAll {
		return emitValueAll
	}
	names := make([]string, 0, emitAccessorFamilyCount)
	if masked&EmitAccessorPinned != 0 {
		names = append(names, "pinned")
	}
	if masked&EmitAccessorBytes != 0 {
		names = append(names, "bytes")
	}
	if masked&EmitAccessorReference != 0 {
		names = append(names, "reference")
	}
	if masked&EmitAccessorIter != 0 {
		names = append(names, "iter")
	}
	if masked&EmitAccessorCounts != 0 {
		names = append(names, "counts")
	}
	return strings.Join(names, ", ")
}

// EmitConfig stores optional code generation surface defaults declared in a .pwk emit
// block.
//
// EmitConfig is excluded from wire layout, CanonicalASTBytes, LineageASTBytes,
// CompatibilityID and Fingerprint.
type EmitConfig struct {
	// Position locates the emit block in the schema source.
	Position Position

	// Decode selects none, root or full decoding when non-zero.
	Decode EmitDecodeMode

	// Accessors selects optional view accessor families when HasAccessors is true.
	Accessors EmitAccessors

	// Encoder enables encoder generation when HasEncoder is true.
	Encoder bool

	// HasEncoder reports whether encoder was declared in the emit block.
	HasEncoder bool

	// Builder enables builder generation when HasBuilder is true.
	Builder bool

	// HasBuilder reports whether builder was declared in the emit block.
	HasBuilder bool

	// Views enables view generation when HasViews is true.
	Views bool

	// HasViews reports whether views was declared in the emit block.
	HasViews bool

	// Partial enables partial, section and directory views when HasPartial is true.
	Partial bool

	// HasPartial reports whether partial was declared in the emit block.
	HasPartial bool

	// Trusted enables TrustedView and Open<Root>Trusted when HasTrusted is true.
	Trusted bool

	// HasTrusted reports whether trusted was declared in the emit block.
	HasTrusted bool

	// HasAccessors reports whether accessors was declared in the emit block.
	HasAccessors bool

	// Identity enables salted identity helpers and AST literals when HasIdentity is true.
	Identity bool

	// HasIdentity reports whether identity was declared in the emit block.
	HasIdentity bool

	// VerifyOnEncode enables encoder-side verification under EncodeOptions.Limits when
	// HasVerifyOnEncode is true.
	VerifyOnEncode bool

	// HasVerifyOnEncode reports whether verify_on_encode was declared in the emit block.
	HasVerifyOnEncode bool

	// VerifyOnEncodeDefault verifies every encoded frame with DefaultVerifyLimits when no
	// explicit Limits are provided and HasVerifyOnEncodeDefault is true.
	VerifyOnEncodeDefault bool

	// HasVerifyOnEncodeDefault reports whether verify_on_encode_default was declared in the
	// emit block.
	HasVerifyOnEncodeDefault bool
}
