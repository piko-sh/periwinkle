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
	"sync/atomic"
)

// LimitsPreset stores the default verification limits for one generated root.
//
// The zero value uses the standard defaults. Encoders use the preset only when the schema
// sets verify_on_encode_default.
//
// A LimitsPreset supports concurrent use. Do not copy it after first use.
type LimitsPreset struct {
	// override holds the limits set by SetDefault, or nil for the standard defaults.
	override atomic.Pointer[VerifyLimits]
}

// Resolve uses the package default when the caller supplies no limits.
//
// Treat the shared default as read-only. A nil receiver has no default.
//
// Takes limits (*VerifyLimits) which overrides the default when non-nil.
//
// Returns *VerifyLimits which points to the caller's limits, the shared default or nil if
// neither is set.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (p *LimitsPreset) Resolve(limits *VerifyLimits) *VerifyLimits {
	if limits != nil || p == nil {
		return limits
	}
	return p.override.Load()
}

// SetDefault replaces the limits used by subsequent calls to Resolve(nil).
//
// The preset stores a normalised copy without Scratch because concurrent checks need
// separate scratch space. Previously returned pointers keep their original limits. A nil
// receiver ignores the call.
//
// Takes limits (*VerifyLimits) which supplies the new default, or nil to clear it.
func (p *LimitsPreset) SetDefault(limits *VerifyLimits) {
	if p == nil {
		return
	}
	if limits == nil {
		p.override.Store(nil)
		return
	}
	stored := limits.normalised()
	stored.Scratch = nil
	p.override.Store(&stored)
}

// PrepareEncodeOptions enables required frame features in place.
//
// PrepareEncodeOptions stores fallback in options.Limits when that field is nil. If both
// are nil, the settings stay unchanged. Passing nil for options causes a panic.
//
// Takes options (*EncodeOptions) which receives the updated settings.
// Takes fallback (*VerifyLimits) which supplies the encoder's limits, or nil.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func PrepareEncodeOptions(options *EncodeOptions, fallback *VerifyLimits) {
	if options.Limits == nil {
		options.Limits = fallback
	}
	if options.Limits != nil {
		alignEncodeOptionsInPlace(options)
	}
}

// AlignEncodeOptions enables the frame features required by the verification limits.
//
// Strict mode enables the compact root and short header layouts when requested. A
// required checksum is enabled only for full headers. Existing features stay enabled, so
// conflicting settings can still fail during encoding or verification.
//
// Takes options (EncodeOptions) which supplies the requested settings and limits.
//
// Returns EncodeOptions which contains the adjusted settings, or the original settings if
// Limits is nil.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func AlignEncodeOptions(options EncodeOptions) EncodeOptions {
	if options.Limits != nil {
		alignEncodeOptionsInPlace(&options)
	}
	return options
}

// alignEncodeOptionsInPlace enables required checksums and strict layouts in place.
//
// The call panics if options or options.Limits is nil.
//
// Takes options (*EncodeOptions) which supplies the limits and receives the settings.
//
//go:noinline
func alignEncodeOptionsInPlace(options *EncodeOptions) {
	limits := options.Limits
	if limits.Mode == VerifyStrictCanonical {
		options.CompactRoot = options.CompactRoot || limits.StrictCompactRoot
		options.ShortHeader = options.ShortHeader || limits.StrictShortHeader
	}
	if limits.RequireChecksum && !options.ShortHeader {
		options.Checksum = true
	}
}

// With applies non-nil options to a copy of o in argument order.
//
// Takes options (...EncodeOption) which override the existing settings.
//
// Returns EncodeOptions which contains the combined settings.
func (o EncodeOptions) With(options ...EncodeOption) EncodeOptions {
	for _, option := range options {
		if option != nil {
			o = option(o)
		}
	}
	return o
}

// trustedVerifyLimits prepares compatible-mode limits for a trusted frame.
//
// Strict mode still requires a matching fingerprint when identity checks are enabled and
// the header contains one.
//
// Takes limits (*VerifyLimits) which supplies the caller's limits, or nil for the
// standard defaults.
//
// Returns VerifyLimits which keeps normalised numeric limits and skips UTF-8 and checksum
// checks.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func trustedVerifyLimits(limits *VerifyLimits) VerifyLimits {
	resolved := standardVerifyLimits
	if limits != nil {
		resolved = limits.normalised()
	}
	resolved.RequireFingerprint = resolved.RequireFingerprint || resolved.Mode != VerifyCompatible
	resolved.Mode = VerifyCompatible
	resolved.SkipUTF8Check = true
	resolved.VerifyChecksum = false
	resolved.RequireChecksum = false
	return resolved
}

// checkTrustedFrame checks the frame size before any requested identity comparison.
//
// The compatibility ID must match when identity checks are enabled. A full header also
// needs a matching fingerprint in strict mode or when RequireFingerprint is set.
//
// Takes buffer ([]byte) which holds the trusted frame.
// Takes header (*Header) which holds the parsed header of buffer.
// Takes limits (*VerifyLimits) which supplies normalised limits.
// Takes compatibilityID (uint64) which is the expected compatibility ID.
// Takes fingerprint ([fingerprintSize]byte) which is the expected schema fingerprint.
// Takes checkIdentity (bool) which enables the identity comparison.
//
// Returns error which is ErrInvalidValue for a nil header or limits, ErrLimitExceeded for
// an oversized frame or ErrSchemaMismatch for an identity mismatch.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func checkTrustedFrame(
	buffer []byte,
	header *Header,
	limits *VerifyLimits,
	compatibilityID uint64,
	fingerprint [fingerprintSize]byte,
	checkIdentity bool,
) error {
	if header == nil || limits == nil {
		return ErrInvalidValue
	}
	if uint64(len(buffer)) > limits.MaxBytes {
		return ErrLimitExceeded
	}
	if !checkIdentity {
		return nil
	}
	if header.SchemaCompatibilityID != compatibilityID {
		return ErrSchemaMismatch
	}
	if (limits.Mode != VerifyCompatible || limits.RequireFingerprint) && header.Flags&FlagShortHeader == 0 &&
		header.SchemaFingerprint != fingerprint {
		return ErrSchemaMismatch
	}
	return nil
}

// OpenTrustedFrame checks a trusted frame's directory, size and optional schema identity.
//
// Directory errors take precedence over size errors. An oversized frame fails before
// the identity check. The section metadata may change even on failure.
//
// When identity.Check is true, the compatibility ID must match. Full headers also need a
// matching fingerprint in strict mode or when RequireFingerprint is set. Short headers
// carry only the compatibility ID.
//
// Takes buffer ([]byte) which holds the trusted frame.
// Takes specs ([]SectionSpec) which lists the schema's sections in ascending ID order.
// Takes rootSectionID (uint16) which identifies the expected root section.
// Takes sections ([]SectionMeta) which receives the metadata and must have at least
// one slot per spec.
// Takes limits (*VerifyLimits) which supplies the caller's limits, or nil for the
// standard defaults.
// Takes identity (TrustedIdentity) which selects the identity check and expected IDs.
//
// Returns VerifyLimits which selects compatible mode with normalised numeric limits
// and no UTF-8 or checksum checks, or the zero value on error.
// Returns error which reports an OpenTrustedDirectory failure, ErrLimitExceeded or
// ErrSchemaMismatch.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func OpenTrustedFrame(
	buffer []byte,
	specs []SectionSpec,
	rootSectionID uint16,
	sections []SectionMeta,
	limits *VerifyLimits,
	identity TrustedIdentity,
) (VerifyLimits, error) {
	header, err := OpenTrustedDirectory(buffer, specs, rootSectionID, sections)
	if err != nil {
		return VerifyLimits{}, err
	}
	trusted := trustedVerifyLimits(limits)
	if err := checkTrustedFrame(buffer, &header, &trusted, identity.CompatibilityID, identity.Fingerprint, identity.Check); err != nil {
		return VerifyLimits{}, err
	}
	return trusted, nil
}

// TrustedIdentity selects the schema identity check of OpenTrustedFrame.
type TrustedIdentity struct {
	// CompatibilityID is the expected compatibility ID.
	CompatibilityID uint64

	// Fingerprint is the expected schema fingerprint.
	Fingerprint [fingerprintSize]byte

	// Check enables schema identity checks for the trusted frame.
	Check bool
}
