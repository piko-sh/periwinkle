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
	"sync"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestLimitsPresetResolvesOverrideAndCallerLimits(t *testing.T) {
	t.Parallel()

	var preset LimitsPreset
	assert.Nil(t, preset.Resolve(nil), "the zero value keeps the standard defaults")

	caller := DefaultVerifyLimits()
	assert.Same(t, &caller, preset.Resolve(&caller))

	override := VerifyLimits{MaxDepth: 7, Scratch: new(VerifyScratch)}
	preset.SetDefault(&override)
	override.MaxDepth = 9
	current := preset.Resolve(nil)
	require.NotNil(t, current)
	assert.Equal(t, uint32(7), current.MaxDepth)
	assert.Nil(t, current.Scratch)
	assert.True(t, current.isNormalised())
	assert.Same(t, current, preset.Resolve(nil), "the default needs no allocation")
	assert.Same(t, &caller, preset.Resolve(&caller))

	preset.SetDefault(nil)
	assert.Nil(t, preset.Resolve(nil))
}

func TestPrepareEncodeOptions(t *testing.T) {
	var options EncodeOptions
	PrepareEncodeOptions(&options, nil)
	assert.Equal(t, EncodeOptions{}, options)
	required := DefaultVerifyLimits(WithRequireChecksum(true))
	PrepareEncodeOptions(&options, &required)
	assert.Same(t, &required, options.Limits)
	assert.True(t, options.Checksum)
	caller := DefaultVerifyLimits()
	options = EncodeOptions{Limits: &caller}
	PrepareEncodeOptions(&options, &required)
	assert.Same(t, &caller, options.Limits)
	assert.False(t, options.Checksum)
	assert.Zero(t, testing.AllocsPerRun(100, func() {
		var prepared EncodeOptions
		PrepareEncodeOptions(&prepared, &required)
	}))
}

func TestLimitsPresetNilReceiver(t *testing.T) {
	t.Parallel()

	var preset *LimitsPreset
	assert.Nil(t, preset.Resolve(nil))
	limits := DefaultVerifyLimits()
	assert.Same(t, &limits, preset.Resolve(&limits))
	preset.SetDefault(&VerifyLimits{})
}

func TestLimitsPresetConcurrentUse(t *testing.T) {
	t.Parallel()

	var preset LimitsPreset
	var group sync.WaitGroup
	for index := range 8 {
		group.Go(func() {
			for step := range 100 {
				if index%2 == 0 {
					preset.SetDefault(&VerifyLimits{MaxDepth: uint32(step + 1)})
					continue
				}
				if current := preset.Resolve(nil); current != nil {
					assert.NotZero(t, current.MaxDepth)
				}
			}
		})
	}
	group.Wait()
}

func TestAlignEncodeOptions(t *testing.T) {
	t.Parallel()

	strict := DefaultVerifyLimits(WithStrictCanonical(), WithStrictCompactRoot(), WithRequireChecksum(true))
	short := DefaultVerifyLimits(WithStrictShortHeader())
	required := DefaultVerifyLimits(WithRequireChecksum(true))
	testCases := []struct {
		name    string
		options EncodeOptions
		want    EncodeOptions
	}{
		{name: "nil limits", options: EncodeOptions{Checksum: false}, want: EncodeOptions{}},
		{name: "required checksum", options: EncodeOptions{Limits: &required}, want: EncodeOptions{Limits: &required, Checksum: true}},
		{name: "short header keeps checksum off", options: EncodeOptions{Limits: &required, ShortHeader: true}, want: EncodeOptions{Limits: &required, ShortHeader: true}},
		{name: "strict compact root", options: EncodeOptions{Limits: &strict}, want: EncodeOptions{Limits: &strict, Checksum: true, CompactRoot: true}},
		{name: "strict short header", options: EncodeOptions{Limits: &short}, want: EncodeOptions{Limits: &short, ShortHeader: true}},
		{name: "never turns off", options: EncodeOptions{Limits: &short, CompactRoot: true, InvalidUTF8: UTF8Replace}, want: EncodeOptions{Limits: &short, CompactRoot: true, ShortHeader: true, InvalidUTF8: UTF8Replace}},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			assert.Equal(t, testCase.want, AlignEncodeOptions(testCase.options))
		})
	}
}

func TestEncodeLimitsHelpersEnableTheRequiredChecksum(t *testing.T) {
	t.Parallel()

	limits := DefaultVerifyLimits(WithRequireChecksum(true))
	options := EncodeOptionsWithLimits(limits)
	assert.True(t, options.Checksum)
	require.NotNil(t, options.Limits)
	assert.True(t, options.Limits.RequireChecksum)

	applied := ApplyEncodeOptions(WithInvalidUTF8(UTF8Replace), WithEncodeLimits(limits))
	assert.True(t, applied.Checksum)
	assert.Equal(t, UTF8Replace, applied.InvalidUTF8)

	disabled := ApplyEncodeOptions(WithEncodeLimits(limits), WithChecksum(false))
	assert.False(t, disabled.Checksum, "a later option wins")

	composed := options.With(WithInvalidUTF8(UTF8Replace), nil, WithCompactRoot(true))
	assert.True(t, composed.Checksum)
	assert.True(t, composed.CompactRoot)
	assert.Equal(t, UTF8Replace, composed.InvalidUTF8)
	assert.False(t, options.CompactRoot, "With works on a copy")
}

func TestTrustedVerifyLimits(t *testing.T) {
	t.Parallel()

	defaults := trustedVerifyLimits(nil)
	assert.Equal(t, VerifyCompatible, defaults.Mode)
	assert.True(t, defaults.SkipUTF8Check)
	assert.False(t, defaults.VerifyChecksum)
	assert.Equal(t, DefaultMaxDepth, defaults.MaxDepth)

	limits := VerifyLimits{Mode: VerifyStrictCanonical, MaxDepth: 9, RequireChecksum: true}
	trusted := trustedVerifyLimits(&limits)
	assert.Equal(t, VerifyCompatible, trusted.Mode)
	assert.False(t, trusted.RequireChecksum)
	assert.True(t, trusted.RequireFingerprint, "strict mode keeps the fingerprint check")
	assert.Equal(t, uint32(9), trusted.MaxDepth)
	assert.Equal(t, DefaultMaxBytes, trusted.MaxBytes)
	assert.Equal(t, VerifyStrictCanonical, limits.Mode, "the input is not changed")
}

func TestCheckTrustedFrame(t *testing.T) {
	t.Parallel()

	fingerprint := [fingerprintSize]byte{1, 2, 3}
	compatible := trustedVerifyLimits(nil)
	requireFingerprint := trustedVerifyLimits(new(DefaultVerifyLimits(WithRequireFingerprint(), WithMaxBytes(64))))
	full := Header{SchemaCompatibilityID: 7, SchemaFingerprint: fingerprint}
	otherFingerprint := Header{SchemaCompatibilityID: 7}
	shortHeader := Header{SchemaCompatibilityID: 7, Flags: FlagShortHeader}
	buffer := make([]byte, 48)
	testCases := []struct {
		header   *Header
		limits   *VerifyLimits
		want     error
		name     string
		buffer   []byte
		identity bool
	}{
		{name: "match", header: &full, limits: &compatible, buffer: buffer, identity: true},
		{name: "compatibility mismatch", header: &Header{SchemaCompatibilityID: 8}, limits: &compatible, buffer: buffer, identity: true, want: ErrSchemaMismatch},
		{name: "skip identity", header: &Header{SchemaCompatibilityID: 8}, limits: &compatible, buffer: buffer},
		{name: "fingerprint ignored in compatible mode", header: &otherFingerprint, limits: &compatible, buffer: buffer, identity: true},
		{name: "fingerprint required", header: &otherFingerprint, limits: &requireFingerprint, buffer: buffer, identity: true, want: ErrSchemaMismatch},
		{name: "short header has no fingerprint", header: &shortHeader, limits: &requireFingerprint, buffer: buffer, identity: true},
		{name: "too large", header: &full, limits: &requireFingerprint, buffer: make([]byte, 72), want: ErrLimitExceeded},
		{name: "nil header", limits: &compatible, buffer: buffer, want: ErrInvalidValue},
		{name: "nil limits", header: &full, buffer: buffer, want: ErrInvalidValue},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			err := checkTrustedFrame(testCase.buffer, testCase.header, testCase.limits, 7, fingerprint, testCase.identity)
			if testCase.want == nil {
				require.NoError(t, err)
				return
			}
			require.ErrorIs(t, err, testCase.want)
		})
	}
}

func TestOpenTrustedFrameRejectsAShortBuffer(t *testing.T) {
	t.Parallel()

	_, err := OpenTrustedFrame(nil, nil, 2, nil, nil, TrustedIdentity{Check: true})
	require.Error(t, err)
}
