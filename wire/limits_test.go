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
	"encoding/binary"
	"math"
	"slices"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestVerifyScratchResetReleasesOversizedBuffers(t *testing.T) {
	t.Parallel()

	var scratch VerifyScratch
	bits := scratch.EnsureBits(uint32(maxRetainedBitsetWords)*uint32(bitsPerWord) + 1)
	graph := scratch.ensureDAGScratch(uint32(maxRetainedDAGNodes + 1))
	require.NotEmpty(t, bits)
	require.NotEmpty(t, graph.Depth)
	bits[len(bits)-1] = 1
	graph.Depth[0] = 1
	graph.Paths[0] = 1
	graph.InDegree[0] = 1
	graph.Order[0] = 1
	graph.Visited[0] = 1

	scratch.Reset()

	require.Zero(t, bits[len(bits)-1])
	require.Zero(t, graph.Depth[0])
	require.Zero(t, graph.Paths[0])
	require.Zero(t, graph.InDegree[0])
	require.Zero(t, graph.Order[0])
	require.Zero(t, graph.Visited[0])
	require.Nil(t, scratch.bits)
	require.Nil(t, scratch.dagDepth)
	require.Nil(t, scratch.dagPaths)
	require.Nil(t, scratch.dagInDegree)
	require.Nil(t, scratch.dagOrder)
	require.Nil(t, scratch.dagVisited)
}

func TestVerifyScratchResetRetainsBoundedBuffers(t *testing.T) {
	t.Parallel()

	var scratch VerifyScratch
	bits := scratch.EnsureBits(uint32(maxRetainedBitsetWords) * uint32(bitsPerWord))
	graph := scratch.ensureDAGScratch(uint32(maxRetainedDAGNodes))
	scratch.Reset()

	require.Empty(t, scratch.bits)
	require.Empty(t, scratch.dagDepth)
	require.Same(t, &bits[0], &scratch.EnsureBits(1)[0])
	require.Same(t, &graph.Depth[0], &scratch.ensureDAGScratch(1).Depth[0])
}

func TestDefaultVerifyLimits(t *testing.T) {
	var limits VerifyLimits
	assertZeroAllocations(t, "DefaultVerifyLimits", func() {
		limits = DefaultVerifyLimits()
	})
	require.Equal(t, defaultVerifyLimitsValue(), limits)

	configured := DefaultVerifyLimits(
		func(value VerifyLimits) VerifyLimits {
			value.MaxDepth = 0
			value.MaxSections = 12
			return value
		},
		func(value VerifyLimits) VerifyLimits {
			value.MaxSections += 4
			return value
		},
	)
	require.Equal(t, DefaultMaxDepth, configured.MaxDepth)
	require.Equal(t, uint16(16), configured.MaxSections)
	require.Equal(t, limits, DefaultVerifyLimits())

	strictShort := DefaultVerifyLimits(WithStrictShortHeader())
	require.Equal(t, VerifyStrictCanonical, strictShort.Mode)
	require.True(t, strictShort.StrictShortHeader)
	require.False(t, strictShort.StrictCompactRoot)

	strictBoth := DefaultVerifyLimits(WithStrictCompactRoot(), WithStrictShortHeader())
	require.Equal(t, VerifyStrictCanonical, strictBoth.Mode)
	require.True(t, strictBoth.StrictCompactRoot)
	require.True(t, strictBoth.StrictShortHeader)

	resetStrict := DefaultVerifyLimits(WithStrictCompactRoot(), WithStrictShortHeader(), WithStrictCanonical())
	require.Equal(t, VerifyStrictCanonical, resetStrict.Mode)
	require.False(t, resetStrict.StrictCompactRoot)
	require.False(t, resetStrict.StrictShortHeader)
}

func TestResolveVerifyLimitsChecksDefaultsAndNonMutation(t *testing.T) {
	var fallback VerifyLimits
	resolved := ResolveVerifyLimits(nil, &fallback)
	require.Equal(t, defaultVerifyLimitsValue(), *resolved)
	require.Same(t, &fallback, resolved, "nil limits must not expose the shared defaults")
	resolved.Scratch = new(VerifyScratch)
	resolved.MaxDepth = 1
	var otherFallback VerifyLimits
	require.Equal(t, defaultVerifyLimitsValue(), *ResolveVerifyLimits(nil, &otherFallback),
		"writes through a resolved pointer must not change later defaults")
	require.Equal(t, defaultVerifyLimitsValue(), DefaultVerifyLimits())

	normalised := DefaultVerifyLimits(WithMaxDepth(32))
	resolved = ResolveVerifyLimits(&normalised, &fallback)
	require.Same(t, &normalised, resolved)
	require.Equal(t, uint32(32), resolved.MaxDepth)

	unnormalised := VerifyLimits{MaxDepth: 16, VerifyChecksum: true}
	before := unnormalised
	resolved = ResolveVerifyLimits(&unnormalised, &fallback)
	require.Same(t, &fallback, resolved)
	require.Equal(t, before, unnormalised, "caller VerifyLimits must not be mutated")
	require.Equal(t, DefaultMaxBytes, resolved.MaxBytes)
	require.Equal(t, uint32(16), resolved.MaxDepth)
	require.True(t, resolved.VerifyChecksum)

	assertZeroAllocations(t, "ResolveVerifyLimits(nil)", func() {
		resolved = ResolveVerifyLimits(nil, &fallback)
	})
	assertZeroAllocations(t, "ResolveVerifyLimits(normalised)", func() {
		resolved = ResolveVerifyLimits(&normalised, &fallback)
	})
	assertZeroAllocations(t, "ResolveVerifyLimits(unnormalised)", func() {
		resolved = ResolveVerifyLimits(&unnormalised, &fallback)
	})
}

func TestLengthLimitsDefaultToUnlimited(t *testing.T) {
	t.Parallel()

	defaults := DefaultVerifyLimits()
	require.Equal(t, uint32(math.MaxUint32), defaults.MaxStringBytes)
	require.Equal(t, uint32(math.MaxUint32), defaults.MaxBlobBytes)
	require.Equal(t, uint32(math.MaxUint32), defaults.MaxSliceLength)

	zero := VerifyLimits{}.normalised()
	require.Equal(t, DefaultMaxStringBytes, zero.MaxStringBytes)
	require.Equal(t, DefaultMaxBlobBytes, zero.MaxBlobBytes)
	require.Equal(t, DefaultMaxSliceLength, zero.MaxSliceLength)

	configured := DefaultVerifyLimits(WithMaxStringBytes(3), WithMaxBlobBytes(4), WithMaxSliceLength(5))
	require.Equal(t, uint32(3), configured.MaxStringBytes)
	require.Equal(t, uint32(4), configured.MaxBlobBytes)
	require.Equal(t, uint32(5), configured.MaxSliceLength)

	restored := DefaultVerifyLimits(WithMaxStringBytes(3), WithMaxStringBytes(0))
	require.Equal(t, DefaultMaxStringBytes, restored.MaxStringBytes)
}

func TestSlabLengthLimits(t *testing.T) {
	t.Parallel()

	slab := make([]byte, 12+5)
	binary.LittleEndian.PutUint32(slab[0:4], 0)
	binary.LittleEndian.PutUint32(slab[4:8], 2)
	binary.LittleEndian.PutUint32(slab[8:12], 5)
	copy(slab[12:], "abcde")

	require.NoError(t, VerifyStringSlabLimits(slab, 2, nil))
	require.NoError(t, VerifyBlobSlabLimits(slab, 2, nil))
	for _, testCase := range []struct {
		limit uint32
		fails bool
	}{{0, false}, {2, true}, {3, false}, {4, false}} {
		limits := VerifyLimits{MaxStringBytes: testCase.limit, MaxBlobBytes: testCase.limit}
		stringErr := VerifyStringSlabLimits(slab, 2, &limits)
		blobErr := VerifyBlobSlabLimits(slab, 2, &limits)
		if testCase.fails {
			require.ErrorIs(t, stringErr, ErrLimitExceeded, "limit=%d", testCase.limit)
			require.ErrorIs(t, blobErr, ErrLimitExceeded, "limit=%d", testCase.limit)
			continue
		}
		require.NoError(t, stringErr, "limit=%d", testCase.limit)
		require.NoError(t, blobErr, "limit=%d", testCase.limit)
	}

	truncated := VerifyLimits{MaxStringBytes: 1, MaxBlobBytes: 1}
	require.ErrorIs(t, VerifyStringSlabLimits(slab[:8], 2, &truncated), ErrBoundsViolation)
	require.ErrorIs(t, VerifyBlobSlabLimits(slab[:8], 2, &truncated), ErrBoundsViolation)

	invalid := slices.Clone(slab)
	invalid[13] = 0xFF
	require.ErrorIs(t, VerifyStringSlabLimits(invalid, 2, &VerifyLimits{}), ErrInvalidUTF8)
	require.NoError(t, VerifyStringSlabLimits(invalid, 2, &VerifyLimits{SkipUTF8Check: true}))
}

func TestEncodeOptionsComposeWithoutDroppingFields(t *testing.T) {
	t.Parallel()

	salt := []byte("pepper")
	resolved := ApplyEncodeOptions(WithInvalidUTF8(UTF8Replace), WithFingerprintSalt(salt), WithChecksum(true), WithChecksum(false))
	require.Equal(t, UTF8Replace, resolved.InvalidUTF8)
	require.Equal(t, salt, resolved.FingerprintSalt)
	require.False(t, resolved.Checksum)

	reordered := ApplyEncodeOptions(WithChecksum(true), WithFingerprintSalt(salt), WithInvalidUTF8(UTF8Replace), WithInvalidUTF8(UTF8Reject))
	require.Equal(t, UTF8Reject, reordered.InvalidUTF8)
	require.Equal(t, salt, reordered.FingerprintSalt)
	require.True(t, reordered.Checksum)
	require.Nil(t, reordered.Limits)
}

func TestWithEncodeLimitsKeepsACopyOfTheLimits(t *testing.T) {
	t.Parallel()

	limits := DefaultVerifyLimits(WithMaxDepth(64))
	resolved := ApplyEncodeOptions(WithEncodeLimits(limits), WithChecksum(true))
	limits.MaxDepth = 1
	require.NotNil(t, resolved.Limits)
	require.Equal(t, uint32(64), resolved.Limits.MaxDepth)
	require.True(t, resolved.Checksum)
}

func TestLimitsOptionsAndNormalisation(t *testing.T) {
	t.Parallel()

	scratch := &VerifyScratch{}
	limits := DefaultVerifyLimits(
		nil,
		WithMaxBytes(128<<20),
		WithMaxSections(32),
		WithMaxRecordsTotal(10_000),
		WithMaxStrings(5000),
		WithMaxBlobs(2500),
		WithMaxDepth(64),
		WithMaxDAGNodes(1024),
		WithMaxDAGExpandedPaths(50_000),
		WithMaxRecordStride(1024),
		WithStrictCanonical(),
		WithRequireChecksum(true),
		WithVerifyChecksum(false),
		WithSkipUTF8Check(true),
		WithVerifyScratch(scratch),
	)

	assert.Equal(t, uint64(128<<20), limits.MaxBytes)
	assert.Equal(t, uint16(32), limits.MaxSections)
	assert.Equal(t, uint64(10_000), limits.MaxRecordsTotal)
	assert.Equal(t, uint32(5000), limits.MaxStrings)
	assert.Equal(t, uint32(2500), limits.MaxBlobs)
	assert.Equal(t, uint32(64), limits.MaxDepth)
	assert.Equal(t, uint32(1024), limits.MaxDAGNodes)
	assert.Equal(t, uint64(50_000), limits.MaxDAGExpandedPaths)
	assert.Equal(t, uint32(1024), limits.MaxRecordStride)
	assert.Equal(t, VerifyStrictCanonical, limits.Mode)
	assert.True(t, limits.RequireChecksum)
	assert.False(t, limits.VerifyChecksum)
	assert.True(t, limits.SkipUTF8Check)
	assert.Same(t, scratch, limits.Scratch)

	zeroNormalised := (VerifyLimits{}).normalised()
	assert.Equal(t, DefaultMaxBytes, zeroNormalised.MaxBytes)
	assert.Equal(t, DefaultMaxSections, zeroNormalised.MaxSections)
	assert.Equal(t, DefaultMaxRecordsTotal, zeroNormalised.MaxRecordsTotal)
	assert.Equal(t, DefaultMaxStrings, zeroNormalised.MaxStrings)
	assert.Equal(t, DefaultMaxBlobs, zeroNormalised.MaxBlobs)
	assert.Equal(t, DefaultMaxDepth, zeroNormalised.MaxDepth)
	assert.Equal(t, DefaultMaxDAGNodes, zeroNormalised.MaxDAGNodes)
	assert.Equal(t, DefaultMaxDAGExpandedPaths, zeroNormalised.MaxDAGExpandedPaths)
	assert.Equal(t, DefaultMaxRecordStride, zeroNormalised.MaxRecordStride)

	for _, overLimit := range []uint64{MaxWireBytesV1 + 1, 0x80000000, math.MaxUint64} {
		clamped := DefaultVerifyLimits(WithMaxBytes(overLimit))
		assert.Equal(t, MaxWireBytesV1, clamped.MaxBytes)
	}
	maximumLimits := DefaultVerifyLimits(WithMaxBytes(MaxWireBytesV1))
	assert.Equal(t, MaxWireBytesV1, maximumLimits.MaxBytes)

	encoder := ApplyEncodeOptions(
		nil,
		WithChecksum(true),
		WithFingerprintSalt([]byte("isa-v2")),
	)
	assert.True(t, encoder.Checksum)
	assert.Equal(t, []byte("isa-v2"), encoder.FingerprintSalt)
}

func TestVerifyScratchEnsureBitsAndReset(t *testing.T) {
	t.Parallel()

	var scratch VerifyScratch
	assert.Nil(t, scratch.EnsureBits(0))

	singleBit := scratch.EnsureBits(1)
	require.Len(t, singleBit, 1)
	singleBit[0] = 0xDEADBEEF

	singleWord := scratch.EnsureBits(64)
	require.Len(t, singleWord, 1)
	assert.Equal(t, uint64(0), singleWord[0])

	expandedBits := scratch.EnsureBits(65)
	require.Len(t, expandedBits, 2)
	expandedBits[0] = 1
	expandedBits[1] = 2

	scratch.Reset()
	reusedBits := scratch.EnsureBits(128)
	require.Len(t, reusedBits, 2)
	assert.Equal(t, uint64(0), reusedBits[0])
	assert.Equal(t, uint64(0), reusedBits[1])
}

func TestBitsetWordsCoversEveryBitCount(t *testing.T) {
	t.Parallel()

	for _, test := range []struct {
		bitCount uint32
		want     int
	}{
		{bitCount: 0, want: 0},
		{bitCount: 1, want: 1},
		{bitCount: 64, want: 1},
		{bitCount: 65, want: 2},
		{bitCount: DefaultMaxStrings + 1, want: int((uint64(DefaultMaxStrings) + 1 + wordRoundingMask) / bitsPerWord)},
		{bitCount: math.MaxUint32, want: 1 << 26},
	} {
		got := bitsetWords(test.bitCount)
		assert.Equal(t, test.want, got, "bit count %d", test.bitCount)
		assert.LessOrEqual(t, uint64(got), maxBitsetWords)
		assert.GreaterOrEqual(t, uint64(got)*bitsPerWord, uint64(test.bitCount))
	}

	var scratch VerifyScratch
	bits := scratch.EnsureBits(DefaultMaxStrings + 1)
	require.Len(t, bits, bitsetWords(DefaultMaxStrings+1), "the generated Count + 1 at the default MaxStrings")
}

func TestVerifyScratchEnsureDAGScratch(t *testing.T) {
	t.Parallel()

	var scratch VerifyScratch

	empty := scratch.ensureDAGScratch(0)
	assert.Nil(t, empty.Depth)
	assert.Nil(t, empty.Paths)
	assert.Nil(t, empty.InDegree)
	assert.Nil(t, empty.Order)
	assert.Nil(t, empty.Visited)

	overLimit := scratch.ensureDAGScratch(1<<20 + 1)
	assert.Nil(t, overLimit.Depth)

	first := scratch.ensureDAGScratch(3000)
	require.Len(t, first.Depth, 3000)
	require.Len(t, first.Paths, 3000)
	require.Len(t, first.InDegree, 3000)
	require.Len(t, first.Order, 3000)
	require.Len(t, first.Visited, (3000+63)/64)

	first.Depth[0] = 7
	first.Paths[2999] = 42
	first.InDegree[10] = 3
	first.Order[10] = 99
	first.Visited[0] = 0xFF

	second := scratch.ensureDAGScratch(2500)
	require.Len(t, second.Depth, 2500)
	assert.Equal(t, uint16(0), second.Depth[0])
	assert.Equal(t, uint32(0), second.InDegree[10])
	assert.Equal(t, uint32(0), second.Order[10])
	assert.Equal(t, uint64(0), second.Visited[0])
	assert.Equal(t, cap(first.Depth), cap(second.Depth))

	initialCapacity := cap(second.Depth)
	scratch.Reset()
	reused := scratch.ensureDAGScratch(2500)
	assert.Equal(t, initialCapacity, cap(reused.Depth))

	large := scratch.ensureDAGScratch(20_000)
	require.Len(t, large.Depth, 20_000)
	large.Depth[19_999] = 1
	scratch.Reset()
	afterLargeReset := scratch.ensureDAGScratch(64)
	require.Len(t, afterLargeReset.Depth, 64)
	assert.Less(t, cap(afterLargeReset.Depth), 20_000)
}

func TestLimitsHotPathsDoNotAllocate(t *testing.T) {
	var scratch VerifyScratch
	_ = scratch.EnsureBits(100_000)
	var bits []uint64
	assertZeroAllocations(t, "VerifyScratch.EnsureBits (warm)", func() {
		bits = scratch.EnsureBits(100_000)
	})
	require.NotEmpty(t, bits)

	_ = scratch.ensureDAGScratch(4096)
	var graph dagArrays
	assertZeroAllocations(t, "VerifyScratch.ensureDAGScratch (warm)", func() {
		graph = scratch.ensureDAGScratch(4096)
	})
	require.Len(t, graph.Depth, 4096)

	var encoderOptions EncodeOptions
	assertZeroAllocations(t, "ApplyEncodeOptions(WithChecksum(true))", func() {
		encoderOptions = ApplyEncodeOptions(WithChecksum(true))
	})
	require.True(t, encoderOptions.Checksum)
	assertZeroAllocations(t, "ApplyEncodeOptions(WithChecksum(false))", func() {
		encoderOptions = ApplyEncodeOptions(WithChecksum(false))
	})
	require.False(t, encoderOptions.Checksum)
	assertZeroAllocations(t, "ApplyEncodeOptions(WithShortHeader(true))", func() {
		encoderOptions = ApplyEncodeOptions(WithShortHeader(true))
	})
	require.True(t, encoderOptions.ShortHeader)
	assertZeroAllocations(t, "ApplyEncodeOptions(WithShortHeader(false))", func() {
		encoderOptions = ApplyEncodeOptions(WithShortHeader(false))
	})
	require.False(t, encoderOptions.ShortHeader)
}

func TestResolveVerifyLimitsWithoutFallback(t *testing.T) {
	t.Parallel()
	resolved := ResolveVerifyLimits(nil, nil)
	require.NotNil(t, resolved)
	require.NotSame(t, &standardVerifyLimits, resolved)
	require.Equal(t, standardVerifyLimits, *resolved)

	custom := DefaultVerifyLimits()
	custom.MaxDepth = 7
	resolved = ResolveVerifyLimits(&custom, nil)
	require.Equal(t, uint32(7), resolved.MaxDepth)
}
