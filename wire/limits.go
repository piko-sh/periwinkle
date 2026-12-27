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
	// MaxWireBytesV1 caps frames at 2 GiB minus 8 bytes so offsets and lengths fit in both
	// uint32 and a 32-bit int.
	MaxWireBytesV1 uint64 = 0x7FFFFFF8

	// DefaultMaxBytes is the default maximum accepted wire buffer size (64 MiB).
	DefaultMaxBytes uint64 = 64 << 20

	// DefaultMaxSections is the default maximum number of sections in a directory.
	DefaultMaxSections uint16 = 256

	// DefaultMaxRecordsTotal caps the sum of records and fixed vector elements.
	DefaultMaxRecordsTotal uint64 = 4_000_000

	// DefaultMaxStrings is the default cap on entries in StringSlab.
	DefaultMaxStrings uint32 = 1_000_000

	// DefaultMaxBlobs is the default cap on entries in BlobSlab.
	DefaultMaxBlobs uint32 = 1_000_000

	// DefaultMaxDepth limits tree height and DAG path length by default.
	DefaultMaxDepth uint32 = 256

	// DefaultMaxDAGNodes limits the vertices across one recursive DAG.
	DefaultMaxDAGNodes uint32 = 65_536

	// DefaultMaxDAGExpandedPaths limits the expanded paths from each DAG node.
	DefaultMaxDAGExpandedPaths uint64 = 1_000_000

	// DefaultMaxRecordStride limits the record width in bytes.
	DefaultMaxRecordStride uint32 = 65_536

	// DefaultMaxStringBytes places no limit on the byte length of one string.
	DefaultMaxStringBytes uint32 = math.MaxUint32

	// DefaultMaxBlobBytes places no limit on the byte length of one blob.
	DefaultMaxBlobBytes uint32 = math.MaxUint32

	// DefaultMaxSliceLength places no limit on the element count of one slice or map.
	DefaultMaxSliceLength uint32 = math.MaxUint32

	// StackStringBitsetMax is the maximum string count verified using a stack bitset.
	StackStringBitsetMax uint32 = 65_536

	// StackDAGNodesMax is the maximum DAG node count verified using stack arrays.
	StackDAGNodesMax uint32 = 2048

	// bitsPerWord counts the flags in one bitset word.
	bitsPerWord uint64 = 64

	// wordRoundingMask rounds a bit count up before division by bitsPerWord.
	wordRoundingMask uint64 = 63

	// maxBitsetWords limits the number of words in a scratch bitset.
	maxBitsetWords uint64 = 1 << 27

	// maxDAGScratchNodes limits each reusable graph allocation.
	maxDAGScratchNodes uint64 = 1 << 20

	// maxRetainedDAGNodes limits graph capacity retained by Reset.
	maxRetainedDAGNodes int = 1 << 14

	// maxRetainedBitsetWords limits retained string tracking storage to 1 MiB.
	maxRetainedBitsetWords int = 1 << 17
)

// VerifyMode selects compatible or strict canonical verification semantics.
type VerifyMode uint8

const (
	// VerifyCompatible allows append-only changes with the same compatibility ID.
	VerifyCompatible VerifyMode = iota

	// VerifyStrictCanonical requires the selected header and root layouts, current record
	// strides and no unused strings. Full headers must match the schema fingerprint.
	VerifyStrictCanonical
)

// UTF8Policy selects how encoders treat strings that are not valid UTF-8.
type UTF8Policy uint8

const (
	// UTF8Reject fails encoding with ErrInvalidUTF8 for any invalid string.
	UTF8Reject UTF8Policy = iota

	// UTF8Replace maps each run of invalid bytes in a value string to U+FFFD.
	//
	// Map and @sorted_by keys reject invalid UTF-8 because replacement could reorder entries
	// or merge distinct keys.
	UTF8Replace
)

var (
	// standardVerifyLimits supplies a read-only copy of the defaults.
	standardVerifyLimits = defaultVerifyLimitsValue()
)

// VerifyScratch reuses storage across string and graph checks.
//
// The zero value is ready to use. Each concurrent check needs its own VerifyScratch, even
// when different VerifyLimits values point to the same storage.
//
//rocq:invariant len(self.bits) <= maxBitsetWords claim=P-PERF-BITSET
//rocq:invariant len(self.dagDepth) <= maxDAGScratchNodes claim=P-PERF-BITSET
//rocq:invariant len(self.dagPaths) <= maxDAGScratchNodes claim=P-PERF-BITSET
//rocq:invariant len(self.dagInDegree) <= maxDAGScratchNodes claim=P-PERF-BITSET
//rocq:invariant len(self.dagOrder) <= maxDAGScratchNodes claim=P-PERF-BITSET
//rocq:invariant len(self.dagVisited) <= maxBitsetWords claim=P-PERF-BITSET
type VerifyScratch struct {
	// bits marks referenced strings during strict verification.
	bits []uint64

	// dagDepth backs the reusable depth table.
	dagDepth []uint16

	// dagPaths backs the reusable path counts.
	dagPaths []uint64

	// dagInDegree backs the reusable incoming edge counts.
	dagInDegree []uint32

	// dagOrder backs the reusable topological order.
	dagOrder []uint32

	// dagVisited backs the reusable set of visited graph nodes.
	dagVisited []uint64
}

// EnsureBits reserves a cleared bitset for string references.
//
// All uint32 counts fit. The largest request needs 1<<26 words. Generated verifiers
// reserve one extra bit for reference zero.
//
// Stop using the returned slice before the next EnsureBits or Reset call.
//
// Takes bitCount (uint32) which specifies the number of bits required.
//
// Returns []uint64 which provides bitCount bits or is nil for a zero bitCount.
//
//rocq:no-narrowing claim=P-PERF-BITSET
//rocq:requires self != nil claim=P-PERF-BITSET
//rocq:ensures bitCount == 0 ==> len(result) == 0 claim=P-PERF-BITSET
//rocq:ensures bitCount > 0 ==> len(result) == (bitCount + wordRoundingMask) / bitsPerWord claim=P-PERF-BITSET
//rocq:ensures uint64(len(result)) <= maxBitsetWords claim=P-PERF-BITSET
//rocq:ensures forall index in [0, len(result)): result[index] == 0 claim=P-PERF-BITSET
func (s *VerifyScratch) EnsureBits(bitCount uint32) []uint64 {
	if bitCount == 0 {
		return nil
	}
	words := bitsetWords(bitCount)
	if cap(s.bits) < words {
		s.bits = make([]uint64, words)
		return s.bits
	}
	s.bits = s.bits[:words]
	clear(s.bits)
	return s.bits
}

// Reset clears borrowed storage and releases oversized buffers.
//
// Bitsets above 1 MiB and graph arrays with capacity above 16,384 nodes are discarded.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-BITSET
//rocq:releases self scope=derived claim=P-PERF-BITSET
//rocq:requires self != nil claim=P-PERF-BITSET
//rocq:ensures len(self.bits) == 0 claim=P-PERF-BITSET
//rocq:ensures cap(self.bits) <= maxRetainedBitsetWords claim=P-PERF-BITSET
//rocq:ensures cap(self.dagDepth) > 0 ==> len(self.dagDepth) == 0 && len(self.dagPaths) == 0 && len(self.dagInDegree) == 0 && len(self.dagOrder) == 0 && len(self.dagVisited) == 0 claim=P-PERF-BITSET
func (s *VerifyScratch) Reset() {
	clear(s.bits)
	s.bits = s.bits[:0]
	if s.dagDepth != nil || cap(s.bits) > maxRetainedBitsetWords {
		s.resetLargeBuffers()
	}
}

// resetLargeBuffers clears graph state and releases oversized scratch buffers.
//
//go:noinline
//rocq:allocates 0 claim=P-PERF-BITSET
//rocq:requires self != nil claim=P-PERF-BITSET
//rocq:ensures len(self.dagDepth) == 0 && len(self.dagPaths) == 0 && len(self.dagInDegree) == 0 && len(self.dagOrder) == 0 && len(self.dagVisited) == 0 claim=P-PERF-BITSET
func (s *VerifyScratch) resetLargeBuffers() {
	if cap(s.bits) > maxRetainedBitsetWords {
		s.bits = nil
	}
	clear(s.dagDepth)
	clear(s.dagPaths)
	clear(s.dagInDegree)
	clear(s.dagOrder)
	clear(s.dagVisited)
	if cap(s.dagDepth) > maxRetainedDAGNodes {
		s.dagDepth = nil
		s.dagPaths = nil
		s.dagInDegree = nil
		s.dagOrder = nil
		s.dagVisited = nil
		return
	}
	s.dagDepth = s.dagDepth[:0]
	s.dagPaths = s.dagPaths[:0]
	s.dagInDegree = s.dagInDegree[:0]
	s.dagOrder = s.dagOrder[:0]
	s.dagVisited = s.dagVisited[:0]
}

// ensureDAGScratch prepares cleared arrays for graph verification.
//
// The arrays belong to the receiver. Their contents expire on the next ensureDAGScratch
// or Reset call.
//
// Takes nodeCount (uint32) which specifies the number of graph nodes.
//
// Returns dagArrays which contains zeroed arrays or is empty for zero nodes or more than
// 1,048,576 nodes.
//
//rocq:no-narrowing claim=P-PERF-BITSET
//rocq:requires self != nil claim=P-PERF-BITSET
//rocq:ensures nodeCount == 0 || nodeCount > maxDAGScratchNodes ==> len(result.Depth) == 0 && len(result.Paths) == 0 claim=P-PERF-BITSET
//rocq:ensures nodeCount == 0 || nodeCount > maxDAGScratchNodes ==> len(result.InDegree) == 0 && len(result.Order) == 0 && len(result.Visited) == 0 claim=P-PERF-BITSET
//rocq:ensures nodeCount > 0 && nodeCount <= maxDAGScratchNodes ==> len(result.Depth) == nodeCount && len(result.Paths) == nodeCount claim=P-PERF-BITSET
//rocq:ensures nodeCount > 0 && nodeCount <= maxDAGScratchNodes ==> len(result.InDegree) == nodeCount && len(result.Order) == nodeCount claim=P-PERF-BITSET
//rocq:ensures nodeCount > 0 && nodeCount <= maxDAGScratchNodes ==> len(result.Visited) == (nodeCount + wordRoundingMask) / bitsPerWord claim=P-PERF-BITSET
//rocq:ensures forall index in [0, len(result.Depth)): result.Depth[index] == 0 claim=P-PERF-BITSET
//rocq:ensures forall index in [0, len(result.Paths)): result.Paths[index] == 0 claim=P-PERF-BITSET
//rocq:ensures forall index in [0, len(result.InDegree)): result.InDegree[index] == 0 claim=P-PERF-BITSET
//rocq:ensures forall index in [0, len(result.Order)): result.Order[index] == 0 claim=P-PERF-BITSET
//rocq:ensures forall index in [0, len(result.Visited)): result.Visited[index] == 0 claim=P-PERF-BITSET
func (s *VerifyScratch) ensureDAGScratch(nodeCount uint32) dagArrays {
	if nodeCount == 0 || uint64(nodeCount) > maxDAGScratchNodes {
		return dagArrays{}
	}
	count := int(nodeCount)
	visitedU64 := (uint64(nodeCount) + wordRoundingMask) / bitsPerWord
	if visitedU64 > maxBitsetWords {
		return dagArrays{}
	}
	visitedWords := int(visitedU64)
	s.dagDepth = ensureZeroSlice(s.dagDepth, count)
	s.dagPaths = ensureZeroSlice(s.dagPaths, count)
	s.dagInDegree = ensureZeroSlice(s.dagInDegree, count)
	s.dagOrder = ensureZeroSlice(s.dagOrder, count)
	s.dagVisited = ensureZeroSlice(s.dagVisited, visitedWords)
	return dagArrays{
		Depth:    s.dagDepth,
		Paths:    s.dagPaths,
		InDegree: s.dagInDegree,
		Order:    s.dagOrder,
		Visited:  s.dagVisited,
	}
}

// VerifyLimits sets the size limits and validation policy for a frame.
//
// Zero numeric limits take their defaults. Use DefaultVerifyLimits to enable checksum
// verification by default. A zero VerifyLimits leaves checksum verification disabled.
type VerifyLimits struct {
	// Scratch supplies optional storage for large string and DAG checks and must not be
	// shared by concurrent verifications.
	Scratch *VerifyScratch

	// MaxBytes limits the complete frame size, including alignment padding.
	MaxBytes uint64

	// MaxRecordsTotal limits the combined count of records and vector elements.
	MaxRecordsTotal uint64

	// MaxDAGExpandedPaths limits the expanded paths from each DAG node independently, so the
	// total across roots can exceed the limit.
	MaxDAGExpandedPaths uint64

	// MaxStrings limits the number of distinct non-empty strings.
	MaxStrings uint32

	// MaxBlobs limits the number of non-empty binary blobs.
	MaxBlobs uint32

	// MaxDepth limits tree height and the longest DAG path, counting nodes.
	MaxDepth uint32

	// MaxDAGNodes limits the combined vertex count of each recursive DAG.
	MaxDAGNodes uint32

	// MaxRecordStride limits the accepted record width in bytes.
	MaxRecordStride uint32

	// MaxStringBytes limits each string's byte length when nonzero.
	MaxStringBytes uint32

	// MaxBlobBytes limits each blob's byte length when nonzero.
	MaxBlobBytes uint32

	// MaxSliceLength caps entries per slice or map when nonzero.
	MaxSliceLength uint32

	// MaxSections limits the number of directory entries.
	MaxSections uint16

	// Mode selects compatible or strict canonical verification.
	Mode VerifyMode

	// VerifyChecksum enables CRC32C verification when the frame carries a checksum.
	VerifyChecksum bool

	// RequireChecksum requires a checksum when true and forbids one in strict mode when
	// false.
	RequireChecksum bool

	// RequireFingerprint rejects a missing or mismatched schema fingerprint with
	// ErrSchemaMismatch.
	//
	// Strict mode already compares full-header fingerprints. Compatible readers still allow
	// unknown sections and wider records.
	RequireFingerprint bool

	// SkipUTF8Check allows unchecked string bytes only in compatible mode.
	SkipUTF8Check bool

	// StrictCompactRoot selects compact roots only in strict mode, which
	// WithStrictCompactRoot also enables.
	StrictCompactRoot bool

	// StrictShortHeader selects 24-byte headers only in strict mode, which
	// WithStrictShortHeader also enables.
	StrictShortHeader bool
}

// normalised fills zero numeric limits with defaults and caps MaxBytes at MaxWireBytesV1.
//
// Returns VerifyLimits which contains the effective limits with the original flags and
// scratch pointer.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:idempotent claim=P-WIRE-PHASE0
//rocq:nopanic claim=P-WIRE-PHASE0
//rocq:ensures result.MaxBytes > 0 && result.MaxBytes <= MaxWireBytesV1 claim=P-WIRE-PHASE0
//rocq:ensures result.MaxSections > 0 && result.MaxRecordsTotal > 0 && result.MaxStrings > 0 && result.MaxBlobs > 0 claim=P-WIRE-PHASE0
//rocq:ensures result.MaxDepth > 0 && result.MaxDAGNodes > 0 && result.MaxDAGExpandedPaths > 0 && result.MaxRecordStride > 0 claim=P-WIRE-PHASE0
//rocq:ensures result.MaxStringBytes > 0 && result.MaxBlobBytes > 0 && result.MaxSliceLength > 0 claim=P-WIRE-LENGTHS
func (l VerifyLimits) normalised() VerifyLimits {
	l.normaliseInPlace()
	return l
}

// isNormalised reports whether all numeric limits are already set within valid bounds.
//
// Returns bool which is true when no defaults or capping need to be applied.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires self != nil claim=P-WIRE-PHASE0
//rocq:nopanic claim=P-WIRE-PHASE0
func (l *VerifyLimits) isNormalised() bool {
	return l.MaxBytes-1 < MaxWireBytesV1 &&
		l.MaxSections != 0 &&
		l.MaxRecordsTotal != 0 &&
		l.MaxStrings != 0 &&
		l.MaxBlobs != 0 &&
		l.MaxDepth != 0 &&
		l.MaxDAGNodes != 0 &&
		l.MaxDAGExpandedPaths != 0 &&
		l.MaxRecordStride != 0 &&
		l.MaxStringBytes != 0 &&
		l.MaxBlobBytes != 0 &&
		l.MaxSliceLength != 0
}

// normaliseInPlace applies numeric defaults and the v1 byte ceiling when limits exist.
//
// A receiver whose numeric limits are already normalised is read-only during this call.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-PHASE0
func (l *VerifyLimits) normaliseInPlace() {
	if l == nil {
		return
	}
	l.MaxBytes = normaliseMaxBytes(l.MaxBytes)
	l.MaxSections = defaultLimitU16(l.MaxSections, DefaultMaxSections)
	l.MaxRecordsTotal = defaultLimitU64(l.MaxRecordsTotal, DefaultMaxRecordsTotal)
	l.MaxStrings = defaultLimitU32(l.MaxStrings, DefaultMaxStrings)
	l.MaxBlobs = defaultLimitU32(l.MaxBlobs, DefaultMaxBlobs)
	l.MaxDepth = defaultLimitU32(l.MaxDepth, DefaultMaxDepth)
	l.MaxDAGNodes = defaultLimitU32(l.MaxDAGNodes, DefaultMaxDAGNodes)
	l.MaxDAGExpandedPaths = defaultLimitU64(l.MaxDAGExpandedPaths, DefaultMaxDAGExpandedPaths)
	l.MaxRecordStride = defaultLimitU32(l.MaxRecordStride, DefaultMaxRecordStride)
	l.MaxStringBytes = defaultLimitU32(l.MaxStringBytes, DefaultMaxStringBytes)
	l.MaxBlobBytes = defaultLimitU32(l.MaxBlobBytes, DefaultMaxBlobBytes)
	l.MaxSliceLength = defaultLimitU32(l.MaxSliceLength, DefaultMaxSliceLength)
}

// VerifyOption transforms a VerifyLimits configuration by value.
type VerifyOption func(VerifyLimits) VerifyLimits

// EncodeOptions configures optional wire encoding features.
type EncodeOptions struct {
	// Limits makes the encoder verify each frame and return any error in place of the frame.
	// The default nil pointer skips verification.
	Limits *VerifyLimits

	// FingerprintSalt supplies the optional suffix for both schema hashes.
	FingerprintSalt []byte

	// Checksum enables CRC32C sealing of the encoded frame.
	Checksum bool

	// InvalidUTF8 controls rejection or replacement of invalid text in values.
	InvalidUTF8 UTF8Policy

	// CompactRoot omits the directory when the root has a fixed layout.
	CompactRoot bool

	// ShortHeader selects a 24-byte header without a fingerprint or checksum.
	ShortHeader bool
}

// EncodeOption transforms an EncodeOptions configuration by value.
type EncodeOption func(EncodeOptions) EncodeOptions

// dagArrays holds reusable slices for verifying large DAGs.
type dagArrays struct {
	// Depth stores path lengths that fit in 16 bits.
	Depth []uint16

	// Paths stores the expanded path count from each node.
	Paths []uint64

	// InDegree counts the remaining incoming edges for each node.
	InDegree []uint32

	// Order holds the nodes in topological order.
	Order []uint32

	// Visited marks visited nodes during the canonical ordering check.
	Visited []uint64
}

// ResolveVerifyLimits reuses normalised limits or writes a normalised copy into fallback.
//
// Nil limits copy the defaults into fallback. A nil fallback requests fresh storage. Use
// separate storage to preserve the original limits and treat the result as read-only.
//
// Takes limits (*VerifyLimits) which supplies the caller's settings, or nil for defaults.
// Takes fallback (*VerifyLimits) which supplies storage for a copy or is nil.
//
// Returns *VerifyLimits which points to limits, fallback or fresh storage, never to
// shared defaults.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires fallback != nil claim=P-WIRE-PHASE0
//rocq:nopanic claim=P-WIRE-PHASE0
//rocq:ensures limits == nil ==> result == fallback claim=P-WIRE-LIMITS-SHARE
//rocq:ensures result == limits || result == fallback claim=P-WIRE-LIMITS-SHARE
func ResolveVerifyLimits(limits, fallback *VerifyLimits) *VerifyLimits {
	if limits != nil {
		return resolveNonNilVerifyLimits(limits, fallback)
	}
	if fallback == nil {
		fallback = new(VerifyLimits)
	}
	*fallback = standardVerifyLimits
	return fallback
}

// DefaultVerifyLimits applies options to the standard verification settings.
//
// The defaults accept compatible revisions and verify any checksum present. Calls without
// options allocate no heap memory.
//
// Takes options (...VerifyOption) which supplies settings and may contain nil entries.
//
// Returns VerifyLimits which contains the normalised settings after applying each non-nil
// option in argument order.
//
//rocq:inline claim=P-PERF-INLINE
func DefaultVerifyLimits(options ...VerifyOption) VerifyLimits {
	if len(options) == 0 {
		return standardVerifyLimits
	}
	return verifyLimitsWithOptions(options)
}

// WithMaxBytes limits the frame size.
//
// Takes limit (uint64) which counts bytes, capped at MaxWireBytesV1.
//
// Returns VerifyOption which sets MaxBytes or restores its default for zero.
func WithMaxBytes(limit uint64) VerifyOption {
	return func(limits VerifyLimits) VerifyLimits {
		limits.MaxBytes = limit
		return limits
	}
}

// WithMaxSections limits the directory size.
//
// Takes limit (uint16) which counts section descriptors.
//
// Returns VerifyOption which sets MaxSections or restores its default for zero.
func WithMaxSections(limit uint16) VerifyOption {
	return func(limits VerifyLimits) VerifyLimits {
		limits.MaxSections = limit
		return limits
	}
}

// WithMaxRecordsTotal limits the total number of records and vector elements.
//
// Takes limit (uint64) which counts entries across the frame.
//
// Returns VerifyOption which sets MaxRecordsTotal or restores its default for zero.
func WithMaxRecordsTotal(limit uint64) VerifyOption {
	return func(limits VerifyLimits) VerifyLimits {
		limits.MaxRecordsTotal = limit
		return limits
	}
}

// WithMaxStrings limits the number of distinct non-empty strings.
//
// Takes limit (uint32) which counts string entries.
//
// Returns VerifyOption which sets MaxStrings or restores its default for zero.
func WithMaxStrings(limit uint32) VerifyOption {
	return func(limits VerifyLimits) VerifyLimits {
		limits.MaxStrings = limit
		return limits
	}
}

// WithMaxBlobs limits the number of non-empty blobs.
//
// Takes limit (uint32) which counts blob entries.
//
// Returns VerifyOption which sets MaxBlobs or restores its default for zero.
func WithMaxBlobs(limit uint32) VerifyOption {
	return func(limits VerifyLimits) VerifyLimits {
		limits.MaxBlobs = limit
		return limits
	}
}

// WithMaxDepth limits the tree height and longest DAG path.
//
// Takes limit (uint32) which counts nodes on a path.
//
// Returns VerifyOption which sets MaxDepth or restores its default for zero.
func WithMaxDepth(limit uint32) VerifyOption {
	return func(limits VerifyLimits) VerifyLimits {
		limits.MaxDepth = limit
		return limits
	}
}

// WithMaxDAGNodes limits the number of vertices across each recursive DAG.
//
// Takes limit (uint32) which counts graph nodes.
//
// Returns VerifyOption which sets MaxDAGNodes or restores its default for zero.
func WithMaxDAGNodes(limit uint32) VerifyOption {
	return func(limits VerifyLimits) VerifyLimits {
		limits.MaxDAGNodes = limit
		return limits
	}
}

// WithMaxDAGExpandedPaths limits the expanded paths from each DAG node.
//
// Readers that expand shared nodes once per reference need a separate budget for the
// total across roots.
//
// Takes limit (uint64) which counts the paths from one node, including the node.
//
// Returns VerifyOption which sets MaxDAGExpandedPaths or restores its default for zero.
func WithMaxDAGExpandedPaths(limit uint64) VerifyOption {
	return func(limits VerifyLimits) VerifyLimits {
		limits.MaxDAGExpandedPaths = limit
		return limits
	}
}

// WithMaxRecordStride limits the record width.
//
// Takes limit (uint32) which counts bytes per record.
//
// Returns VerifyOption which sets MaxRecordStride or restores its default for zero.
func WithMaxRecordStride(limit uint32) VerifyOption {
	return func(limits VerifyLimits) VerifyLimits {
		limits.MaxRecordStride = limit
		return limits
	}
}

// WithMaxStringBytes limits the byte length of each string.
//
// Takes limit (uint32) which counts bytes in one string entry.
//
// Returns VerifyOption which sets MaxStringBytes or restores the unlimited default for
// zero.
func WithMaxStringBytes(limit uint32) VerifyOption {
	return func(limits VerifyLimits) VerifyLimits {
		limits.MaxStringBytes = limit
		return limits
	}
}

// WithMaxBlobBytes limits the byte length of each blob.
//
// Takes limit (uint32) which counts bytes in one blob entry.
//
// Returns VerifyOption which sets MaxBlobBytes or restores the unlimited default for
// zero.
func WithMaxBlobBytes(limit uint32) VerifyOption {
	return func(limits VerifyLimits) VerifyLimits {
		limits.MaxBlobBytes = limit
		return limits
	}
}

// WithMaxSliceLength limits the element count of each slice and map field.
//
// Takes limit (uint32) which counts elements or entries in one collection.
//
// Returns VerifyOption which sets MaxSliceLength or restores the unlimited default for
// zero.
func WithMaxSliceLength(limit uint32) VerifyOption {
	return func(limits VerifyLimits) VerifyLimits {
		limits.MaxSliceLength = limit
		return limits
	}
}

// WithStrictCanonical selects strict verification with a full header and an explicit
// directory.
//
// This option clears any earlier compact root and short header selections.
//
// Returns VerifyOption which selects VerifyStrictCanonical.
func WithStrictCanonical() VerifyOption {
	return enableStrictCanonical
}

// WithStrictCompactRoot requires the compact root layout in strict mode.
//
// Returns VerifyOption which selects VerifyStrictCanonical with StrictCompactRoot set.
func WithStrictCompactRoot() VerifyOption {
	return enableStrictCompactRoot
}

// WithStrictShortHeader requires a 24-byte header in strict mode.
//
// Short headers omit the fingerprint and checksum. Requiring either one rejects short
// headers. This option preserves the compact root setting.
//
// Returns VerifyOption which selects VerifyStrictCanonical with StrictShortHeader set.
func WithStrictShortHeader() VerifyOption {
	return enableStrictShortHeader
}

// WithRequireFingerprint requires an exact fingerprint match even in compatible mode.
//
// Returns VerifyOption which sets RequireFingerprint.
func WithRequireFingerprint() VerifyOption {
	return enableRequireFingerprint
}

// WithRequireChecksum controls the presence of a checksum.
//
// In strict mode false forbids a checksum. In compatible mode false permits either
// encoding.
//
// Takes required (bool) which requires a checksum when true.
//
// Returns VerifyOption which sets RequireChecksum independently of CRC32C verification.
func WithRequireChecksum(required bool) VerifyOption {
	if required {
		return enableRequireChecksum
	}
	return disableRequireChecksum
}

// WithVerifyChecksum controls whether to verify a checksum when present.
//
// Takes enabled (bool) which enables comparison with the computed CRC32C.
//
// Returns VerifyOption which sets VerifyChecksum without changing the presence
// requirement.
func WithVerifyChecksum(enabled bool) VerifyOption {
	if enabled {
		return enableVerifyChecksum
	}
	return disableVerifyChecksum
}

// WithSkipUTF8Check allows compatible readers to omit UTF-8 checks for trusted input.
//
// Strict mode rejects this setting with ErrNonCanonical when skip is true.
//
// Takes skip (bool) which disables validation of string data and rune boundaries.
//
// Returns VerifyOption which sets SkipUTF8Check.
func WithSkipUTF8Check(skip bool) VerifyOption {
	if skip {
		return enableSkipUTF8Check
	}
	return disableSkipUTF8Check
}

// WithVerifyScratch reuses storage for large string and graph checks.
//
// Give each concurrent check its own limits and scratch space. Sharing scratch storage
// can corrupt verification state or cause a panic, even if each caller copies the limits.
//
// Takes scratch (*VerifyScratch) which supplies storage for one verification at a time or
// nil to disable reuse.
//
// Returns VerifyOption which sets Scratch.
func WithVerifyScratch(scratch *VerifyScratch) VerifyOption {
	return func(limits VerifyLimits) VerifyLimits {
		limits.Scratch = scratch
		return limits
	}
}

// WithShortHeader controls whether frames use the 24-byte short header.
//
// Short headers keep the 8-byte compatibility ID and omit the fingerprint and checksum.
// Generated encoders return ErrUnsupportedFlags when both ShortHeader and Checksum are
// enabled.
//
// Takes enabled (bool) which enables short headers when true.
//
// Returns EncodeOption which sets ShortHeader.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func WithShortHeader(enabled bool) EncodeOption {
	if enabled {
		return enableShortHeader
	}
	return disableShortHeader
}

// WithChecksum controls CRC32C sealing of encoded frames.
//
// Takes enabled (bool) which requests a checksum when true.
//
// Returns EncodeOption which sets Checksum.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CRC
func WithChecksum(enabled bool) EncodeOption {
	if enabled {
		return enableChecksum
	}
	return disableChecksum
}

// WithCompactRoot controls whether fixed roots omit the section directory.
//
// Readers must support FlagCompactRoot. A root that can reference other sections keeps
// its directory even when those sections are empty.
//
// Takes enabled (bool) which enables compact encoding when true.
//
// Returns EncodeOption which sets CompactRoot.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func WithCompactRoot(enabled bool) EncodeOption {
	if enabled {
		return enableCompactRoot
	}
	return disableCompactRoot
}

// WithFingerprintSalt adds a suffix to the schema fingerprint and compatibility hashes.
//
// The option retains salt without copying. Keep the bytes unchanged whilst using the
// option or the resulting settings.
//
// Takes salt ([]byte) which supplies the suffix shared with readers.
//
// Returns EncodeOption which sets FingerprintSalt.
func WithFingerprintSalt(salt []byte) EncodeOption {
	return func(options EncodeOptions) EncodeOptions {
		options.FingerprintSalt = salt
		return options
	}
}

// WithInvalidUTF8 selects how the encoder treats strings that are not valid UTF-8.
//
// UTF8Reject, the default, fails with ErrInvalidUTF8. UTF8Replace replaces each run of
// invalid bytes in a value string with U+FFFD before deduplication. Map keys and
// @sorted_by keys always reject invalid UTF-8.
//
// Takes policy (UTF8Policy) which selects rejection or replacement.
//
// Returns EncodeOption which sets InvalidUTF8.
func WithInvalidUTF8(policy UTF8Policy) EncodeOption {
	return func(options EncodeOptions) EncodeOptions {
		options.InvalidUTF8 = policy
		return options
	}
}

// WithEncodeLimits makes the encoder verify each frame before returning it.
//
// The option enables required features through AlignEncodeOptions. The encoder reapplies
// the requirements after later options and returns no frame if verification fails.
// Concurrent encoders need separate Scratch storage.
//
// Takes limits (VerifyLimits) which supplies the reader's verification policy.
//
// Returns EncodeOption which sets Limits to a copy of limits.
func WithEncodeLimits(limits VerifyLimits) EncodeOption {
	return func(options EncodeOptions) EncodeOptions {
		options.Limits = new(limits)
		return AlignEncodeOptions(options)
	}
}

// EncodeOptionsWithLimits builds settings for verifying frames during encoding.
//
// The copy retains limits.Scratch. Give concurrent encoders separate scratch space.
//
// Takes limits (VerifyLimits) which supplies the reader's verification policy.
//
// Returns EncodeOptions which holds a copy of limits and enables the features selected by
// AlignEncodeOptions.
func EncodeOptionsWithLimits(limits VerifyLimits) EncodeOptions {
	return AlignEncodeOptions(EncodeOptions{
		Limits:          new(limits),
		FingerprintSalt: nil,
		Checksum:        false,
		InvalidUTF8:     UTF8Reject,
		CompactRoot:     false,
		ShortHeader:     false,
	})
}

// ApplyEncodeOptions combines encoding settings in argument order.
//
// Takes options (...EncodeOption) which supplies settings and may contain nil entries.
//
// Returns EncodeOptions which contains the settings after applying each non-nil option.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=indirect claim=P-PERF-ZEROALLOC
func ApplyEncodeOptions(options ...EncodeOption) EncodeOptions {
	if len(options) == 0 {
		return EncodeOptions{}
	}
	return applyEncodeOptionsSlow(options)
}

// bitsetWords counts the 64-bit words that hold bitCount bits.
//
// Takes bitCount (uint32) which specifies the number of bits required.
//
// Returns int which is the rounded-up word count, at most 1<<26.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-PERF-BITSET
//rocq:nopanic claim=P-PERF-BITSET
//rocq:ensures uint64(result) == (uint64(bitCount) + wordRoundingMask) / bitsPerWord claim=P-PERF-BITSET
//rocq:ensures uint64(result) <= maxBitsetWords claim=P-PERF-BITSET
func bitsetWords(bitCount uint32) int {
	return int(bitCount>>verifyBitsetShift) + int((bitCount&verifyBitsetMask+verifyBitsetMask)>>verifyBitsetShift)
}

// resolveNonNilVerifyLimits reuses normalised limits or stores a copy in fallback.
//
// Takes limits (*VerifyLimits) which supplies non-nil settings.
// Takes fallback (*VerifyLimits) which supplies optional storage for a normalised copy.
//
// Returns *VerifyLimits which points to limits if already normalised. Only a new
// copy without supplied storage needs an allocation.
//
//go:noinline
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires limits != nil && fallback != nil claim=P-WIRE-PHASE0
//rocq:nopanic claim=P-WIRE-PHASE0
//rocq:ensures result == limits || result == fallback claim=P-WIRE-LIMITS-SHARE
func resolveNonNilVerifyLimits(limits, fallback *VerifyLimits) *VerifyLimits {
	if limits.isNormalised() {
		return limits
	}
	if fallback == nil {
		return new(limits.normalised())
	}
	*fallback = limits.normalised()
	return fallback
}

// verifyLimitsWithOptions applies value options to a copy of the standard defaults.
//
// Takes options ([]VerifyOption) which supplies callbacks in argument order.
//
// Returns VerifyLimits which contains the normalised settings.
//
//go:noinline
func verifyLimitsWithOptions(options []VerifyOption) VerifyLimits {
	limits := standardVerifyLimits
	for _, option := range options {
		if option != nil {
			limits = option(limits)
		}
	}
	return limits.normalised()
}

// enableStrictCanonical selects strict mode with a full header and an explicit directory.
//
// Takes limits (VerifyLimits) which supplies the existing settings.
//
// Returns VerifyLimits which clears StrictCompactRoot and StrictShortHeader.
func enableStrictCanonical(limits VerifyLimits) VerifyLimits {
	limits.Mode = VerifyStrictCanonical
	limits.StrictCompactRoot = false
	limits.StrictShortHeader = false
	return limits
}

// enableStrictCompactRoot requires a compact root in strict mode.
//
// Takes limits (VerifyLimits) which supplies the existing settings.
//
// Returns VerifyLimits which keeps the existing header width setting.
func enableStrictCompactRoot(limits VerifyLimits) VerifyLimits {
	limits.Mode = VerifyStrictCanonical
	limits.StrictCompactRoot = true
	return limits
}

// enableStrictShortHeader requires a short header in strict mode.
//
// Takes limits (VerifyLimits) which supplies the existing settings.
//
// Returns VerifyLimits which keeps the existing root layout setting.
func enableStrictShortHeader(limits VerifyLimits) VerifyLimits {
	limits.Mode = VerifyStrictCanonical
	limits.StrictShortHeader = true
	return limits
}

// enableRequireFingerprint requires the exact schema fingerprint.
//
// Takes limits (VerifyLimits) which supplies the existing settings.
//
// Returns VerifyLimits which sets RequireFingerprint.
func enableRequireFingerprint(limits VerifyLimits) VerifyLimits {
	limits.RequireFingerprint = true
	return limits
}

// enableRequireChecksum requires a checksum on each frame.
//
// Takes limits (VerifyLimits) which supplies the existing settings.
//
// Returns VerifyLimits which sets RequireChecksum without changing VerifyChecksum.
func enableRequireChecksum(limits VerifyLimits) VerifyLimits {
	limits.RequireChecksum = true
	return limits
}

// disableRequireChecksum removes the checksum requirement.
//
// Takes limits (VerifyLimits) which supplies the existing settings.
//
// Returns VerifyLimits which forbids checksums in strict mode and permits either layout
// in compatible mode.
func disableRequireChecksum(limits VerifyLimits) VerifyLimits {
	limits.RequireChecksum = false
	return limits
}

// enableVerifyChecksum verifies CRC32C when a checksum is present.
//
// Takes limits (VerifyLimits) which supplies the existing settings.
//
// Returns VerifyLimits which sets VerifyChecksum and preserves the presence policy.
func enableVerifyChecksum(limits VerifyLimits) VerifyLimits {
	limits.VerifyChecksum = true
	return limits
}

// disableVerifyChecksum skips the CRC32C comparison.
//
// Takes limits (VerifyLimits) which supplies the existing settings.
//
// Returns VerifyLimits which preserves the checksum presence policy.
func disableVerifyChecksum(limits VerifyLimits) VerifyLimits {
	limits.VerifyChecksum = false
	return limits
}

// enableSkipUTF8Check allows compatible readers to skip UTF-8 validation.
//
// Takes limits (VerifyLimits) which supplies the existing settings.
//
// Returns VerifyLimits which sets SkipUTF8Check.
func enableSkipUTF8Check(limits VerifyLimits) VerifyLimits {
	limits.SkipUTF8Check = true
	return limits
}

// disableSkipUTF8Check restores UTF-8 validation.
//
// Takes limits (VerifyLimits) which supplies the existing settings.
//
// Returns VerifyLimits which clears SkipUTF8Check.
func disableSkipUTF8Check(limits VerifyLimits) VerifyLimits {
	limits.SkipUTF8Check = false
	return limits
}

// enableShortHeader selects a 24-byte header.
//
// Takes options (EncodeOptions) which supplies the existing settings.
//
// Returns EncodeOptions which sets ShortHeader and preserves the other settings.
func enableShortHeader(options EncodeOptions) EncodeOptions {
	options.ShortHeader = true
	return options
}

// disableShortHeader selects a 48-byte header.
//
// Takes options (EncodeOptions) which supplies the existing settings.
//
// Returns EncodeOptions which clears ShortHeader and preserves the other settings.
func disableShortHeader(options EncodeOptions) EncodeOptions {
	options.ShortHeader = false
	return options
}

// enableCompactRoot requests an implicit root directory.
//
// Takes options (EncodeOptions) which holds the existing encoder settings.
//
// Returns EncodeOptions which enables CompactRoot.
func enableCompactRoot(options EncodeOptions) EncodeOptions {
	options.CompactRoot = true
	return options
}

// disableCompactRoot requests an explicit root directory.
//
// Takes options (EncodeOptions) which holds the existing encoder settings.
//
// Returns EncodeOptions which disables CompactRoot.
func disableCompactRoot(options EncodeOptions) EncodeOptions {
	options.CompactRoot = false
	return options
}

// applyEncodeOptionsSlow applies the non-nil encoding options in order.
//
// Takes options ([]EncodeOption) which lists the requested changes.
//
// Returns EncodeOptions which contains the combined settings.
//
//go:noinline
func applyEncodeOptionsSlow(options []EncodeOption) EncodeOptions {
	var resolved EncodeOptions
	for _, option := range options {
		if option != nil {
			resolved = option(resolved)
		}
	}
	return resolved
}

// enableChecksum enables CRC32C sealing.
//
// Takes options (EncodeOptions) which supplies the existing settings.
//
// Returns EncodeOptions which preserves every other setting.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CRC
//rocq:ensures result.Checksum claim=P-WIRE-CRC
//rocq:ensures result.InvalidUTF8 == options.InvalidUTF8 claim=P-WIRE-CRC
func enableChecksum(options EncodeOptions) EncodeOptions {
	options.Checksum = true
	return options
}

// disableChecksum disables CRC32C sealing.
//
// Takes options (EncodeOptions) which supplies the existing settings.
//
// Returns EncodeOptions which preserves every other setting.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CRC
//rocq:ensures !result.Checksum claim=P-WIRE-CRC
//rocq:ensures result.InvalidUTF8 == options.InvalidUTF8 claim=P-WIRE-CRC
func disableChecksum(options EncodeOptions) EncodeOptions {
	options.Checksum = false
	return options
}

// ensureZeroSlice reuses or allocates a cleared slice of the requested length.
//
// Takes buffer ([]T) which provides reusable storage.
// Takes count (int) which specifies the non-negative element count.
//
// Returns []T which contains count zero values and aliases buffer when capacity permits.
func ensureZeroSlice[T any](buffer []T, count int) []T {
	if cap(buffer) < count {
		return make([]T, count)
	}
	resized := buffer[:count]
	clear(resized)
	return resized
}

// defaultVerifyLimitsValue builds the standard verification settings.
//
// Returns VerifyLimits which enables compatible reads with checksum verification and
// default numeric limits.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-PHASE0
func defaultVerifyLimitsValue() VerifyLimits {
	return VerifyLimits{
		Scratch:             nil,
		MaxBytes:            DefaultMaxBytes,
		MaxRecordsTotal:     DefaultMaxRecordsTotal,
		MaxDAGExpandedPaths: DefaultMaxDAGExpandedPaths,
		MaxStrings:          DefaultMaxStrings,
		MaxBlobs:            DefaultMaxBlobs,
		MaxDepth:            DefaultMaxDepth,
		MaxDAGNodes:         DefaultMaxDAGNodes,
		MaxRecordStride:     DefaultMaxRecordStride,
		MaxStringBytes:      DefaultMaxStringBytes,
		MaxBlobBytes:        DefaultMaxBlobBytes,
		MaxSliceLength:      DefaultMaxSliceLength,
		MaxSections:         DefaultMaxSections,
		Mode:                VerifyCompatible,
		VerifyChecksum:      true,
		RequireChecksum:     false,
		RequireFingerprint:  false,
		SkipUTF8Check:       false,
		StrictCompactRoot:   false,
		StrictShortHeader:   false,
	}
}

// normaliseMaxBytes replaces zero with DefaultMaxBytes and caps values at MaxWireBytesV1.
//
// Takes maxBytes (uint64) which limits the complete wire frame size in bytes.
//
// Returns uint64 which is in [1, MaxWireBytesV1].
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-PHASE0
//rocq:idempotent claim=P-WIRE-PHASE0
//rocq:ensures result > 0 && result <= MaxWireBytesV1 claim=P-WIRE-PHASE0
//rocq:ensures maxBytes > 0 && maxBytes <= MaxWireBytesV1 ==> result == maxBytes claim=P-WIRE-PHASE0
func normaliseMaxBytes(maxBytes uint64) uint64 {
	if maxBytes == 0 {
		return DefaultMaxBytes
	}
	if maxBytes > MaxWireBytesV1 {
		return MaxWireBytesV1
	}
	return maxBytes
}

// defaultLimitU64 returns fallback when value is zero and value otherwise.
//
// Takes value (uint64) which holds the configured limit.
// Takes fallback (uint64) which supplies the positive default limit.
//
// Returns uint64 which is value when nonzero and fallback otherwise.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-PHASE0
//rocq:requires fallback > 0 claim=P-WIRE-PHASE0
//rocq:ensures result > 0 claim=P-WIRE-PHASE0
//rocq:ensures value > 0 ==> result == value claim=P-WIRE-PHASE0
func defaultLimitU64(value, fallback uint64) uint64 {
	if value == 0 {
		return fallback
	}
	return value
}

// defaultLimitU32 returns fallback when value is zero and value otherwise.
//
// Takes value (uint32) which holds the configured limit.
// Takes fallback (uint32) which supplies the positive default limit.
//
// Returns uint32 which is value when nonzero and fallback otherwise.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-PHASE0
//rocq:requires fallback > 0 claim=P-WIRE-PHASE0
//rocq:ensures result > 0 claim=P-WIRE-PHASE0
//rocq:ensures value > 0 ==> result == value claim=P-WIRE-PHASE0
func defaultLimitU32(value, fallback uint32) uint32 {
	if value == 0 {
		return fallback
	}
	return value
}

// defaultLimitU16 returns fallback when value is zero and value otherwise.
//
// Takes value (uint16) which holds the configured limit.
// Takes fallback (uint16) which supplies the positive default limit.
//
// Returns uint16 which is value when nonzero and fallback otherwise.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-PHASE0
//rocq:requires fallback > 0 claim=P-WIRE-PHASE0
//rocq:ensures result > 0 claim=P-WIRE-PHASE0
//rocq:ensures value > 0 ==> result == value claim=P-WIRE-PHASE0
func defaultLimitU16(value, fallback uint16) uint16 {
	if value == 0 {
		return fallback
	}
	return value
}
