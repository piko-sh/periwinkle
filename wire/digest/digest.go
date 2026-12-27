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

package digest

import (
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"hash"
	"math"
	"slices"
	"sync"
	"unicode/utf8"

	"piko.sh/periwinkle/wire"
)

const (
	// AlgorithmV1 identifies the fixed PWKD1 node encoding and SHA-256 hash.
	AlgorithmV1 = "pwkd1-sha256"

	// Size is the length of a digest in bytes.
	Size = sha256.Size

	// KindUnit marks a union variant without a payload or an absent optional map value.
	KindUnit byte = 0x01

	// KindFalse marks the boolean false.
	KindFalse byte = 0x02

	// KindTrue marks the boolean true.
	KindTrue byte = 0x03

	// KindUint marks an integer n >= 0 followed by uvarint(n).
	KindUint byte = 0x04

	// KindNint marks an integer n < 0 followed by uvarint(-1-n).
	KindNint byte = 0x05

	// KindFloat marks a float as eight big-endian bytes of wire.CanonicalF64Bits.
	KindFloat byte = 0x06

	// KindRaw32 marks the four raw big-endian bytes of an @raw_ieee754 float32.
	KindRaw32 byte = 0x07

	// KindRaw64 marks the eight raw big-endian bytes of an @raw_ieee754 float64.
	KindRaw64 byte = 0x08

	// KindString marks uvarint(length) and UTF-8 bytes.
	KindString byte = 0x09

	// KindBytes marks uvarint(length) and raw bytes.
	KindBytes byte = 0x0A

	// KindList marks uvarint(count) and count nodes.
	KindList byte = 0x0B

	// KindMap marks uvarint(count) followed by length-prefixed keys and their nodes in
	// strictly increasing byte order of keys.
	KindMap byte = 0x0C

	// KindLink marks the 32-byte link digest of a linked record.
	KindLink byte = 0x0E

	// KindRecord marks uvarint(count) followed by uvarint field IDs and their nodes in
	// strictly increasing ID order.
	KindRecord byte = 0x0F

	// KindTagged marks uvarint(union tag) and one node.
	KindTagged byte = 0x10

	// KindTime marks a timestamp with its zone offset in the digest stream.
	KindTime byte = 0x11

	// rootPrefix starts the input of every v1 root digest.
	rootPrefix = "PWKD\x01R"

	// rootPrefixBytes is the byte length of rootPrefix.
	rootPrefixBytes uint = uint(len(rootPrefix))

	// rootPrefixZeroDomain starts a v1 root digest with an empty domain.
	rootPrefixZeroDomain = "PWKD\x01R\x00"

	// rootPrefixZeroDomainBytes is the byte length of rootPrefixZeroDomain.
	rootPrefixZeroDomainBytes uint = uint(len(rootPrefixZeroDomain))

	// linkPrefix starts the input of every v1 link digest.
	linkPrefix = "PWKD\x01L"

	// linkPrefixBytes is the byte length of linkPrefix.
	linkPrefixBytes uint = uint(len(linkPrefix))

	// bufferSize is the size of the block that batches writes to SHA-256.
	bufferSize = 512

	// bufferMask keeps buffer indices in range without bounds checks.
	bufferMask = bufferSize - 1

	// maxUvarintBytes is the longest minimal LEB128 encoding of a uint64.
	maxUvarintBytes = 10

	// uvarintContinuation marks a LEB128 byte followed by another byte.
	uvarintContinuation = 0x80

	// timeOffsetBytes is the width of the zone offset in a KindTime node.
	timeOffsetBytes = 4

	// uvarintPayloadBits counts the value bits in one LEB128 byte.
	uvarintPayloadBits = 7

	// float32Bytes is the width of a float32 payload.
	float32Bytes = 4

	// float64Bytes is the width of a float64 payload.
	float64Bytes = 8

	// kindFloat32Bytes is the width of a kind byte plus a float32 payload.
	kindFloat32Bytes = 1 + float32Bytes

	// kindFloat64Bytes is the width of a kind byte plus a float64 payload.
	kindFloat64Bytes = 1 + float64Bytes

	// asciiHighBitMask selects the high bit of every byte in a 64-bit word.
	asciiHighBitMask uint64 = 0x8080808080808080

	// asciiWordBytes is the byte width of one 64-bit ASCII scan word.
	asciiWordBytes = 8

	// shortStringHeaderBytes counts the kind byte and one-byte string length.
	shortStringHeaderBytes = 2

	// asciiShortStringLimit caps the length of strings copied byte by byte.
	asciiShortStringLimit = 16

	// asciiThirdWordOffset locates the third word in a four-word ASCII block.
	asciiThirdWordOffset = 2 * asciiWordBytes

	// asciiFourthWordOffset locates the fourth word in a four-word ASCII block.
	asciiFourthWordOffset = 3 * asciiWordBytes

	// asciiBlockBytes is the byte width of a four-word ASCII scan block.
	asciiBlockBytes = 4 * asciiWordBytes

	// recordKeyTableShift places the table number above the record index.
	recordKeyTableShift = 32

	// linkInProgress marks a link whose record is still being hashed.
	linkInProgress uint8 = 1

	// linkDone marks a memoised link digest.
	linkDone uint8 = 2

	// intBytes is the byte width of Go's native int, 4 on 32-bit and 8 on 64-bit targets.
	intBytes = 4 << (^uint(0) >> 63)

	// maxOrderItems keeps the total byte size of nested index windows in int range.
	maxOrderItems = math.MaxInt / intBytes

	// maxOrderWindow also respects the wire's 32-bit element count.
	maxOrderWindow = min(math.MaxUint32, maxOrderItems)

	// maxRetainedScratch caps the key and order entries a pooled digester keeps.
	maxRetainedScratch = 1 << 16

	// maxRetainedLinks caps the memoised links whose map a digester keeps for reuse.
	maxRetainedLinks = 1 << 12

	// maxRetainedHashes caps the spare hashes and link frames a digester keeps.
	maxRetainedHashes = 64
)

var (
	// digesterPool stores reusable digesters for AcquireDigester and AcquireDigesterFor.
	digesterPool = sync.Pool{New: func() any { return NewDigester() }}

	// ErrInvalidUTF8 reports a string that is not valid UTF-8. It wraps wire.ErrInvalidUTF8.
	ErrInvalidUTF8 = fmt.Errorf("%w: digest input", wire.ErrInvalidUTF8)

	// ErrDuplicateKey reports equal keys in a @sorted_by sequence and wraps
	// wire.ErrUnsorted.
	ErrDuplicateKey = fmt.Errorf("%w: duplicate @sorted_by key in digest input", wire.ErrUnsorted)

	// ErrDepth reports a @tree or @dag path beyond the depth limit and wraps
	// wire.ErrLimitExceeded.
	ErrDepth = fmt.Errorf("%w: digest depth", wire.ErrLimitExceeded)

	// ErrCycle reports a cycle through @dag or @shared records and wraps
	// wire.ErrCycleOrDAGBomb.
	ErrCycle = fmt.Errorf("%w: cycle in digest input", wire.ErrCycleOrDAGBomb)

	// ErrNewerRevision wraps wire.ErrSchemaMismatch for a different fingerprint and a record
	// stride wider than the reader allows.
	ErrNewerRevision = fmt.Errorf("%w: digest frame has fields from a newer schema revision", wire.ErrSchemaMismatch)

	// errUnbalancedLink reports an unmatched BeginLink or EndLink and wraps
	// wire.ErrInvalidValue.
	errUnbalancedLink = fmt.Errorf("%w: unfinished linked record in digest input", wire.ErrInvalidValue)

	// errBufferState wraps wire.ErrInvalidValue for a position outside the digest buffer.
	errBufferState = fmt.Errorf("%w: digest buffer position out of range", wire.ErrInvalidValue)

	// ErrNilValue reports a nil required record or union element and wraps
	// wire.ErrInvalidValue.
	ErrNilValue = fmt.Errorf("%w: nil required value in digest input", wire.ErrInvalidValue)
)

// Digest holds a 32-byte logical value digest.
type Digest = [Size]byte

// FrameOptions configures the digest of a frame.
type FrameOptions struct {
	// Domain separates applications by adding a length-prefixed byte string after the
	// algorithm prefix.
	Domain []byte

	// AllowProjection hashes only the fields the reader knows when a newer frame would
	// otherwise cause ErrNewerRevision.
	AllowProjection bool
}

// LinkKey identifies a linked record so that the digester hashes it once.
type LinkKey struct {
	// pointer holds a typed Go pointer for a hashable record key, or nil for a frame record.
	pointer any

	// record holds the table and index of a frame record.
	record uint64
}

// Digester hashes the PWKD1 encoding of a logical value with SHA-256.
//
// Create a digester with [NewDigester]. Call Begin, a generated DigestTo method and Sum
// for each digest. The zero value lacks a hash and can panic when the buffer fills. A
// digester reuses its scratch space and avoids allocations once it has enough capacity.
// Use a separate digester for each concurrent operation.
type Digester struct {
	// hash receives the encoding of the node being written when a buffer flushes.
	hash hash.Hash

	// err records the first failure.
	err error

	// links memoises linked records by Go address or frame position.
	links map[LinkKey]linkEntry

	// stack saves the enclosing hashes of the linked records being hashed.
	stack []linkFrame

	// spare holds hashes for reuse by linked records.
	spare []hash.Hash

	// order holds permutations for @sorted_by sequences.
	order []int

	// keys holds sorted map keys.
	keys []string

	// length counts the bytes waiting in buffer.
	length uint

	// maxDepth limits the number of @tree or @dag nodes on one path.
	maxDepth uint32

	// flushed records whether bytes of the current digest have reached hash.
	flushed bool

	// trustedUTF8 skips checks for strings and keys already verified as UTF-8.
	trustedUTF8 bool

	// sum receives link digests and the final digest without allocating.
	sum Digest

	// buffer batches small writes to the hash.
	buffer [bufferSize]byte
}

// NewDigester returns a Digester with the default depth limit, wire.DefaultMaxDepth.
//
// Returns *Digester which is ready for Begin.
//
//rocq:ensures result != nil && result.maxDepth == wire.DefaultMaxDepth claim=P-DIGEST-ENCODE
//rocq:ensures result.length == 0 && !result.flushed && !result.trustedUTF8 claim=P-DIGEST-ENCODE
func NewDigester() *Digester {
	d := new(Digester)
	d.hash = sha256.New()
	d.maxDepth = wire.DefaultMaxDepth
	return d
}

// SetMaxDepth limits the number of @tree or @dag nodes on a path.
//
// Takes limit (uint32) which counts nodes or restores wire.DefaultMaxDepth when zero.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:requires self != nil claim=P-DIGEST-GRAPH
//rocq:ensures limit == 0 ==> self.maxDepth == wire.DefaultMaxDepth claim=P-DIGEST-GRAPH
//rocq:ensures limit != 0 ==> self.maxDepth == limit claim=P-DIGEST-GRAPH
func (d *Digester) SetMaxDepth(limit uint32) {
	d.maxDepth = normaliseMaxDepth(limit)
}

// SetTrustedUTF8 controls UTF-8 checks for strings and map keys.
//
// Enable this only for strings already validated by frame verification. Begin and
// ReleaseDigester reset it to false.
//
// Takes trusted (bool) which skips UTF-8 checks when true.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:requires self != nil claim=P-DIGEST-CANONICAL
//rocq:ensures self.trustedUTF8 == trusted claim=P-DIGEST-CANONICAL
func (d *Digester) SetTrustedUTF8(trusted bool) {
	d.trustedUTF8 = trusted
}

// Begin starts a digest with the v1 root prefix and the length-prefixed domain.
//
// Begin clears earlier errors, links and scratch reservations. It restores UTF-8 checks
// and keeps the depth limit. The caller may reuse domain after Begin returns.
//
// Takes domain ([]byte) which separates applications and may be empty.
//
//rocq:borrows domain claim=P-DIGEST-ZEROALLOC
//rocq:ensures self.err == nil && !self.trustedUTF8 && self.maxDepth == old(self.maxDepth) claim=P-DIGEST-ENCODE
//rocq:ensures len(self.keys) == 0 && len(self.order) == 0 && len(self.stack) == 0 claim=P-DIGEST-ENCODE
//rocq:ensures len(domain) == 0 ==> self.length == rootPrefixZeroDomainBytes && !self.flushed claim=P-DIGEST-ENCODE
//rocq:ensures len(domain) < uvarintContinuation ==> self.length == rootPrefixZeroDomainBytes + uint(len(domain)) && !self.flushed claim=P-DIGEST-ENCODE
func (d *Digester) Begin(domain []byte) {
	if len(d.stack) > 0 || len(d.keys) > 0 || len(d.links) > 0 {
		d.resetCollections()
	}
	d.flushed = false
	d.trustedUTF8 = false
	d.err = nil
	clear(d.order)
	d.order = d.order[:0]
	if len(domain) == 0 {
		copy(d.buffer[:rootPrefixZeroDomainBytes], rootPrefixZeroDomain)
		d.length = rootPrefixZeroDomainBytes
		return
	}
	copy(d.buffer[:rootPrefixBytes], rootPrefix)
	d.length = rootPrefixBytes
	d.uvarint(uint64(len(domain)))
	d.raw(domain)
}

// Sum returns the digest of the nodes written since Begin.
//
// An unfinished link records an error unless an earlier failure takes precedence.
// Repeated calls without intervening writes return the same result.
//
// Returns Digest which is the logical value digest, or zero on failure.
// Returns error which is the first failure recorded while writing the value.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures (result.1 == nil) == (old(self.err == nil) && len(self.stack) == 0 && old(self.length) <= bufferSize) claim=P-DIGEST-ENCODE
//rocq:ensures result.1 == nil && self.flushed ==> self.length == 0 claim=P-DIGEST-ENCODE
//rocq:ensures result.1 != nil ==> self.err != nil claim=P-DIGEST-ENCODE
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) Sum() (Digest, error) {
	if d.err == nil && len(d.stack) != 0 {
		d.err = errUnbalancedLink
	}
	if d.err != nil {
		return Digest{}, d.err
	}
	if !d.flushed && d.length <= bufferSize {
		return sha256.Sum256(d.buffer[:d.length]), nil
	}
	d.flush()
	if d.err != nil {
		return Digest{}, d.err
	}
	d.hash.Sum(d.sum[:0])
	return d.sum, nil
}

// Err reports the first failure recorded since Begin.
//
// Returns error which is nil while the digest is valid.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:ensures (result == nil) == (self.err == nil) claim=P-DIGEST-ENCODE
func (d *Digester) Err() error {
	return d.err
}

// Fail records err unless an earlier failure was recorded.
//
// Takes err (error) which describes why the value has no digest.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:ensures (self.err == nil) == (old(self.err == nil) && err == nil) claim=P-DIGEST-ENCODE
//rocq:ensures self.length == old(self.length) && self.flushed == old(self.flushed) claim=P-DIGEST-ENCODE
func (d *Digester) Fail(err error) {
	if d.err == nil {
		d.err = err
	}
}

// Record starts a record or struct node with count present fields.
//
// Write each field with Field followed by one node, in strictly increasing field ID
// order.
//
// Takes count (int) which counts the fields that are not at their absent value.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures count < uvarintContinuation && old(self.length) <= bufferSize-2 ==> self.length == old(self.length) + 2 claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) <= bufferSize-1-maxUvarintBytes ==> self.length >= old(self.length) + 2 && self.length <= old(self.length) + 1 + maxUvarintBytes claim=P-DIGEST-ENCODE
func (d *Digester) Record(count int) {
	d.head(KindRecord, countValue(count))
}

// Field writes the stable ID of the next record field.
//
// Takes id (uint64) which is the field's digest ID.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) <= bufferSize-maxUvarintBytes ==> self.length > old(self.length) && self.length <= old(self.length) + maxUvarintBytes claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) == bufferSize ==> self.flushed && self.length >= 1 && self.length <= maxUvarintBytes claim=P-DIGEST-ENCODE
//rocq:ensures id < uvarintContinuation && old(self.length) < bufferSize ==> self.length == old(self.length) + 1 claim=P-DIGEST-ENCODE
func (d *Digester) Field(id uint64) {
	d.uvarint(id)
}

// Tagged starts a union node with its schema tag followed by one payload node.
//
// Takes tag (uint64) which is the variant tag.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures tag < uvarintContinuation && old(self.length) <= bufferSize-2 ==> self.length == old(self.length) + 2 claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) <= bufferSize-1-maxUvarintBytes ==> self.length >= old(self.length) + 2 && self.length <= old(self.length) + 1 + maxUvarintBytes claim=P-DIGEST-ENCODE
func (d *Digester) Tagged(tag uint64) {
	d.head(KindTagged, tag)
}

// List starts a list node with count items.
//
// Takes count (int) which counts the nodes that follow.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures count < uvarintContinuation && old(self.length) <= bufferSize-2 ==> self.length == old(self.length) + 2 claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) <= bufferSize-1-maxUvarintBytes ==> self.length >= old(self.length) + 2 && self.length <= old(self.length) + 1 + maxUvarintBytes claim=P-DIGEST-ENCODE
func (d *Digester) List(count int) {
	d.head(KindList, countValue(count))
}

// Map starts a map node with count entries.
//
// Write each key with MapKey or MapKeyBytes followed by one node. Keys must increase
// strictly in byte order.
//
// Takes count (int) which counts the entries.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures count < uvarintContinuation && old(self.length) <= bufferSize-2 ==> self.length == old(self.length) + 2 claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) <= bufferSize-1-maxUvarintBytes ==> self.length >= old(self.length) + 2 && self.length <= old(self.length) + 1 + maxUvarintBytes claim=P-DIGEST-ENCODE
func (d *Digester) Map(count int) {
	d.head(KindMap, countValue(count))
}

// MapKey writes a length-prefixed string key.
//
// Invalid UTF-8 records ErrInvalidUTF8 unless SetTrustedUTF8 disabled validation.
//
// Takes key (string) which is the entry key.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(key) < uvarintContinuation && old(self.length) + 1 + uint(len(key)) <= bufferSize ==> self.length == old(self.length) + 1 + uint(len(key)) claim=P-DIGEST-ENCODE
//rocq:ensures self.trustedUTF8 && old(self.length) <= bufferSize ==> (self.err == nil) == old(self.err == nil) claim=P-DIGEST-CANONICAL
func (d *Digester) MapKey(key string) {
	keyLen := uint(len(key))
	position := d.length
	if keyLen <= asciiShortStringLimit && position <= bufferSize-1-keyLen {
		d.writeShortMapKey(position, key)
		return
	}
	d.uvarint(uint64(len(key)))
	if d.trustedUTF8 {
		d.rawString(key)
		return
	}
	d.rawValidatedString(key)
}

// MapKeyBytes writes a length-prefixed key from a byte slice.
//
// Invalid UTF-8 records ErrInvalidUTF8 unless SetTrustedUTF8 disabled validation.
//
// Takes key ([]byte) which is the entry key.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:borrows key claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(key) < uvarintContinuation && old(self.length) + 1 + uint(len(key)) <= bufferSize ==> self.length == old(self.length) + 1 + uint(len(key)) claim=P-DIGEST-ENCODE
//rocq:ensures self.trustedUTF8 && old(self.length) <= bufferSize ==> (self.err == nil) == old(self.err == nil) claim=P-DIGEST-CANONICAL
func (d *Digester) MapKeyBytes(key []byte) {
	keyLen := uint(len(key))
	position := d.length
	if keyLen <= asciiShortStringLimit && position <= bufferSize-1-keyLen {
		d.writeShortBytes(position, false, key)
		return
	}
	if !d.trustedUTF8 && !validUTF8Bytes(key) {
		d.Fail(ErrInvalidUTF8)
	}
	d.uvarint(uint64(len(key)))
	d.raw(key)
}

// Unit writes a payload-free node.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) < bufferSize ==> self.length == old(self.length) + 1 claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) == bufferSize ==> self.flushed && self.length == 1 claim=P-DIGEST-ENCODE
func (d *Digester) Unit() {
	d.byte1(KindUnit)
}

// Bool writes a boolean node.
//
// Takes value (bool) which selects KindTrue or KindFalse.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) < bufferSize ==> self.length == old(self.length) + 1 claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) == bufferSize ==> self.flushed && self.length == 1 claim=P-DIGEST-ENCODE
func (d *Digester) Bool(value bool) {
	kind := KindFalse
	if value {
		kind = KindTrue
	}
	d.byte1(kind)
}

// Uint writes an unsigned integer of any width.
//
// Takes value (uint64) which is the integer.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures value < uvarintContinuation && old(self.length) <= bufferSize-2 ==> self.length == old(self.length) + 2 claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) <= bufferSize-1-maxUvarintBytes ==> self.length >= old(self.length) + 2 && self.length <= old(self.length) + 1 + maxUvarintBytes claim=P-DIGEST-ENCODE
func (d *Digester) Uint(value uint64) {
	d.head(KindUint, value)
}

// Int writes non-negative integers like Uint and encodes negative integers as KindNint
// followed by uvarint(-1-value).
//
// Takes value (int64) which is the integer.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures value >= -uvarintContinuation && value < uvarintContinuation && old(self.length) <= bufferSize-2 ==> self.length == old(self.length) + 2 claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) <= bufferSize-1-maxUvarintBytes ==> self.length >= old(self.length) + 2 && self.length <= old(self.length) + 1 + maxUvarintBytes claim=P-DIGEST-ENCODE
func (d *Digester) Int(value int64) {
	kind, magnitude := encodeIntKindMagnitude(value)
	d.head(kind, magnitude)
}

// Float64 maps negative zero to positive zero and all NaNs to one canonical bit pattern.
//
// Takes value (float64) which is the number.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) <= bufferSize-kindFloat64Bytes ==> self.length == old(self.length) + kindFloat64Bytes claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) > bufferSize-kindFloat64Bytes && old(self.length) <= bufferSize ==> self.flushed && self.length == kindFloat64Bytes claim=P-DIGEST-ENCODE
func (d *Digester) Float64(value float64) {
	d.kindUint64(KindFloat, wire.CanonicalF64Bits(value))
}

// Float32 writes a float32 widened exactly to float64, in canonical form.
//
// Takes value (float32) which is the number.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) <= bufferSize-kindFloat64Bytes ==> self.length == old(self.length) + kindFloat64Bytes claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) > bufferSize-kindFloat64Bytes && old(self.length) <= bufferSize ==> self.flushed && self.length == kindFloat64Bytes claim=P-DIGEST-ENCODE
func (d *Digester) Float32(value float32) {
	d.kindUint64(KindFloat, wire.CanonicalF64Bits(float64(value)))
}

// Time writes the instant and zone offset as a PWKD1 TIME node.
//
// Both fields use big-endian two's complement, with eight bytes for the instant and four
// for the offset. The same instant at different offsets gives different nodes.
//
// Takes unixNanos (int64) which is the time in nanoseconds since the Unix epoch.
// Takes offsetSeconds (int32) which is the zone offset east of UTC in seconds.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) <= bufferSize-kindFloat64Bytes-timeOffsetBytes ==> self.length == old(self.length) + kindFloat64Bytes + timeOffsetBytes claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) > bufferSize-kindFloat64Bytes && old(self.length) <= bufferSize ==> self.flushed && self.length == kindFloat64Bytes + timeOffsetBytes claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length)>bufferSize-kindFloat64Bytes-timeOffsetBytes && old(self.length)<=bufferSize-kindFloat64Bytes ==> self.flushed && self.length<=timeOffsetBytes claim=P-DIGEST-ENCODE
func (d *Digester) Time(unixNanos int64, offsetSeconds int32) {
	var offset [timeOffsetBytes]byte
	//nolint:gosec // The offset keeps its signed bit pattern.
	offsetBits := uint32(offsetSeconds)
	//nolint:gosec // The nanosecond count keeps its signed bit pattern.
	nanosBits := uint64(unixNanos)
	binary.BigEndian.PutUint32(offset[:], offsetBits)
	d.kindUint64(KindTime, nanosBits)
	d.raw(offset[:])
}

// RawFloat64 writes the raw bits of an @raw_ieee754 float64.
//
// Takes value (float64) which keeps its sign of zero and NaN payload.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) <= bufferSize-kindFloat64Bytes ==> self.length == old(self.length) + kindFloat64Bytes claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) > bufferSize-kindFloat64Bytes && old(self.length) <= bufferSize ==> self.flushed && self.length == kindFloat64Bytes claim=P-DIGEST-ENCODE
func (d *Digester) RawFloat64(value float64) {
	d.kindUint64(KindRaw64, math.Float64bits(value))
}

// RawFloat32 writes the raw bits of an @raw_ieee754 float32.
//
// Takes value (float32) which keeps its sign of zero and NaN payload.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) <= bufferSize-kindFloat32Bytes ==> self.length == old(self.length) + kindFloat32Bytes claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) > bufferSize-kindFloat32Bytes && old(self.length) <= bufferSize ==> self.flushed && self.length == kindFloat32Bytes claim=P-DIGEST-ENCODE
func (d *Digester) RawFloat32(value float32) {
	d.kindUint32(KindRaw32, math.Float32bits(value))
}

// String writes the original string bytes without normalisation.
//
// Invalid UTF-8 records ErrInvalidUTF8 unless SetTrustedUTF8 disabled validation.
//
// Takes text (string) which is the value.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(text) < uvarintContinuation && old(self.length) + 2 + uint(len(text)) <= bufferSize ==> self.length == old(self.length) + 2 + uint(len(text)) claim=P-DIGEST-ENCODE
//rocq:ensures self.trustedUTF8 && old(self.length) <= bufferSize ==> (self.err == nil) == old(self.err == nil) claim=P-DIGEST-CANONICAL
func (d *Digester) String(text string) {
	textLen := uint(len(text))
	position := d.length
	if textLen <= asciiShortStringLimit && position <= bufferSize-shortStringHeaderBytes-textLen {
		d.writeShortString(position, text)
		return
	}
	d.head(KindString, uint64(len(text)))
	if d.trustedUTF8 {
		d.rawString(text)
		return
	}
	d.rawValidatedString(text)
}

// StringBytes writes a string node from a byte slice without normalisation.
//
// Invalid UTF-8 records ErrInvalidUTF8 unless SetTrustedUTF8 disabled validation.
//
// Takes text ([]byte) which is the value.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:borrows text claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(text) < uvarintContinuation && old(self.length) + 2 + uint(len(text)) <= bufferSize ==> self.length == old(self.length) + 2 + uint(len(text)) claim=P-DIGEST-ENCODE
//rocq:ensures self.trustedUTF8 && old(self.length) <= bufferSize ==> (self.err == nil) == old(self.err == nil) claim=P-DIGEST-CANONICAL
func (d *Digester) StringBytes(text []byte) {
	textLen := uint(len(text))
	position := d.length
	if textLen <= asciiShortStringLimit && position <= bufferSize-shortStringHeaderBytes-textLen {
		d.writeShortBytes(position, true, text)
		return
	}
	if !d.trustedUTF8 && !validUTF8Bytes(text) {
		d.Fail(ErrInvalidUTF8)
	}
	d.head(KindString, uint64(len(text)))
	d.raw(text)
}

// Bytes writes a byte string node for []byte, blobs and [N]uint8.
//
// Takes data ([]byte) which is the value.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:borrows data claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(data) < uvarintContinuation && old(self.length) + 2 + uint(len(data)) <= bufferSize ==> self.length == old(self.length) + 2 + uint(len(data)) claim=P-DIGEST-ENCODE
func (d *Digester) Bytes(data []byte) {
	d.head(KindBytes, uint64(len(data)))
	d.raw(data)
}

// MaxDepth reports the depth limit set by SetMaxDepth.
//
// Returns uint32 which counts @tree and @dag nodes, as wire.VerifyLimits.MaxDepth does.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:requires self != nil claim=P-DIGEST-GRAPH
//rocq:ensures result == self.maxDepth claim=P-DIGEST-GRAPH
func (d *Digester) MaxDepth() uint32 {
	return d.maxDepth
}

// CheckDepth records ErrDepth when a @tree or @dag path exceeds the depth limit.
//
// Takes depth (uint32) which is the node's depth within its recursive group.
//
// Returns bool which is true if the depth is within the limit and no failure is recorded.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:requires self != nil claim=P-DIGEST-GRAPH
//rocq:ensures depth > self.maxDepth ==> !result claim=P-DIGEST-GRAPH
//rocq:ensures result == (old(self.err == nil) && depth <= self.maxDepth) claim=P-DIGEST-GRAPH
//rocq:ensures result == (self.err == nil) claim=P-DIGEST-GRAPH
func (d *Digester) CheckDepth(depth uint32) bool {
	if depth > d.maxDepth {
		d.Fail(ErrDepth)
	}
	return d.err == nil
}

// ReuseLink writes the cached link digest for a previously hashed record.
//
// A reference to a record still being hashed records ErrCycle. Call BeginLink only when
// ReuseLink returns false.
//
// Takes key (LinkKey) which identifies the record.
//
// Returns bool which is true for both cached and in-progress records.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures !result ==> self.length == old(self.length) && self.flushed == old(self.flushed) claim=P-DIGEST-GRAPH
//rocq:ensures result && self.err == nil && !self.flushed ==> self.length == old(self.length) + 1 + Size claim=P-DIGEST-GRAPH
//rocq:ensures len(self.stack) == old(len(self.stack)) claim=P-DIGEST-GRAPH
func (d *Digester) ReuseLink(key LinkKey) bool {
	entry, found := d.links[key]
	if !found {
		return false
	}
	if entry.state == linkInProgress {
		d.Fail(ErrCycle)
		return true
	}
	d.sum = entry.sum
	d.byte1(KindLink)
	d.raw(d.sum[:])
	return true
}

// BeginLink starts hashing a linked record.
//
// Write the record's node and call EndLink before resuming the enclosing digest.
//
// Takes key (LinkKey) which identifies the record.
//
//rocq:ensures self.length == linkPrefixBytes && !self.flushed claim=P-DIGEST-GRAPH
//rocq:ensures len(self.stack) == old(len(self.stack)) + 1 claim=P-DIGEST-GRAPH
//rocq:ensures len(self.spare) == max(0,old(len(self.spare)) - 1) claim=P-DIGEST-GRAPH
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) BeginLink(key LinkKey) {
	if d.links == nil {
		d.links = make(map[LinkKey]linkEntry)
	}
	d.links[key] = linkEntry{sum: Digest{}, state: linkInProgress}
	d.flush()
	d.stack = append(d.stack, linkFrame{parent: d.hash, key: key})
	spare := d.spare
	if last := len(spare) - 1; last >= 0 {
		d.spare = d.spare[:last]
		d.hash = spare[last]
		spare[last] = nil
	} else {
		d.hash = sha256.New()
	}
	d.flushed = false
	copy(d.buffer[:linkPrefixBytes], linkPrefix)
	d.length = linkPrefixBytes
}

// EndLink caches the latest linked record's digest and writes its link to the parent.
//
// An unmatched EndLink records an error.
//
//rocq:ensures old(len(self.stack)) == 0 ==> self.err != nil && self.length == old(self.length) claim=P-DIGEST-GRAPH
//rocq:ensures old(len(self.stack)) > 0 ==> self.flushed && self.length == 1 + Size claim=P-DIGEST-GRAPH
//rocq:ensures len(self.stack) == max(0,old(len(self.stack)) - 1) claim=P-DIGEST-GRAPH
//rocq:ensures old(len(self.stack)) > 0 ==> len(self.spare) == old(len(self.spare)) + 1 claim=P-DIGEST-GRAPH
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) EndLink() {
	stack := d.stack
	top := len(stack) - 1
	if top < 0 {
		d.Fail(errUnbalancedLink)
		return
	}
	d.stack = d.stack[:top]
	frame := stack[top]
	stack[top] = linkFrame{}
	if !d.flushed && d.length <= bufferSize {
		d.sum = sha256.Sum256(d.buffer[:d.length])
		d.length = 0
	} else {
		d.flush()
		d.hash.Sum(d.sum[:0])
	}
	d.spare = append(d.spare, d.hash)
	d.hash = frame.parent
	d.flushed = true
	d.links[frame.key] = linkEntry{sum: d.sum, state: linkDone}
	d.byte1(KindLink)
	d.raw(d.sum[:])
}

// KeyAt reads a sorted map key and panics if position is outside the key slice.
//
// Takes position (int) which lies in a window returned by SortedKeys.
//
// Returns string which is the key.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) KeyAt(position int) string {
	return d.keys[position]
}

// PopKeys releases the keys from start onward and panics if start is outside [0,
// len(d.keys)].
//
// Takes start (int) which SortedKeys returned.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) PopKeys(start int) {
	clear(d.keys[start:])
	d.keys = d.keys[:start]
}

// orderFits checks that a new index window fits after the earlier ones.
//
// The count must fit the wire format, and all windows together must fit in memory.
//
// Takes start (int) which counts the indices that are already reserved.
// Takes count (int) which gives the number of indices to add.
//
// Returns bool which reports whether both limits hold.
//
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:nopanic claim=P-DIGEST-ZEROALLOC
//rocq:ensures result == (start >= 0 && count > 0 && uint64(count) <= math.MaxUint32 && uint64(start)+uint64(count) <= maxOrderItems) claim=P-DIGEST-ZEROALLOC
func orderFits(start, count int) bool {
	return start >= 0 && count > 0 && count <= maxOrderWindow && count <= maxOrderItems-start
}

// ReserveOrder reserves mutable scratch space containing the indices [0, count).
//
// Nested reservations leave earlier slices intact. Stop using a slice when Begin starts a
// new digest or ReleaseDigester returns the digester to the pool.
//
// Takes count (int) which is the number of items to order.
//
// Returns []int which holds 0..count-1 with capacity equal to count, or nil when count is
// not positive. A count beyond uint32 or a total scratch size beyond the
// native int byte range returns nil and records wire.ErrLimitExceeded if
// no earlier failure exists. Earlier windows remain intact.
//
//rocq:generator params=self,count generateReservation
//rocq:requires self != nil claim=P-DIGEST-ZEROALLOC
//rocq:ensures count <= 0 ==> len(result) == 0 claim=P-DIGEST-ZEROALLOC
//rocq:ensures count > 0 && count <= maxOrderWindow && count <= maxOrderItems-old(len(self.order)) ==> len(result) == count && cap(result) == count claim=P-DIGEST-ZEROALLOC
//rocq:ensures count > maxOrderWindow || count > maxOrderItems-old(len(self.order)) ==> len(result) == 0 && self.err != nil claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(self.order) == old(len(self.order)) + len(result) claim=P-DIGEST-ZEROALLOC
//rocq:ensures forall i in [0,len(result)): result[i] == i claim=P-DIGEST-ZEROALLOC
func (d *Digester) ReserveOrder(count int) []int {
	if count <= 0 {
		return nil
	}
	start := len(d.order)
	if !orderFits(start, count) {
		d.Fail(wire.ErrLimitExceeded)
		return nil
	}
	d.order = slices.Grow(d.order, count)
	end := start + count
	window := d.order[start:end:end]
	for index := range window {
		window[index] = index
	}
	d.order = d.order[:end]
	return window
}

// reset clears digest state and releases oversized scratch storage while preserving the
// depth limit.
//
//rocq:scrubs self fields=length,flushed,trustedUTF8,err,links claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(self.stack) == 0 claim=P-DIGEST-ZEROALLOC
//rocq:ensures self.length == 0 && !self.flushed && !self.trustedUTF8 && self.err == nil claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(self.keys) == 0 && len(self.order) == 0 claim=P-DIGEST-ZEROALLOC
//rocq:ensures cap(self.order) <= maxRetainedScratch && cap(self.keys) <= maxRetainedScratch claim=P-DIGEST-ZEROALLOC
//rocq:ensures cap(self.stack) <= maxRetainedHashes && cap(self.spare) <= maxRetainedHashes claim=P-DIGEST-ZEROALLOC
func (d *Digester) reset() {
	if len(d.stack) > 0 || len(d.keys) > 0 || len(d.links) > 0 {
		d.resetCollections()
	}
	d.length = 0
	d.flushed = false
	d.trustedUTF8 = false
	d.err = nil
	clear(d.order)
	d.order = d.order[:0]
	if cap(d.order) > maxRetainedScratch || cap(d.keys) > maxRetainedScratch ||
		cap(d.spare) > maxRetainedHashes || cap(d.stack) > maxRetainedHashes {
		d.releaseOversized()
	}
}

// resetCollections unwinds active links and clears key and map storage.
//
// PopKeys clears released keys, so only live keys need clearing. Maps with more than
// maxRetainedLinks entries are dropped to release their buckets.
//
//go:noinline
//rocq:scrubs self fields=links claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(self.stack) == 0 && len(self.links) == 0 claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(self.keys) == 0 claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(self.spare) == old(len(self.spare)) + old(len(self.stack)) claim=P-DIGEST-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) resetCollections() {
	stack := d.stack
	for len(stack) > 0 {
		top := len(stack) - 1
		d.spare = append(d.spare, d.hash)
		d.hash = stack[top].parent
		stack = stack[:top]
	}
	clear(d.stack)
	d.stack = d.stack[:0]
	clear(d.keys)
	d.keys = d.keys[:0]
	if len(d.links) > maxRetainedLinks {
		d.links = nil
	} else {
		clear(d.links)
	}
}

// releaseOversized drops oversized scratch arrays and retains at most maxRetainedHashes
// spare hashes.
//
//go:noinline
//rocq:ensures cap(self.order) <= maxRetainedScratch && cap(self.keys) <= maxRetainedScratch claim=P-DIGEST-ZEROALLOC
//rocq:ensures cap(self.stack) <= maxRetainedHashes && cap(self.spare) <= maxRetainedHashes claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(self.spare) == min(old(len(self.spare)), maxRetainedHashes) claim=P-DIGEST-ZEROALLOC
func (d *Digester) releaseOversized() {
	if cap(d.order) > maxRetainedScratch {
		d.order = nil
	}
	if cap(d.keys) > maxRetainedScratch {
		d.keys = nil
	}
	if cap(d.stack) > maxRetainedHashes {
		d.stack = nil
	}
	if cap(d.spare) > maxRetainedHashes {
		retained := make([]hash.Hash, min(len(d.spare), maxRetainedHashes))
		copy(retained, d.spare)
		d.spare = retained
	}
}

// flush writes the buffered bytes to the active hash.
//
// A buffer position out of range or a failed write records an error.
//
//go:noinline
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures self.flushed && self.length == 0 claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) > bufferSize ==> self.err != nil claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) <= bufferSize ==> (self.err == nil) == old(self.err == nil) claim=P-DIGEST-ENCODE
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) flush() {
	if !d.flushed {
		d.hash.Reset()
		d.flushed = true
	}
	if d.length > 0 {
		if d.length > bufferSize {
			d.Fail(errBufferState)
		} else if _, err := d.hash.Write(d.buffer[:d.length]); err != nil {
			d.Fail(err)
		}
		d.length = 0
	}
}

// byte1 appends one byte.
//
// Takes value (byte) which is the next input byte.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) < bufferSize ==> self.length == old(self.length) + 1 claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) == bufferSize ==> self.flushed && self.length == 1 claim=P-DIGEST-ENCODE
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) byte1(value byte) {
	if d.length >= bufferSize {
		d.flush()
	}
	d.buffer[d.length&bufferMask] = value
	d.length++
}

// raw copies data into the digest without retaining the caller's slice.
//
// Takes data ([]byte) which is copied.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:borrows data claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) + uint(len(data)) <= bufferSize ==> self.length == old(self.length) + uint(len(data)) claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length)<=bufferSize && old(self.length)+uint(len(data))>bufferSize ==> self.flushed && self.length == (old(self.length)+uint(len(data))-1)%bufferSize+1 claim=P-DIGEST-ENCODE
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) raw(data []byte) {
	position := d.length
	if position > bufferSize {
		d.Fail(errBufferState)
		return
	}
	for uint(len(data)) > bufferSize-position {
		copied := copy(d.buffer[position:], data)
		position += countValueUint(copied)
		data = data[copied:]
		d.length = position
		d.flush()
		position = 0
	}
	position += countValueUint(copy(d.buffer[position:], data))
	d.length = position
}

// rawString appends the bytes of a string without converting it to a slice.
//
// Takes text (string) which is copied through the buffer.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) + uint(len(text)) <= bufferSize ==> self.length == old(self.length) + uint(len(text)) claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length)<=bufferSize && old(self.length)+uint(len(text))>bufferSize ==> self.flushed && self.length == (old(self.length)+uint(len(text))-1)%bufferSize+1 claim=P-DIGEST-ENCODE
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) rawString(text string) {
	position := d.length
	if position > bufferSize {
		d.Fail(errBufferState)
		return
	}
	for uint(len(text)) > bufferSize-position {
		copied := copy(d.buffer[position:], text)
		position += countValueUint(copied)
		text = text[copied:]
		d.length = position
		d.flush()
		position = 0
	}
	position += countValueUint(copy(d.buffer[position:], text))
	d.length = position
}

// writeShortString appends a short string header and payload known to fit in buffer.
//
// Takes position (uint) which is the current buffer length.
// Takes text (string) which fits in the remaining buffer space with its two-byte header.
//
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(text) > asciiShortStringLimit ==> self.err != nil && self.length == old(self.length) claim=P-DIGEST-ENCODE
//rocq:ensures len(text) <= asciiShortStringLimit && position > bufferSize-shortStringHeaderBytes-uint(len(text)) ==> self.err != nil && self.length == old(self.length) claim=P-DIGEST-ENCODE
//rocq:ensures len(text)<=asciiShortStringLimit && position<=bufferSize-shortStringHeaderBytes-uint(len(text)) ==> self.length == position+shortStringHeaderBytes+uint(len(text)) claim=P-DIGEST-ENCODE
func (d *Digester) writeShortString(position uint, text string) {
	textLen := len(text)
	if textLen > asciiShortStringLimit {
		d.Fail(errBufferState)
		return
	}
	headerLen := byte(textLen)
	length := uint(textLen)
	if position > bufferSize-shortStringHeaderBytes-length {
		d.Fail(errBufferState)
		return
	}
	end := position + shortStringHeaderBytes + length
	window := d.buffer[position:end]
	window[0] = KindString
	window[1] = headerLen
	payload := window[shortStringHeaderBytes:]
	if d.trustedUTF8 {
		copy(payload, text)
	} else if !copyShortASCII(payload, text) && !utf8.ValidString(text) {
		d.Fail(ErrInvalidUTF8)
	}
	d.length = end
}

// writeShortBytes appends a short string or map key from bytes known to fit in buffer.
//
// Takes position (uint) which is the current buffer length.
// Takes withKind (bool) which prefixes KindString for string nodes and omits it for keys.
// Takes data ([]byte) which fits in the remaining buffer space with its header.
//
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:borrows data claim=P-DIGEST-ZEROALLOC
func (d *Digester) writeShortBytes(position uint, withKind bool, data []byte) {
	dataLen := len(data)
	if dataLen > asciiShortStringLimit {
		d.Fail(errBufferState)
		return
	}
	headerBytes := uint(1)
	if withKind {
		headerBytes = shortStringHeaderBytes
	}
	length := uint(dataLen)
	if position > bufferSize-headerBytes-length {
		d.Fail(errBufferState)
		return
	}
	end := position + headerBytes + length
	window := d.buffer[position:end]
	if withKind {
		window[0] = KindString
		window[1] = byte(dataLen)
	} else {
		window[0] = byte(dataLen)
	}
	payload := window[headerBytes:]
	if d.trustedUTF8 {
		copy(payload, data)
	} else if !copyShortASCIIBytes(payload, data) && !utf8.Valid(data) {
		d.Fail(ErrInvalidUTF8)
	}
	d.length = end
}

// writeShortMapKey appends a short length-prefixed map key known to fit in buffer.
//
// Takes position (uint) which is the current buffer length.
// Takes key (string) which fits in the remaining buffer space with its one-byte length.
//
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) writeShortMapKey(position uint, key string) {
	keyLen := len(key)
	if keyLen > asciiShortStringLimit {
		d.Fail(errBufferState)
		return
	}
	length := uint(keyLen)
	if position > bufferSize-1-length {
		d.Fail(errBufferState)
		return
	}
	end := position + 1 + length
	window := d.buffer[position:end]
	window[0] = byte(keyLen)
	payload := window[1:]
	if d.trustedUTF8 {
		copy(payload, key)
	} else if !copyShortASCII(payload, key) && !utf8.ValidString(key) {
		d.Fail(ErrInvalidUTF8)
	}
	d.length = end
}

// rawValidatedString appends text and records ErrInvalidUTF8 for malformed input.
//
// Takes text (string) which is validated and copied through the buffer.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) + uint(len(text)) <= bufferSize ==> self.length == old(self.length) + uint(len(text)) claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length)<=bufferSize && old(self.length)+uint(len(text))>bufferSize ==> self.flushed && self.length == (old(self.length)+uint(len(text))-1)%bufferSize+1 claim=P-DIGEST-ENCODE
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) rawValidatedString(text string) {
	position := d.length
	if position > bufferSize {
		d.Fail(errBufferState)
		return
	}
	remaining := d.buffer[position:]
	if len(text) <= asciiShortStringLimit && len(text) <= len(remaining) {
		if !copyShortASCII(remaining[:len(text)], text) && !utf8.ValidString(text) {
			d.Fail(ErrInvalidUTF8)
		}
		d.length = position + countValueUint(len(text))
		return
	}
	validated := false
	for uint(len(text)) > bufferSize-position {
		chunk := d.buffer[position:]
		copied := copy(chunk, text)
		validated = d.validateChunk(validated, chunk, copied, text)
		text = text[copied:]
		d.length = position + countValueUint(copied)
		d.flush()
		position = 0
	}
	chunk := d.buffer[position:]
	copied := copy(chunk, text)
	d.validateChunk(validated, chunk, copied, text)
	d.length = position + countValueUint(copied)
}

// validateChunk validates the remaining string at the first non-ASCII byte.
//
// Checking the whole remainder avoids rejecting a rune split across chunks.
//
// Takes validated (bool) which reports whether the remaining string was already checked.
// Takes chunk ([]byte) which holds the buffer slice written by copy.
// Takes copied (int) which counts the bytes copied into chunk.
// Takes remainder (string) which begins at the start of the copied chunk.
//
// Returns bool which is true once full UTF-8 validation has run on remainder.
//
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:borrows chunk claim=P-DIGEST-ZEROALLOC
//rocq:ensures validated ==> result claim=P-DIGEST-CANONICAL
//rocq:ensures copied < 0 || copied > len(chunk) ==> result == validated claim=P-DIGEST-CANONICAL
//rocq:ensures !result ==> (self.err == nil) == old(self.err == nil) claim=P-DIGEST-CANONICAL
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) validateChunk(validated bool, chunk []byte, copied int, remainder string) bool {
	if validated || copied < 0 || copied > len(chunk) || isAllASCII(chunk[:copied]) {
		return validated
	}
	if !utf8.ValidString(remainder) {
		d.Fail(ErrInvalidUTF8)
	}
	return true
}

// uvarint appends a minimal unsigned LEB128 integer.
//
// Takes value (uint64) which is encoded in one to ten bytes.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) <= bufferSize-maxUvarintBytes ==> self.length > old(self.length) && self.length <= old(self.length) + maxUvarintBytes claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) == bufferSize ==> self.flushed && self.length >= 1 && self.length <= maxUvarintBytes claim=P-DIGEST-ENCODE
//rocq:ensures value < uvarintContinuation && old(self.length) < bufferSize ==> self.length == old(self.length) + 1 claim=P-DIGEST-ENCODE
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) uvarint(value uint64) {
	if value < uvarintContinuation && d.length < bufferSize {
		d.buffer[d.length] = byte(value)
		d.length++
	} else {
		d.uvarintSlow(value)
	}
}

// uvarintSlow appends a uvarint of any size.
//
// Takes value (uint64) which is encoded in one to ten bytes.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) <= bufferSize-maxUvarintBytes ==> self.length > old(self.length) && self.length <= old(self.length) + maxUvarintBytes claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) == bufferSize ==> self.flushed && self.length >= 1 && self.length <= maxUvarintBytes claim=P-DIGEST-ENCODE
func (d *Digester) uvarintSlow(value uint64) {
	position := d.length
	if position > bufferSize-maxUvarintBytes {
		d.flush()
		position = 0
	}
	written := putUvarint(d.buffer[position:], value)
	d.length = position + countValueUint(written)
}

// head appends a kind byte followed by a minimal unsigned LEB128 integer.
//
// Takes kind (byte) which is the node kind.
// Takes value (uint64) which is the count, tag or integer that follows the kind.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures value < uvarintContinuation && old(self.length) <= bufferSize-2 ==> self.length == old(self.length) + 2 claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) <= bufferSize-1-maxUvarintBytes ==> self.length >= old(self.length) + 2 && self.length <= old(self.length) + 1 + maxUvarintBytes claim=P-DIGEST-ENCODE
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) head(kind byte, value uint64) {
	if position := d.length; value < uvarintContinuation && position < bufferSize-1 {
		d.buffer[position+1] = byte(value)
		d.buffer[position] = kind
		d.length = position + 2
	} else {
		d.headSlow(kind, value)
	}
}

// headSlow appends a kind byte and a uvarint of any size.
//
// Takes kind (byte) which is the node kind.
// Takes value (uint64) which follows the kind.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) <= bufferSize-1-maxUvarintBytes ==> self.length >= old(self.length) + 2 && self.length <= old(self.length) + 1 + maxUvarintBytes claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) > bufferSize-1-maxUvarintBytes && old(self.length) <= bufferSize ==> self.flushed && self.length <= 1 + maxUvarintBytes claim=P-DIGEST-ENCODE
func (d *Digester) headSlow(kind byte, value uint64) {
	d.byte1(kind)
	d.uvarintSlow(value)
}

// kindUint64 appends a kind byte followed by eight big-endian bytes.
//
// Takes kind (byte) which is the node kind.
// Takes value (uint64) which holds the payload bits.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) <= bufferSize-kindFloat64Bytes ==> self.length == old(self.length) + kindFloat64Bytes claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) > bufferSize-kindFloat64Bytes && old(self.length) <= bufferSize ==> self.flushed && self.length == kindFloat64Bytes claim=P-DIGEST-ENCODE
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) kindUint64(kind byte, value uint64) {
	if d.length > bufferSize-kindFloat64Bytes {
		d.flush()
	}
	position := d.length
	if position > bufferSize-kindFloat64Bytes {
		d.Fail(errBufferState)
		return
	}
	d.buffer[position] = kind
	binary.BigEndian.PutUint64(d.buffer[position+1:position+kindFloat64Bytes], value)
	d.length = position + kindFloat64Bytes
}

// kindUint32 appends a kind byte followed by four big-endian bytes.
//
// Takes kind (byte) which is the node kind.
// Takes value (uint32) which holds the payload bits.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures old(self.length) <= bufferSize-kindFloat32Bytes ==> self.length == old(self.length) + kindFloat32Bytes claim=P-DIGEST-ENCODE
//rocq:ensures old(self.length) > bufferSize-kindFloat32Bytes && old(self.length) <= bufferSize ==> self.flushed && self.length == kindFloat32Bytes claim=P-DIGEST-ENCODE
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func (d *Digester) kindUint32(kind byte, value uint32) {
	if d.length > bufferSize-kindFloat32Bytes {
		d.flush()
	}
	position := d.length
	if position > bufferSize-kindFloat32Bytes {
		d.Fail(errBufferState)
		return
	}
	d.buffer[position] = kind
	binary.BigEndian.PutUint32(d.buffer[position+1:position+kindFloat32Bytes], value)
	d.length = position + kindFloat32Bytes
}

// linkEntry holds the memoised state of a linked record.
type linkEntry struct {
	// sum holds the link digest once the record is hashed.
	sum Digest

	// state is linkInProgress or linkDone.
	state uint8
}

// linkFrame saves the state of an enclosing hash while a linked record is hashed.
type linkFrame struct {
	// parent holds the enclosing hash.
	parent hash.Hash

	// key identifies the linked record.
	key LinkKey
}

// AcquireDigester takes a Digester from a pool and starts a digest with an empty domain
// and the default depth limit.
//
// Returns *Digester which the caller returns with ReleaseDigester.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:owns result claim=P-DIGEST-ZEROALLOC
//rocq:ensures result != nil && result.maxDepth == wire.DefaultMaxDepth && result.length == rootPrefixZeroDomainBytes claim=P-DIGEST-ZEROALLOC
//rocq:ensures !result.flushed && !result.trustedUTF8 claim=P-DIGEST-ZEROALLOC
func AcquireDigester() *Digester {
	return AcquireDigesterFor(nil, wire.DefaultMaxDepth)
}

// AcquireDigesterFor starts a pooled digester with the requested domain and depth limit.
//
// Takes domain ([]byte) which separates applications and may be empty.
// Takes maxDepth (uint32) which limits @tree and @dag depth or selects
// wire.DefaultMaxDepth when zero.
//
// Returns *Digester which the caller returns with ReleaseDigester.
//
//rocq:owns result claim=P-DIGEST-ZEROALLOC
//rocq:borrows domain claim=P-DIGEST-ZEROALLOC
//rocq:ensures result != nil && !result.trustedUTF8 claim=P-DIGEST-ZEROALLOC
//rocq:ensures maxDepth == 0 ==> result.maxDepth == wire.DefaultMaxDepth claim=P-DIGEST-ZEROALLOC
//rocq:ensures maxDepth != 0 ==> result.maxDepth == maxDepth claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(domain) == 0 ==> result.length == rootPrefixZeroDomainBytes && !result.flushed claim=P-DIGEST-ZEROALLOC
func AcquireDigesterFor(domain []byte, maxDepth uint32) *Digester {
	d, ok := digesterPool.Get().(*Digester)
	if !ok {
		d = NewDigester()
	}
	d.SetMaxDepth(maxDepth)
	d.Begin(domain)
	return d
}

// ReleaseDigester returns a digester to the pool.
//
// Stop using the digester and any borrowed scratch space before releasing it.
//
// Takes d (*Digester) which is nil or came from NewDigester, AcquireDigester or
// AcquireDigesterFor.
//
//rocq:releases d claim=P-DIGEST-ZEROALLOC
func ReleaseDigester(d *Digester) {
	if d == nil || d.hash == nil {
		return
	}
	d.reset()
	digesterPool.Put(d)
}

// PointerKey identifies a linked Go record by its pointer.
//
// Takes pointer (*T) which points to the record and should be non-nil.
//
// Returns LinkKey which compares equal for pointers with the same type and address.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
func PointerKey[T any](pointer *T) LinkKey {
	return LinkKey{pointer: pointer, record: 0}
}

// RecordKey identifies a linked record of a frame by its table and index.
//
// Takes table (uint32) which distinguishes record tables.
// Takes index (uint32) which is the zero-based record index.
//
// Returns LinkKey which is equal for the same record.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:ensures result.record == (uint64(table)<<recordKeyTableShift)|uint64(index) claim=P-DIGEST-GRAPH
func RecordKey(table, index uint32) LinkKey {
	return LinkKey{pointer: nil, record: uint64(table)<<recordKeyTableShift | uint64(index)}
}

// SortedKeys stores map keys in byte order in the digester's scratch space.
//
// Read the keys with KeyAt and release them with PopKeys(start).
//
// Takes d (*Digester) which owns the scratch space.
// Takes entries (map[string]V) which supplies the keys.
//
// Returns start (int) which gives the first scratch position.
// Returns end (int) which gives the position after the last key.
//
//rocq:allocates 0 except=growth claim=P-DIGEST-ZEROALLOC
func SortedKeys[V any](d *Digester, entries map[string]V) (start, end int) {
	start = len(d.keys)
	d.keys = slices.Grow(d.keys, len(entries))
	for key := range entries {
		d.keys = append(d.keys, key)
	}
	end = len(d.keys)
	slices.Sort(d.keys[start:end])
	return start, end
}

// Float64Bits returns the canonical bits a float64 contributes to a digest.
//
// Takes value (float64) which is the number.
//
// Returns uint64 which is wire.CanonicalF64Bits(value).
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
func Float64Bits(value float64) uint64 {
	return wire.CanonicalF64Bits(value)
}

// Float32Bits returns the bits a float32 contributes to a digest after exact widening.
//
// Takes value (float32) which is the number.
//
// Returns uint64 which is the canonical float64 bit pattern of the widened value.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
func Float32Bits(value float32) uint64 {
	return wire.CanonicalF64Bits(float64(value))
}

// countValue converts a node count to uint64.
//
// Takes count (int) which counts nodes or entries.
//
// Returns uint64 which gives the count or zero for a negative count.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:nopanic claim=P-DIGEST-ENCODE
//rocq:ensures count < 0 ==> result == 0 claim=P-DIGEST-ENCODE
//rocq:ensures count >= 0 ==> result == uint64(count) claim=P-DIGEST-ENCODE
//rocq:proof rocq/proofs/digest/countValue.v#countValue_contract
func countValue(count int) uint64 {
	if count < 0 {
		return 0
	}
	return uint64(count)
}

// countValueUint converts a non-negative byte count to uint.
//
// Takes count (int) which is a slice length or copy count.
//
// Returns uint which is the count, or zero if negative.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:nopanic claim=P-DIGEST-ENCODE
//rocq:ensures count < 0 ==> result == 0 claim=P-DIGEST-ENCODE
//rocq:ensures count >= 0 ==> result == uint(count) claim=P-DIGEST-ENCODE
//rocq:proof rocq/proofs/digest/countValueUint.v#countValueUint_contract
func countValueUint(count int) uint {
	if count < 0 {
		return 0
	}
	return uint(count)
}

// normaliseMaxDepth resolves a zero depth limit to wire.DefaultMaxDepth.
//
// Takes limit (uint32) which is the requested maximum graph depth.
//
// Returns uint32 which is wire.DefaultMaxDepth when limit is zero, or limit otherwise.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:nopanic claim=P-DIGEST-GRAPH
//rocq:ensures limit == 0 ==> result == wire.DefaultMaxDepth claim=P-DIGEST-GRAPH
//rocq:ensures limit != 0 ==> result == limit claim=P-DIGEST-GRAPH
//rocq:proof rocq/proofs/digest/normaliseMaxDepth.v#normaliseMaxDepth_contract
func normaliseMaxDepth(limit uint32) uint32 {
	if limit == 0 {
		return wire.DefaultMaxDepth
	}
	return limit
}

// encodeIntKindMagnitude splits a signed 64-bit integer into its PWKD1 kind byte and
// unsigned magnitude (value for non-negative, -1-value for negative).
//
// Takes value (int64) which is the signed integer to encode.
//
// Returns byte which is KindUint for non-negative integers and KindNint for negative
// integers.
// Returns uint64 which is value when non-negative and ^value when negative.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:nopanic claim=P-DIGEST-ENCODE
//rocq:ensures value >= 0 ==> result.0 == KindUint && result.1 == uint64(value) claim=P-DIGEST-ENCODE
//rocq:ensures value < 0 ==> result.0 == KindNint && result.1 == uint64(^value) claim=P-DIGEST-ENCODE
//rocq:proof rocq/proofs/digest/encodeIntKindMagnitude.v#encodeIntKindMagnitude_contract
func encodeIntKindMagnitude(value int64) (byte, uint64) {
	if value >= 0 {
		return KindUint, uint64(value)
	}
	if magnitude := ^value; magnitude >= 0 {
		return KindNint, uint64(magnitude)
	}
	return KindNint, 0
}

// putUvarint writes value as minimal unsigned LEB128 into destination and returns the
// number of bytes written.
//
// Takes destination ([]byte) which must hold at least maxUvarintBytes bytes.
// Takes value (uint64) which is encoded in one to ten bytes.
//
// Returns int which counts the bytes written (1..maxUvarintBytes).
//
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:borrows destination claim=P-DIGEST-ZEROALLOC
//rocq:terminates claim=P-DIGEST-ENCODE
//rocq:nopanic claim=P-DIGEST-ENCODE
//rocq:requires len(destination) >= maxUvarintBytes claim=P-DIGEST-ENCODE
//rocq:ensures result >= 1 && result <= maxUvarintBytes claim=P-DIGEST-ENCODE
//rocq:ensures value < uvarintContinuation ==> result == 1 claim=P-DIGEST-ENCODE
//rocq:proof rocq/proofs/digest/putUvarint.v#putUvarint_contract
func putUvarint(destination []byte, value uint64) int {
	index := 0
	//rocq:invariant 0 <= index && index < maxUvarintBytes
	for value >= uvarintContinuation {
		destination[index] = byte(value) | uvarintContinuation
		index++
		value >>= uvarintPayloadBits
	}
	destination[index] = byte(value)
	return index + 1
}

// copyShortASCII copies text into destination of equal length and reports whether every
// byte is below 0x80.
//
// Takes destination ([]byte) which receives the copied bytes.
// Takes text (string) which supplies len(destination) bytes.
//
// Returns bool which is true when every copied byte is ASCII.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:borrows destination claim=P-DIGEST-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
//rocq:ensures len(text) < len(destination) ==> !result && (forall i in [0,len(destination)): destination[i] == old(destination[i])) claim=P-DIGEST-CANONICAL
//rocq:ensures len(text) >= len(destination) ==> (forall i in [0,len(destination)): destination[i] == text[i]) claim=P-DIGEST-CANONICAL
//rocq:ensures result == (len(text) >= len(destination) && (forall i in [0,len(destination)): destination[i] < utf8.RuneSelf)) claim=P-DIGEST-CANONICAL
func copyShortASCII(destination []byte, text string) bool {
	if len(text) < len(destination) {
		return false
	}
	var high byte
	for index := range destination {
		value := text[index]
		high |= value
		destination[index] = value
	}
	return high < utf8.RuneSelf
}

// copyShortASCIIBytes copies data into destination of equal length and reports whether every
// byte is below 0x80.
//
// Takes destination ([]byte) which receives the copied bytes.
// Takes data ([]byte) which supplies len(destination) bytes.
//
// Returns bool which is true when every copied byte is ASCII.
//
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:borrows destination claim=P-DIGEST-ZEROALLOC
//rocq:borrows data claim=P-DIGEST-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
func copyShortASCIIBytes(destination, data []byte) bool {
	if len(data) < len(destination) {
		return false
	}
	var high byte
	for index := range destination {
		value := data[index]
		high |= value
		destination[index] = value
	}
	return high < utf8.RuneSelf
}

// isAllASCII reports whether every byte in data is below 0x80.
//
// Takes data ([]byte) which holds the bytes to check.
//
// Returns bool which is true when every byte is ASCII.
//
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:borrows data claim=P-DIGEST-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
//rocq:ensures result == (forall i in [0,len(data)): old(data[i]) < utf8.RuneSelf) claim=P-DIGEST-CANONICAL
func isAllASCII(data []byte) bool {
	for len(data) >= asciiBlockBytes {
		block := data[:asciiBlockBytes]
		first := binary.LittleEndian.Uint64(block[0:asciiWordBytes])
		second := binary.LittleEndian.Uint64(block[asciiWordBytes:asciiThirdWordOffset])
		third := binary.LittleEndian.Uint64(block[asciiThirdWordOffset:asciiFourthWordOffset])
		fourth := binary.LittleEndian.Uint64(block[asciiFourthWordOffset:asciiBlockBytes])
		if wordHasNonASCII(first | second | third | fourth) {
			return false
		}
		data = data[asciiBlockBytes:]
	}
	for len(data) >= asciiWordBytes {
		if wordHasNonASCII(binary.LittleEndian.Uint64(data[:asciiWordBytes])) {
			return false
		}
		data = data[asciiWordBytes:]
	}
	for _, value := range data {
		if value >= utf8.RuneSelf {
			return false
		}
	}
	return true
}

// validUTF8Bytes checks the UTF-8 encoding of data.
//
// Takes data ([]byte) which holds the bytes to check.
//
// Returns bool which reports whether data is valid UTF-8.
//
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:borrows data claim=P-DIGEST-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-DIGEST-ZEROALLOC
//rocq:ensures (forall i in [0,len(data)): old(data[i]) < utf8.RuneSelf) ==> result claim=P-DIGEST-CANONICAL
//rocq:ensures len(data) == 1 ==> result == (old(data[0]) < utf8.RuneSelf) claim=P-DIGEST-CANONICAL
//rocq:ensures len(data) > 0 && ((old(data[0]) >= 128 && old(data[0]) < 194) || old(data[0]) > 244) ==> !result claim=P-DIGEST-CANONICAL
func validUTF8Bytes(data []byte) bool {
	if len(data) >= asciiBlockBytes {
		return wire.ValidUTF8(data)
	}
	for len(data) >= asciiWordBytes {
		if wordHasNonASCII(binary.LittleEndian.Uint64(data[:asciiWordBytes])) {
			return utf8.Valid(data)
		}
		data = data[asciiWordBytes:]
	}
	for index, value := range data {
		if value >= utf8.RuneSelf {
			return utf8.Valid(data[index:])
		}
	}
	return true
}

// wordHasNonASCII reports whether any byte in a packed 64-bit word has its high bit set.
//
// Takes word (uint64) which holds eight packed little-endian bytes.
//
// Returns bool which is true when at least one byte in word is >= 0x80.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-DIGEST-ZEROALLOC
//rocq:nopanic claim=P-DIGEST-ENCODE
//rocq:ensures result == ((word & asciiHighBitMask) != 0) claim=P-DIGEST-ENCODE
//rocq:proof rocq/proofs/digest/wordHasNonASCII.v#wordHasNonASCII_contract
func wordHasNonASCII(word uint64) bool {
	return word&asciiHighBitMask != 0
}
