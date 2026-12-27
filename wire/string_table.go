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
	"errors"
	"math"
	"slices"
	"strings"
	"unicode/utf8"
)

const (
	// inlineStringCapacity limits how many strings a StringTable checks by linear scan
	// before building an index.
	inlineStringCapacity = 16

	// maxRetainedStringTableEntries limits the entries ReleaseOversized keeps.
	maxRetainedStringTableEntries = 1 << 16

	// largeStringTableEntries sets the capacity at which the entry list doubles.
	largeStringTableEntries = 1 << 11

	// initialStringIndexSlots sets the initial power-of-two index size.
	initialStringIndexSlots = 64

	// smallStringIndexGrowth multiplies the slot count while the index fits in memory that
	// ReleaseOversized retains.
	smallStringIndexGrowth = 4

	// mediumStringIndexSlots sets the slot count after the first index growth.
	mediumStringIndexSlots = initialStringIndexSlots * smallStringIndexGrowth

	// maxCombinedStringSlots limits the index that shares storage with its entries.
	maxCombinedStringSlots = mediumStringIndexSlots * smallStringIndexGrowth

	// maxCombinedStringEntries keeps the shared allocation within 32 KiB.
	maxCombinedStringEntries = maxCombinedStringSlots / 2

	// maxRetainedStringIndexSlots caps the index length ReleaseOversized keeps.
	maxRetainedStringIndexSlots = 2 * maxRetainedStringTableEntries

	// maxIndexedStrings caps deduplication beyond the largest valid frame.
	maxIndexedStrings = 1 << 29

	// sparseIndexClearFactor sets how sparse the index must be to clear only used slots.
	sparseIndexClearFactor = 32

	// stringIndexTagShift places the eight-bit tag in the top byte of an index slot.
	stringIndexTagShift = 24

	// maxTaggedIndexReference is the first reference that does not fit in 24 bits.
	maxTaggedIndexReference = 1 << stringIndexTagShift

	// stringIndexRefMask extracts the 24-bit reference from a tagged index slot.
	stringIndexRefMask = maxTaggedIndexReference - 1

	// stringIndexTagMask extracts the eight-bit tag from a hash or tagged index slot.
	stringIndexTagMask = ^uint32(stringIndexRefMask)
)

// StringTable deduplicates strings for a single encode and writes them as a string slab.
//
// Intern and InternKey assign one-based references in first-seen order and reserve zero
// for the empty string. After Finalise sorts the strings, Ranks maps those references to
// their positions in the slab. The index uses random keys to resist deliberate hash
// collisions.
//
// The zero value is an empty table with the UTF8Reject policy. Use a separate table for
// each concurrent encode.
//
//rocq:invariant self.inlineLength <= 16 claim=P-PERF-STRINGTABLE
//rocq:invariant self.spillHint <= 65536 claim=P-PERF-STRINGTABLE
type StringTable struct {
	// index stores references, tagged when possible, until Finalise reuses it for ranks.
	index []uint32

	// list holds spilled strings in first-seen order for tables that fit in a frame.
	list []stringEntry

	// rank maps raw references to slab positions and borrows index for valid frames.
	rank []uint32

	// sortKeys holds reusable pointer-free prefix keys for sorting spilled entries.
	sortKeys []stringSortKey

	// sortedKeys gives the slab order when list is not already sorted.
	sortedKeys []stringSortKey

	// fastText caches the first inline string under UTF8Reject for inline hits.
	fastText string

	// inline holds the first strings before the table spills.
	inline [inlineStringCapacity]stringEntry

	// hashKeys holds the random keys drawn when the index is created.
	hashKeys stringHashKeys

	// byteCount sums the lengths of the interned strings.
	byteCount uint64

	// rankInline maps raw references to sorted references before the table spills.
	rankInline [inlineStringCapacity + 1]uint32

	// inlineLength counts the strings in inline.
	inlineLength uint32

	// indexMask is the length of index minus one once index exists.
	indexMask uint32

	// spillHint records an expected distinct count for the next spill.
	spillHint uint32

	// spilled reports whether the strings live in list and index.
	spilled bool

	// listSorted reports whether Finalise has assigned slab references to multiple entries.
	listSorted bool

	// untaggedIndex reports whether index holds raw 32-bit references without tags.
	untaggedIndex bool

	// policy selects how Intern treats invalid UTF-8.
	policy UTF8Policy
}

// SetPolicy selects how Intern treats invalid UTF-8 until the next Reset.
//
// Takes policy (UTF8Policy) which is UTF8Reject or UTF8Replace.
//
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
func (t *StringTable) SetPolicy(policy UTF8Policy) {
	t.policy = policy
	if policy != UTF8Reject {
		t.fastText = ""
	}
}

// SetSpillHint records an expected distinct string count for the next spill.
//
// Hints up to 16 clear any earlier hint. Larger hints are capped at 65,536 entries.
// SetSpillHint allocates no storage.
//
// Takes expectedDistinct (int) which estimates the distinct non-empty strings to intern.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
func (t *StringTable) SetSpillHint(expectedDistinct int) {
	if expectedDistinct <= inlineStringCapacity {
		t.spillHint = 0
		return
	}
	t.spillHint = uint32(min(expectedDistinct, maxRetainedStringTableEntries))
}

// Reserve preallocates entry and index storage for expectedDistinct strings.
//
// Reserve ignores hints up to 16 and caps larger hints at 65,536 entries. The first 16
// distinct strings still fit inline. Reserve leaves a sorted, spilled table unchanged.
//
// Takes expectedDistinct (int) which estimates the distinct non-empty strings to intern.
//
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
func (t *StringTable) Reserve(expectedDistinct int) {
	if expectedDistinct <= inlineStringCapacity {
		return
	}
	target := min(expectedDistinct, maxRetainedStringTableEntries)
	if t.spilled {
		slots, entriesCap := reserveCapacity(target)
		t.reserveSpilled(target, slots, entriesCap)
		return
	}
	t.allocateSpillStorage(target)
}

// Intern stores a string if needed and returns its raw reference.
//
// With UTF8Replace, each run of invalid bytes becomes U+FFFD before deduplication.
//
// Takes text (string) which is the value to intern.
//
// Returns uint32 which is zero for the empty string or the first-seen raw reference.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-STRINGTABLE
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
//rocq:ensures len(text) == 0 ==> result == 0 claim=P-PERF-STRINGTABLE
func (t *StringTable) Intern(text string) uint32 {
	if len(text) == 0 {
		return 0
	}
	if text == t.fastText {
		return 1
	}
	return t.internValue(text)
}

// InternKey stores a map or @sorted_by key unchanged and returns its raw reference.
//
// Replacing invalid UTF-8 could reorder entries or merge distinct keys. WriteSlab rejects
// an invalid key with ErrInvalidUTF8.
//
// Takes text (string) which is the key to intern.
//
// Returns uint32 which is zero for the empty string or the first-seen raw reference.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=growth claim=P-PERF-STRINGTABLE
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
//rocq:ensures len(text) == 0 ==> result == 0 claim=P-PERF-STRINGTABLE
func (t *StringTable) InternKey(text string) uint32 {
	if len(text) == 0 {
		return 0
	}
	if text == t.fastText {
		return 1
	}
	return t.intern(text, false)
}

// Len counts the distinct non-empty strings.
//
// Returns int which is the number of slab entries.
//
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
func (t *StringTable) Len() int {
	if t.spilled {
		return len(t.list)
	}
	return int(t.inlineLength)
}

// SlabFlags returns SectionFlagOffsets16 when the string bytes fit in 16-bit offsets.
//
// Returns uint8 which is SectionFlagOffsets16 or zero.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
func (t *StringTable) SlabFlags() uint8 {
	if UseOffsets16(t.byteCount) {
		return SectionFlagOffsets16
	}
	return 0
}

// SlabLength calculates the canonical byte length of the string slab.
//
// Returns uint64 which uses 16-bit offsets when the text fits in 65,535 bytes and 32-bit
// offsets otherwise.
//
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
func (t *StringTable) SlabLength() uint64 {
	count := uint64(t.inlineLength)
	if t.spilled {
		count = uint64(len(t.list))
	}
	length, _ := CompactSlabLength(count, t.byteCount)
	return length
}

// Finalise determines byte order and builds the rank table returned by Ranks.
//
//rocq:allocates 0 except=growth claim=P-PERF-STRINGTABLE
//rocq:terminates claim=P-PERF-STRINGTABLE
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
func (t *StringTable) Finalise() {
	if t.spilled {
		t.finaliseSpilled()
		return
	}
	count := int(min(t.inlineLength, inlineStringCapacity))
	if count == 0 {
		return
	}
	inline := t.inline[:count:count]
	if count > 1 {
		t.listSorted = true
		t.fastText = ""
		//rocq:invariant 1 <= position && position <= count
		//rocq:decreases count - position
		for position := 1; position < len(inline); position++ {
			key := inline[position]
			previous := position
			//rocq:invariant 0 <= previous && previous <= position
			//rocq:decreases previous
			for previous > 0 && previous < len(inline) && inline[previous-1].text > key.text {
				inline[previous] = inline[previous-1]
				previous--
			}
			if previous < len(inline) {
				inline[previous] = key
			}
		}
	}
	t.rankInline[0] = 0
	//rocq:invariant 0 <= index && index <= count
	//rocq:decreases count - index
	for index := range inline {
		t.rankInline[inline[index].rawReference] = uint32(index + 1)
	}
}

// Ranks borrows the mapping from raw references to slab references after Finalise.
//
// Treat the result as read-only and stop using it when the table changes.
//
// Returns []uint32 which is indexed by raw reference and maps zero to zero.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
func (t *StringTable) Ranks() []uint32 {
	if t.spilled {
		return t.rank
	}
	return t.rankInline[:]
}

// WriteSlab writes the sorted strings using SlabFlags after Finalise.
//
// An invalid string can leave the slab partially written. Use DescribeError to locate the
// rejected string.
//
// Takes slab ([]byte) which must be exactly SlabLength() bytes long.
//
// Returns error which is ErrLimitExceeded when the string bytes exceed MaxWireBytesV1,
// ErrTruncated when slab has the wrong length or ErrInvalidUTF8 for an invalid string.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
func (t *StringTable) WriteSlab(slab []byte) error {
	return t.WriteSlabWithFlags(slab, t.SlabFlags())
}

// WriteSlabWithFlags writes the sorted strings after Finalise.
//
// Invalid UTF-8 can leave the slab partially written. Use DescribeError to locate the
// rejected string.
//
// Takes slab ([]byte) which must be exactly the slab byte length for flags.
// Takes flags (uint8) which selects 16-bit offsets when SectionFlagOffsets16 is set.
//
// Returns error which is ErrLimitExceeded if the text exceeds MaxWireBytesV1 or the
// selected offset range, ErrTruncated for the wrong slab length or ErrInvalidUTF8 for
// invalid text.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
func (t *StringTable) WriteSlabWithFlags(slab []byte, flags uint8) error {
	entries := t.inline[:min(t.inlineLength, inlineStringCapacity)]
	var sortedKeys []stringSortKey
	if t.spilled {
		entries = t.list
		sortedKeys = t.sortedKeys
	}
	if t.byteCount > MaxWireBytesV1 {
		return ErrLimitExceeded
	}
	if flags&SectionFlagOffsets16 != 0 {
		return writeStringSlab16(slab, entries, sortedKeys, t.byteCount)
	}
	return writeStringSlab32(slab, entries, sortedKeys, t.byteCount)
}

// DescribeError locates the invalid string behind an ErrInvalidUTF8 from WriteSlab.
//
// Call DescribeError before Reset releases the strings.
//
// Takes err (error) which is the error WriteSlab returned.
//
// Returns error which is an *InvalidUTF8Error for the first interned invalid string,
// ErrInvalidUTF8 if no individual string is invalid, or err unchanged if it does not
// match ErrInvalidUTF8.
//
//rocq:requires self != nil claim=P-CODEGEN-UTF8POLICY
func (t *StringTable) DescribeError(err error) error {
	if !errors.Is(err, ErrInvalidUTF8) {
		return err
	}
	entries := t.inline[:min(t.inlineLength, inlineStringCapacity)]
	if t.spilled {
		entries = t.list
	}
	return invalidUTF8Error(entries)
}

// Reset empties the table, keeps its capacity and restores the UTF8Reject policy.
//
// Clearing releases the strings the table held, so it keeps no caller memory reachable.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
//rocq:scrubs self fields=rank,fastText claim=P-PERF-STRINGTABLE
//rocq:requires self != nil && (!self.spilled ==> len(self.list) == 0) claim=P-PERF-STRINGTABLE
//rocq:requires !(self.spilled && self.listSorted) ==> len(self.rank) == 0 claim=P-PERF-STRINGTABLE
//rocq:requires (!self.spilled && self.inlineLength == 0) ==> len(self.fastText) == 0 claim=P-PERF-STRINGTABLE
//rocq:ensures self.inlineLength == 0 && !self.spilled && len(self.list) == 0 claim=P-PERF-STRINGTABLE
func (t *StringTable) Reset() {
	if t.spilled || t.inlineLength > 0 || t.rank != nil {
		t.resetSpilled()
	}
	t.spillHint, t.policy = 0, UTF8Reject
}

// ReleaseOversized drops oversized buffers after Reset or before the table spills.
//
// The table keeps up to 65,536 entries, 131,072 index slots and 131,072 sort keys.
//
// Returns bool which reports whether any buffer was released.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
func (t *StringTable) ReleaseOversized() bool {
	if t.spilled {
		return false
	}
	released := false
	if len(t.index) > maxRetainedStringIndexSlots {
		t.index = nil
		released = true
	}
	if cap(t.list) > maxRetainedStringTableEntries {
		t.list = nil
		released = true
	}
	if cap(t.sortKeys) > maxRetainedSortKeys {
		t.sortKeys = nil
		released = true
	}
	return released
}

// ReleaseIndex drops an unused spill index.
//
// Call Reset first when the table has spilled. The next spill draws new keys. Retained
// sort keys can keep shared storage alive even after ReleaseIndex drops the entry and
// index slices.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
//rocq:requires self != nil claim=P-PERF-STRINGTABLE
func (t *StringTable) ReleaseIndex() {
	if !t.spilled {
		if cap(t.list) <= maxCombinedStringEntries {
			t.list = nil
		}
		t.index = nil
	}
}

// resetSpilled clears active inline or spilled entries while retaining capacity.
//
//go:noinline
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
//rocq:scrubs self fields=rank,fastText claim=P-PERF-STRINGTABLE
//rocq:requires self != nil && (!self.spilled ==> len(self.list) == 0) && (!(self.spilled && self.listSorted) ==> len(self.rank) == 0) claim=P-PERF-STRINGTABLE
//rocq:ensures len(self.list) == 0 claim=P-PERF-STRINGTABLE
func (t *StringTable) resetSpilled() {
	if t.rank != nil {
		clear(t.rank[:cap(t.rank)])
		t.rank = nil
	}
	if t.spilled {
		if t.listSorted {
			t.sortedKeys = nil
		} else {
			t.clearIndex()
		}
		clear(t.list)
		t.list = t.list[:0]
		t.spilled = false
		t.untaggedIndex = false
	}
	if t.inlineLength > 0 {
		clear(t.inline[:min(t.inlineLength, inlineStringCapacity)])
		t.inlineLength = 0
	}
	t.fastText = ""
	t.listSorted = false
	t.byteCount = 0
}

// replaceInvalidUTF8 substitutes U+FFFD for each run of invalid bytes.
//
// Takes text (string) which may hold invalid UTF-8.
//
// Returns string which is valid UTF-8.
//
//go:noinline
func (*StringTable) replaceInvalidUTF8(text string) string {
	if ValidUTF8String(text) {
		return text
	}
	return strings.ToValidUTF8(text, string(utf8.RuneError))
}

// internValue interns a value string using the table's UTF-8 policy.
//
// Takes text (string) which is the non-empty string to intern.
//
// Returns uint32 which is the string's raw reference.
//
//go:noinline
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-STRINGTABLE
func (t *StringTable) internValue(text string) uint32 {
	return t.intern(text, t.policy == UTF8Replace)
}

// intern assigns a reference to a non-empty string or reuses its existing reference.
//
// Takes text (string) which is the non-empty string to intern.
// Takes replaceUTF8 (bool) which enables replacing invalid UTF-8 runs with U+FFFD.
//
// Returns uint32 which is the string's raw reference.
//
//go:noinline
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-STRINGTABLE
func (t *StringTable) intern(text string, replaceUTF8 bool) uint32 {
	if replaceUTF8 {
		text = t.replaceInvalidUTF8(text)
	}
	if t.needsIndex() {
		if reference := t.prepareIndex(text); reference != 0 {
			return reference
		}
	}
	hash := indexHash(text, &t.hashKeys)
	if t.untaggedIndex {
		return t.internSpilledUntagged(text, hash)
	}
	index := t.index
	if len(index) == 0 {
		return t.internEmptyIndex(text)
	}
	mask := len(index) - 1
	position := int(hash) & mask
	tag := hash & stringIndexTagMask
	list := t.list
	for {
		slot := index[position&mask]
		if slot == 0 {
			break
		}
		if slot&stringIndexTagMask == tag {
			reference := slot & stringIndexRefMask
			entry := &list[reference-1]
			if entry.hash == hash && stringEqual(entry.text, text) {
				return reference
			}
		}
		position = (position + 1) & mask
	}
	return t.appendSpilled(text, hash, tag, uint32(min(uint64(max(position, 0)), math.MaxUint32)))
}

// needsIndex reports whether interning must handle inline storage or rebuild the index.
//
// Returns bool which is true when the table has not spilled, is sorted or lacks a valid
// index.
//
//rocq:inline callers=(*StringTable).intern claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func (t *StringTable) needsIndex() bool {
	return !t.spilled || t.listSorted || len(t.index) != int(t.indexMask)+1
}

// prepareIndex handles inline interning, spilling and post-Finalise index rebuilds.
//
// Takes text (string) which is the non-empty string to intern.
//
// Returns uint32 which is the raw reference if handled inline, or zero to probe index.
//
//rocq:allocates 0 except=growth claim=P-PERF-STRINGTABLE
func (t *StringTable) prepareIndex(text string) uint32 {
	if !t.spilled {
		if reference := t.internInline(text); reference != 0 {
			return reference
		}
		t.spill()
		return 0
	}
	t.buildIndex()
	return 0
}

// internInline searches the inline array and appends or spills when full.
//
// Takes text (string) which is the non-empty string to intern.
//
// Returns uint32 which is the raw reference if handled inline, or zero after spilling.
//
//rocq:allocates 0 except=growth claim=P-PERF-STRINGTABLE
func (t *StringTable) internInline(text string) uint32 {
	count := min(t.inlineLength, inlineStringCapacity)
	for index := range t.inline[:count] {
		if t.inline[index].text == text {
			return t.inline[index].rawReference
		}
	}
	if count >= inlineStringCapacity {
		return 0
	}
	t.inline[count] = stringEntry{text: text, rawReference: count + 1, hash: 0}
	if count == 0 && t.policy == UTF8Reject {
		t.fastText = text
	}
	t.inlineLength = count + 1
	t.byteCount += uint64(len(text))
	return count + 1
}

// appendSpilled appends a new string to the spilled entry list and records its slot.
//
// Takes text (string) which is the new non-empty string.
// Takes hash (uint32) which is the cached hash of text.
// Takes tag (uint32) which holds the top eight tag bits of hash.
// Takes position (uint32) which is the free slot index found by probing.
//
// Returns uint32 which is the newly assigned raw reference.
//
//rocq:allocates 0 except=growth claim=P-PERF-STRINGTABLE
func (t *StringTable) appendSpilled(text string, hash, tag, position uint32) uint32 {
	identifier := uint32(min(len(t.list)+1, math.MaxInt32))
	if len(t.list) == cap(t.list) {
		t.growEntries()
	}
	t.list = append(t.list, stringEntry{text: text, rawReference: identifier, hash: hash})
	t.byteCount += uint64(len(text))
	if identifier >= maxTaggedIndexReference {
		t.stripIndexTags()
		t.index[position] = identifier
	} else {
		t.index[position] = tag | identifier
	}
	if len(t.list) > len(t.index)/2 {
		t.growIndex()
	}
	return identifier
}

// internEmptyIndex rebuilds a missing index and interns text again.
//
// The rebuild can pick new hash keys, so text needs a new hash. A rebuilt index always
// has slots, so the second attempt cannot return here.
//
// Takes text (string) which is the non-empty string to intern.
//
// Returns uint32 which is the string's raw reference.
//
//go:noinline
//rocq:allocates 0 except=growth claim=P-PERF-STRINGTABLE
func (t *StringTable) internEmptyIndex(text string) uint32 {
	t.buildIndex()
	return t.intern(text, false)
}

// internSpilledUntagged interns a string when references exceed 24 bits.
//
// Takes text (string) which is the non-empty string to intern.
// Takes hash (uint32) which is the precomputed index hash of text.
//
// Returns uint32 which is the string's raw reference.
//
//go:noinline
//rocq:allocates 0 except=growth claim=P-PERF-STRINGTABLE
func (t *StringTable) internSpilledUntagged(text string, hash uint32) uint32 {
	index := t.index
	if len(index) == 0 {
		return t.internEmptyIndex(text)
	}
	mask := len(index) - 1
	position := int(hash) & mask
	list := t.list
	for {
		reference := index[position&mask]
		if reference == 0 {
			break
		}
		entry := &list[reference-1]
		if entry.hash == hash && stringEqual(entry.text, text) {
			return reference
		}
		position = (position + 1) & mask
	}
	identifier := uint32(min(len(t.list)+1, math.MaxInt32))
	if len(t.list) == cap(t.list) {
		t.growEntries()
	}
	t.list = append(t.list, stringEntry{text: text, rawReference: identifier, hash: hash})
	t.byteCount += uint64(len(text))
	if len(t.list) <= maxIndexedStrings {
		index[position&mask] = identifier
		if len(t.list) > len(index)/2 {
			t.growIndex()
		}
	}
	return identifier
}

// stripIndexTags removes eight-bit hash tags when references outgrow 24 bits.
//
//go:noinline
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func (t *StringTable) stripIndexTags() {
	for position, slot := range t.index {
		t.index[position] = slot & stringIndexRefMask
	}
	t.untaggedIndex = true
}

// reserveSpilled expands the entry list and index unless the table is already sorted.
//
// Takes target (int) which is the capped expected distinct string count.
// Takes slots (uint32) which is the desired power-of-two index slot count.
// Takes entriesCap (int) which is the desired entry list capacity.
//
//go:noinline
//rocq:grows
func (t *StringTable) reserveSpilled(target int, slots uint32, entriesCap int) {
	if t.listSorted {
		return
	}
	if cap(t.list) >= target && len(t.index) >= int(slots) && len(t.index) == int(t.indexMask)+1 {
		return
	}
	if slots <= maxCombinedStringSlots && cap(t.list) < entriesCap && len(t.index) < int(slots) {
		old := t.list
		var keys []stringSortKey
		t.list, t.index, keys = smallStringStorage(int(slots))
		if cap(t.sortKeys) < cap(keys) {
			t.sortKeys = keys
		}
		t.list = append(t.list, old...)
		clear(old)
		t.indexMask = slots - 1
		t.rehashIndex()
		return
	}
	if cap(t.list) < entriesCap {
		old := t.list
		grown := make([]stringEntry, len(old), entriesCap)
		copy(grown, old)
		if cap(old) <= maxCombinedStringEntries {
			clear(old)
		}
		t.list = grown
	}
	if len(t.index) < int(slots) || len(t.index) != int(t.indexMask)+1 {
		t.index = make([]uint32, slots)
		t.indexMask = slots - 1
		t.rehashIndex()
	}
}

// growEntries expands a full entry list and clears any strings held by an old index.
//
// Capping the last growth keeps ReleaseOversized from discarding a list that holds
// exactly the maximum number of reusable entries.
//
//go:noinline
//rocq:grows
func (t *StringTable) growEntries() {
	if len(t.list) < largeStringTableEntries || len(t.list) >= maxRetainedStringTableEntries {
		old := t.list
		t.list = slices.Grow(old, 1)
		if cap(old) <= maxCombinedStringEntries {
			clear(old)
		}
		return
	}
	grown := make([]stringEntry, len(t.list), min(2*len(t.list), maxRetainedStringTableEntries))
	copy(grown, t.list)
	t.list = grown
}

// ensureSortKeys grows the reusable sort key buffer to hold at least needed keys.
//
// Takes needed (int) which is the minimum number of sort keys required.
//
//go:noinline
//rocq:grows
func (t *StringTable) ensureSortKeys(needed int) {
	if cap(t.sortKeys) >= needed {
		return
	}
	capacity := needed
	if needed <= maxRetainedSortKeys {
		capacity = min(max(needed, 2*cap(t.sortKeys)), maxRetainedSortKeys)
	}
	t.sortKeys = make([]stringSortKey, capacity)
}

// allocateSpillStorage ensures entry and index capacity for an unspilled table.
//
// Takes target (int) which is the capped expected distinct string count.
//
//go:noinline
//rocq:grows
func (t *StringTable) allocateSpillStorage(target int) {
	slots, entriesCap := reserveCapacity(target)
	if cap(t.list) >= target && len(t.index) >= int(slots) && len(t.index) == int(t.indexMask)+1 {
		return
	}
	needsKeys := len(t.index) == 0
	if slots <= maxCombinedStringSlots && cap(t.list) < entriesCap && len(t.index) < int(slots) {
		var keys []stringSortKey
		t.list, t.index, keys = smallStringStorage(int(slots))
		if cap(t.sortKeys) < cap(keys) {
			t.sortKeys = keys
		}
		t.indexMask = slots - 1
		t.untaggedIndex = false
		if needsKeys {
			t.hashKeys = newStringHashKeys()
		}
		return
	}
	if cap(t.list) < entriesCap {
		t.list = make([]stringEntry, 0, entriesCap)
	}
	if len(t.index) < int(slots) || len(t.index) != int(t.indexMask)+1 {
		t.index = make([]uint32, slots)
		t.indexMask = slots - 1
		t.untaggedIndex = false
		if needsKeys {
			t.hashKeys = newStringHashKeys()
		}
	}
}

// spill moves the inline strings into the entry list and the index.
//
//go:noinline
//rocq:grows
func (t *StringTable) spill() {
	target := max(int(min(t.spillHint, maxRetainedStringTableEntries)), initialStringIndexSlots/2)
	t.allocateSpillStorage(target)
	t.list = t.list[:0]
	count := min(t.inlineLength, inlineStringCapacity)
	t.list = append(t.list, t.inline[:count]...)
	clear(t.inline[:count])
	t.fastText = ""
	t.inlineLength = 0
	t.spilled = true
	t.untaggedIndex = false
	t.buildIndex()
}

// buildIndex indexes the strings in first-seen order.
//
// Interning after Finalise reuses the rank slots and requires the original string order.
//
//go:noinline
//rocq:grows
func (t *StringTable) buildIndex() {
	if t.listSorted {
		clear(t.rank)
		t.rank = nil
		if len(t.sortedKeys) > 0 {
			t.sortedKeys = nil
			t.listSorted = false
		} else {
			t.restoreFirstSeenOrder()
		}
	}
	indexed := min(len(t.list), maxIndexedStrings)
	if len(t.index) == 0 || len(t.index) != int(t.indexMask)+1 || indexed > len(t.index)/2 {
		mask := uint32(initialStringIndexSlots - 1)
		for indexed > int((mask+1)>>1) {
			mask = mask<<1 | 1
		}
		t.hashKeys = newStringHashKeys()
		t.index = make([]uint32, int(mask)+1)
		t.indexMask = mask
	}
	t.untaggedIndex = indexed >= maxTaggedIndexReference
	for position := range t.list[:indexed] {
		entry := &t.list[position]
		entry.hash = indexHash(entry.text, &t.hashKeys)
		t.placeSlot(entry.hash, entry.rawReference)
	}
}

// growIndex rebuilds the index from cached hashes.
//
// Small indices grow fourfold to reduce allocations. Larger ones double to bound the
// space retained after a large encode.
//
//go:noinline
//rocq:grows
func (t *StringTable) growIndex() {
	growth := uint32(2)
	if len(t.index) <= maxRetainedStringIndexSlots/smallStringIndexGrowth {
		growth = smallStringIndexGrowth
	}
	t.indexMask = (t.indexMask+1)*growth - 1
	slots := int(t.indexMask) + 1
	if (slots == mediumStringIndexSlots || slots == maxCombinedStringSlots) && cap(t.list) <= slots/2 {
		old := t.list
		var keys []stringSortKey
		t.list, t.index, keys = smallStringStorage(slots)
		if cap(t.sortKeys) < cap(keys) {
			t.sortKeys = keys
		}
		t.list = append(t.list, old...)
		clear(old)
	} else {
		t.index = make([]uint32, slots)
	}
	t.rehashIndex()
}

// rehashIndex places all indexed entries into a freshly zeroed index using cached hashes.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func (t *StringTable) rehashIndex() {
	indexed := min(len(t.list), maxIndexedStrings)
	t.untaggedIndex = indexed >= maxTaggedIndexReference
	for position := range t.list[:indexed] {
		entry := &t.list[position]
		t.placeSlot(entry.hash, entry.rawReference)
	}
}

// placeSlot stores a new reference in the first free slot of its probe chain.
//
// Takes hash (uint32) which selects the first candidate slot.
// Takes reference (uint32) which identifies the string in first-seen order.
//
//rocq:inline callers=(*StringTable).rehashIndex,(*StringTable).buildIndex claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func (t *StringTable) placeSlot(hash, reference uint32) {
	index := t.index
	if len(index) == 0 {
		return
	}
	mask := len(index) - 1
	position := int(hash) & mask
	for index[position&mask] != 0 {
		position = (position + 1) & mask
	}
	index[position&mask] = t.slotValue(hash, reference)
}

// slotValue encodes a reference and optional eight-bit tag for storage in index.
//
// Takes hash (uint32) which supplies the top eight tag bits.
// Takes reference (uint32) which identifies the string in first-seen order.
//
// Returns uint32 which is the encoded slot value.
//
//rocq:inline claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func (t *StringTable) slotValue(hash, reference uint32) uint32 {
	if t.untaggedIndex {
		return reference
	}
	return (hash & stringIndexTagMask) | reference
}

// restoreFirstSeenOrder restores raw reference order for interning after Finalise.
//
// Swaps stop when a reference is out of range or its target already holds that reference.
//
//go:noinline
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func (t *StringTable) restoreFirstSeenOrder() {
	t.listSorted = false
	entries := t.list
	if !t.spilled {
		entries = t.inline[:min(t.inlineLength, inlineStringCapacity)]
	}
	for index := range entries {
		for {
			target := int(entries[index].rawReference) - 1
			if target == index || target < 0 || target >= len(entries) || entries[target].rawReference == entries[index].rawReference {
				break
			}
			entries[index], entries[target] = entries[target], entries[index]
		}
	}
}

// clearIndex removes all index entries.
//
// A sparse index clears only used slots to avoid work proportional to an earlier, larger
// encode. If the entry list cannot account for the slots, clearIndex clears the whole
// index.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func (t *StringTable) clearIndex() {
	index := t.index
	if len(index) == 0 || len(t.list) <= inlineStringCapacity || len(t.list) > maxIndexedStrings ||
		len(t.list) >= len(index)/sparseIndexClearFactor || len(index) != int(t.indexMask)+1 {
		clear(index)
		return
	}
	mask := len(index) - 1
	for _, entry := range t.list {
		want := t.slotValue(entry.hash, entry.rawReference)
		position := int(entry.hash) & mask
		for index[position&mask] != want {
			if index[position&mask] == 0 {
				clear(index)
				return
			}
			position = (position + 1) & mask
		}
		index[position&mask] = 0
	}
}

// finaliseSpilled computes slab order and maps raw references to slab references.
//
// Only a table too large for a frame can outgrow its index.
//
//go:noinline
//rocq:allocates 0 except=growth claim=P-PERF-STRINGTABLE
func (t *StringTable) finaliseSpilled() {
	count := len(t.list)
	if count == 0 || t.listSorted {
		return
	}
	t.clearIndex()
	if count < len(t.index) {
		t.rank = t.index[: count+1 : count+1]
	} else {
		t.growRank(count + 1)
	}
	t.sortedKeys = nil
	if uint64(count) > math.MaxUint32 {
		t.sortOversizedList()
	} else if !stringEntriesAscending(t.list) {
		needed := count
		if count >= stringRadixMinimum {
			needed = 2 * count
		}
		t.ensureSortKeys(needed)
		t.sortedKeys = sortStringEntryKeys(t.list, t.sortKeys[:needed])
	}
	t.listSorted = true
	rank := t.rank
	rank[0] = 0
	if len(t.sortedKeys) > 0 {
		for index, key := range t.sortedKeys {
			rank[key.ref+1] = uint32(min(index+1, math.MaxInt32))
		}
		return
	}
	for index, entry := range t.list {
		rank[entry.rawReference] = uint32(min(index+1, math.MaxInt32))
	}
}

// growRank replaces the rank slice with one that holds length references.
//
// Takes length (int) which is the number of references the rank slice must hold.
//
//go:noinline
//rocq:grows
func (t *StringTable) growRank(length int) {
	t.rank = make([]uint32, length)
}

// sortOversizedList sorts a spilled string list that outgrew 32-bit rank indices.
//
//go:noinline
//rocq:grows
func (t *StringTable) sortOversizedList() {
	slices.SortFunc(t.list, func(left, right stringEntry) int {
		return strings.Compare(left.text, right.text)
	})
}

// stringEntry pairs an interned string with its first-seen reference.
type stringEntry struct {
	// text holds the interned string.
	text string

	// rawReference is the reference handed out when the string was first interned.
	rawReference uint32

	// hash holds the low 32 bits of the index hash after the table spills.
	hash uint32
}

// writeStringSlab16 writes sorted entries with 16-bit offsets.
//
// Takes slab ([]byte) which receives the encoded string slab.
// Takes entries ([]stringEntry) which holds the interned strings.
// Takes sortedKeys ([]stringSortKey) which supplies the sorted order when non-empty.
// Takes byteCount (uint64) which is the total string byte length.
//
// Returns error which reports limit, length or UTF-8 failures.
func writeStringSlab16(slab []byte, entries []stringEntry, sortedKeys []stringSortKey, byteCount uint64) error {
	if byteCount > maxOffsets16Bytes {
		return ErrLimitExceeded
	}
	offsetsLength := (uint64(len(entries)) + 1) * slabEntrySize16
	if uint64(len(slab)) != offsetsLength+byteCount {
		return ErrTruncated
	}
	offsets := slab[:offsetsLength]
	data := slab[offsetsLength:]
	binary.LittleEndian.PutUint16(offsets[:slabEntrySize16], 0)
	entryOffsets := offsets[slabEntrySize16:]
	var err error
	if len(sortedKeys) > 0 {
		err = writeStringSlab16Keys(entryOffsets, data, entries, sortedKeys)
	} else {
		err = writeStringSlab16Entries(entryOffsets, data, entries)
	}
	if err != nil {
		return err
	}
	if valid, _ := validateUTF8(data); !valid {
		return ErrInvalidUTF8
	}
	return nil
}

// writeStringSlab16Keys copies strings in sortedKeys order with 16-bit offsets.
//
// Takes entryOffsets ([]byte) which receives each two-byte end offset.
// Takes data ([]byte) which receives the concatenated string bytes.
// Takes entries ([]stringEntry) which holds the interned strings.
// Takes sortedKeys ([]stringSortKey) which supplies the sorted indices into entries.
//
// Returns error which reports ErrTruncated or ErrInvalidUTF8.
func writeStringSlab16Keys(entryOffsets, data []byte, entries []stringEntry, sortedKeys []stringSortKey) error {
	remaining := data
	var dataPos uint64
	for _, key := range sortedKeys {
		if uint64(key.ref) >= uint64(len(entries)) || len(entryOffsets) < int(slabEntrySize16) {
			return ErrTruncated
		}
		text := entries[key.ref].text
		if len(text) == 0 || !utf8.RuneStart(text[0]) {
			return ErrInvalidUTF8
		}
		written := copy(remaining, text)
		remaining = remaining[written:]
		dataPos += uint64(max(written, 0))
		binary.LittleEndian.PutUint16(entryOffsets, uint16(min(dataPos, maxOffsets16Bytes)))
		entryOffsets = entryOffsets[slabEntrySize16:]
	}
	return nil
}

// writeStringSlab16Entries copies already-sorted entries with 16-bit offsets.
//
// Takes entryOffsets ([]byte) which receives each two-byte end offset.
// Takes data ([]byte) which receives the concatenated string bytes.
// Takes entries ([]stringEntry) which holds the sorted strings.
//
// Returns error which reports ErrTruncated or ErrInvalidUTF8.
func writeStringSlab16Entries(entryOffsets, data []byte, entries []stringEntry) error {
	remaining := data
	var dataPos uint64
	for index := range entries {
		if len(entryOffsets) < int(slabEntrySize16) {
			return ErrTruncated
		}
		text := entries[index].text
		if len(text) == 0 || !utf8.RuneStart(text[0]) {
			return ErrInvalidUTF8
		}
		written := copy(remaining, text)
		remaining = remaining[written:]
		dataPos += uint64(max(written, 0))
		binary.LittleEndian.PutUint16(entryOffsets, uint16(min(dataPos, maxOffsets16Bytes)))
		entryOffsets = entryOffsets[slabEntrySize16:]
	}
	return nil
}

// writeStringSlab32 writes sorted entries with 32-bit offsets.
//
// Takes slab ([]byte) which receives the encoded string slab.
// Takes entries ([]stringEntry) which holds the interned strings.
// Takes sortedKeys ([]stringSortKey) which supplies the sorted order when non-empty.
// Takes byteCount (uint64) which is the total string byte length.
//
// Returns error which reports length or UTF-8 failures.
func writeStringSlab32(slab []byte, entries []stringEntry, sortedKeys []stringSortKey, byteCount uint64) error {
	offsetsLength := (uint64(len(entries)) + 1) * slabEntrySize
	if uint64(len(slab)) != offsetsLength+byteCount {
		return ErrTruncated
	}
	offsets := slab[:offsetsLength]
	data := slab[offsetsLength:]
	binary.LittleEndian.PutUint32(offsets[:slabEntrySize], 0)
	entryOffsets := offsets[slabEntrySize:]
	var err error
	if len(sortedKeys) > 0 {
		err = writeStringSlab32Keys(entryOffsets, data, entries, sortedKeys)
	} else {
		err = writeStringSlab32Entries(entryOffsets, data, entries)
	}
	if err != nil {
		return err
	}
	if valid, _ := validateUTF8(data); !valid {
		return ErrInvalidUTF8
	}
	return nil
}

// writeStringSlab32Keys copies strings in sortedKeys order with 32-bit offsets.
//
// Takes entryOffsets ([]byte) which receives each four-byte end offset.
// Takes data ([]byte) which receives the concatenated string bytes.
// Takes entries ([]stringEntry) which holds the interned strings.
// Takes sortedKeys ([]stringSortKey) which supplies the sorted indices into entries.
//
// Returns error which reports ErrTruncated or ErrInvalidUTF8.
func writeStringSlab32Keys(entryOffsets, data []byte, entries []stringEntry, sortedKeys []stringSortKey) error {
	remaining := data
	var dataPos uint64
	for _, key := range sortedKeys {
		if uint64(key.ref) >= uint64(len(entries)) || len(entryOffsets) < int(slabEntrySize) {
			return ErrTruncated
		}
		text := entries[key.ref].text
		if len(text) == 0 || !utf8.RuneStart(text[0]) {
			return ErrInvalidUTF8
		}
		written := copy(remaining, text)
		remaining = remaining[written:]
		dataPos += uint64(max(written, 0))
		binary.LittleEndian.PutUint32(entryOffsets, uint32(min(dataPos, math.MaxUint32)))
		entryOffsets = entryOffsets[slabEntrySize:]
	}
	return nil
}

// writeStringSlab32Entries copies already-sorted entries with 32-bit offsets.
//
// Takes entryOffsets ([]byte) which receives each four-byte end offset.
// Takes data ([]byte) which receives the concatenated string bytes.
// Takes entries ([]stringEntry) which holds the sorted strings.
//
// Returns error which reports ErrTruncated or ErrInvalidUTF8.
func writeStringSlab32Entries(entryOffsets, data []byte, entries []stringEntry) error {
	remaining := data
	var dataPos uint64
	for index := range entries {
		if len(entryOffsets) < int(slabEntrySize) {
			return ErrTruncated
		}
		text := entries[index].text
		if len(text) == 0 || !utf8.RuneStart(text[0]) {
			return ErrInvalidUTF8
		}
		written := copy(remaining, text)
		remaining = remaining[written:]
		dataPos += uint64(max(written, 0))
		binary.LittleEndian.PutUint32(entryOffsets, uint32(min(dataPos, math.MaxUint32)))
		entryOffsets = entryOffsets[slabEntrySize:]
	}
	return nil
}

// smallStringStorage allocates the entry list, index and sort keys together for a small
// table.
//
// The pointer-free sort keys and index follow the entries so the garbage collector only
// needs to scan the entries.
//
// Takes slots (int) which selects one of the first three index sizes.
//
// Returns []stringEntry which provides an empty entry list.
// Returns []uint32 which holds the zeroed index.
// Returns []stringSortKey which provides reusable sort key scratch space.
//
//go:noinline
//rocq:grows
func smallStringStorage(slots int) ([]stringEntry, []uint32, []stringSortKey) {
	switch slots {
	case initialStringIndexSlots:
		storage := new(struct {
			entries  [initialStringIndexSlots/2 + 1]stringEntry
			sortKeys [initialStringIndexSlots]stringSortKey
			index    [initialStringIndexSlots]uint32
		})
		return storage.entries[:0], storage.index[:], storage.sortKeys[:]
	case mediumStringIndexSlots:
		storage := new(struct {
			entries  [mediumStringIndexSlots/2 + 1]stringEntry
			sortKeys [mediumStringIndexSlots]stringSortKey
			index    [mediumStringIndexSlots]uint32
		})
		return storage.entries[:0], storage.index[:], storage.sortKeys[:]
	default:
		storage := new(struct {
			entries  [maxCombinedStringEntries]stringEntry
			sortKeys [maxCombinedStringSlots]stringSortKey
			index    [maxCombinedStringSlots]uint32
		})
		return storage.entries[:0], storage.index[:], storage.sortKeys[:]
	}
}

// reserveCapacity computes the power-of-two index size and entry capacity for target.
//
// Takes target (int) which is the capped expected distinct string count.
//
// Returns slots (uint32) which is the power-of-two index slot count.
// Returns entriesCap (int) which is the entry list capacity to allocate.
func reserveCapacity(target int) (slots uint32, entriesCap int) {
	switch {
	case target <= initialStringIndexSlots/2:
		return initialStringIndexSlots, initialStringIndexSlots/2 + 1
	case target <= mediumStringIndexSlots/2:
		return mediumStringIndexSlots, mediumStringIndexSlots/2 + 1
	case target <= maxCombinedStringSlots/2:
		return maxCombinedStringSlots, maxCombinedStringEntries
	default:
		slots = maxCombinedStringSlots * 2
		for int(slots/2) < target {
			slots <<= 1
		}
		return slots, min(int(slots/2), maxRetainedStringTableEntries)
	}
}

// stringEqual compares two strings byte for byte.
//
// Takes left (string) which supplies the first string.
// Takes right (string) which supplies the second string.
//
// Returns bool which is true when both strings hold identical bytes.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func stringEqual(left, right string) bool {
	return sameStringBacking(left, right) || left == right
}

// indexHash returns the 32-bit hash that places text in the index.
//
// Takes text (string) which is the string to hash.
// Takes keys (*stringHashKeys) which seeds the hash.
//
// Returns uint32 which is the low half of the string's hash.
//
//rocq:inline callers=(*StringTable).intern,(*StringTable).buildIndex claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func indexHash(text string, keys *stringHashKeys) uint32 {
	return uint32(hashString(text, keys) & math.MaxUint32)
}

// invalidUTF8Error locates the first invalid string in raw reference order.
//
// Takes entries ([]stringEntry) which holds the strings of the slab.
//
// Returns error which is an *InvalidUTF8Error for the invalid string that was interned
// first, or ErrInvalidUTF8 when no single string is invalid.
func invalidUTF8Error(entries []stringEntry) error {
	var found *stringEntry
	for index := range entries {
		entry := &entries[index]
		if ValidUTF8String(entry.text) {
			continue
		}
		if found == nil || entry.rawReference < found.rawReference {
			found = entry
		}
	}
	if found == nil {
		return ErrInvalidUTF8
	}
	return &InvalidUTF8Error{InternIndex: found.rawReference, Offset: firstInvalidUTF8Offset(found.text), Length: len(found.text)}
}

// firstInvalidUTF8Offset returns the byte offset of the first invalid byte in text.
//
// Takes text (string) which is known to hold invalid UTF-8.
//
// Returns int which is the offset of the first byte that does not start a valid encoding,
// or len(text) when text is valid.
func firstInvalidUTF8Offset(text string) int {
	offset := 0
	for offset < len(text) {
		decoded, size := utf8.DecodeRuneInString(text[offset:])
		if decoded == utf8.RuneError && size == 1 {
			return offset
		}
		offset += size
	}
	return offset
}
