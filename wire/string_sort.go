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
	"math/bits"
)

const (
	// stringSortInsertionLimit caps the slice length sorted by insertion sort.
	stringSortInsertionLimit = 16

	// stringRadixMinimum keeps small tables out of the 256-bucket radix pass.
	stringRadixMinimum = 128

	// stringRadixBuckets counts the possible values of a single byte.
	stringRadixBuckets = 256

	// stringPrefixTopByteShift shifts a packed prefix down to its leading byte.
	stringPrefixTopByteShift = bitsPerWord - bitsPerByte

	// stringSortNintherThreshold sets the minimum size for a ninther pivot.
	stringSortNintherThreshold = 64

	// stringSortNintherDivisor spaces ninther pivot samples across the partition.
	stringSortNintherDivisor = 8

	// stringSortRepackDepth caps nested prefix repacking on long shared-prefix ties.
	stringSortRepackDepth = 4

	// stringPrefixCap marks keys that need suffix comparisons.
	stringPrefixCap = wordSize + 1

	// maxRetainedSortKeys caps the cached sort key capacity ReleaseOversized keeps.
	maxRetainedSortKeys = 2 * maxRetainedStringTableEntries
)

// stringSortKey caches an eight-byte big-endian prefix for pointer-free sorting.
type stringSortKey struct {
	// prefix stores up to eight bytes after the shared prefix with zero padding.
	prefix uint64

	// ref is the zero-based index of the entry in the unsorted slice.
	ref uint32

	// length counts bytes after the shared prefix, capped at nine.
	length uint32
}

// sortStringEntryKeys returns sorted pointer-free keys for entries in byte order.
//
// Takes entries ([]stringEntry) which holds the strings to sort, including duplicates.
// Takes buffer ([]stringSortKey) which provides at least len(entries) scratch keys.
//
// Returns []stringSortKey which borrows buffer for the sorted keys, or is nil when
// entries are already in byte order.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func sortStringEntryKeys(entries []stringEntry, buffer []stringSortKey) []stringSortKey {
	if len(entries) <= 1 || stringEntriesAscending(entries) {
		return nil
	}
	base := sharedEntryPrefixLength(entries)
	count := len(entries)
	keys := buffer[:count]
	populateSortKeys(entries, keys, base)
	sorted := keys
	if count >= stringRadixMinimum && len(buffer) >= 2*count {
		sorted = radixPartitionSortKeys(keys, buffer[count:2*count])
	} else {
		sortPrefixRange(sorted, stringSortBudget(count))
	}
	resolvePrefixTies(entries, sorted, base, stringSortRepackDepth)
	return sorted
}

// populateSortKeys fills keys with big-endian prefixes starting at base.
//
// Takes entries ([]stringEntry) which holds the unsorted entries.
// Takes keys ([]stringSortKey) which receives one key per entry.
// Takes base (int) which is the shared prefix length already matched by every entry.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func populateSortKeys(entries []stringEntry, keys []stringSortKey, base int) {
	for index := range entries {
		text := entries[index].text[base:]
		keys[index] = stringSortKey{
			prefix: stringPrefix64(text),
			ref:    clampUint32(index),
			length: uint32(min(len(text), stringPrefixCap)),
		}
	}
}

// stringPrefix64 packs up to eight bytes of text in big-endian order, zero-padded.
//
// Takes text (string) which supplies the prefix bytes.
//
// Returns uint64 which preserves byte order across differing prefix bytes.
//
//rocq:inline callers=populateSortKeys,resolveTieGroup claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func stringPrefix64(text string) uint64 {
	if len(text) >= wordSize {
		return binary.BigEndian.Uint64([]byte(text[:wordSize]))
	}
	var prefix uint64
	shift := uint(stringPrefixTopByteShift)
	for index := range len(text) {
		prefix |= uint64(text[index]) << shift
		shift -= bitsPerByte
	}
	return prefix
}

// radixPartitionSortKeys splits keys by their top prefix byte and sorts each bucket.
//
// Takes keys ([]stringSortKey) which holds the populated sort keys.
// Takes scratch ([]stringSortKey) which provides separate storage for len(keys) keys.
//
// Returns []stringSortKey which holds the sorted keys in scratch or in keys if all
// leading bytes match.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func radixPartitionSortKeys(keys, scratch []stringSortKey) []stringSortKey {
	var counts [stringRadixBuckets]uint32
	low, high := stringRadixBuckets, 0
	for index := range keys {
		bucket := int(keys[index].prefix >> stringPrefixTopByteShift)
		low = min(low, bucket)
		high = max(high, bucket)
		counts[bucket]++
	}
	if low == high {
		sortPrefixRange(keys, stringSortBudget(len(keys)))
		return keys
	}
	active := counts[low : high+1]
	var total uint32
	for index, count := range active {
		active[index] = total
		total += count
	}
	for index := range keys {
		key := keys[index]
		bucket := key.prefix >> stringPrefixTopByteShift
		position := counts[bucket]
		scratch[position] = key
		counts[bucket] = position + 1
	}
	var start uint32
	for _, end := range active {
		if end-start > 1 {
			group := scratch[start:end]
			if !prefixKeysAscending(group) {
				sortPrefixRange(group, stringSortBudget(len(group)))
			}
		}
		start = end
	}
	return scratch
}

// resolvePrefixTies orders contiguous runs that tied on their eight-byte prefix.
//
// Takes entries ([]stringEntry) which holds the underlying strings.
// Takes keys ([]stringSortKey) which is already sorted by prefixKeyLess.
// Takes base (int) which is the prefix offset encoded in keys.
// Takes depth (int) which caps further prefix repacking before direct suffix sorting.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func resolvePrefixTies(entries []stringEntry, keys []stringSortKey, base, depth int) {
	offset := base + wordSize
	position := 0
	for position < len(keys) {
		if keys[position].length <= wordSize {
			position++
			continue
		}
		prefix := keys[position].prefix
		end := position + 1
		for end < len(keys) && keys[end].prefix == prefix && keys[end].length > wordSize {
			end++
		}
		if end-position > 1 {
			resolveTieGroup(entries, keys[position:end], offset, depth)
		}
		position = end
	}
}

// resolveTieGroup sorts a group of keys that share all bytes up to offset.
//
// Takes entries ([]stringEntry) which holds the underlying strings.
// Takes group ([]stringSortKey) which holds at least two tied keys.
// Takes offset (int) which is the first byte position not yet compared.
// Takes depth (int) which caps further prefix repacking before direct suffix sorting.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func resolveTieGroup(entries []stringEntry, group []stringSortKey, offset, depth int) {
	if len(group) <= stringSortInsertionLimit {
		insertionSortSuffixKeys(entries, group, offset)
		return
	}
	if suffixKeysAscending(entries, group, offset) {
		return
	}
	if depth <= 0 {
		sortSuffixRange(entries, group, offset, stringSortBudget(len(group)))
		return
	}
	nextOffset := offset + sharedGroupPrefixLength(entries, group, offset)
	for index := range group {
		text := entries[group[index].ref].text[nextOffset:]
		group[index].prefix = stringPrefix64(text)
		group[index].length = uint32(min(len(text), stringPrefixCap))
	}
	sortPrefixRange(group, stringSortBudget(len(group)))
	resolvePrefixTies(entries, group, nextOffset, depth-1)
}

// sortPrefixRange sorts keys by cached prefix and length for short strings.
//
// Takes keys ([]stringSortKey) which is sorted in place.
// Takes budget (int) which counts the partitions left before falling back to heapsort.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func sortPrefixRange(keys []stringSortKey, budget int) {
	for len(keys) > stringSortInsertionLimit {
		if budget <= 0 {
			heapSortPrefixKeys(keys)
			return
		}
		left, right := splitPrefixRange(keys)
		if len(left) > len(right) {
			left, right = right, left
		}
		budget--
		if len(left) > 1 {
			sortPrefixRange(left, budget)
		}
		keys = right
	}
	insertionSortPrefixKeys(keys)
}

// splitPrefixRange partitions keys around a chosen pivot, using a three-way split when
// endpoints equal the pivot.
//
// Takes keys ([]stringSortKey) which holds more than stringSortInsertionLimit elements.
//
// Returns left ([]stringSortKey) which holds the lower partition.
// Returns right ([]stringSortKey) which holds the upper partition.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func splitPrefixRange(keys []stringSortKey) (left, right []stringSortKey) {
	pivot := choosePrefixPivot(keys)
	if !prefixKeyLess(keys[0], pivot) && !prefixKeyLess(pivot, keys[len(keys)-1]) {
		less, greater := partitionPrefix3Way(keys, pivot)
		return keys[:less], keys[greater:]
	}
	split := partitionPrefixKeys(keys, pivot)
	return keys[:split], keys[split:]
}

// partitionPrefix3Way groups keys below, equal to and above pivot in one pass.
//
// Takes keys ([]stringSortKey) which is partitioned in place.
// Takes pivot (stringSortKey) which divides the partition.
//
// Returns less (int) which marks the start of keys equal to pivot.
// Returns greater (int) which marks the start of keys strictly above pivot.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func partitionPrefix3Way(keys []stringSortKey, pivot stringSortKey) (less, greater int) {
	equal := 0
	greater = len(keys)
	for equal < greater {
		key := keys[equal]
		switch {
		case prefixKeyLess(key, pivot):
			keys[less], keys[equal] = key, keys[less]
			less++
			equal++
		case prefixKeyLess(pivot, key):
			greater--
			keys[equal], keys[greater] = keys[greater], key
		default:
			equal++
		}
	}
	return less, greater
}

// choosePrefixPivot selects a pivot and orders the endpoints for Hoare partitioning.
//
// Takes keys ([]stringSortKey) which holds at least three keys.
//
// Returns stringSortKey which lies between keys[0] and keys[len(keys)-1].
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func choosePrefixPivot(keys []stringSortKey) stringSortKey {
	last := len(keys) - 1
	middle := last / 2
	if len(keys) >= stringSortNintherThreshold {
		step := len(keys) / stringSortNintherDivisor
		keys[0], keys[step], keys[2*step] = sortThreePrefixKeys(keys[0], keys[step], keys[2*step])
		keys[0], keys[step] = keys[step], keys[0]
		keys[middle-step], keys[middle], keys[middle+step] = sortThreePrefixKeys(keys[middle-step], keys[middle], keys[middle+step])
		keys[last-2*step], keys[last-step], keys[last] = sortThreePrefixKeys(keys[last-2*step], keys[last-step], keys[last])
		keys[last], keys[last-step] = keys[last-step], keys[last]
	}
	keys[0], keys[middle], keys[last] = sortThreePrefixKeys(keys[0], keys[middle], keys[last])
	return keys[middle]
}

// sortThreePrefixKeys returns three keys ordered by prefixKeyLess.
//
// Takes first (stringSortKey) which supplies the first key.
// Takes second (stringSortKey) which supplies the second key.
// Takes third (stringSortKey) which supplies the third key.
//
// Returns low (stringSortKey) which is the smallest of the three keys.
// Returns middle (stringSortKey) which is the median of the three keys.
// Returns high (stringSortKey) which is the largest of the three keys.
//
//rocq:inline callers=choosePrefixPivot claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func sortThreePrefixKeys(first, second, third stringSortKey) (low, middle, high stringSortKey) {
	if second.prefix < first.prefix || (second.prefix == first.prefix && second.length < first.length) {
		first, second = second, first
	}
	if third.prefix < second.prefix || (third.prefix == second.prefix && third.length < second.length) {
		second, third = third, second
		if second.prefix < first.prefix || (second.prefix == first.prefix && second.length < first.length) {
			first, second = second, first
		}
	}
	return first, second, third
}

// partitionPrefixKeys partitions keys around pivot using Hoare's two-pointer scheme.
//
// Takes keys ([]stringSortKey) which is partitioned in place.
// Takes pivot (stringSortKey) which divides the partition.
//
// Returns int which is the split index between the low and high partitions.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func partitionPrefixKeys(keys []stringSortKey, pivot stringSortKey) int {
	left := 0
	right := len(keys) - 1
	for {
		for prefixKeyLess(keys[left], pivot) {
			left++
		}
		for prefixKeyLess(pivot, keys[right]) {
			right--
		}
		if left >= right {
			return right + 1
		}
		keys[left], keys[right] = keys[right], keys[left]
		left++
		right--
	}
}

// insertionSortPrefixKeys sorts a small slice by cached prefix and short length.
//
// Takes keys ([]stringSortKey) which is sorted in place.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func insertionSortPrefixKeys(keys []stringSortKey) {
	for position := 1; position < len(keys); position++ {
		current := keys[position]
		previous := position - 1
		for previous >= 0 && prefixKeyLess(current, keys[previous]) {
			keys[previous+1] = keys[previous]
			previous--
		}
		keys[previous+1] = current
	}
}

// heapSortPrefixKeys sorts keys in O(n log n) comparisons by cached prefix.
//
// Takes keys ([]stringSortKey) which is sorted in place.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func heapSortPrefixKeys(keys []stringSortKey) {
	for root := len(keys)/2 - 1; root >= 0; root-- {
		siftDownPrefixKeys(keys, root)
	}
	for end := len(keys) - 1; end > 0; end-- {
		keys[0], keys[end] = keys[end], keys[0]
		siftDownPrefixKeys(keys[:end], 0)
	}
}

// siftDownPrefixKeys restores the max-heap property below root.
//
// Takes keys ([]stringSortKey) which forms a max-heap except at root.
// Takes root (int) which is the position to sift down.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func siftDownPrefixKeys(keys []stringSortKey, root int) {
	current := keys[root]
	for {
		child := 2*root + 1
		if child >= len(keys) {
			break
		}
		if child+1 < len(keys) && prefixKeyLess(keys[child], keys[child+1]) {
			child++
		}
		if !prefixKeyLess(current, keys[child]) {
			break
		}
		keys[root] = keys[child]
		root = child
	}
	keys[root] = current
}

// prefixKeyLess orders keys by cached prefix and short length without touching entries.
//
// Takes left (stringSortKey) which supplies the first key.
// Takes right (stringSortKey) which supplies the second key.
//
// Returns bool which reports whether left precedes right by prefix, then by length capped
// at nine bytes.
//
//rocq:inline claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func prefixKeyLess(left, right stringSortKey) bool {
	return left.prefix < right.prefix ||
		(left.prefix == right.prefix && left.length < right.length)
}

// prefixKeysAscending reports whether keys are already ordered by prefixKeyLess.
//
// Takes keys ([]stringSortKey) which holds the keys to check.
//
// Returns bool which is true when keys are in nondecreasing prefix order.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func prefixKeysAscending(keys []stringSortKey) bool {
	for index := 1; index < len(keys); index++ {
		if prefixKeyLess(keys[index], keys[index-1]) {
			return false
		}
	}
	return true
}

// sortSuffixRange sorts keys directly by suffix bytes starting at offset.
//
// Takes entries ([]stringEntry) which holds the underlying strings.
// Takes keys ([]stringSortKey) which is sorted in place.
// Takes offset (int) which is the shared prefix length already matched.
// Takes budget (int) which counts the partitions left before falling back to heapsort.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func sortSuffixRange(entries []stringEntry, keys []stringSortKey, offset, budget int) {
	for len(keys) > stringSortInsertionLimit {
		if budget <= 0 {
			heapSortSuffixKeys(entries, keys, offset)
			return
		}
		last := len(keys) - 1
		middle := last / 2
		sortThreeSuffixKeys(entries, keys, 0, middle, last, offset)
		pivot := entries[keys[middle].ref].text[offset:]
		split := partitionSuffixKeys(entries, keys, pivot, offset)
		left, right := keys[:split], keys[split:]
		budget--
		if len(left) < len(right) {
			if len(left) > 1 {
				sortSuffixRange(entries, left, offset, budget)
			}
			keys = right
		} else {
			if len(right) > 1 {
				sortSuffixRange(entries, right, offset, budget)
			}
			keys = left
		}
	}
	insertionSortSuffixKeys(entries, keys, offset)
}

// sortThreeSuffixKeys orders three keys by suffix text starting at offset.
//
// Takes entries ([]stringEntry) which holds the underlying strings.
// Takes keys ([]stringSortKey) which holds the keys to reorder.
// Takes first (int) which is the first index.
// Takes second (int) which is the second index.
// Takes third (int) which is the third index.
// Takes offset (int) which is the shared prefix length already matched.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func sortThreeSuffixKeys(entries []stringEntry, keys []stringSortKey, first, second, third, offset int) {
	if entries[keys[second].ref].text[offset:] < entries[keys[first].ref].text[offset:] {
		keys[first], keys[second] = keys[second], keys[first]
	}
	if entries[keys[third].ref].text[offset:] < entries[keys[second].ref].text[offset:] {
		keys[second], keys[third] = keys[third], keys[second]
		if entries[keys[second].ref].text[offset:] < entries[keys[first].ref].text[offset:] {
			keys[first], keys[second] = keys[second], keys[first]
		}
	}
}

// partitionSuffixKeys partitions keys around pivot suffix using Hoare's scheme.
//
// Takes entries ([]stringEntry) which holds the underlying strings.
// Takes keys ([]stringSortKey) which is partitioned in place.
// Takes pivot (string) which divides the partition.
// Takes offset (int) which is the shared prefix length already matched.
//
// Returns int which is the split index between the low and high partitions.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func partitionSuffixKeys(entries []stringEntry, keys []stringSortKey, pivot string, offset int) int {
	left := 0
	right := len(keys) - 1
	for {
		for entries[keys[left].ref].text[offset:] < pivot {
			left++
		}
		for pivot < entries[keys[right].ref].text[offset:] {
			right--
		}
		if left >= right {
			return right + 1
		}
		keys[left], keys[right] = keys[right], keys[left]
		left++
		right--
	}
}

// insertionSortSuffixKeys sorts a small slice of keys by suffix bytes from offset.
//
// Takes entries ([]stringEntry) which holds the underlying strings.
// Takes keys ([]stringSortKey) which is sorted in place.
// Takes offset (int) which is the shared prefix length already matched.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func insertionSortSuffixKeys(entries []stringEntry, keys []stringSortKey, offset int) {
	for position := 1; position < len(keys); position++ {
		current := keys[position]
		text := entries[current.ref].text[offset:]
		previous := position - 1
		for previous >= 0 && text < entries[keys[previous].ref].text[offset:] {
			keys[previous+1] = keys[previous]
			previous--
		}
		keys[previous+1] = current
	}
}

// heapSortSuffixKeys sorts keys in O(n log n) comparisons by suffix bytes from offset.
//
// Takes entries ([]stringEntry) which holds the underlying strings.
// Takes keys ([]stringSortKey) which is sorted in place.
// Takes offset (int) which is the shared prefix length already matched.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func heapSortSuffixKeys(entries []stringEntry, keys []stringSortKey, offset int) {
	for root := len(keys)/2 - 1; root >= 0; root-- {
		siftDownSuffixKeys(entries, keys, root, offset)
	}
	for end := len(keys) - 1; end > 0; end-- {
		keys[0], keys[end] = keys[end], keys[0]
		siftDownSuffixKeys(entries, keys[:end], 0, offset)
	}
}

// siftDownSuffixKeys restores the max-heap property below root by suffix text.
//
// Takes entries ([]stringEntry) which holds the underlying strings.
// Takes keys ([]stringSortKey) which forms a max-heap except at root.
// Takes root (int) which is the position to sift down.
// Takes offset (int) which is the shared prefix length already matched.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func siftDownSuffixKeys(entries []stringEntry, keys []stringSortKey, root, offset int) {
	current := keys[root]
	text := entries[current.ref].text[offset:]
	for {
		child := 2*root + 1
		if child >= len(keys) {
			break
		}
		value := entries[keys[child].ref].text[offset:]
		if child+1 < len(keys) {
			next := entries[keys[child+1].ref].text[offset:]
			if value < next {
				child++
				value = next
			}
		}
		if text >= value {
			break
		}
		keys[root] = keys[child]
		root = child
	}
	keys[root] = current
}

// suffixKeysAscending reports whether keys are ordered by suffix bytes from offset.
//
// Takes entries ([]stringEntry) which holds the underlying strings.
// Takes keys ([]stringSortKey) which holds the keys to check.
// Takes offset (int) which is the shared prefix length already matched.
//
// Returns bool which is true when suffixes are in nondecreasing byte order.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func suffixKeysAscending(entries []stringEntry, keys []stringSortKey, offset int) bool {
	previous := entries[keys[0].ref].text[offset:]
	for index := 1; index < len(keys); index++ {
		current := entries[keys[index].ref].text[offset:]
		if current < previous {
			return false
		}
		previous = current
	}
	return true
}

// sharedGroupPrefixLength measures the extra prefix shared by all keys from offset.
//
// Takes entries ([]stringEntry) which holds the underlying strings.
// Takes group ([]stringSortKey) which selects at least two strings.
// Takes offset (int) which is where the measured prefix starts.
//
// Returns int which is the length of the shared prefix starting at offset.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func sharedGroupPrefixLength(entries []stringEntry, group []stringSortKey, offset int) int {
	first := entries[group[0].ref].text[offset:]
	shared := commonPrefixLength(first, entries[group[len(group)-1].ref].text[offset:])
	if shared == 0 {
		return 0
	}
	first = first[:shared]
	for index := 1; index < len(group)-1; index++ {
		shared = commonPrefixLength(first, entries[group[index].ref].text[offset:])
		if shared == 0 {
			return 0
		}
		first = first[:shared]
	}
	return len(first)
}

// stringSortBudget sets the partition budget before a slice switches to heapsort.
//
// Takes count (int) which is the non-negative size of the slice.
//
// Returns int which is twice the bit length of count.
//
//rocq:inline claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func stringSortBudget(count int) int {
	return 2 * bits.Len(uint(count))
}

// sharedEntryPrefixLength measures the leading bytes shared by every entry.
//
// Takes entries ([]stringEntry) which holds at least two entries.
//
// Returns int which is the length of the prefix common to all entries.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func sharedEntryPrefixLength(entries []stringEntry) int {
	first := entries[0].text
	shared := commonPrefixLength(first, entries[len(entries)-1].text)
	if shared == 0 {
		return 0
	}
	first = first[:shared]
	for index := 1; index < len(entries)-1; index++ {
		shared = commonPrefixLength(first, entries[index].text)
		if shared == 0 {
			return 0
		}
		first = first[:shared]
	}
	return len(first)
}

// commonPrefixLength counts the leading bytes that two strings share.
//
// Takes left (string) which supplies the first string.
// Takes right (string) which supplies the second string.
//
// Returns int which is the length of the shared prefix.
//
//rocq:inline callers=sharedEntryPrefixLength,sharedGroupPrefixLength claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
//rocq:terminates claim=P-PERF-STRINGTABLE
func commonPrefixLength(left, right string) int {
	limit := min(len(left), len(right))
	position := 0
	//rocq:decreases limit - position
	for position+wordSize <= limit {
		difference := binary.LittleEndian.Uint64([]byte(left[position:position+wordSize])) ^
			binary.LittleEndian.Uint64([]byte(right[position:position+wordSize]))
		if difference != 0 {
			return position + bits.TrailingZeros64(difference)/bitsPerByte
		}
		position += wordSize
	}
	//rocq:decreases limit - position
	for position < limit && left[position] == right[position] {
		position++
	}
	return position
}

// stringEntriesAscending checks whether entries are already in byte order.
//
// Takes entries ([]stringEntry) which holds the strings to check.
//
// Returns bool which reports whether the entries are in nondecreasing order.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func stringEntriesAscending(entries []stringEntry) bool {
	for index := 1; index < len(entries); index++ {
		if entries[index].text < entries[index-1].text {
			return false
		}
	}
	return true
}

// clampUint32 converts a non-negative int to uint32, clamping values above MaxUint32.
//
// Takes value (int) which is the index or length to convert.
//
// Returns uint32 which is value clamped to [0, math.MaxUint32].
//
//rocq:inline claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func clampUint32(value int) uint32 {
	if value <= 0 {
		return 0
	}
	return uint32(min(uint64(value), math.MaxUint32))
}
