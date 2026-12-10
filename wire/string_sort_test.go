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
	"bytes"
	"fmt"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

func stringEntriesOf(texts []string) []stringEntry {
	entries := make([]stringEntry, len(texts))
	for index, text := range texts {
		entries[index] = stringEntry{text: text, rawReference: uint32(index + 1), hash: uint32(index + 1)}
	}
	return entries
}

func applySortedKeysForTest(entries []stringEntry, keys []stringSortKey) {
	if keys == nil {
		return
	}
	reordered := make([]stringEntry, len(entries))
	for index, key := range keys {
		reordered[index] = entries[key.ref]
	}
	copy(entries, reordered)
}

func sortTestEntries(entries []stringEntry) {
	sorted := sortStringEntryKeys(entries, make([]stringSortKey, 2*len(entries)))
	applySortedKeysForTest(entries, sorted)
}

func requireSortedLikeSlicesSort(t *testing.T, texts []string, sort func([]stringEntry)) {
	t.Helper()
	entries := stringEntriesOf(texts)
	sort(entries)
	want := slices.Clone(texts)
	slices.Sort(want)
	got := make([]string, len(entries))
	seen := make([]bool, len(entries)+1)
	for index, entry := range entries {
		got[index] = entry.text
		require.Equal(t, entry.rawReference, entry.hash)
		require.Equal(t, texts[entry.rawReference-1], entry.text, "entry %d lost its reference", index)
		require.False(t, seen[entry.rawReference], "reference %d appears twice", entry.rawReference)
		seen[entry.rawReference] = true
	}
	require.Equal(t, want, got)
}

func randomStrings(random *rand.Rand, count, maxLength int, alphabet string, unique bool) []string {
	seen := make(map[string]bool, count)
	texts := make([]string, 0, count)
	for attempts := 0; len(texts) < count && attempts < count*20; attempts++ {
		length := random.IntN(maxLength + 1)
		var builder strings.Builder
		for range length {
			builder.WriteByte(alphabet[random.IntN(len(alphabet))])
		}
		text := builder.String()
		if unique && seen[text] {
			continue
		}
		seen[text] = true
		texts = append(texts, text)
	}
	return texts
}

func TestSortStringEntriesMatchesSlicesSort(t *testing.T) {
	t.Parallel()

	random := rand.New(rand.NewPCG(7, 11))
	for _, alphabet := range []string{"ab", "\x00\x01ab\xff", "abcdefghijklmnopqrstuvwxyz0123456789/_-."} {
		for _, count := range []int{0, 1, 2, 3, 8, 9, 16, 17, 100, 128, 512, 1000} {
			for _, unique := range []bool{true, false} {
				texts := randomStrings(random, count, 24, alphabet, unique)
				requireSortedLikeSlicesSort(t, texts, sortTestEntries)
			}
		}
	}
}

func TestStringRadixScratch(t *testing.T) {
	t.Parallel()

	random := rand.New(rand.NewPCG(17, 29))
	for _, size := range []int{stringRadixMinimum - 1, stringRadixMinimum, stringRadixMinimum + 1, 512, 8192} {
		texts := randomStrings(random, size, 20, "\x00\xffab", false)
		for _, slots := range []int{size, 2*size - 1, 2 * size, 3 * size} {
			requireSortedLikeSlicesSort(t, texts, func(entries []stringEntry) {
				buffer := make([]stringSortKey, slots)
				sorted := sortStringEntryKeys(entries, buffer)
				applySortedKeysForTest(entries, sorted)
			})
		}
	}
}

func TestSortStringEntriesSharedPrefixes(t *testing.T) {
	t.Parallel()

	long := strings.Repeat("shared/prefix/", 200)
	var texts []string
	for index := range 500 {
		texts = append(texts, fmt.Sprintf("%s%05d", long, (index*7919)%500))
		texts = append(texts, fmt.Sprintf("/docs/section-%02d/article-%04d", index%16, index))
		texts = append(texts, long[:index%len(long)+1])
	}
	slices.Sort(texts)
	texts = slices.Compact(texts)
	rand.New(rand.NewPCG(1, 2)).Shuffle(len(texts), func(left, right int) { texts[left], texts[right] = texts[right], texts[left] })
	requireSortedLikeSlicesSort(t, texts, sortTestEntries)

	sorted := slices.Clone(texts)
	slices.Sort(sorted)
	requireSortedLikeSlicesSort(t, sorted, sortTestEntries)
	slices.Reverse(sorted)
	requireSortedLikeSlicesSort(t, sorted, sortTestEntries)
}

func TestSortStringEntriesEdgeCases(t *testing.T) {
	t.Parallel()

	cases := map[string][]string{
		"prefix and nul within eight bytes": {
			"a\x00\x00", "aa", "a\x00", "a", "a\x00b", "a\x00\x00\x00\x00\x00\x00\x00",
			"a\x00\x00\x00\x00\x00\x00\x00x", "a\x00\x00\x00\x00\x00\x00\x00\x00", "", "\x00", "\x00\x00",
		},
		"shared eight and sixteen byte prefixes": {
			"12345678", "12345678a", "12345678\x00", "1234567890123456", "1234567890123456b",
			"1234567890123456a", "1234567890123456\x00", "1234567", "12345678901234567",
		},
		"utf8 multibyte": {
			"caf\xc3\xa9", "cafe", "caf\xc3\xa8", "\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e",
			"\xf0\x9f\x9a\x80", "\xf0\x9f\x9a\x81", "\xc3\xa9", "\xc3\xa9\x00", "caf\xc3\xa9!",
		},
	}
	for name, texts := range cases {
		t.Run(name, func(t *testing.T) {
			t.Parallel()

			requireSortedLikeSlicesSort(t, texts, sortTestEntries)
			expanded := make([]string, 0, len(texts)*20)
			for range 20 {
				expanded = append(expanded, texts...)
			}
			requireSortedLikeSlicesSort(t, expanded, sortTestEntries)
		})
	}
}

func TestSortStringEntriesDuplicatesAndPrefixesOfEachOther(t *testing.T) {
	t.Parallel()

	var texts []string
	for range 50 {
		texts = append(texts, "same", "", "sam", "same\x00", "same")
	}
	for length := range 64 {
		texts = append(texts, strings.Repeat("a", length))
	}
	requireSortedLikeSlicesSort(t, texts, sortTestEntries)
}

func TestSortStringEntriesFallbackWhenBudgetIsSpent(t *testing.T) {
	t.Parallel()

	random := rand.New(rand.NewPCG(3, 5))
	texts := randomStrings(random, 300, 12, "abc", true)
	requireSortedLikeSlicesSort(t, texts, func(entries []stringEntry) {
		keys := make([]stringSortKey, len(entries))
		populateSortKeys(entries, keys, 0)
		sortPrefixRange(keys, 0)
		resolvePrefixTies(entries, keys, 0, 0)
		applySortedKeysForTest(entries, keys)
	})

	shared := make([]string, len(texts))
	for index, text := range texts {
		shared[index] = "prefix" + text
	}
	entries := stringEntriesOf(shared)
	keys := make([]stringSortKey, len(entries))
	populateSortKeys(entries, keys, len("prefix"))
	sortSuffixRange(entries, keys, len("prefix"), 0)
	applySortedKeysForTest(entries, keys)
	require.True(t, slices.IsSortedFunc(entries, func(left, right stringEntry) int {
		return strings.Compare(left.text, right.text)
	}))
}

func TestHeapSortKeys(t *testing.T) {
	t.Parallel()

	random := rand.New(rand.NewPCG(21, 22))
	for _, count := range []int{0, 1, 2, 3, 50, 500} {
		texts := randomStrings(random, count, 10, "\x00ab\xff", false)
		requireSortedLikeSlicesSort(t, texts, func(entries []stringEntry) {
			keys := make([]stringSortKey, len(entries))
			populateSortKeys(entries, keys, 0)
			heapSortPrefixKeys(keys)
			resolvePrefixTies(entries, keys, 0, 0)
			applySortedKeysForTest(entries, keys)
		})
		requireSortedLikeSlicesSort(t, texts, func(entries []stringEntry) {
			keys := make([]stringSortKey, len(entries))
			populateSortKeys(entries, keys, 0)
			heapSortSuffixKeys(entries, keys, 0)
			applySortedKeysForTest(entries, keys)
		})
	}
}

func TestSortStringEntriesDoesNotAllocate(t *testing.T) {
	random := rand.New(rand.NewPCG(5, 9))
	source := stringEntriesOf(randomStrings(random, 2000, 20, "abcdefgh/_", true))
	single := make([]stringSortKey, len(source))
	double := make([]stringSortKey, 2*len(source))
	require.Zero(t, testing.AllocsPerRun(10, func() {
		_ = sortStringEntryKeys(source, double)
	}))
	require.Zero(t, testing.AllocsPerRun(10, func() {
		_ = sortStringEntryKeys(source, single)
	}))
	require.Zero(t, testing.AllocsPerRun(10, func() {
		populateSortKeys(source, single, 0)
		sortPrefixRange(single, 0)
		resolvePrefixTies(source, single, 0, 0)
	}))
}

func TestStringPrefix64(t *testing.T) {
	t.Parallel()

	require.Equal(t, uint64(0), stringPrefix64(""))
	require.Equal(t, uint64('a')<<56, stringPrefix64("a"))
	require.Equal(t, uint64('a')<<56|uint64('b')<<48, stringPrefix64("ab"))
	require.Equal(t, uint64(0x0102030405060708), stringPrefix64("\x01\x02\x03\x04\x05\x06\x07\x08\x09"))
	require.Equal(t, uint64(0x00ff000000000000), stringPrefix64("\x00\xff"))
}

func TestCommonPrefixLength(t *testing.T) {
	t.Parallel()

	cases := []struct {
		left, right string
		want        int
	}{
		{"", "", 0},
		{"a", "", 0},
		{"abc", "abd", 2},
		{"abcdefgh", "abcdefgh", 8},
		{"abcdefghij", "abcdefghik", 9},
		{"abcdefgXij", "abcdefghik", 7},
		{strings.Repeat("x", 100), strings.Repeat("x", 100) + "y", 100},
		{strings.Repeat("x", 37) + "a", strings.Repeat("x", 37) + "b", 37},
	}
	for _, testCase := range cases {
		require.Equal(t, testCase.want, commonPrefixLength(testCase.left, testCase.right), "%q %q", testCase.left, testCase.right)
		require.Equal(t, testCase.want, commonPrefixLength(testCase.right, testCase.left), "%q %q", testCase.right, testCase.left)
	}
	require.Equal(t, 4, sharedEntryPrefixLength(stringEntriesOf([]string{"xabcd", "xabce", "xabc"})))
	require.Equal(t, 1, sharedEntryPrefixLength(stringEntriesOf([]string{"xa", "x"})))
	require.Equal(t, 0, sharedEntryPrefixLength(stringEntriesOf([]string{"a", "b", "a"})))
}

func TestSortStringEntriesAdversarialShapes(t *testing.T) {
	t.Parallel()

	const count = 20000
	prefix := strings.Repeat("p", 300)
	shapes := map[string]func() []string{
		"identical": func() []string {
			texts := make([]string, count)
			for index := range texts {
				texts[index] = prefix
			}
			return texts
		},
		"reverse": func() []string {
			texts := make([]string, count)
			for index := range texts {
				texts[index] = fmt.Sprintf("%s%08d", prefix, count-index)
			}
			return texts
		},
		"nested prefixes": func() []string {
			texts := make([]string, 3000)
			for index := range texts {
				texts[index] = strings.Repeat("a", index+1)
			}
			rand.New(rand.NewPCG(1, 2)).Shuffle(len(texts), func(left, right int) {
				texts[left], texts[right] = texts[right], texts[left]
			})
			return texts
		},
		"organ pipe": func() []string {
			texts := make([]string, count)
			for index := range texts {
				value := index
				if index > count/2 {
					value = count - index
				}
				texts[index] = fmt.Sprintf("%s%c%08d", prefix, byte(value%256), value)
			}
			return texts
		},
		"all bytes with many duplicates": func() []string {
			texts := make([]string, count)
			random := rand.New(rand.NewPCG(3, 4))
			for index := range texts {
				texts[index] = string([]byte{byte(random.IntN(256)), byte(random.IntN(3))})
			}
			return texts
		},
		"sawtooth bytes": func() []string {
			texts := make([]string, count)
			for index := range texts {
				texts[index] = prefix + string([]byte{byte(index % 256), byte((index / 256) % 256)})
			}
			return texts
		},
		"mixed end keys": func() []string {
			texts := make([]string, count)
			for index := range texts {
				texts[index] = prefix[:index%7]
			}
			return texts
		},
	}
	for name, build := range shapes {
		t.Run(name, func(t *testing.T) {
			t.Parallel()

			requireSortedLikeSlicesSort(t, build(), sortTestEntries)
		})
	}
}

func FuzzSortStringEntries(f *testing.F) {
	f.Add([]byte("a,b,ab,,ba,a\x00,a"))
	f.Add([]byte("/docs/a,/docs/b,/docs/,/doc"))
	f.Add(bytes.Repeat([]byte("prefix-prefix-prefix,"), 20))
	f.Add(bytes.Repeat([]byte("x\xff,x,x\x00,xy,xyy,"), stringRadixMinimum))
	f.Fuzz(func(t *testing.T, data []byte) {
		var texts []string
		for part := range bytes.SplitSeq(data, []byte{','}) {
			texts = append(texts, string(part))
		}
		requireSortedLikeSlicesSort(t, texts, sortTestEntries)
		unique := slices.Clone(texts)
		slices.Sort(unique)
		unique = slices.Compact(unique)
		rand.New(rand.NewPCG(uint64(len(data)), 1)).Shuffle(len(unique), func(left, right int) {
			unique[left], unique[right] = unique[right], unique[left]
		})
		requireSortedLikeSlicesSort(t, unique, sortTestEntries)
	})
}

func TestStringEntriesAscending(t *testing.T) {
	t.Parallel()

	entries := func(values ...string) []stringEntry {
		list := make([]stringEntry, len(values))
		for index, value := range values {
			list[index] = stringEntry{text: value, rawReference: uint32(index + 1)}
		}
		return list
	}
	require.True(t, stringEntriesAscending(nil))
	require.True(t, stringEntriesAscending(entries("a")))
	require.True(t, stringEntriesAscending(entries("a", "a", "ab", "b")))
	require.False(t, stringEntriesAscending(entries("b", "a")))
	require.False(t, stringEntriesAscending(entries("a", "c", "b")))
}

func TestSortStringEntriesLeavesSortedInputUnchanged(t *testing.T) {
	t.Parallel()

	list := []stringEntry{{text: "a", rawReference: 3}, {text: "b", rawReference: 1}, {text: "c", rawReference: 2}}
	sortTestEntries(list)
	require.Equal(t, []uint32{3, 1, 2}, []uint32{list[0].rawReference, list[1].rawReference, list[2].rawReference})
}
