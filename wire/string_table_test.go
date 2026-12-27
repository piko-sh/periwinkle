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
	"strconv"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/stretchr/testify/require"
)

func writeStringTable(t *testing.T, table *StringTable) []byte {
	t.Helper()
	table.Finalise()
	slab := make([]byte, table.SlabLength())
	require.NoError(t, table.WriteSlab(slab))
	return slab
}

func TestStringTableDeduplicatesSortsAndRanks(t *testing.T) {
	t.Parallel()

	for _, count := range []int{0, 1, 2, 15, 16, 17, 64} {
		var table StringTable
		values := make([]string, count)
		references := make([]uint32, count)
		for index := range count {
			values[index] = fmt.Sprintf("value-%03d", count-index)
			references[index] = table.Intern(values[index])
			require.Equal(t, uint32(index+1), references[index])
			require.Equal(t, references[index], table.Intern(values[index]), "count=%d repeat", count)
		}
		require.Zero(t, table.Intern(""))
		require.Equal(t, count, table.Len())
		slab := writeStringTable(t, &table)
		ranks := table.Ranks()
		sorted := slices.Clone(values)
		slices.Sort(sorted)
		for index, value := range values {
			rank := ranks[references[index]]
			text, ok := StringBytesAtFlags(slab, uint32(count), rank, table.SlabFlags())
			require.True(t, ok)
			require.Equal(t, value, string(text))
			require.Equal(t, sorted[rank-1], value)
		}
		table.Reset()
		require.Zero(t, table.Len())
		require.Equal(t, SectionFlagOffsets16, table.SlabFlags())
		require.Equal(t, uint64(2), table.SlabLength())
		require.False(t, table.spilled)
		for index := range table.inline {
			require.Empty(t, table.inline[index].text, "count=%d inline entry %d kept a caller string", count, index)
		}
		for index := range table.list[:cap(table.list)] {
			require.Empty(t, table.list[:cap(table.list)][index].text)
		}
	}
}

func TestStringTableUTF8Policy(t *testing.T) {
	t.Parallel()

	var table StringTable
	invalid := "bad\xffvalue"
	table.SetPolicy(UTF8Replace)
	reference := table.Intern(invalid)
	require.Equal(t, reference, table.Intern("bad�value"))
	slab := writeStringTable(t, &table)
	text, ok := StringBytesAtFlags(slab, 1, table.Ranks()[reference], table.SlabFlags())
	require.True(t, ok)
	require.Equal(t, "bad�value", string(text))

	table.Reset()
	require.Equal(t, UTF8Reject, table.policy)
	table.SetPolicy(UTF8Replace)
	table.InternKey(invalid)
	table.Finalise()
	require.ErrorIs(t, table.WriteSlab(make([]byte, table.SlabLength())), ErrInvalidUTF8)

	table.Reset()
	table.Intern(invalid)
	table.Finalise()
	require.ErrorIs(t, table.WriteSlab(make([]byte, table.SlabLength())), ErrInvalidUTF8)
	require.ErrorIs(t, table.WriteSlab(make([]byte, table.SlabLength()+1)), ErrTruncated)
}

func TestStringTableInvalidUTF8ErrorLocatesString(t *testing.T) {
	for _, count := range []int{3, 40} {
		var table StringTable
		for index := range count {
			table.Intern(fmt.Sprintf("valid-%02d", index))
		}
		table.Intern("zz\x80late")
		table.Intern("ab\xc3first")
		table.Finalise()
		require.Equal(t, ErrInvalidUTF8, table.WriteSlab(make([]byte, table.SlabLength())))
		err := table.DescribeError(ErrInvalidUTF8)
		require.ErrorIs(t, err, ErrInvalidUTF8)
		var located *InvalidUTF8Error
		require.ErrorAs(t, err, &located)
		require.Equal(t, uint32(count+1), located.InternIndex, "count=%d", count)
		require.Equal(t, 2, located.Offset)
		require.Equal(t, len("zz\x80late"), located.Length)
		require.Contains(t, err.Error(), "interned string "+strconv.Itoa(count+1)+" has an invalid byte at offset 2")
		require.NotContains(t, err.Error(), "late")
	}

	var table StringTable
	table.InternKey("\x80key")
	table.Finalise()
	var located *InvalidUTF8Error
	require.ErrorAs(t, table.DescribeError(table.WriteSlab(make([]byte, table.SlabLength()))), &located)
	require.Equal(t, InvalidUTF8Error{InternIndex: 1, Offset: 0, Length: 4}, *located)
	require.Equal(t, 5, firstInvalidUTF8Offset("valid"))
	require.Equal(t, ErrTruncated, table.DescribeError(ErrTruncated))
	require.Nil(t, table.DescribeError(nil))
}

func TestStringTableWarmPathsDoNotAllocate(t *testing.T) {
	values := make([]string, 256)
	for index := range values {
		values[index] = fmt.Sprintf("entry-%03d", (index*113)%len(values))
	}
	slab := make([]byte, 4096)
	for _, count := range []int{16, 40, len(values)} {
		var (
			table    StringTable
			writeErr error
		)
		run := func() {
			table.Reset()
			for _, value := range values[:count] {
				table.Intern(value)
				table.InternKey(value)
			}
			table.Finalise()
			writeErr = table.WriteSlab(slab[:table.SlabLength()])
		}
		run()
		require.NoError(t, writeErr)
		require.Zero(t, testing.AllocsPerRun(20, run), "count=%d", count)
		require.NoError(t, writeErr)
	}
}

func TestStringTableReleaseOversized(t *testing.T) {
	t.Parallel()

	var table StringTable
	require.False(t, table.ReleaseOversized())
	table.list = make([]stringEntry, 0, maxRetainedStringTableEntries+1)
	require.True(t, table.ReleaseOversized())
	require.Nil(t, table.list)
	require.Nil(t, table.rank)
	table.index = make([]uint32, maxRetainedStringIndexSlots)
	require.False(t, table.ReleaseOversized())
	require.NotNil(t, table.index)
	table.index = make([]uint32, 2*maxRetainedStringIndexSlots)
	require.True(t, table.ReleaseOversized())
	require.Nil(t, table.index)
	table.index = make([]uint32, initialStringIndexSlots)
	table.ReleaseIndex()
	require.Nil(t, table.index)
	require.Equal(t, uint32(1), table.Intern("a"))
}

func TestStringTableReuseAtRetentionLimit(t *testing.T) {
	values := make([]string, maxRetainedStringTableEntries)
	for i := range values {
		values[i] = strconv.Itoa(i)
	}
	var table StringTable
	fill := func() {
		table.Reset()
		for _, value := range values {
			table.Intern(value)
		}
	}
	fill()
	require.Equal(t, maxRetainedStringTableEntries, table.Len())
	require.Equal(t, maxRetainedStringTableEntries, cap(table.list))
	table.Reset()
	require.False(t, table.ReleaseOversized())
	require.Zero(t, testing.AllocsPerRun(2, fill))
	require.Equal(t, uint32(maxRetainedStringTableEntries+1), table.Intern("extra"))
	table.Reset()
	require.True(t, table.ReleaseOversized())
	require.Nil(t, table.list)
	require.Nil(t, table.index)
}

func TestStringTableWriteSlabRejectsOversizedStrings(t *testing.T) {
	t.Parallel()

	var table StringTable
	table.Intern("alpha")
	table.Finalise()
	table.byteCount = MaxWireBytesV1 + 1
	require.ErrorIs(t, table.WriteSlab(make([]byte, 16)), ErrLimitExceeded)
}

func TestStringTableOffsets16And32Threshold(t *testing.T) {
	t.Parallel()

	var compact StringTable
	first := strings.Repeat("a", 32_767)
	second := strings.Repeat("b", 32_768)
	refA := compact.Intern(first)
	refB := compact.Intern(second)
	require.Equal(t, SectionFlagOffsets16, compact.SlabFlags())
	require.Equal(t, SlabLength16(2, 65_535), compact.SlabLength())
	compact.Finalise()
	compactSlab := make([]byte, compact.SlabLength())
	require.NoError(t, compact.WriteSlab(compactSlab))
	require.NoError(t, VerifyStringSlab(compactSlab, 2, SectionFlagOffsets16, nil))
	gotA, ok := StringBytesAt16(compactSlab, 2, compact.Ranks()[refA])
	require.True(t, ok)
	require.Equal(t, first, string(gotA))
	gotB, ok := StringBytesAt16(compactSlab, 2, compact.Ranks()[refB])
	require.True(t, ok)
	require.Equal(t, second, string(gotB))

	explicit32 := make([]byte, SlabLength(2, 65_535))
	require.NoError(t, compact.WriteSlabWithFlags(explicit32, 0))
	require.NoError(t, VerifyStringSlab(explicit32, 2, 0, nil))
	require.ErrorIs(t, compact.WriteSlabWithFlags(explicit32[:len(explicit32)-1], 0), ErrTruncated)

	var wide StringTable
	wideFirst := strings.Repeat("a", 32_768)
	wideSecond := strings.Repeat("b", 32_768)
	wideRefA := wide.Intern(wideFirst)
	wideRefB := wide.Intern(wideSecond)
	require.Zero(t, wide.SlabFlags())
	require.Equal(t, SlabLength(2, 65_536), wide.SlabLength())
	wide.Finalise()
	wideSlab := make([]byte, wide.SlabLength())
	require.NoError(t, wide.WriteSlab(wideSlab))
	require.NoError(t, VerifyStringSlab(wideSlab, 2, 0, nil))
	gotWideA, ok := StringBytesAt(wideSlab, 2, wide.Ranks()[wideRefA])
	require.True(t, ok)
	require.Equal(t, wideFirst, string(gotWideA))
	gotWideB, ok := StringBytesAt(wideSlab, 2, wide.Ranks()[wideRefB])
	require.True(t, ok)
	require.Equal(t, wideSecond, string(gotWideB))

	require.ErrorIs(t, wide.WriteSlabWithFlags(make([]byte, SlabLength16(2, 65_536)), SectionFlagOffsets16), ErrLimitExceeded)
}

func TestStringTableIndexMatchesFirstSeenModel(t *testing.T) {
	t.Parallel()

	random := rand.New(rand.NewPCG(13, 17))
	var table StringTable
	for _, distinct := range []int{17, 100, 5000, 40} {
		values := make([]string, distinct)
		for index := range values {
			values[index] = fmt.Sprintf("value/%d/%x", index%7, uint64(index)*2654435761)
		}
		model := make(map[string]uint32)
		var order []string
		for range distinct * 4 {
			value := values[random.IntN(distinct)]
			want, exists := model[value]
			if !exists {
				want = uint32(len(model) + 1)
				model[value] = want
				order = append(order, value)
			}
			require.Equal(t, want, table.Intern(strings.Clone(value)))
		}
		require.Equal(t, len(model), table.Len())
		slab := writeStringTable(t, &table)
		require.NoError(t, VerifyStringSlab(slab, uint32(table.Len()), table.SlabFlags(), nil))
		ranks := table.Ranks()
		for index, value := range order {
			text, ok := StringBytesAtFlags(slab, uint32(table.Len()), ranks[index+1], table.SlabFlags())
			require.True(t, ok)
			require.Equal(t, value, string(text))
		}
		table.Reset()
		for _, slot := range table.index {
			require.Zero(t, slot)
		}
	}
}

func TestStringTableIndexStaysAtMostHalfFull(t *testing.T) {
	t.Parallel()

	var table StringTable
	for index := range 3000 {
		previous := len(table.index)
		table.Intern("k" + strconv.Itoa(index))
		if table.spilled {
			require.LessOrEqual(t, 2*table.Len(), len(table.index))
			require.Equal(t, 0, len(table.index)&(len(table.index)-1), "index length %d", len(table.index))
			if table.Len() <= previous/2 {
				require.Len(t, table.index, previous, "grew before the index was half full")
			}
		}
	}
	keys := table.hashKeys
	table.Reset()
	table.Intern("again")
	for index := range 20 {
		table.Intern("k" + strconv.Itoa(index))
	}
	require.Equal(t, keys, table.hashKeys, "a retained index keeps its keys")
	table.Reset()
	table.ReleaseIndex()
	for index := range 20 {
		table.Intern("k" + strconv.Itoa(index))
	}
	require.NotEqual(t, keys, table.hashKeys, "a new index draws new keys")
}

func TestStringTableInternAfterFinaliseKeepsFirstSeenReferences(t *testing.T) {
	t.Parallel()

	for _, first := range []int{5, 16, 40, 512, 2048} {
		var table StringTable
		var values []string
		for index := range first {
			values = append(values, fmt.Sprintf("z-%05d", first-index))
			require.Equal(t, uint32(index+1), table.Intern(values[index]))
		}
		table.Finalise()
		for index := range 30 {
			value := fmt.Sprintf("a-%03d", index)
			values = append(values, value)
			require.Equal(t, uint32(len(values)), table.Intern(value), "first=%d", first)
		}
		for index, value := range values {
			require.Equal(t, uint32(index+1), table.Intern(value), "first=%d %q", first, value)
		}
		slab := writeStringTable(t, &table)
		require.NoError(t, VerifyStringSlab(slab, uint32(table.Len()), table.SlabFlags(), nil))
		for index, value := range values {
			text, ok := StringBytesAtFlags(slab, uint32(table.Len()), table.Ranks()[index+1], table.SlabFlags())
			require.True(t, ok)
			require.Equal(t, value, string(text))
		}
	}
}

func TestStringTableFinaliseReusesIndex(t *testing.T) {
	for _, count := range []int{17, 32, 33, 128, 129, 512, 513, 514, 2048, 2049} {
		var table StringTable
		for index := range count {
			table.Intern(fmt.Sprintf("key-%05d", count-index))
		}
		table.Finalise()
		ranks := table.Ranks()
		require.Same(t, &table.index[0], &ranks[0])
		require.Equal(t, count+1, cap(ranks))
		table.Finalise()
		for index := range count {
			require.Equal(t, uint32(count-index), table.Ranks()[index+1])
		}
		require.Zero(t, testing.AllocsPerRun(10, func() {
			table.Intern("key-00001")
			table.Finalise()
		}))
		table.Reset()
		table.ReleaseIndex()
		require.Nil(t, table.rank)
		require.Nil(t, table.index)
		if count <= maxCombinedStringEntries {
			require.Nil(t, table.list)
		}
		for index := range count {
			require.Equal(t, uint32(index+1), table.Intern(strconv.Itoa(index)))
		}
	}
}

func TestStringTableGrowthReleasesOldStrings(t *testing.T) {
	t.Parallel()

	for _, count := range []int{32, 128, 512} {
		var table StringTable
		for index := range count {
			table.Intern(strconv.Itoa(index))
		}
		table.Finalise()
		previous := table.list[:cap(table.list)]
		for index := count; index <= count+1; index++ {
			require.Equal(t, uint32(index+1), table.Intern(strconv.Itoa(index)))
		}
		for _, entry := range previous {
			require.Empty(t, entry.text)
		}
		for index := range count + 2 {
			require.Equal(t, uint32(index+1), table.Intern(strconv.Itoa(index)))
		}
	}
}

func TestStringTableResetClearsSparseIndex(t *testing.T) {
	t.Parallel()

	var table StringTable
	for index := range 4000 {
		table.Intern("large-" + strconv.Itoa(index))
	}
	table.Finalise()
	table.Reset()
	indexLength := len(table.index)
	for range 3 {
		for index := range 20 {
			require.Equal(t, uint32(index+1), table.Intern("small-"+strconv.Itoa(index)))
		}
		require.Greater(t, len(table.index), sparseIndexClearFactor*table.Len())
		table.Finalise()
		table.Reset()
		require.Equal(t, indexLength, len(table.index))
		for position, slot := range table.index {
			require.Zero(t, slot, "slot %d", position)
		}
	}
}

func TestStringTableKeepsIndexWhileSpilled(t *testing.T) {
	t.Parallel()

	var table StringTable
	for index := range 20 {
		table.Intern("k" + strconv.Itoa(index))
	}
	table.ReleaseIndex()
	require.NotNil(t, table.index)
	require.False(t, table.ReleaseOversized())
	require.Equal(t, uint32(3), table.Intern("k2"))
	require.Equal(t, uint32(21), table.Intern("k20"))
	table.Reset()
	table.ReleaseIndex()
	require.Nil(t, table.index)
	require.Nil(t, table.list)
}

func TestStringTableReleaseOversizedKeepsSpilledStrings(t *testing.T) {
	t.Parallel()

	var table StringTable
	const count = maxRetainedStringTableEntries + 1
	for index := range count {
		require.Equal(t, uint32(index+1), table.Intern("s"+strconv.Itoa(index)))
	}
	listCapacity := cap(table.list)
	require.Greater(t, listCapacity, maxRetainedStringTableEntries)

	require.False(t, table.ReleaseOversized())
	require.Equal(t, count, table.Len())
	require.Equal(t, listCapacity, cap(table.list))
	require.Equal(t, uint32(1), table.Intern("s0"))
	require.Equal(t, uint32(count), table.Intern("s"+strconv.Itoa(count-1)))

	table.Finalise()
	require.False(t, table.ReleaseOversized())
	require.Len(t, table.Ranks(), count+1)

	table.Reset()
	require.True(t, table.ReleaseOversized())
	require.Nil(t, table.list)
	require.Nil(t, table.rank)
	for index := range 20 {
		require.Equal(t, uint32(index+1), table.Intern("fresh"+strconv.Itoa(index)))
	}
	require.Equal(t, uint32(21), table.Intern("s60000"))
}

func TestStringTableResetClearsIndexTheListCannotAccountFor(t *testing.T) {
	t.Parallel()

	spillLarge := func(table *StringTable) {
		for index := range 4000 {
			table.Intern("large-" + strconv.Itoa(index))
		}
		table.Reset()
		for index := range 20 {
			table.Intern("small-" + strconv.Itoa(index))
		}
		require.Greater(t, len(table.index), sparseIndexClearFactor*table.Len())
	}
	requireIndexEmpty := func(t *testing.T, table *StringTable) {
		t.Helper()
		for position, slot := range table.index {
			require.Zero(t, slot, "slot %d", position)
		}
	}

	t.Run("short list", func(t *testing.T) {
		t.Parallel()

		var table StringTable
		spillLarge(&table)
		table.list = table.list[:0]
		table.Reset()
		requireIndexEmpty(t, &table)
	})

	t.Run("string without a slot", func(t *testing.T) {
		t.Parallel()

		var table StringTable
		spillLarge(&table)
		entry := table.list[3]
		wantSlot := table.slotValue(entry.hash, entry.rawReference)
		position := entry.hash & table.indexMask
		for table.index[position] != wantSlot {
			position = (position + 1) & table.indexMask
		}
		table.index[position] = 0
		table.Reset()
		requireIndexEmpty(t, &table)
	})
}

func BenchmarkStringTableEncodeCycle(b *testing.B) {
	for _, distinct := range []int{2000, 10000} {
		calls := make([]string, 0, 3*distinct)
		for index := range 3 * distinct {
			calls = append(calls, fmt.Sprintf("/docs/section-%02d/article-%06d", index%16, (index*7)%distinct))
		}
		b.Run(strconv.Itoa(distinct), func(b *testing.B) {
			var table StringTable
			slab := make([]byte, 0, 1<<22)
			b.ReportAllocs()
			for b.Loop() {
				for _, text := range calls {
					table.Intern(text)
				}
				table.Finalise()
				if err := table.WriteSlab(slab[:table.SlabLength()]); err != nil {
					require.NoError(b, err)
				}
				table.Reset()
			}
		})
	}
}

func BenchmarkStringTableInternRepeatedIDs(b *testing.B) {
	makeIDs := func(width int) []string {
		identifiers := make([]string, 40)
		for index := range identifiers {
			identifiers[index] = fmt.Sprintf("%0*x", width, uint64(index+1)*0x9E3779B97F4A7C15)[:width]
		}
		return identifiers
	}
	cases := []struct {
		name        string
		identifiers []string
	}{
		{name: "Name17", identifiers: makeIDs(17)},
		{name: "RunID24", identifiers: makeIDs(24)},
		{name: "ULID26", identifiers: makeIDs(26)},
		{name: "UUID36", identifiers: makeIDs(36)},
		{name: "Path40", identifiers: makeIDs(40)},
	}
	for _, testCase := range cases {
		calls := make([]string, 0, 768)
		for index := range cap(calls) {
			calls = append(calls, strings.Clone(testCase.identifiers[(index*7)%len(testCase.identifiers)]))
		}
		b.Run(testCase.name+"/StringTable", func(b *testing.B) {
			var table StringTable
			b.ReportAllocs()
			for b.Loop() {
				for _, text := range calls {
					table.Intern(text)
				}
				table.Reset()
			}
		})
		b.Run(testCase.name+"/GoMap", func(b *testing.B) {
			index := make(map[string]uint32, 64)
			b.ReportAllocs()
			for b.Loop() {
				for _, text := range calls {
					if _, found := index[text]; !found {
						index[text] = uint32(len(index) + 1)
					}
				}
				clear(index)
			}
		})
	}
}

func FuzzStringTableMatchesFirstSeenModel(f *testing.F) {
	f.Add([]byte{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 200, 18, 201, 202, 19})
	f.Add([]byte("abcdefghijklmnopqrstuvwxyz\xc8ABC\xc9\xcaabcdefghijklmnopqrstuvwxyz0123456789\xcb\xcc"))
	f.Add([]byte("abcdefghijklmnopqrstuvwxyz\xff\xc8\xe0\xffabc\xc8\xf0\xffxyz"))
	f.Add([]byte{255, 230, 1, 200, 220, 230, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 200})
	f.Fuzz(func(t *testing.T, operations []byte) {
		var table StringTable
		var model []string
		seen := map[string]uint32{}
		intern := func(text string, operation int) {
			identifier := table.Intern(text)
			want, ok := seen[text]
			if !ok {
				model = append(model, text)
				want = uint32(len(model))
				seen[text] = want
			}
			if identifier != want {
				require.Equal(t, want, identifier, "operation %d %q", operation, text)
			}
		}
		for position, operation := range operations {
			switch {
			case operation < 200:
				text := fmt.Sprintf("s%03d-%d", operation, int(operation)%7)
				if operation%5 == 0 {
					text = "p" + string(make([]byte, int(operation)/5+1))
				}
				intern(text, position)
			case operation < 220:
				requireStringTableMatchesModel(t, &table, model)
			case operation < 230:
				table.Reset()
				model = nil
				seen = map[string]uint32{}
			case operation < 240:
				table.ReleaseOversized()
			case operation < 250:
				table.ReleaseIndex()
			case operation < 255:
				for index := range 300 * (int(operation) - 249) {
					intern(fmt.Sprintf("bulk-%d-%d", index%(int(operation)*3), index), position)
				}
			default:
				for index := range maxRetainedStringTableEntries + 1 {
					intern("large-"+strconv.Itoa(index), position)
				}
			}
		}
		requireStringTableMatchesModel(t, &table, model)
		table.Reset()
		requireStringTableMatchesModel(t, &table, nil)
	})
}

func FuzzStringTableSlabPassesVerifyStringSlab(f *testing.F) {
	f.Add([]byte("a\x00b\x00\xc3\x00\xa9\x00abc"), false, true)
	f.Add([]byte("\xe2\x82\x00\xac\x00x"), true, false)
	f.Fuzz(func(t *testing.T, data []byte, replace, keys bool) {
		var table StringTable
		if replace {
			table.SetPolicy(UTF8Replace)
		}
		var texts []string
		var identifiers []uint32
		anyInvalid := false
		position := 0
		for part := range bytes.SplitSeq(data, []byte{0}) {
			text := string(part)
			var identifier uint32
			if keys && position%2 == 0 {
				identifier = table.InternKey(text)
			} else {
				identifier = table.Intern(text)
				if replace {
					text = strings.ToValidUTF8(text, string(utf8.RuneError))
				}
			}
			anyInvalid = anyInvalid || !utf8.ValidString(text)
			texts = append(texts, text)
			identifiers = append(identifiers, identifier)
			position++
		}
		table.Finalise()
		slab := make([]byte, table.SlabLength())
		err := table.WriteSlab(slab)
		if anyInvalid {
			require.ErrorIs(t, err, ErrInvalidUTF8)
			return
		}
		require.NoError(t, err)
		count := uint32(table.Len())
		flags := table.SlabFlags()
		require.NoError(t, VerifyStringSlab(slab, count, flags, nil))
		ranks := table.Ranks()
		for position, text := range texts {
			got, ok := StringBytesAtFlags(slab, count, ranks[identifiers[position]], flags)
			require.True(t, ok)
			require.Equal(t, text, string(got))
		}
	})
}

func requireStringTableMatchesModel(t *testing.T, table *StringTable, model []string) {
	t.Helper()
	table.Finalise()
	require.Equal(t, len(model), table.Len())
	slab := writeStringTable(t, table)
	sorted := slices.Clone(model)
	slices.Sort(sorted)
	count := uint32(len(sorted))
	flags := table.SlabFlags()
	inSlab := make([]string, len(sorted))
	for position := range sorted {
		got, ok := StringBytesAtFlags(slab, count, uint32(position+1), flags)
		require.True(t, ok)
		inSlab[position] = string(got)
	}
	if !slices.Equal(sorted, inSlab) {
		require.Equal(t, sorted, inSlab)
	}
	ranks := table.Ranks()
	ranked := make([]string, len(model))
	for raw := range model {
		ranked[raw] = sorted[ranks[raw+1]-1]
	}
	if !slices.Equal(model, ranked) {
		require.Equal(t, model, ranked)
	}
}

func BenchmarkStringTableWriteSlab(b *testing.B) {
	_, items := makeSortedStringSlab(256, false)
	var table StringTable
	slab := make([]byte, 0, 1<<16)
	b.ReportAllocs()
	for b.Loop() {
		table.Reset()
		for _, item := range items {
			table.Intern(item)
		}
		table.Finalise()
		benchmarkCondition = table.WriteSlab(slab[:table.SlabLength()]) == nil
	}
}

func TestStringTableReserve(t *testing.T) {
	t.Run("ignores small and negative hints", func(t *testing.T) {
		var table StringTable
		for _, hint := range []int{-100, -1, 0, 1, inlineStringCapacity} {
			table.Reserve(hint)
			require.Nil(t, table.list)
			require.Nil(t, table.index)
			require.False(t, table.spilled)
		}
	})

	t.Run("preserves inline fast path until spill", func(t *testing.T) {
		var table StringTable
		table.Reserve(512)
		require.False(t, table.spilled)
		require.Equal(t, maxCombinedStringEntries, cap(table.list))
		require.Len(t, table.index, maxCombinedStringSlots)

		for index := range inlineStringCapacity {
			require.Equal(t, uint32(index+1), table.Intern(fmt.Sprintf("inline-%02d", index)))
		}
		require.False(t, table.spilled)
		require.Equal(t, inlineStringCapacity, table.Len())

		extra := make([]string, 512-inlineStringCapacity)
		for index := range extra {
			extra[index] = fmt.Sprintf("spilled-%04d", index)
		}
		allocs := testing.AllocsPerRun(1, func() {
			for _, value := range extra {
				table.Intern(value)
			}
		})
		require.Zero(t, allocs)
		require.True(t, table.spilled)
		require.Equal(t, 512, table.Len())
		require.Len(t, table.index, maxCombinedStringSlots)
	})

	t.Run("caps huge hints at retention limit", func(t *testing.T) {
		var table StringTable
		table.Reserve(maxRetainedStringTableEntries * 4)
		require.False(t, table.spilled)
		require.Equal(t, maxRetainedStringTableEntries, cap(table.list))
		require.Len(t, table.index, maxRetainedStringIndexSlots)
		require.False(t, table.ReleaseOversized())
	})

	t.Run("warm reuse does not allocate", func(t *testing.T) {
		values := make([]string, 512)
		for index := range values {
			values[index] = fmt.Sprintf("warm-%04d", (index*131)%len(values))
		}
		slab := make([]byte, 1<<16)
		var (
			table    StringTable
			writeErr error
		)
		run := func() {
			table.Reset()
			table.Reserve(len(values))
			for _, value := range values {
				table.Intern(value)
			}
			table.Finalise()
			writeErr = table.WriteSlab(slab[:table.SlabLength()])
		}
		run()
		require.NoError(t, writeErr)
		require.Zero(t, testing.AllocsPerRun(20, run))
		require.NoError(t, writeErr)
	})

	t.Run("parity with unreserved table", func(t *testing.T) {
		for _, count := range []int{0, 1, 16, 17, 64, 512, 1024} {
			values := make([]string, count)
			for index := range values {
				values[index] = fmt.Sprintf("parity-%04d-%d", count-index, index%13)
			}
			var reserved, plain StringTable
			reserved.Reserve(count)
			for _, value := range values {
				require.Equal(t, plain.Intern(value), reserved.Intern(value), "count=%d", count)
				require.Equal(t, plain.InternKey(value), reserved.InternKey(value), "count=%d", count)
			}
			require.Equal(t, plain.Len(), reserved.Len())
			require.Equal(t, plain.SlabFlags(), reserved.SlabFlags())
			require.Equal(t, plain.SlabLength(), reserved.SlabLength())
			plainSlab := writeStringTable(t, &plain)
			reservedSlab := writeStringTable(t, &reserved)
			require.Equal(t, plainSlab, reservedSlab, "count=%d", count)
			require.Equal(t, plain.Ranks()[:count+1], reserved.Ranks()[:count+1], "count=%d", count)
		}
	})

	t.Run("spilled and post-release behaviour", func(t *testing.T) {
		var table StringTable
		for index := range 20 {
			require.Equal(t, uint32(index+1), table.Intern(fmt.Sprintf("pre-%02d", index)))
		}
		require.True(t, table.spilled)
		table.Reserve(512)
		require.Equal(t, maxCombinedStringEntries, cap(table.list))
		require.Len(t, table.index, maxCombinedStringSlots)
		for index := range 20 {
			require.Equal(t, uint32(index+1), table.Intern(fmt.Sprintf("pre-%02d", index)))
		}
		table.Reserve(2000)
		require.GreaterOrEqual(t, cap(table.list), 2000)
		require.GreaterOrEqual(t, len(table.index), 4096)
		table.Finalise()
		ranksBefore := slices.Clone(table.Ranks())
		table.Reserve(4000)
		require.Equal(t, ranksBefore, table.Ranks())

		table.Reset()
		keys := table.hashKeys
		table.ReleaseIndex()
		require.Nil(t, table.index)
		listCap := cap(table.list)
		table.Reserve(100)
		require.Equal(t, listCap, cap(table.list))
		require.Len(t, table.index, mediumStringIndexSlots)
		require.NotEqual(t, keys, table.hashKeys)
	})
}

func TestStringTableReleaseOversizedSortKeys(t *testing.T) {
	t.Parallel()

	var table StringTable
	table.sortKeys = make([]stringSortKey, maxRetainedSortKeys)
	require.False(t, table.ReleaseOversized())
	require.NotNil(t, table.sortKeys)

	table.sortKeys = make([]stringSortKey, maxRetainedSortKeys+1)
	require.True(t, table.ReleaseOversized())
	require.Nil(t, table.sortKeys)
}

func TestStringTableSameStringBackingAndUntaggedFallback(t *testing.T) {
	t.Parallel()

	base := "shared-backing-string"
	cloned := strings.Clone(base)
	if !isSafeStringBuild() {
		require.True(t, sameStringBacking(base, base))
		require.False(t, sameStringBacking(base, cloned))
		require.False(t, sameStringBacking(base, base[:5]))
	} else {
		require.False(t, sameStringBacking(base, base))
	}

	var table StringTable
	for index := range 40 {
		text := fmt.Sprintf("item-%03d", index)
		ref := table.Intern(text)
		require.Equal(t, ref, table.Intern(text))
		require.Equal(t, ref, table.Intern(strings.Clone(text)))
	}

	table.stripIndexTags()
	require.True(t, table.untaggedIndex)
	for index := range 40 {
		require.Equal(t, uint32(index+1), table.Intern(fmt.Sprintf("item-%03d", index)))
	}
	require.Equal(t, uint32(41), table.Intern("item-040"))
	require.Equal(t, uint32(41), table.Intern(strings.Clone("item-040")))
	slab := writeStringTable(t, &table)
	require.NoError(t, VerifyStringSlab(slab, 41, table.SlabFlags(), nil))
	table.Reset()
	require.False(t, table.untaggedIndex)
}

func TestStringTableSetSpillHint(t *testing.T) {
	t.Run("zero allocations when staying inline", func(t *testing.T) {
		var table StringTable
		var last uint32
		allocs := testing.AllocsPerRun(20, func() {
			table.Reset()
			table.SetSpillHint(512)
			for range 100 {
				last = table.Intern("repeated-value")
			}
			table.Finalise()
		})
		require.Zero(t, allocs)
		require.Equal(t, uint32(1), last)
		require.False(t, table.spilled)
		require.Nil(t, table.list)
		require.Nil(t, table.index)
	})

	t.Run("single allocation on spill up to 512 and growth at 513", func(t *testing.T) {
		values := make([]string, 513)
		for index := range values {
			values[index] = fmt.Sprintf("distinct-%04d", index)
		}
		var spilledTable StringTable
		allocs := testing.AllocsPerRun(1, func() {
			spilledTable = StringTable{}
			spilledTable.SetSpillHint(512)
			for index := range 512 {
				_ = spilledTable.Intern(values[index])
			}
		})
		require.Equal(t, float64(1), allocs)
		require.True(t, spilledTable.spilled)
		require.Equal(t, 512, spilledTable.Len())
		require.Equal(t, maxCombinedStringEntries, cap(spilledTable.list))
		require.Len(t, spilledTable.index, maxCombinedStringSlots)

		var table StringTable
		table.SetSpillHint(512)
		for index := range 512 {
			require.Equal(t, uint32(index+1), table.Intern(values[index]))
		}
		require.Equal(t, maxCombinedStringEntries, cap(table.list))
		require.Len(t, table.index, maxCombinedStringSlots)
		require.Equal(t, uint32(513), table.Intern(values[512]))
		require.Greater(t, cap(table.list), maxCombinedStringEntries)
		require.Greater(t, len(table.index), maxCombinedStringSlots)

		table.Reset()
		require.Zero(t, table.spillHint)
		table.SetSpillHint(-1)
		require.Zero(t, table.spillHint)
		table.SetSpillHint(maxRetainedStringTableEntries * 4)
		require.Equal(t, uint32(maxRetainedStringTableEntries), table.spillHint)
	})
}

func TestStringTableRebuildsMissingIndex(t *testing.T) {
	t.Parallel()
	for _, untagged := range []bool{false, true} {
		var table StringTable
		var references []uint32
		for index := range 20 {
			references = append(references, table.Intern("s"+strconv.Itoa(index)))
		}
		table.index = nil
		if untagged {
			reference := table.internSpilledUntagged("s7", indexHash("s7", &table.hashKeys))
			require.Equal(t, references[7], reference, "a rebuilt index must find known strings")
		}
		require.Equal(t, uint32(21), table.Intern("fresh"), "untagged %t", untagged)
		for index, reference := range references {
			require.Equal(t, reference, table.Intern("s"+strconv.Itoa(index)), "a rebuilt index changed a reference")
		}
	}
}
