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
	"testing"

	"github.com/stretchr/testify/require"
)

func TestDecodeArenaExactReusesAndClears(t *testing.T) {
	var arena DecodeArena[*int]
	require.Empty(t, arena.Exact(0))
	require.Empty(t, arena.Exact(-1))

	value := 7
	first := arena.Exact(4)
	require.Len(t, first, 4)
	for index := range first {
		require.Nil(t, first[index])
		first[index] = &value
	}

	shorter := arena.Exact(2)
	require.Len(t, shorter, 2)
	require.Same(t, &first[0], &shorter[0])
	require.Nil(t, shorter[0])
	require.Nil(t, shorter[1])
	require.Nil(t, first[3], "elements beyond the new length keep no stale values")

	longer := arena.Exact(3)
	require.Same(t, &first[0], &longer[0])
	for index := range longer {
		require.Nil(t, longer[index])
	}

	grown := arena.Exact(5)
	require.Len(t, grown, 5)
	require.NotSame(t, &first[0], &grown[0])

	require.Zero(t, testing.AllocsPerRun(10, func() { _ = arena.Exact(5) }), "warm Exact allocated")
	require.Zero(t, testing.AllocsPerRun(10, func() { _ = arena.Exact(0) }), "Exact(0) allocated")
}

func TestDecodeArenaOverwriteKeepsReturnedElementsAndClearsTail(t *testing.T) {
	var arena DecodeArena[*int]
	require.Empty(t, arena.Overwrite(0))
	require.Empty(t, arena.Overwrite(-1))

	value := 7
	first := arena.Overwrite(4)
	require.Len(t, first, 4)
	for index := range first {
		require.Nil(t, first[index], "a new backing array starts zeroed")
		first[index] = &value
	}

	shorter := arena.Overwrite(2)
	require.Len(t, shorter, 2)
	require.Same(t, &first[0], &shorter[0])
	require.Same(t, &value, shorter[0], "returned elements are left for the caller to overwrite")
	require.Nil(t, first[2], "elements beyond the new length keep no stale values")
	require.Nil(t, first[3], "elements beyond the new length keep no stale values")

	grown := arena.Overwrite(5)
	require.Len(t, grown, 5)
	require.NotSame(t, &first[0], &grown[0])
	require.Nil(t, first[0], "a replaced backing array keeps no stale values")

	require.Zero(t, testing.AllocsPerRun(10, func() { _ = arena.Overwrite(5) }), "warm Overwrite allocated")
	require.Empty(t, arena.Overwrite(0))
	require.Nil(t, grown[0], "Overwrite(0) clears every element")
}

func TestDecodeArenaCopy(t *testing.T) {
	var arena DecodeArena[*int]
	one, two, three := 1, 2, 3
	source := []*int{&one, &two, &three}
	first := arena.Copy(source)
	require.Equal(t, source, first)
	require.NotSame(t, &source[0], &first[0])
	require.GreaterOrEqual(t, cap(first), len(source))

	last := arena.Copy(first[1:])
	require.Same(t, &first[0], &last[0])
	require.Equal(t, source[1:], last)
	require.Nil(t, first[2])
	require.Zero(t, testing.AllocsPerRun(20, func() { arena.Copy(source) }))

	nextInput := make([]*int, cap(first)+1)
	for index := range nextInput {
		nextInput[index] = source[index%len(source)]
	}
	larger := arena.Copy(nextInput)
	require.Equal(t, nextInput, larger)
	require.Equal(t, []*int{nil, nil, nil}, first)
	require.Empty(t, arena.Copy(nil))
	require.Equal(t, make([]*int, len(nextInput)), larger)
}

func TestDecodeArenaCopyGrowth(t *testing.T) {
	const size = 64 << 10
	source := make([]byte, size+64)
	for i := range source {
		source[i] = byte(i%251 + 1)
	}

	var arena DecodeArena[byte]
	first := arena.Copy(source[:size])
	require.Equal(t, size, cap(arena.items))
	grown := arena.Copy(source[:size+1])
	require.Equal(t, source[:size+1], grown)
	require.Zero(t, first[0])
	require.Zero(t, first[size-1])
	for n := size + 2; n <= len(source); n++ {
		arena.Copy(source[:n])
	}
	require.Same(t, &grown[0], &arena.items[0])
	require.Equal(t, source, arena.items)
	arena.Reset()
	require.Nil(t, arena.items)
	require.Zero(t, grown[0])
}

func TestDecodeArenaCopyNearLimit(t *testing.T) {
	var arena DecodeArena[byte]
	source := make([]byte, maxRetainedDecodeArenaElements)
	source[0] = 1
	arena.Copy(source[:16000])
	grown := arena.Copy(source[:16016])
	arena.Reset()
	require.Zero(t, grown[0])
	require.LessOrEqual(t, cap(arena.items), maxRetainedDecodeArenaElements)
	require.Same(t, &grown[0], &arena.Copy(source)[0])
	require.Equal(t, source, arena.items)
}

func TestDecodeArenaResetRetainsBoundedCapacity(t *testing.T) {
	t.Parallel()

	var small DecodeArena[uint64]
	items := small.Exact(maxRetainedDecodeArenaElements)
	items[len(items)-1] = 1
	small.Reset()
	require.Empty(t, small.items)
	require.Zero(t, items[len(items)-1])
	require.Same(t, &items[0], &small.Exact(1)[0])

	var large DecodeArena[uint64]
	oversized := large.Exact(maxRetainedDecodeArenaElements + 1)
	oversized[0] = 1
	large.Reset()
	require.Nil(t, large.items)
	require.Zero(t, oversized[0])
}

func TestStringModeValues(t *testing.T) {
	t.Parallel()

	var zero StringMode
	require.Equal(t, CopyStrings, zero)
	require.NotEqual(t, CopyStrings, PinStrings)
}
