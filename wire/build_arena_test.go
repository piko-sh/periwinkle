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

func buildArenaRetained[T any](arena *BuildArena[T]) int {
	total := 0
	for _, chunk := range arena.chunks {
		total += cap(chunk)
	}
	return total
}

func TestBuildArenaPointersStayValidAcrossGrowth(t *testing.T) {
	t.Parallel()

	var arena BuildArena[string]
	first := arena.New()
	*first = "first"
	values := arena.Make(3)
	require.Len(t, values, 3)
	require.Equal(t, 3, cap(values))
	values[0] = "a"
	large := arena.Make(1000)
	require.Len(t, large, 1000)
	require.Equal(t, 1000, cap(large))
	for range 100 {
		*arena.New() = "filler"
	}
	require.Equal(t, "first", *first)
	require.Equal(t, "a", values[0])

	empty := arena.Make(0)
	require.NotNil(t, empty)
	require.Empty(t, empty)
	require.NotNil(t, arena.Make(-1))

	grown := append(values, "d")
	grown[0] = "changed"
	require.Equal(t, "a", values[0], "appending to a result never writes into the arena")
}

func TestBuildArenaResetClearsAndReuses(t *testing.T) {
	var arena BuildArena[*int]
	value := 7
	build := func() []*int {
		pointers := arena.Make(5)
		for index := range pointers {
			pointers[index] = &value
		}
		more := arena.Make(40)
		more[39] = &value
		*arena.New() = &value
		return pointers
	}
	firstRound := build()
	arena.Reset()
	require.Nil(t, firstRound[0], "Reset clears the elements it handed out")
	require.Zero(t, arena.current)
	secondRound := build()
	require.Same(t, &firstRound[0], &secondRound[0], "the same requests reuse the same chunks")
	arena.Reset()

	require.Zero(t, testing.AllocsPerRun(10, func() {
		_ = build()
		arena.Reset()
	}), "warm BuildArena allocated")
	require.Zero(t, testing.AllocsPerRun(10, func() { _ = arena.Make(0) }), "Make(0) allocated")
}

func TestBuildArenaResetRetainsBoundedCapacity(t *testing.T) {
	t.Parallel()

	var arena BuildArena[uint64]
	for range 20 {
		arena.Make(maxRetainedBuildArenaElements / 8)[0] = 1
	}
	require.Greater(t, buildArenaRetained(&arena), maxRetainedBuildArenaElements)
	kept := arena.chunks[0]
	arena.Reset()
	require.LessOrEqual(t, buildArenaRetained(&arena), maxRetainedBuildArenaElements)
	require.NotEmpty(t, arena.chunks)
	require.Zero(t, kept[:1][0])

	var huge BuildArena[byte]
	oversized := huge.Make(maxRetainedBuildArenaElements + 1)
	oversized[0] = 1
	huge.Reset()
	require.Empty(t, huge.chunks)
	require.Zero(t, oversized[0])
}

func TestBuildArenaZeroSizeElements(t *testing.T) {
	t.Parallel()

	var arena BuildArena[struct{}]
	require.NotNil(t, arena.New())
	require.Len(t, arena.Make(1<<20), 1<<20)
	arena.Reset()
	require.LessOrEqual(t, buildArenaRetained(&arena), maxRetainedBuildArenaElements)
}
