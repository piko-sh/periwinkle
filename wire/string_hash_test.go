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
	"fmt"
	"hash/maphash"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestNewStringHashKeysAreOddAndFresh(t *testing.T) {
	t.Parallel()

	first := newStringHashKeys()
	second := newStringHashKeys()
	for index := range first {
		require.Equal(t, uint64(1), first[index]&1)
	}
	require.NotEqual(t, first, second)
}

func TestHashStringCoversEveryLengthAndByte(t *testing.T) {
	t.Parallel()

	keys := newStringHashKeys()
	require.Equal(t, keys[0], hashString("", &keys))
	text := strings.Repeat("0123456789abcdef", 8)
	seen := make(map[uint64]int)
	for length := range len(text) + 1 {
		prefix := text[:length]
		hash := hashString(prefix, &keys)
		require.Equal(t, hash, hashString(strings.Clone(prefix), &keys), "length %d", length)
		previous, exists := seen[hash]
		require.False(t, exists, "lengths %d and %d collide", previous, length)
		seen[hash] = length
		for position := range length {
			changed := []byte(prefix)
			changed[position] ^= 0x01
			require.NotEqual(t, hash, hashString(string(changed), &keys), "length %d byte %d", length, position)
		}
	}
}

func TestHashStringDependsOnKeys(t *testing.T) {
	t.Parallel()

	first := stringHashKeys{1, 3, 5, 7}
	second := stringHashKeys{1, 3, 5, 9}
	for _, length := range []int{17, 24, 32, 33, 36, 48, 64, 65, 200} {
		text := strings.Repeat("x", length)
		require.Equal(t, hashString(text, &first), hashString(text, &first))
		require.NotEqual(t, hashString(text, &first), hashString(text, &second), "length %d", length)
		for index := range first {
			changed := first
			changed[index] += 2
			require.NotEqual(t, hashString(text, &first), hashString(text, &changed), "length %d key %d", length, index)
		}
	}
}

func TestHashStringMidLengthStringsSpreadAcrossSlots(t *testing.T) {
	t.Parallel()

	keys := newStringHashKeys()
	const slots = 64
	counts := make([]int, slots)
	total := 0
	for width := 13; width <= 60; width++ {
		for index := range 2 * slots {
			text := fmt.Sprintf("run_%0*d", width, index)
			require.GreaterOrEqual(t, len(text), 17)
			require.LessOrEqual(t, len(text), 64)
			counts[hashString(text, &keys)%slots]++
			total++
		}
	}
	require.Equal(t, 96*slots, total)
	for slot, count := range counts {
		require.Less(t, count, 96*4, "slot %d holds %d strings", slot, count)
	}
}

func TestNewStringHashKeysDoesNotAllocate(t *testing.T) {
	if raceEnabled {
		t.Skip("the race detector allocates inside crypto/rand")
	}
	var keys stringHashKeys
	require.Zero(t, testing.AllocsPerRun(20, func() {
		keys = newStringHashKeys()
	}))
	require.NotZero(t, keys[0])
}

func TestHashStringDoesNotAllocate(t *testing.T) {
	keys := newStringHashKeys()
	texts := []string{"a", "abcde", "abcdefghijkl", strings.Repeat("z", 30), strings.Repeat("y", 300)}
	var sink uint64
	require.Zero(t, testing.AllocsPerRun(20, func() {
		for _, text := range texts {
			sink ^= hashString(text, &keys)
		}
	}))
	require.NotZero(t, sink|1)
}

func BenchmarkStringHash(b *testing.B) {
	keys := newStringHashKeys()
	seed := maphash.MakeSeed()
	var sink uint64
	for _, length := range []int{4, 8, 17, 24, 26, 36, 40, 128} {
		text := strings.Repeat("a", length)
		b.Run(fmt.Sprintf("len=%d/hashString", length), func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				sink ^= hashString(text, &keys)
			}
		})
		b.Run(fmt.Sprintf("len=%d/maphash", length), func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				sink ^= maphash.String(seed, text)
			}
		})
	}
	if sink == 1 {
		b.Log(sink)
	}
}
