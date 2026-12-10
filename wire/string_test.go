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
	"runtime/debug"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestCompareBytesString(t *testing.T) {
	t.Parallel()

	samples := []string{
		"",
		"a",
		"ab",
		"abc",
		"abd",
		"b",
		"alpha-entry-longer-than-thirty-two-bytes-to-exercise-simd-path",
		"alpha-entry-longer-than-thirty-two-bytes-to-exercise-simd-patz",
		"caf\xc3\xa9",
		"\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e",
		"\xff",
	}
	for _, left := range samples {
		leftBytes := []byte(left)
		for _, right := range samples {
			want := strings.Compare(left, right)
			got := CompareBytesString(leftBytes, right)
			assert.Equal(t, want, got, "CompareBytesString(%q, %q)", left, right)
		}
	}
	assert.Equal(t, 0, CompareBytesString(nil, ""))
	assert.Equal(t, -1, CompareBytesString(nil, "a"))
}

func TestStringHotPathsDoNotAllocate(t *testing.T) {
	longBytes := stringBytesUnchecked(buildHotPathStringSlab(), 3, 2)

	if !isSafeStringBuild() {
		var sinkString string
		assertZeroAllocations(t, "BytesToStringPinned", func() {
			sinkString = BytesToStringPinned(longBytes)
		})
		require.NotEmpty(t, sinkString)
	}

	target := "beta-entry-longer-than-thirty-two-bytes-to-force-escape-check"
	order := -1
	assertZeroAllocations(t, "CompareBytesString", func() {
		order = CompareBytesString(longBytes, target)
	})
	require.Zero(t, order)
}

func isSafeStringBuild() bool {
	info, ok := debug.ReadBuildInfo()
	if !ok {
		return false
	}
	for _, setting := range info.Settings {
		if setting.Key == "-tags" {
			for tag := range strings.SplitSeq(setting.Value, ",") {
				if strings.TrimSpace(tag) == "safe" {
					return true
				}
			}
		}
	}
	return false
}

func BenchmarkBytesToStringPinned(b *testing.B) {
	payload := []byte("pkg/module_0042/internal/symbol_name_01337")
	b.SetBytes(int64(len(payload)))
	b.ReportAllocs()
	for b.Loop() {
		benchmarkString = BytesToStringPinned(payload)
	}
}

func TestMapIdentityTellsLiveMapsApart(t *testing.T) {
	type named map[string]int
	first := map[string]int{"a": 1}
	second := map[string]int{"a": 1}
	copied := first
	assert.Equal(t, MapIdentity(first), MapIdentity(copied), "a copy refers to the same map")
	assert.NotEqual(t, MapIdentity(first), MapIdentity(second), "equal contents do not make two maps one")
	assert.Equal(t, MapIdentity(first), MapIdentity(named(first)), "a named map type keeps the identity")
	assert.Zero(t, MapIdentity(map[string]int(nil)))
	assert.NotZero(t, MapIdentity(map[string]int{}))
	assert.Zero(t, testing.AllocsPerRun(10, func() { _ = MapIdentity(first) }))
}
