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

const (
	// minimumBuildArenaChunk sets the minimum capacity of the first chunk.
	minimumBuildArenaChunk = 16

	// maxRetainedBuildArenaElements caps both the capacity retained across chunks on Reset
	// and the size reached by doubling a chunk.
	maxRetainedBuildArenaElements = 1 << 16
)

// BuildArena stores values and slices of T in reusable chunks.
//
// The zero value is ready to use. Pointers and slices remain valid until Reset. Use a
// separate arena for each concurrent builder.
//
//rocq:invariant self.current >= 0 claim=P-PERF-ARENA
type BuildArena[T any] struct {
	// chunks holds the backing arrays sliced to their used lengths.
	chunks [][]T

	// current indexes the chunk that serves the next request.
	current int
}

// New reserves one zero value of T until Reset.
//
// Returns *T which points to the zeroed element.
//
//rocq:requires self != nil claim=P-PERF-ARENA
//rocq:ensures result != nil claim=P-PERF-ARENA
func (a *BuildArena[T]) New() *T {
	return &a.Make(1)[0]
}

// Make reserves zeroed elements of T until Reset.
//
// The result has length and capacity count for a positive count, so appending cannot
// overwrite neighbouring elements.
//
// Takes count (int) which gives the number of elements required.
//
// Returns []T which holds count zero values or is non-nil and empty when count is zero or
// negative.
//
//rocq:requires self != nil claim=P-PERF-ARENA
//rocq:ensures count <= 0 ==> len(result) == 0 claim=P-PERF-ARENA
//rocq:ensures count > 0 ==> len(result) == count && cap(result) == count claim=P-PERF-ARENA
func (a *BuildArena[T]) Make(count int) []T {
	if count <= 0 {
		return make([]T, 0)
	}
	for a.current < len(a.chunks) {
		chunk := a.chunks[a.current]
		used := len(chunk)
		if cap(chunk)-used >= count {
			a.chunks[a.current] = chunk[:used+count]
			return chunk[used : used+count : used+count]
		}
		a.current++
	}
	return a.grow(count)
}

// Reset clears all handed-out elements and retains at most 65,536 elements of capacity.
//
// Reset releases references held by the elements and invalidates all earlier New and Make
// results.
//
//rocq:allocates 0 claim=P-PERF-ARENA
//rocq:requires self != nil claim=P-PERF-ARENA
//rocq:ensures self.current == 0 claim=P-PERF-ARENA
func (a *BuildArena[T]) Reset() {
	retained := 0
	kept := 0
	for index, chunk := range a.chunks {
		clear(chunk)
		if kept == index && retained+cap(chunk) <= maxRetainedBuildArenaElements {
			retained += cap(chunk)
			a.chunks[index] = chunk[:0]
			kept++
			continue
		}
		a.chunks[index] = nil
	}
	a.chunks = a.chunks[:kept]
	a.current = 0
}

// grow allocates a new arena chunk to satisfy a request.
//
// Takes count (int) which gives the positive number of elements required.
//
// Returns []T which holds count zero values from the new chunk.
func (a *BuildArena[T]) grow(count int) []T {
	size := minimumBuildArenaChunk
	if last := len(a.chunks); last > 0 {
		size = min(2*cap(a.chunks[last-1]), maxRetainedBuildArenaElements)
	}
	chunk := make([]T, count, max(size, count))
	a.chunks = append(a.chunks, chunk)
	a.current = len(a.chunks) - 1
	return chunk[:count:count]
}
