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
	// maxRetainedDecodeArenaElements caps the capacity retained by Reset.
	maxRetainedDecodeArenaElements = 1 << 14
)

// StringMode selects whether a generated decoder copies or borrows strings and blobs.
type StringMode uint8

const (
	// CopyStrings copies strings and blobs so they can outlive the frame.
	//
	// The decoder can reuse an unchanged copy of the string data. Copied strings stay valid
	// after the next decode or reset, which can overwrite the blobs.
	CopyStrings StringMode = iota

	// PinStrings borrows strings and blobs from the frame.
	//
	// Keep the frame unchanged while using borrowed strings or blobs. Safe builds still copy
	// the string table.
	PinStrings
)

// DecodeArena reuses storage for the decoded elements of a section.
//
// The zero value is ready to use. Results expire on the next Exact, Overwrite, Copy or
// Reset call. Use a separate arena for each concurrent decoder.
//
//rocq:invariant cap(self.items) >= len(self.items) claim=P-PERF-ARENA
type DecodeArena[T any] struct {
	// items backs the elements of the most recent allocation request.
	items []T
}

// Exact returns zeroed elements backed by the arena.
//
// Exact reuses available capacity and clears references left by earlier calls.
//
// Takes count (int) which gives the number of elements required.
//
// Returns []T which holds count zero values or is empty when count is zero or negative.
//
//rocq:requires self != nil claim=P-PERF-ARENA
//rocq:ensures count <= 0 ==> len(result) == 0 claim=P-PERF-ARENA
//rocq:ensures count > 0 ==> len(result) == count claim=P-PERF-ARENA
func (a *DecodeArena[T]) Exact(count int) []T {
	if count <= 0 {
		clear(a.items)
		a.items = a.items[:0]
		return a.items
	}
	if cap(a.items) < count {
		clear(a.items)
		a.items = make([]T, count)
		return a.items
	}
	previous := len(a.items)
	a.items = a.items[:count]
	clear(a.items[:max(previous, count)])
	return a.items
}

// Overwrite returns arena elements for a caller that will replace every element.
//
// Assign every returned element before reading it. Overwrite clears references beyond the
// requested length.
//
// Takes count (int) which gives the number of elements required.
//
// Returns []T which holds count elements or is empty when count is zero or negative.
//
//rocq:requires self != nil claim=P-PERF-ARENA
//rocq:ensures count <= 0 ==> len(result) == 0 claim=P-PERF-ARENA
//rocq:ensures count > 0 ==> len(result) == count claim=P-PERF-ARENA
func (a *DecodeArena[T]) Overwrite(count int) []T {
	if count <= 0 {
		clear(a.items)
		a.items = a.items[:0]
		return a.items
	}
	if cap(a.items) < count {
		clear(a.items)
		a.items = make([]T, count)
		return a.items
	}
	previous := len(a.items)
	a.items = a.items[:count]
	if previous > count {
		clear(a.items[count:previous])
	}
	return a.items
}

// Copy stores a shallow copy of source in the arena.
//
// Copy reuses available capacity and clears references beyond the copied elements. The
// source may overlap the arena. When source outgrows an existing buffer, Copy can reserve
// extra space for later calls.
//
// Takes source ([]T) which supplies the elements to copy.
//
// Returns []T which borrows the copied elements until the next arena operation.
//
//rocq:allocates 0 except=growth claim=P-PERF-ARENA
//rocq:requires self != nil claim=P-PERF-ARENA
//rocq:ensures len(result) == len(source) claim=P-PERF-ARENA
func (a *DecodeArena[T]) Copy(source []T) []T {
	previous := a.items
	if len(source) > cap(previous) {
		a.items = growCopy(previous, source)
		clear(previous)
	} else {
		a.items = append(a.items[:0], source...)
		clear(previous[min(len(source), len(previous)):])
	}
	return a.items
}

// Reset clears the arena and drops backing arrays with capacity above 16,384 elements.
//
//rocq:allocates 0 claim=P-PERF-ARENA
//rocq:requires self != nil claim=P-PERF-ARENA
//rocq:ensures len(self.items) == 0 claim=P-PERF-ARENA
//rocq:ensures cap(self.items) <= maxRetainedDecodeArenaElements claim=P-PERF-ARENA
func (a *DecodeArena[T]) Reset() {
	clear(a.items)
	if cap(a.items) > maxRetainedDecodeArenaElements {
		a.items = nil
		return
	}
	a.items = a.items[:0]
}

// growCopy copies source into a larger buffer.
//
// The first allocation copies source without pre-zeroing. Later copies can reserve space
// without crossing the capacity limit for Reset until the source itself exceeds it.
//
// Takes previous ([]T) which supplies the current buffer.
// Takes source ([]T) which supplies more elements than the arena can hold.
//
// Returns []T which holds a shallow copy of source.
//
//rocq:grows
func growCopy[T any](previous, source []T) []T {
	capacity := cap(previous)
	if capacity == 0 || capacity >= maxRetainedDecodeArenaElements {
		return append(previous[:0], source...)
	}
	return append(make([]T, 0, max(len(source), min(2*capacity, maxRetainedDecodeArenaElements))), source...)
}
