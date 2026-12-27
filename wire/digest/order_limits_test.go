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

package digest

import (
	"errors"
	"math"
	"strconv"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/wire"
)

func generateOwnedWriter(shape, node uint8) (*Digester, wire.Value) {
	return generateNodeWriter(shape), generateWriterValue(node)
}

func generateOwnedNodeWriter(shape, node uint8) (*Digester, *wire.Value) {
	return generateNodeWriter(shape), new(generateWriterValue(node))
}

func generateViewWriter(shape, node uint8) (*Digester, wire.ValueView) {
	return generateNodeWriter(shape), generateWriterView(node)
}

func generateNodeWriter(shape uint8) *Digester {
	d := generateWriter(shape)
	if shape == math.MaxUint8 {
		d.Begin(nil)
		d.length = ^uint(0)
	}
	return d
}

func generateReservation(shape uint8, size int16, mode uint8) (*Digester, int) {
	d := generateWriter(shape)
	switch mode % 8 {
	case 0:
		return d, math.MaxInt
	case 1:
		return d, maxOrderWindow + 1
	default:
		return d, generateOrderReservation(size)
	}
}

func TestDigesterOrderRange(t *testing.T) {
	t.Parallel()
	limit := math.MaxInt / (strconv.IntSize / 8)
	for _, start := range []int{math.MinInt, -1, 0, 1, limit - 1, limit, limit + 1, math.MaxInt} {
		for _, count := range []int{math.MinInt, -1, 0, 1, 2, maxOrderWindow - 1, maxOrderWindow, maxOrderWindow + 1, math.MaxInt} {
			fits := start >= 0 && count > 0 && uint64(count) <= math.MaxUint32 && uint64(start)+uint64(count) <= uint64(limit)
			assert.Equal(t, fits, orderFits(start, count), "start %d count %d", start, count)
		}
	}
}

func TestDigesterRejectedOrder(t *testing.T) {
	t.Parallel()
	for _, prior := range []bool{false, true} {
		d := NewDigester()
		d.Begin(nil)
		first := d.ReserveOrder(3)
		first[0] = 42
		want := wire.ErrLimitExceeded
		if prior {
			want = ErrDepth
			d.Fail(want)
		}
		for _, count := range []int{math.MaxInt, maxOrderWindow + 1} {
			require.Nil(t, d.ReserveOrder(count), "count %d must be rejected, prior error %t", count, prior)
			require.Equal(t, []int{42, 1, 2}, d.order, "rejected count %d with prior error %t changed earlier reservation", count, prior)
			require.Same(t, want, d.Err())
		}
		next := d.ReserveOrder(2)
		require.Equal(t, []int{0, 1}, next, "a valid reservation must still work after a rejection")
		require.Equal(t, 42, first[0], "a nested reservation changed an earlier one")
		require.Same(t, want, d.Err())
		sum, err := d.Sum()
		require.Same(t, want, err)
		require.Zero(t, sum)
		d.Begin(nil)
		require.NoError(t, d.Err(), "new digest retained rejection")
		require.Empty(t, d.order, "new digest retained reservations")
		require.Equal(t, []int{0}, d.ReserveOrder(1))
		ReleaseDigester(d)
	}
}

func TestDigesterOrderLimitAllocations(t *testing.T) {
	d := NewDigester()
	defer ReleaseDigester(d)
	got := testing.AllocsPerRun(256, func() {
		d.Begin(nil)
		window := d.ReserveOrder(3)
		if d.ReserveOrder(math.MaxInt) != nil || window[2] != 2 || !errors.Is(d.Err(), wire.ErrLimitExceeded) {
			require.Fail(t, "the index count limit was not applied")
		}
	})
	assert.Zero(t, got, "rejection allocated")
}

func TestDigesterNodeWriterPositions(t *testing.T) {
	t.Parallel()
	for op := range 4 {
		d := generateNodeWriter(math.MaxUint8)
		switch op {
		case 0:
			WriteValue(d, wire.NullValue(), 0)
		case 1:
			WriteValueView(d, generateWriterView(3), 0)
		case 2:
			writeValueNode(d, new(wire.NullValue()), 0)
		case 3:
			writeValueViewNode(d, generateWriterView(3), 0)
		}
		require.ErrorIs(t, d.Err(), errBufferState, "writer %d hid an invalid position", op)
		require.LessOrEqual(t, d.length, uint(bufferSize), "writer %d retained an invalid position", op)
		ReleaseDigester(d)
	}
}
