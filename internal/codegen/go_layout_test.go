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

package codegen

import (
	"reflect"
	"strconv"
	"testing"

	"github.com/stretchr/testify/assert"

	"piko.sh/periwinkle/wire"
)

type layoutProbeArray struct {
	items [3]string
	tail  uint8
}

type layoutProbeMixed struct {
	flag   bool
	values []int64
	count  uint32
	name   string
	tail   uint16
}

func TestLayoutOf64MatchesHostOnSixtyFourBit(t *testing.T) {
	t.Parallel()
	if strconv.IntSize != 64 {
		t.Skip("host layout only matches the fixed 64-bit rules on 64-bit targets")
	}
	types := []reflect.Type{
		reflect.TypeFor[wire.Value](),
		reflect.TypeFor[layoutProbeArray](),
		reflect.TypeFor[layoutProbeMixed](),
		reflect.TypeFor[complex64](),
		reflect.TypeFor[any](),
	}
	for _, goType := range types {
		layout := layoutOf64(goType)
		assert.Equal(t, int(goType.Size()), layout.size, goType.String())
		assert.Equal(t, goType.Align(), layout.alignment, goType.String())
	}
}

func TestLayoutOf64PointerPrefix(t *testing.T) {
	t.Parallel()
	assert.Equal(t, 40, layoutOf64(reflect.TypeFor[[3]string]()).pointerBytes)
	assert.Equal(t, 40, layoutOf64(reflect.TypeFor[layoutProbeArray]()).pointerBytes)
	assert.Equal(t, 48, layoutOf64(reflect.TypeFor[layoutProbeMixed]()).pointerBytes)
	assert.Zero(t, layoutOf64(reflect.TypeFor[[4]uint64]()).pointerBytes)
	assert.Equal(t, 16, layoutOf64(reflect.TypeFor[any]()).pointerBytes)
}

func TestValueDTOLayoutFollowsWireValue(t *testing.T) {
	t.Parallel()
	assert.Equal(t, layoutOf64(reflect.TypeFor[wire.Value]()), valueDTOLayout)
	assert.Positive(t, valueDTOLayout.pointerBytes)
	assert.LessOrEqual(t, valueDTOLayout.pointerBytes, valueDTOLayout.size)
}
