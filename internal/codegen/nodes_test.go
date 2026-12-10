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
	"go/token"
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
)

func TestIntegerSpellsDecimalLiterals(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name string
		want string
		got  string
	}{
		{name: "zero", want: "0", got: integer(0).Value},
		{name: "small unsigned", want: "48", got: integer(uint16(48)).Value},
		{name: "negative", want: "-7", got: integer(int8(-7)).Value},
		{name: "minimum int64", want: "-9223372036854775808", got: integer(int64(math.MinInt64)).Value},
		{name: "maximum uint64", want: "18446744073709551615", got: integer(uint64(math.MaxUint64)).Value},
		{name: "named type", want: "3", got: integer(token.Pos(3)).Value},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			assert.Equal(t, testCase.want, testCase.got)
		})
	}
	assert.Equal(t, token.INT, integer(1).Kind)
}

func TestIntegerDoesNotAllocateForSmallValues(t *testing.T) {
	allocations := testing.AllocsPerRun(10, func() {
		_ = integer(uint16(42)).Value
	})
	assert.LessOrEqual(t, allocations, 1.0)
}
