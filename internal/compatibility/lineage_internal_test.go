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

package compatibility

import (
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func TestLineageVersionsValid(t *testing.T) {
	t.Parallel()

	assert.False(t, lineageVersionsValid(nil))
	assert.False(t, lineageVersionsValid([]uint32{}))
	assert.False(t, lineageVersionsValid([]uint32{0}))
	assert.False(t, lineageVersionsValid([]uint32{0, 1}))
	assert.False(t, lineageVersionsValid([]uint32{1, 1}))
	assert.False(t, lineageVersionsValid([]uint32{2, 1}))
	assert.False(t, lineageVersionsValid([]uint32{1, 3}))
	assert.False(t, lineageVersionsValid([]uint32{math.MaxUint32, 0}))

	assert.True(t, lineageVersionsValid([]uint32{1}))
	assert.True(t, lineageVersionsValid([]uint32{1, 2, 3}))
	assert.True(t, lineageVersionsValid([]uint32{2, 3, 4}))
	assert.True(t, lineageVersionsValid([]uint32{math.MaxUint32 - 1, math.MaxUint32}))
}

func TestUnionVariantOrderIsAdditive(t *testing.T) {
	t.Parallel()
	previous := parseResolvedSchema(t, `package u

schema u

type U union {
	A uint32 = 1
	B int32  = 2
}

@root
type R record {
	X U
}
`)
	current := parseResolvedSchema(t, `package u

schema u

type U union {
	B int32  = 2
	A uint32 = 1
}

@root
type R record {
	X U
}
`)
	require.True(t, unionsAdditive(previous, current), "variants must match by name and not by position")
}

func TestStructSortKeyChangeIsNotAdditive(t *testing.T) {
	t.Parallel()
	previous := parseResolvedSchema(t, `package s

schema s

@sorted_by(A)
type S struct {
	A uint32
	B uint32
}

@root
type R record {
	Items []S
}
`)
	current := parseResolvedSchema(t, `package s

schema s

@sorted_by(B)
type S struct {
	A uint32
	B uint32
}

@root
type R record {
	Items []S
}
`)
	require.False(t, structsAdditive(previous, current), "a new sort key changes the order of existing rows")
}

func TestDemotedRootIsNotAdditive(t *testing.T) {
	t.Parallel()
	previous := parseResolvedSchema(t, `package r

schema r

@root
type A record {
	ID uint64
}

@root
type B record {
	ID uint64
}
`)
	current := parseResolvedSchema(t, `package r

schema r

@root
type A record {
	ID uint64
}

type B record {
	ID uint64
}
`)
	require.False(t, isEpoch0FlattenedAdditive(previous, current), "every published root must stay a root")
}

func TestLineageRefusesMovedValueSections(t *testing.T) {
	t.Parallel()
	first := parseResolvedSchema(t, `package vshift

schema vshift

@root
type Doc record {
	Meta value
}
`)
	second := parseResolvedSchema(t, `package vshift

schema vshift

@root
type Doc record {
	Meta  value
	Extra ?Extra @since(1)
}

@id(3)
type Extra record {
	ID uint64
}
`)
	require.NotEqual(t, first.ValueNodeSectionID, second.ValueNodeSectionID, "the explicit ID must move the value sections")
	var errorCodes []string
	for _, diagnostic := range VetLineage([]schema.LineageRevision{{Version: 1, Schema: first}, {Version: 2, Schema: second}}) {
		if diagnostic.Severity == schema.SeverityError {
			errorCodes = append(errorCodes, diagnostic.Code)
		}
	}
	require.Equal(t, []string{schema.CodeLineageCompatibilityIDCollision}, errorCodes, "the shared compatibility ID must refuse the revision")
}
