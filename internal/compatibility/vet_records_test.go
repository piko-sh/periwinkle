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

package compatibility_test

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	"piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

func TestVetRejectsFloatStructSortedByKey(t *testing.T) {
	t.Parallel()
	definition, err := parser.Parse("bad.pwk", []byte(`package bad_posting_pwk

schema bad_posting

@sorted_by(Score)
type FloatKey struct {
	Score float32
}

@root
type Root record {
	Float []FloatKey
}
`))
	require.NoError(t, err)
	diagnostics := compatibility.Vet(definition)
	require.Len(t, diagnostics, 1)
	assert.Equal(t, schema.CodeInvalidSortedBy, diagnostics[0].Code)
}

func TestVetRejectsValueInStruct(t *testing.T) {
	t.Parallel()
	definition, err := parser.Parse("bad.pwk", []byte(`package bad_value_pwk

schema bad_value

type Holder struct {
	Data value
}

@root
type Root record {
	Held Holder
}
`))
	require.NoError(t, err)
	diagnostics := compatibility.Vet(definition)
	require.NotEmpty(t, diagnostics)
	assert.Equal(t, schema.CodeInvalidStructField, diagnostics[0].Code)
}
