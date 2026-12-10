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

package schema_test

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

func TestEmitBlockDoesNotAffectCanonicalASTOrFingerprint(t *testing.T) {
	t.Parallel()

	body := `
type Colour enum uint8 {
	RED  = 0
	BLUE = 1
}

type Point struct {
	X uint32
	Y uint32
}

type Leaf record {
	Name   string
	Weight uint32
}

type Choice union {
	Leaf  Leaf   = 1
	Label string = 2
}

@root
type Doc record {
	Title   string
	Origin  Point
	Colour  Colour
	Leaves  []Leaf
	ByKey   map[string]Leaf
	Choice  ?Choice
	Extra   uint64 @since(1) = 42
}
`

	withoutEmit := "package inv_pwk\n\nschema inv\n" + body
	withEmitA := "package inv_pwk\n\nschema inv\n\nemit {\n\tencoder          true\n\tbuilder          false\n\tviews            true\n\tdecode           none\n\tpartial          false\n\ttrusted          false\n\taccessors        pinned, bytes\n\tidentity         false\n\tverify_on_encode false\n}\n" + body
	withEmitB := "package inv_pwk\n\nschema inv\n\nemit {\n\tencoder          false\n\tviews            true\n\tdecode           root\n\tpartial          true\n\ttrusted          true\n\taccessors        all\n\tidentity         true\n\tverify_on_encode true\n}\n" + body

	resolve := func(source string) *schema.Schema {
		t.Helper()
		parsed, err := parser.Parse("inv.pwk", []byte(source))
		require.NoError(t, err)
		diagnostics := resolveSchema(t, parsed)
		require.Empty(t, diagnostics)
		return parsed
	}

	baseline := resolve(withoutEmit)
	require.Nil(t, baseline.Emit)
	require.NotEmpty(t, baseline.CanonicalASTBytes)
	require.NotEmpty(t, baseline.LineageASTBytes)

	for _, candidate := range []*schema.Schema{resolve(withEmitA), resolve(withEmitB)} {
		require.NotNil(t, candidate.Emit)
		assert.Equal(t, baseline.CanonicalASTBytes, candidate.CanonicalASTBytes, "CanonicalASTBytes must be byte-identical")
		assert.Equal(t, baseline.LineageASTBytes, candidate.LineageASTBytes, "LineageASTBytes must be byte-identical")
		assert.Equal(t, baseline.CompatibilityID, candidate.CompatibilityID, "CompatibilityID must be identical")
		assert.Equal(t, baseline.Fingerprint, candidate.Fingerprint, "Fingerprint must be identical")
		assert.Equal(t, baseline.RootSectionID, candidate.RootSectionID, "RootSectionID must be identical")
		assert.Equal(t, baseline.Sections, candidate.Sections, "resolved sections must be identical")
	}
}

func TestEmitConfigStringFormatters(t *testing.T) {
	t.Parallel()

	assert.Equal(t, "", schema.EmitDecodeDefault.String())
	assert.Equal(t, "none", schema.EmitDecodeNone.String())
	assert.Equal(t, "root", schema.EmitDecodeRoot.String())
	assert.Equal(t, "full", schema.EmitDecodeFull.String())
	assert.Equal(t, "unknown", schema.EmitDecodeMode(99).String())

	assert.Equal(t, "none", schema.EmitAccessors(0).String())
	assert.Equal(t, "all", schema.EmitAccessorsAll.String())
	assert.Equal(t, "pinned, bytes", (schema.EmitAccessorBytes | schema.EmitAccessorPinned).String())
	assert.Equal(t, "reference, iter, counts", (schema.EmitAccessorCounts | schema.EmitAccessorIter | schema.EmitAccessorReference).String())
}
