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
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	"piko.sh/periwinkle/internal/schema"
)

const (
	mapValueViewSchema = `
package mapvalues_pwk

schema mapvalues

type Item record {
	Value uint32
}

@root
type Doc record {
	Lists    map[string][]uint32
	Optional map[string]?uint32
	Items    map[string]Item
}
`
)

func TestMapValueViewsAreExported(t *testing.T) {
	t.Parallel()
	files, err := generate(parseAndVetInline(t, mapValueViewSchema), Options{})
	require.NoError(t, err)
	source := string(files[0].Content)
	assert.Contains(t, source, "type DocListsValue struct {")
	assert.Contains(t, source, "func (v *DocView) ListsValueAt(index int) DocListsValue {")
	assert.Contains(t, source, "type DocOptionalValue struct {")
	assert.Contains(t, source, "func (v *DocView) FindOptional(key string) (DocOptionalValue, bool) {")
	assert.NotContains(t, source, "pwkMapValue_")
	assert.NotContains(t, source, "DocItemsValue", "a record value already has an exported view")
}

func TestMapValueViewNamesCannotCollideWithADeclaration(t *testing.T) {
	t.Parallel()
	definition := parseInline(t, mapValueViewSchema+`
type DocListsValue record {
	Count uint32
}
`)
	diagnostics := compatibility.Vet(definition)
	require.NotEmpty(t, diagnostics)
	found := false
	for _, diagnostic := range diagnostics {
		if diagnostic.Code == schema.CodeNameCollision {
			assert.Contains(t, diagnostic.Message, `"DocListsValue"`)
			found = true
		}
	}
	assert.True(t, found, "diagnostics %v", diagnostics)
}
