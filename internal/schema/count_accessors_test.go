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

	"piko.sh/periwinkle/internal/schema"
)

func TestElementCountName(t *testing.T) {
	t.Parallel()

	definition := &schema.Schema{
		Records: []schema.RecordDeclaration{
			{Name: "item_entry"},
			{Name: "_Map_Root_Lookup", Synthetic: true},
		},
	}
	vector := func(owner, field string) *schema.ResolvedSection {
		return &schema.ResolvedSection{Kind: schema.SectionKindFixedVector, OwnerRecord: owner, OwnerField: field}
	}

	name, ok := definition.ElementCountName(vector("item_entry", "tag_list"))
	assert.True(t, ok)
	assert.Equal(t, "ItemEntryTagListElementCount", name)

	for label, section := range map[string]*schema.ResolvedSection{
		"nil section":      nil,
		"record table":     {Kind: schema.SectionKindRecordTable, OwnerRecord: "item_entry", OwnerField: "tag_list"},
		"no owner record":  vector("", "tag_list"),
		"no owner field":   vector("item_entry", ""),
		"unknown owner":    vector("Missing", "tag_list"),
		"map entry record": vector("_Map_Root_Lookup", "value"),
		"string slab":      {Kind: schema.SectionKindStringSlab},
		"blob slab":        {Kind: schema.SectionKindBlobSlab},
	} {
		_, ok := definition.ElementCountName(section)
		assert.False(t, ok, label)
	}
}

func TestRecordCountNameAndHasRecordCount(t *testing.T) {
	t.Parallel()

	assert.Equal(t, "ItemEntryCount", schema.RecordCountName("item_entry"))
	assert.Equal(t, "ItemCount", schema.RecordCountName("Item"))

	assert.True(t, schema.HasRecordCount(&schema.RecordDeclaration{Name: "Item"}))
	assert.True(t, schema.HasRecordCount(&schema.RecordDeclaration{Name: "Node", IsRoot: true, InCyclicSCC: true}))
	assert.False(t, schema.HasRecordCount(&schema.RecordDeclaration{Name: "Root", IsRoot: true}))
	assert.False(t, schema.HasRecordCount(&schema.RecordDeclaration{Name: "_Map_Root_Lookup", Synthetic: true}))
}
