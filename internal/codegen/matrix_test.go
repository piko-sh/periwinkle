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
	"fmt"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func TestCombinatorialCodegenMatrix(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name      string
		source    string
		revisions []string
		options   Options
	}{
		{
			name: "multiroot_fixed_and_variable",
			source: `package multiroot_fixed_and_variable
schema mix

@root
type Fixed record {
	ID    uint64
	Count uint32
}

@root
type Dynamic record {
	Label string
	Tags  []string
}
`,
			options: Options{EmitTests: true, EmitDigest: true},
		},
		{
			name: "multiroot_value_and_nonvalue_fixed",
			source: `package multiroot_value_and_nonvalue_fixed
schema valmix

@root
type Plain record {
	ID uint64
}

@root
type WithVal record {
	Meta value
	Opt  ?value
}
`,
			options: Options{EmitTests: true, EmitDigest: true},
		},
		{
			name: "multiroot_fixed_lineage",
			revisions: []string{
				`package multiroot_fixed_lineage
schema fixlin

@root
type Alpha record {
	ID uint64
}

@root
type Beta record {
	Code uint32
}
`,
				`package multiroot_fixed_lineage
schema fixlin

@root
type Alpha record {
	ID    uint64
	Flags uint32
}

@root
type Beta record {
	Code  uint32
	Label string
}
`,
			},
			options: Options{EmitTests: true},
		},
		{
			name: "epochs_open_enum_digest",
			source: `package epochs_open_enum_digest
schema epopen

@open
type Status enum uint8 {
	Ok  = 0
	Err = 1
}

@root
type Row record {
	ID     uint64
	Status Status
	Note   ?string @since(1)
	Extra  ?value  @since(2)
}
`,
			options: Options{EmitTests: true, EmitDigest: true},
		},
		{
			name: "tree_and_dag_and_shared",
			source: `package tree_and_dag_and_shared
schema graphs

@shared
type SharedLeaf record {
	Key string
}

@tree
type TreeNode record {
	Name     string
	Children []TreeNode
	Leaf     ?SharedLeaf
}

@dag
type DagNode record {
	ID   uint32
	Next []DagNode
}

@root
type Bundle record {
	Tree ?TreeNode
	Dag  ?DagNode
}
`,
			options: Options{EmitTests: true, EmitDigest: true},
		},
		{
			name: "views_only_surface",
			source: `package views_only_surface
schema viewonly

@root
type Item record {
	ID   uint64
	Name string
	Meta ?value
}
`,
			options: Options{
				ExplicitSurface: SurfaceDecode,
				DecodeMode:      DecodeModeNone,
			},
		},
	}

	directory := createTempConsumerModule(t)
	for index, testCase := range cases {
		var files []GeneratedFile
		var err error
		if len(testCase.revisions) > 0 {
			revisions := make([]schema.LineageRevision, len(testCase.revisions))
			for revisionIndex, source := range testCase.revisions {
				revisions[revisionIndex] = schema.LineageRevision{Version: uint32(revisionIndex + 1), Schema: parseAndVetInline(t, source)}
			}
			files, err = generateLineage(revisions, testCase.options)
		} else {
			definition := parseAndVetInline(t, testCase.source)
			files, err = GenerateContext(t.Context(), definition, testCase.options)
		}
		require.NoError(t, err, "case %d (%s)", index, testCase.name)
		writeGeneratedPackage(t, directory, fmt.Sprintf("m%02d_%s", index, testCase.name), files)
	}
	runGoTest(t, directory, "./...")
}
