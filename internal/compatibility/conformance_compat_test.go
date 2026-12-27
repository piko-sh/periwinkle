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
	"context"

	"piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

func parseConformSchema(src string) *schema.Schema {
	parsed, err := parser.Parse("conform.pwk", []byte(src))
	if err != nil {
		return nil
	}
	diagnostics, err := schema.ResolveContext(context.Background(), parsed)
	if err != nil || len(diagnostics) > 0 {
		return nil
	}
	return parsed
}

func collectCompatCodes(errs []CompatibilityError) (bool, []string) {
	if len(errs) == 0 {
		return true, nil
	}
	codes := make([]string, len(errs))
	for i := range errs {
		codes[i] = errs[i].Code
	}
	return false, codes
}

//rocq:conforms COMPAT flow=evolve draws=0
func conformCompatEvolve(scenario string) (compatible bool, codes []string) {
	switch scenario {
	case "add-since-field":
		oldS := parseConformSchema("package p\nschema s\n@root\ntype R record {\n  ID uint32\n}\n")
		newS := parseConformSchema("package p\nschema s\n@root\ntype R record {\n  ID uint32\n  Note string @since(1)\n}\n")
		return collectCompatCodes(Check(oldS, newS))

	case "deprecate-scalar":
		oldS := parseConformSchema("package p\nschema s\n@root\ntype R record {\n  ID uint32\n  Note string\n}\n")
		newS := parseConformSchema("package p\nschema s\n@root\ntype R record {\n  ID uint32\n  Note string @deprecated\n}\n")
		return collectCompatCodes(Check(oldS, newS))

	case "undeprecate-scalar":
		oldS := parseConformSchema("package p\nschema s\n@root\ntype R record {\n  ID uint32\n  Note string @deprecated\n}\n")
		newS := parseConformSchema("package p\nschema s\n@root\ntype R record {\n  ID uint32\n  Note string\n}\n")
		return collectCompatCodes(Check(oldS, newS))

	case "change-record-sort":
		oldS := parseConformSchema("package p\nschema s\n@root\ntype R record {\n  Items []Item\n}\n@sorted_by(K)\ntype Item record {\n  K string\n  V uint32\n}\n")
		newS := parseConformSchema("package p\nschema s\n@root\ntype R record {\n  Items []Item\n}\n@sorted_by(V)\ntype Item record {\n  K string\n  V uint32\n}\n")
		return collectCompatCodes(Check(oldS, newS))

	case "change-struct-sort":
		oldS := parseConformSchema("package p\nschema s\n@sorted_by(K)\ntype Entry struct {\n  K uint32\n  V uint32\n}\n@root\ntype R record {\n  Items []Entry\n}\n")
		newS := parseConformSchema("package p\nschema s\n@sorted_by(V)\ntype Entry struct {\n  K uint32\n  V uint32\n}\n@root\ntype R record {\n  Items []Entry\n}\n")
		return collectCompatCodes(Check(oldS, newS))

	case "shift-value-sections":
		oldS := parseConformSchema("package p\nschema s\n@root\ntype R record {\n  V value\n}\n")
		newS := parseConformSchema("package p\nschema s\n@root\ntype R record {\n  V value\n  Extra ?Extra @since(1)\n}\n@id(3)\n@since(1)\ntype Extra record {\n  X uint32\n}\n")
		return collectCompatCodes(Check(oldS, newS))

	case "drop-lineage-root":
		v1 := parseConformSchema("package p\nschema s\n@root\ntype A record {\n  ID uint32\n}\n@root\ntype B record {\n  ID uint32\n}\n")
		v2 := parseConformSchema("package p\nschema s\n@root\ntype A record {\n  ID uint32\n}\n")
		diags := VetLineage([]schema.LineageRevision{
			{Version: 1, Schema: v1},
			{Version: 2, Schema: v2},
		})
		var found []string
		for _, d := range diags {
			if d.Severity == schema.SeverityError {
				found = append(found, d.Code)
			}
		}
		if len(found) == 0 {
			return true, nil
		}
		return false, found

	default:
		return false, []string{"UNKNOWN"}
	}
}
