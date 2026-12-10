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
	"go/ast"
	"go/parser"
	"go/token"
	"path/filepath"
	"strconv"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestHeaderOffsetsMatchWire(t *testing.T) {
	t.Parallel()
	path := filepath.Join(repositoryRoot(t), "wire", "header.go")
	parsed, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.SkipObjectResolution)
	require.NoError(t, err)
	wireOffsets := make(map[string]int)
	for _, declaration := range parsed.Decls {
		general, ok := declaration.(*ast.GenDecl)
		if !ok || general.Tok != token.CONST {
			continue
		}
		for _, specification := range general.Specs {
			value, ok := specification.(*ast.ValueSpec)
			if !ok || len(value.Names) != 1 || len(value.Values) != 1 {
				continue
			}
			literal, ok := value.Values[0].(*ast.BasicLit)
			if !ok || literal.Kind != token.INT {
				continue
			}
			number, parseErr := strconv.ParseInt(literal.Value, 0, 64)
			require.NoError(t, parseErr)
			wireOffsets[value.Names[0].Name] = int(number)
		}
	}
	testCases := []struct {
		wireName      string
		codegenOffset int
	}{
		{"headerFlagsOffset", headerFlagsOffset},
		{"headerRootSectionOffset", headerRootOffset},
		{"headerChecksumOffset", headerChecksumOffset},
		{"headerReservedOffset", headerChecksumEnd},
	}
	for _, testCase := range testCases {
		t.Run(testCase.wireName, func(t *testing.T) {
			wireOffset, found := wireOffsets[testCase.wireName]
			require.True(t, found, "wire/header.go no longer declares %s as an integer literal", testCase.wireName)
			require.Equal(t, wireOffset, testCase.codegenOffset)
		})
	}
}
