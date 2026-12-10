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
	"bytes"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestPruneBlankAssignmentsKeepsOnlyNeededNames(t *testing.T) {
	t.Parallel()
	source := `package sample

func sample(unused, used int, values []int) int {
	_, _ = unused, used
	local := used + 1
	_ = local
	idle := 0
	_ = idle
	written := 0
	written = 2
	_ = written
	counted := 0
	counted++
	_ = counted
	shadow := 1
	if used > 0 {
		shadow := 2
		_ = shadow
	}
	_ = shadow
	for index, value := range values {
		_, _ = index, value
		used += value
	}
	_ = packageLevel
	point := struct{ member int }{member: 1}
	_ = point.member
	return local
}
`
	fileSet := token.NewFileSet()
	file, err := parser.ParseFile(fileSet, "", source, 0)
	require.NoError(t, err)
	function, ok := file.Decls[0].(*ast.FuncDecl)
	require.True(t, ok)
	new(nameCounter).prune(function)

	var printed bytes.Buffer
	require.NoError(t, format.Node(&printed, fileSet, function))
	text := printed.String()
	for _, dropped := range []string{"_, _ = unused, used", "_ = local", "_, _ = index, value", "_ = point.member"} {
		if dropped == "_ = point.member" {
			require.Contains(t, text, dropped, "a selector is not a plain name")
			continue
		}
		require.NotContains(t, text, dropped)
	}
	for _, kept := range []string{"_ = idle", "_ = written", "_ = counted", "_ = shadow", "_ = packageLevel", "_ = index\n"} {
		require.Contains(t, text, kept)
	}
	require.Equal(t, 2, strings.Count(text, "_ = shadow"), "a name declared twice keeps both assignments")
}

func TestPruneBlankAssignmentsSkipsFunctionsWithoutBodies(t *testing.T) {
	t.Parallel()
	function := &ast.FuncDecl{Name: identifier("external"), Type: signature(nil, nil)}
	new(nameCounter).prune(function)
	require.Nil(t, function.Body)
}

func TestPruneBlankAssignmentsInSwitchAndSelectClauses(t *testing.T) {
	t.Parallel()
	source := `package sample

func sample(values chan int, kind int) int {
	total := 0
	switch kind {
	case 1:
		inSwitch := kind + 1
		_ = inSwitch
		total += inSwitch
	}
	select {
	case value := <-values:
		inSelect := value + 1
		_ = inSelect
		total += inSelect
	default:
		idle := 0
		_ = idle
	}
	return total
}
`
	fileSet := token.NewFileSet()
	file, err := parser.ParseFile(fileSet, "", source, 0)
	require.NoError(t, err)
	function, ok := file.Decls[0].(*ast.FuncDecl)
	require.True(t, ok)
	new(nameCounter).prune(function)

	var printed bytes.Buffer
	require.NoError(t, format.Node(&printed, fileSet, function))
	text := printed.String()
	require.NotContains(t, text, "_ = inSwitch", "a read name in a switch case needs no blank assignment")
	require.NotContains(t, text, "_ = inSelect", "a read name in a select case needs no blank assignment")
	require.Contains(t, text, "_ = idle", "an unread name keeps its blank assignment")
}
