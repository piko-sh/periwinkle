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

package parser

import (
	"testing"

	"github.com/stretchr/testify/require"
)

func TestUnsupportedStringEscape(t *testing.T) {
	t.Parallel()
	for _, character := range []string{"é", "界", "🌷"} {
		scanner := newLexer("demo.pwk", []byte("\"\\"+character+" next"), ParseOptions{}.normalised())
		require.Equal(t, tokenIllegal, scanner.nextToken(t.Context()).kind)
		require.Len(t, scanner.diagnostics, 1)
		require.Contains(t, scanner.diagnostics[0].Message, "\\"+character)
		next := scanner.nextToken(t.Context())
		require.Equal(t, "next", next.literal)
		require.Equal(t, 5, next.position.Column)
		require.Equal(t, 3+len(character), next.position.Offset)
	}

	scanner := newLexer("demo.pwk", []byte("\"\\\nnext"), ParseOptions{}.normalised())
	require.Equal(t, tokenIllegal, scanner.nextToken(t.Context()).kind)
	require.Len(t, scanner.diagnostics, 1)
	next := scanner.nextToken(t.Context())
	require.Equal(t, 2, next.position.Line)
	require.Equal(t, 1, next.position.Column)
}
