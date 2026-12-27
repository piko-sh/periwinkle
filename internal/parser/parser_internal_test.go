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
	"math"
	"testing"

	"github.com/stretchr/testify/assert"

	"piko.sh/periwinkle/internal/schema"
)

func generateLimitParser(full, previous bool) (*parser, schema.Position) {
	p := typeInput("module.Field")
	if full {
		for range p.options.MaxDiagnostics {
			p.addSyntaxError(p.current.position, "prior")
		}
	}
	if previous {
		p.limitExceeded = true
		p.lexer.report(newDiagnostic(schema.CodeLimit, p.current.position, "first"))
	}
	return p, p.peek.position
}

func generateCountParser(mode uint8, full bool) (*parser, schema.Position) {
	p, pos := generateLimitParser(full, false)
	limits := [...]int{1, 7, math.MaxInt}
	limit := limits[int(mode>>1)%len(limits)]
	count := limit - int(mode&1)
	p.options.MaxFields, p.options.MaxDeclarations = limit, limit
	p.fieldCount, p.declarationCount = count, count
	return p, pos
}

//rocq:ensures result claim=P-PARSER-LIMITS
func probeLimitDiagnostic(full, previous bool) bool {
	p, pos := generateLimitParser(full, previous)
	before := len(p.lexer.diagnostics)
	p.addLimitError(pos, "second")
	p.addLimitError(p.current.position, "third")
	want := newDiagnostic(schema.CodeLimit, pos, "second")
	count := before + 1
	if previous {
		want = newDiagnostic(schema.CodeLimit, p.current.position, "first")
		count = before
	}
	return p.limitExceeded && p.lexer.halted == full && len(p.lexer.diagnostics) == count && p.lexer.diagnostics[count-1] == want
}

func TestLimitCounters(t *testing.T) {
	t.Parallel()
	for mode := range uint8(6) {
		for _, kind := range []string{"declaration", "field", "root"} {
			p, pos := generateCountParser(mode, false)
			before := p.declarationCount
			accept := mode&1 == 1
			var ok bool
			wantField, wantDecl := before, before
			switch kind {
			case "declaration":
				ok = p.countDeclaration(pos)
				if accept {
					wantDecl++
				}
			case "field":
				ok = p.countField(pos)
				if accept {
					wantField++
				}
			case "root":
				p.options.MaxRoots = p.options.MaxFields
				ok = p.countRoot(before, pos)
			}
			assert.Equal(t, accept, ok, "mode %d %s result", mode, kind)
			assert.Equal(t, !accept, p.limitExceeded, "mode %d %s limit state", mode, kind)
			assert.Equal(t, wantField, p.fieldCount, "mode %d %s field count", mode, kind)
			assert.Equal(t, wantDecl, p.declarationCount, "mode %d %s declaration count", mode, kind)
			diagnostics := p.lexer.diagnostics
			if accept {
				assert.Empty(t, diagnostics, "mode %d %s", mode, kind)
				continue
			}
			if assert.Len(t, diagnostics, 1, "mode %d %s", mode, kind) {
				assert.Equal(t, schema.CodeLimit, diagnostics[0].Code, "mode %d %s", mode, kind)
				assert.Equal(t, pos, diagnostics[0].Position, "mode %d %s", mode, kind)
			}
		}
	}
}

func TestLimitDiagnostic(t *testing.T) {
	t.Parallel()
	for flags := range 4 {
		assert.True(t, probeLimitDiagnostic(flags&1 != 0, flags&2 != 0), "limit diagnostic flags %d", flags)
	}
}
