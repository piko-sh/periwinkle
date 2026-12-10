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
	"strconv"

	"piko.sh/periwinkle/wire"
)

const (
	// symbolDecodeTables prefixes chunked table-fill helpers emitted when a root has many
	// record tables so each helper stays below Go's big-function inline threshold.
	symbolDecodeTables = "pwkDecodeTables"

	// maxInlineDecodeTableLoops caps how many record-table decode loops stay inline in one
	// method before splitting into //go:noinline chunk helpers.
	maxInlineDecodeTableLoops = 24
)

// emitRootDecodeTableLoops emits either inline table loops or calls to chunked helper
// methods when the root has more record tables than Go's big-function inline budget
// comfortably holds.
//
// Takes document (ast.Expr) which selects the root view.
// Takes recordArenas ([]decodeArena) which lists the record-table arenas in fill order.
//
// Returns bool which reports whether chunked helper methods must be emitted after
// DecodeInto.
func (e *emitter) emitRootDecodeTableLoops(document ast.Expr, recordArenas []decodeArena) bool {
	if len(recordArenas) <= maxInlineDecodeTableLoops {
		for _, arena := range recordArenas {
			e.emitDecodeIntoTableLoop(arena, document, symbolFill, false)
		}
		return false
	}
	for start, chunkIndex := 0, 0; start < len(recordArenas); start, chunkIndex = start+maxInlineDecodeTableLoops, chunkIndex+1 {
		e.add(evaluate(invoke(selector(viewReceiverID, symbolDecodeTables+strconv.Itoa(chunkIndex)), decodeContextID)))
	}
	return true
}

// emitDecodeTableHelpers splits large record-table fill sequences into //go:noinline
// chunk methods so Go's inliner keeps inlining per-record accessors inside each loop.
//
// Takes receiver ([]*ast.Field) which declares the root view receiver.
// Takes document (ast.Expr) which selects the root view inside each chunk.
// Takes arenas ([]decodeArena) which lists the record-table arenas in fill order.
func (e *emitter) emitDecodeTableHelpers(receiver []*ast.Field, document ast.Expr, arenas []decodeArena) {
	decodeContext := e.internalSymbol(symbolDecodeContext)
	for start, chunkIndex := 0, 0; start < len(arenas); start, chunkIndex = start+maxInlineDecodeTableLoops, chunkIndex+1 {
		end := min(start+maxInlineDecodeTableLoops, len(arenas))
		e.directive(noInlineDirective)
		e.beginFunction(
			symbolDecodeTables+strconv.Itoa(chunkIndex), receiver,
			signature(parameters(parameter(pointerTo(identifier(decodeContext)), decodeContextID.Name)), nil),
		)
		for _, arena := range arenas[start:end] {
			e.emitDecodeIntoTableLoop(arena, document, symbolFill, false)
		}
		e.end()
	}
}

// recordTableArenas selects the record-table arenas in decode order.
//
// Takes arenas ([]decodeArena) which lists all decode arenas for the root.
//
// Returns []decodeArena which holds only the record-table arenas.
func recordTableArenas(arenas []decodeArena) []decodeArena {
	var recordArenas []decodeArena
	for _, arena := range arenas {
		if arena.section != nil && arena.section.Kind == wire.SectionKindRecordTable {
			recordArenas = append(recordArenas, arena)
		}
	}
	return recordArenas
}
