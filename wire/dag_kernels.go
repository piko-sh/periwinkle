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

package wire

import (
	"encoding/binary"
	"math"
)

// checkDAGForwardEdge enforces strict forward ordering in a single-type DAG.
//
// Takes currentNode (uint32) which identifies the source vertex.
// Takes target (uint32) which identifies the destination vertex.
//
// Returns error which is ErrCycleOrDAGBomb when target does not exceed currentNode.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-GRAPH
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures (result == nil) == (target > currentNode) claim=P-CODEGEN-GRAPH
//rocq:ensures target <= currentNode ==> result == ErrCycleOrDAGBomb claim=P-CODEGEN-GRAPH
//rocq:proof rocq/proofs/wire/checkDAGForwardEdge.v#checkDAGForwardEdge_contract
func checkDAGForwardEdge(currentNode, target uint32) error {
	if target <= currentNode {
		return ErrCycleOrDAGBomb
	}
	return nil
}

// countDAGInDegreeEdge rejects same-table back edges and increments target's in-degree.
//
// Takes inDegree ([]uint32) which holds incoming edge counts per vertex.
// Takes currentLow (uint32) which gives the inclusive start of the current vertex table.
// Takes currentHigh (uint32) which gives the exclusive end of the current vertex table.
// Takes currentNode (uint32) which identifies the source vertex.
// Takes target (uint32) which identifies the destination vertex.
//
// Returns error which is ErrCycleOrDAGBomb on a same-table back edge.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-GRAPH
//rocq:borrows inDegree claim=P-CODEGEN-GRAPH
//rocq:requires uint64(target) < uint64(len(inDegree)) claim=P-CODEGEN-GRAPH
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures target >= currentLow && target < currentHigh && target <= currentNode ==> result == ErrCycleOrDAGBomb claim=P-CODEGEN-GRAPH
//rocq:ensures result == nil ==> !(target >= currentLow && target < currentHigh && target <= currentNode) claim=P-CODEGEN-GRAPH
//rocq:proof rocq/proofs/wire/countDAGInDegreeEdge.v#countDAGInDegreeEdge_contract
func countDAGInDegreeEdge(inDegree []uint32, currentLow, currentHigh, currentNode, target uint32) error {
	if target >= currentLow && target < currentHigh && target <= currentNode {
		return ErrCycleOrDAGBomb
	}
	inDegree[target]++
	return nil
}

// stepDAGTopologicalSort decrements target's in-degree and appends target to order when
// its remaining in-degree reaches zero.
//
// Takes inDegree ([]uint32) which holds remaining incoming edge counts.
// Takes order ([]uint32) which receives zero-in-degree vertices in topological order.
// Takes tail (uint32) which gives the current write cursor of order.
// Takes target (uint32) which identifies the destination vertex.
//
// Returns uint32 which is the updated write cursor of order.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-GRAPH
//rocq:borrows inDegree claim=P-CODEGEN-GRAPH
//rocq:borrows order claim=P-CODEGEN-GRAPH
//rocq:requires uint64(target) < uint64(len(inDegree)) && uint64(tail) < uint64(len(order)) && tail < math.MaxUint32 && inDegree[target] > 0 claim=P-CODEGEN-GRAPH
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures old(inDegree[target]) == 1 ==> result == tail + 1 claim=P-CODEGEN-GRAPH
//rocq:ensures old(inDegree[target]) > 1 ==> result == tail claim=P-CODEGEN-GRAPH
//rocq:proof rocq/proofs/wire/stepDAGTopologicalSort.v#stepDAGTopologicalSort_contract
func stepDAGTopologicalSort(inDegree, order []uint32, tail, target uint32) uint32 {
	inDegree[target]--
	if inDegree[target] == 0 {
		order[tail] = target
		return tail + 1
	}
	return tail
}

// accumulateDAGChildDepthAndPaths merges one child's subtree depth and expanded path
// count into the running parent accumulators.
//
// Takes maxChildDepth (uint32) which holds the maximum child height seen so far.
// Takes childDepth (uint32) which holds the target child's subtree height.
// Takes sumPaths (uint64) which holds the running expanded path count for the parent.
// Takes childPaths (uint64) which holds the target child's expanded path count.
// Takes maxPaths (uint64) which caps expanded paths from any single vertex.
//
// Returns uint32 which is the updated maximum child depth.
// Returns uint64 which is the updated expanded path count.
// Returns error which is ErrCycleOrDAGBomb when the path count exceeds maxPaths.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-GRAPH
//rocq:requires sumPaths <= maxPaths claim=P-CODEGEN-GRAPH
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures childPaths > maxPaths - sumPaths ==> result.2 == ErrCycleOrDAGBomb claim=P-CODEGEN-GRAPH
//rocq:ensures result.2 == nil ==> result.0 >= maxChildDepth && result.0 >= childDepth && result.1 == sumPaths + childPaths && result.1 <= maxPaths claim=P-CODEGEN-GRAPH
//rocq:proof rocq/proofs/wire/accumulateDAGChildDepthAndPaths.v#accumulateDAGChildDepthAndPaths_contract
func accumulateDAGChildDepthAndPaths(
	maxChildDepth, childDepth uint32,
	sumPaths, childPaths, maxPaths uint64,
) (uint32, uint64, error) {
	nextDepth := max(maxChildDepth, childDepth)
	if childPaths > maxPaths-sumPaths {
		return 0, 0, ErrCycleOrDAGBomb
	}
	return nextDepth, sumPaths + childPaths, nil
}

// finaliseDAGNodeDepth checks the depth limit and computes the node's subtree height.
//
// Takes maxChildDepth (uint32) which gives the maximum child subtree height.
// Takes maxDepth (uint32) which caps the allowed DAG height in nodes.
//
// Returns uint32 which is maxChildDepth + 1 on success or zero on failure.
// Returns uint16 which holds the same height capped at 65535, or zero on failure.
// Returns error which is ErrLimitExceeded when maxChildDepth >= maxDepth.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-GRAPH
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures maxChildDepth >= maxDepth ==> result.2 == ErrLimitExceeded claim=P-CODEGEN-GRAPH
//rocq:ensures result.2 == nil ==> result.0 == maxChildDepth + 1 && result.0 <= maxDepth claim=P-CODEGEN-GRAPH
//rocq:ensures result.2 == nil && maxDepth <= math.MaxUint16 ==> uint32(result.1) == maxChildDepth + 1 claim=P-CODEGEN-GRAPH
//rocq:proof rocq/proofs/wire/finaliseDAGNodeDepth.v#finaliseDAGNodeDepth_contract
func finaliseDAGNodeDepth(maxChildDepth, maxDepth uint32) (uint32, uint16, error) {
	if maxChildDepth >= maxDepth {
		return 0, 0, ErrLimitExceeded
	}
	depth := maxChildDepth + 1
	return depth, uint16(min(depth, math.MaxUint16)), nil
}

// checkTreeExternalRoots validates the external root count against the anchor node count.
//
// Takes strict (bool) which rejects zero external roots when true.
// Takes externalCount (uint64) which counts external claims on the tree anchor.
// Takes anchorCount (uint32) which gives the total anchor node count.
//
// Returns error which is ErrNonCanonical when roots are missing or exceed anchorCount.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-TREE-EDGES
//rocq:nopanic claim=P-CODEGEN-TREE-EDGES
//rocq:ensures strict && externalCount == 0 ==> result == ErrNonCanonical claim=P-CODEGEN-TREE-EDGES
//rocq:ensures externalCount > uint64(anchorCount) ==> result == ErrNonCanonical claim=P-CODEGEN-TREE-EDGES
//rocq:ensures result == nil ==> externalCount <= uint64(anchorCount) && (!strict || externalCount > 0) claim=P-CODEGEN-TREE-EDGES
//rocq:proof rocq/proofs/wire/checkTreeExternalRoots.v#checkTreeExternalRoots_contract
func checkTreeExternalRoots(strict bool, externalCount uint64, anchorCount uint32) error {
	if strict && externalCount == 0 {
		return ErrNonCanonical
	}
	if externalCount > uint64(anchorCount) {
		return ErrNonCanonical
	}
	return nil
}

// checkTreeOwnedCompleteness checks that every intermediate table cursor reached its full
// section count in strict mode.
//
// Takes strict (bool) which enables gapless completeness checks when true.
// Takes intermediates ([]DAGNodeSpec) which lists owned intermediate record specs.
// Takes sections ([]SectionMeta) which holds verified directory metadata by slot.
// Takes cursors ([]uint64) which tracks claimed record counts per intermediate.
//
// Returns int which is the first incomplete intermediate index, or zero when complete.
// Returns bool which is true when all intermediate tables are complete or strict is
// false.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-TREE-EDGES
//rocq:borrows intermediates claim=P-CODEGEN-TREE-EDGES
//rocq:borrows sections claim=P-CODEGEN-TREE-EDGES
//rocq:borrows cursors claim=P-CODEGEN-TREE-EDGES
//rocq:nopanic claim=P-CODEGEN-TREE-EDGES
//rocq:terminates claim=P-CODEGEN-TREE-EDGES
//rocq:ensures !strict ==> result.1 claim=P-CODEGEN-TREE-EDGES
//rocq:ensures !result.1 ==> result.0 >= 0 && result.0 < len(intermediates) claim=P-CODEGEN-TREE-EDGES
//rocq:proof rocq/proofs/wire/checkTreeOwnedCompleteness.v#checkTreeOwnedCompleteness_contract
func checkTreeOwnedCompleteness(
	strict bool,
	intermediates []DAGNodeSpec,
	sections []SectionMeta,
	cursors []uint64,
) (int, bool) {
	if !strict {
		return 0, true
	}
	limit := min(len(intermediates), len(cursors))
	for index := range limit {
		slot := int(intermediates[index].Slot)
		if slot >= len(sections) || cursors[index] != uint64(sections[slot].Count) {
			return index, false
		}
	}
	return 0, true
}

// advanceTreeDepthStep increments the BFS tree depth when entering a new level.
//
// Takes strict (bool) which forbids skipping empty compatible levels when true.
// Takes internalCursor (uint64) which tracks the next unused anchor index.
// Takes nodeIndex (uint64) which identifies the first node of the new level.
// Takes depth (uint32) which gives the current depth in nodes.
// Takes maxDepth (uint32) which caps the tree depth.
//
// Returns uint32 which is the updated depth.
// Returns error which is ErrLimitExceeded when depth + 1 exceeds maxDepth.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-TREE-EDGES
//rocq:requires depth <= maxDepth claim=P-CODEGEN-TREE-EDGES
//rocq:nopanic claim=P-CODEGEN-TREE-EDGES
//rocq:ensures !strict && internalCursor <= nodeIndex ==> result.0 == depth && result.1 == nil claim=P-CODEGEN-TREE-EDGES
//rocq:ensures result.1 == nil ==> result.0 <= maxDepth && result.0 >= depth claim=P-CODEGEN-TREE-EDGES
//rocq:proof rocq/proofs/wire/advanceTreeDepthStep.v#advanceTreeDepthStep_contract
func advanceTreeDepthStep(strict bool, internalCursor, nodeIndex uint64, depth, maxDepth uint32) (uint32, error) {
	if !strict && internalCursor <= nodeIndex {
		return depth, nil
	}
	if depth >= maxDepth {
		return 0, ErrLimitExceeded
	}
	return depth + 1, nil
}

// referenceInTable reports whether a one-based reference selects a record in the table.
//
// Takes reference (uint32) which holds the one-based record reference.
// Takes tableCount (uint32) which gives the record count of the target table.
//
// Returns bool which is true when 1 <= reference <= tableCount.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-GRAPH
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures result == (reference >= 1 && reference <= tableCount) claim=P-CODEGEN-GRAPH
func referenceInTable(reference, tableCount uint32) bool {
	return reference-1 < tableCount
}

// sliceInTable reports whether a (start, count) slice lies inside a table.
//
// The sum is taken in 64 bits, so a start near math.MaxUint32 cannot wrap.
//
// Takes start (uint32) which gives the zero-based first entry.
// Takes count (uint32) which gives the number of entries.
// Takes tableCount (uint32) which gives the entry count of the target table.
//
// Returns bool which is true when start + count <= tableCount.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-GRAPH
//rocq:nopanic claim=P-CODEGEN-GRAPH
//rocq:ensures result == (uint64(start) + uint64(count) <= uint64(tableCount)) claim=P-CODEGEN-GRAPH
func sliceInTable(start, count, tableCount uint32) bool {
	return uint64(start)+uint64(count) <= uint64(tableCount)
}

// sortKeysStrictlyAscending compares two wire-encoded sort keys of kind.
//
// Signed integer comparisons flip the sign bit so unsigned order matches two's complement
// signed order without signed conversions.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes previousOffset (uint64) which locates the preceding key bytes.
// Takes currentOffset (uint64) which locates the current key bytes.
// Takes kind (SortKeyKind) which selects the scalar or string-reference comparison.
//
// Returns bool which is true when the preceding key is strictly less than the current.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-TREE-EDGES
//rocq:borrows buffer claim=P-CODEGEN-TREE-EDGES
func sortKeysStrictlyAscending(buffer []byte, previousOffset, currentOffset uint64, kind SortKeyKind) bool {
	switch kind {
	case SortKeyString, SortKeyU32:
		return binary.LittleEndian.Uint32(buffer[previousOffset:]) < binary.LittleEndian.Uint32(buffer[currentOffset:])
	case SortKeyBool, SortKeyU8:
		return buffer[previousOffset] < buffer[currentOffset]
	case SortKeyI8:
		return buffer[previousOffset]^dagSignBit8 < buffer[currentOffset]^dagSignBit8
	case SortKeyU16:
		return binary.LittleEndian.Uint16(buffer[previousOffset:]) < binary.LittleEndian.Uint16(buffer[currentOffset:])
	case SortKeyI16:
		return binary.LittleEndian.Uint16(buffer[previousOffset:])^dagSignBit16 < binary.LittleEndian.Uint16(buffer[currentOffset:])^dagSignBit16
	case SortKeyI32:
		return binary.LittleEndian.Uint32(buffer[previousOffset:])^dagSignBit32 < binary.LittleEndian.Uint32(buffer[currentOffset:])^dagSignBit32
	case SortKeyU64:
		return binary.LittleEndian.Uint64(buffer[previousOffset:]) < binary.LittleEndian.Uint64(buffer[currentOffset:])
	case SortKeyI64:
		return binary.LittleEndian.Uint64(buffer[previousOffset:])^dagSignBit64 < binary.LittleEndian.Uint64(buffer[currentOffset:])^dagSignBit64
	case SortKeyF32:
		return math.Float32frombits(binary.LittleEndian.Uint32(buffer[previousOffset:])) < math.Float32frombits(binary.LittleEndian.Uint32(buffer[currentOffset:]))
	case SortKeyF64:
		return math.Float64frombits(binary.LittleEndian.Uint64(buffer[previousOffset:])) < math.Float64frombits(binary.LittleEndian.Uint64(buffer[currentOffset:]))
	default:
		return true
	}
}
