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
	"slices"
)

const (
	// valueStackWords sizes each stack-allocated bitset for up to 2,048 nodes or map
	// entries.
	valueStackWords = int(StackDAGNodesMax / uint32(bitsPerWord))

	// valueWalkStackCap covers the default depth. Each level contributes at most
	// one pending sibling window or one saved depth, regardless of its width.
	valueWalkStackCap = int(DefaultMaxDepth) + 1

	// valueHeadPadMask masks the 7 reserved zero bytes after byte 0 in a node header word.
	valueHeadPadMask uint64 = ^uint64(0xff)

	// valueTimeHeadPadMask selects the three padding bytes before the zone offset.
	valueTimeHeadPadMask uint64 = 0xffff_ff00
)

// ValueCounts tracks section counts accumulated during the encode collect pass.
type ValueCounts struct {
	// Nodes counts 16-byte ValueNode entries to allocate.
	Nodes uint64

	// MapEntries counts 8-byte ValueMapEntry entries to allocate.
	MapEntries uint64

	// Blobs counts non-empty byte slice payloads added to BlobSlab.
	Blobs uint64

	// BlobBytes sums byte lengths of non-empty byte slice payloads.
	BlobBytes uint64
}

// ValueWriter writes dynamic Value trees into pre-allocated frame slices during encode.
type ValueWriter struct {
	// Strings resolves interned string references after StringTable.Finalise.
	Strings *StringTable

	// Nodes is the pre-allocated destination slice for the _Value section.
	Nodes []byte

	// MapEntries is the pre-allocated destination slice for the _ValueMapEntry section.
	MapEntries []byte

	// mapOrder packs (keyRef<<32 | valueIndex) so maps sort as 8-byte integers.
	mapOrder []uint64

	// mapValues stages map values in iteration order to avoid repeated Go map lookups.
	mapValues []Value

	// NextNode indexes the next free 16-byte slot in Nodes.
	NextNode uint32

	// NextMapEntry indexes the next free 8-byte slot in MapEntries.
	NextMapEntry uint32
}

// Reset releases buffer references while retaining scratch capacities for reuse.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:scrubs self fields=Strings,NextNode,NextMapEntry claim=P-VALUE-CODEC
//rocq:ensures self.Strings == nil && len(self.Nodes) == 0 && len(self.MapEntries) == 0 claim=P-VALUE-CODEC
//rocq:ensures len(self.mapValues) == 0 && len(self.mapOrder) == 0 claim=P-VALUE-CODEC
func (w *ValueWriter) Reset() {
	w.Strings = nil
	w.Nodes = nil
	w.MapEntries = nil
	w.mapOrder = w.mapOrder[:0]
	clear(w.mapValues)
	w.mapValues = w.mapValues[:0]
	w.NextNode = 0
	w.NextMapEntry = 0
}

// Write encodes value into the pre-allocated value sections and returns its 1-based ref
// (or 0 for a top-level ValueNull).
//
// Takes value (Value) which supplies the dynamic value to encode.
// Takes blobs (*BlobWriter) which appends non-empty ValueBytes payloads into BlobSlab.
//
// Returns uint32 which is 0 for null or a 1-based node reference.
// Returns error which reports any encoding failure.
//
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-ZEROALLOC
//rocq:generator *BlobWriter generateCodecBlobs inputs=all
//rocq:ensures value.kind == ValueNull ==> result.0 == 0 && result.1 == nil && self.NextNode == old(self.NextNode) claim=P-VALUE-CODEC
//rocq:ensures result.1 != nil ==> result.0 == 0 claim=P-VALUE-CODEC
//rocq:ensures value.kind != ValueNull && result.1 == nil ==> result.0 == old(self.NextNode)+1 && result.0 <= self.NextNode claim=P-VALUE-CODEC
//rocq:ensures old(self.NextNode) == math.MaxUint32 && value.kind != ValueNull ==> result.1 != nil && self.NextNode == old(self.NextNode) claim=P-VALUE-CODEC
//rocq:ensures self.NextNode >= old(self.NextNode) && self.NextMapEntry >= old(self.NextMapEntry) claim=P-VALUE-CODEC
//rocq:ensures len(self.mapValues) == old(len(self.mapValues)) && len(self.mapOrder) == old(len(self.mapOrder)) claim=P-VALUE-CODEC
func (w *ValueWriter) Write(value Value, blobs *BlobWriter) (uint32, error) {
	if value.kind == ValueNull {
		return 0, nil
	}
	slot := w.NextNode
	if slot == math.MaxUint32 {
		return 0, ErrBoundsViolation
	}
	w.NextNode++
	if err := w.writeIntoSlot(slot, value, blobs); err != nil {
		return 0, err
	}
	return slot + 1, nil
}

// writeIntoSlot writes value directly into reserved node index slot.
//
// Takes slot (uint32) which selects the zero-based node slot.
// Takes value (Value) which supplies the dynamic value to write.
// Takes blobs (*BlobWriter) which appends non-empty ValueBytes payloads into BlobSlab.
//
// Returns error which reports any encoding failure.
//
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-ZEROALLOC
//rocq:generator *BlobWriter generateCodecBlobs inputs=all
//rocq:ensures uint64(slot) >= uint64(len(self.Nodes))/uint64(ValueNodeStride) ==> result != nil claim=P-VALUE-CODEC
//rocq:ensures self.NextNode >= old(self.NextNode) && self.NextMapEntry >= old(self.NextMapEntry) claim=P-VALUE-CODEC
//rocq:ensures len(self.mapValues) == old(len(self.mapValues)) && len(self.mapOrder) == old(len(self.mapOrder)) claim=P-VALUE-CODEC
func (w *ValueWriter) writeIntoSlot(slot uint32, value Value, blobs *BlobWriter) error {
	offset := uint64(slot) << valueNodeStrideShift
	if offset+uint64(ValueNodeStride) > uint64(len(w.Nodes)) {
		return ErrBoundsViolation
	}
	destination := (*[ValueNodeStride]byte)(w.Nodes[offset : offset+uint64(ValueNodeStride)])
	binary.LittleEndian.PutUint64(destination[:], uint64(value.kind))

	switch value.kind {
	case ValueNull:
		binary.LittleEndian.PutUint64(destination[valuePayloadOffset:], 0)
		return nil
	case ValueBool:
		var bits uint64
		if value.bits != 0 {
			bits = 1
		}
		binary.LittleEndian.PutUint64(destination[valuePayloadOffset:], bits)
		return nil
	case ValueInt, ValueUint:
		binary.LittleEndian.PutUint64(destination[valuePayloadOffset:], value.bits)
		return nil
	case ValueFloat:
		canonical := CanonicalF64Bits(math.Float64frombits(value.bits))
		binary.LittleEndian.PutUint64(destination[valuePayloadOffset:], canonical)
		return nil
	case ValueString:
		return w.writeStringPayload(destination, value.text)
	case ValueBytes:
		return writeValueBytesPayload(destination, value.bytes, blobs)
	case ValueList:
		return w.writeListPayload(destination, value.list, blobs)
	case ValueMap:
		return w.writeMapPayload(destination, value.entries, blobs)
	case ValueTime:
		if !validValueTimeOffset(value.offset) {
			return ErrInvalidValue
		}
		//nolint:gosec // The cast preserves the two's complement bits.
		binary.LittleEndian.PutUint32(destination[valueTimeOffsetOffset:], uint32(value.offset))
		binary.LittleEndian.PutUint64(destination[valuePayloadOffset:], value.bits)
		return nil
	default:
		return ErrInvalidValue
	}
}

// writeStringPayload resolves text's sorted StringRef and writes it into destination.
//
// Under UTF8Replace the table holds text with invalid UTF-8 replaced, so the lookup falls
// back to the replaced form.
//
// Takes destination (*[ValueNodeStride]byte) which is the 16-byte node.
// Takes text (string) which supplies the string value.
//
// Returns error which wraps ErrInvalidValue when CollectValue did not intern text.
//
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-ZEROALLOC
//rocq:borrows destination claim=P-VALUE-CODEC
func (w *ValueWriter) writeStringPayload(destination *[ValueNodeStride]byte, text string) error {
	if text == "" {
		binary.LittleEndian.PutUint64(destination[valuePayloadOffset:], 0)
		return nil
	}
	ref := lookupFinalisedString(w.Strings, text)
	if ref == 0 && w.Strings != nil && w.Strings.policy == UTF8Replace {
		ref = lookupFinalisedString(w.Strings, w.Strings.replaceInvalidUTF8(text))
	}
	if ref == 0 {
		return errValueStringNotCollected
	}
	binary.LittleEndian.PutUint64(destination[valuePayloadOffset:], uint64(ref))
	return nil
}

// writeListPayload allocates contiguous child slots and writes each list element.
//
// Takes destination (*[ValueNodeStride]byte) which is the 16-byte list node.
// Takes items ([]Value) which supplies the list elements.
// Takes blobs (*BlobWriter) which appends non-empty payloads into BlobSlab.
//
// Returns error which reports bounds or child encoding errors.
//
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (w *ValueWriter) writeListPayload(destination *[ValueNodeStride]byte, items []Value, blobs *BlobWriter) error {
	if len(items) == 0 {
		binary.LittleEndian.PutUint64(destination[valuePayloadOffset:], 0)
		return nil
	}
	start := w.NextNode
	end, ok := valueSlotEnd(start, uint64(len(items)), uint64(len(w.Nodes))>>valueNodeStrideShift)
	if !ok {
		return ErrBoundsViolation
	}
	w.NextNode = end
	binary.LittleEndian.PutUint32(destination[valuePayloadOffset:], start)
	binary.LittleEndian.PutUint32(destination[valueSecondWordOffset:], end-start)
	for index := range items {
		if err := w.writeIntoSlot(start+uint32(index), items[index], blobs); err != nil {
			return err
		}
	}
	return nil
}

// writeMapPayload resolves each key's strictly ordered StringRef once, sorts packed
// (keyRef, valueIndex) integers without string comparisons or second map lookups, and
// writes the sorted map entries.
//
// Takes destination (*[ValueNodeStride]byte) which is the 16-byte map node.
// Takes entries (map[string]Value) which supplies the map entries.
// Takes blobs (*BlobWriter) which appends non-empty payloads into BlobSlab.
//
// Returns error which reports bounds or child encoding errors.
//
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-ZEROALLOC
func (w *ValueWriter) writeMapPayload(destination *[ValueNodeStride]byte, entries map[string]Value, blobs *BlobWriter) error {
	entryCount := len(entries)
	if entryCount == 0 {
		binary.LittleEndian.PutUint64(destination[valuePayloadOffset:], 0)
		return nil
	}
	start := w.NextMapEntry
	end, ok := valueSlotEnd(start, uint64(entryCount), uint64(len(w.MapEntries))>>valueMapEntryStrideShift)
	if !ok {
		return ErrBoundsViolation
	}
	w.NextMapEntry = end
	binary.LittleEndian.PutUint32(destination[valuePayloadOffset:], start)
	binary.LittleEndian.PutUint32(destination[valueSecondWordOffset:], end-start)

	base := len(w.mapOrder)
	w.mapOrder = slices.Grow(w.mapOrder, entryCount)
	w.mapValues = slices.Grow(w.mapValues, entryCount)
	destEntries := w.MapEntries[uint64(start)<<valueMapEntryStrideShift : uint64(end)<<valueMapEntryStrideShift]
	err := w.writeMapEntries(destEntries, entries, blobs, base)
	staged := w.mapValues[base:]
	w.mapValues = w.mapValues[:base]
	w.mapOrder = w.mapOrder[:base]
	clear(staged)
	return err
}

// writeMapEntries writes the entries of one map in canonical key order.
//
// It first appends every key reference and value to the active scratch window. The caller
// releases that window.
//
// Takes destEntries ([]byte) which is the map's reserved range of entries.
// Takes entries (map[string]Value) which supplies the map entries.
// Takes blobs (*BlobWriter) which appends non-empty payloads into BlobSlab.
// Takes base (int) which is the first scratch position owned by this map.
//
// Returns error which reports an uncollected key or a child encoding error.
//
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-ZEROALLOC
func (w *ValueWriter) writeMapEntries(destEntries []byte, entries map[string]Value, blobs *BlobWriter, base int) error {
	localIndex := uint32(0)
	for key, entryValue := range entries {
		var keyRef uint32
		if key != "" {
			keyRef = lookupFinalisedString(w.Strings, key)
			if keyRef == 0 {
				return errValueStringNotCollected
			}
		}
		w.mapOrder = append(w.mapOrder, (uint64(keyRef)<<uint32Shift)|uint64(localIndex))
		w.mapValues = append(w.mapValues, entryValue)
		localIndex++
	}
	order := w.mapOrder[base:]
	slices.Sort(order)

	for index, packed := range order {
		keyRef := uint32(packed >> uint32Shift)
		valIndex := int(uint32(packed & low32Mask))
		valRef, err := w.Write(w.mapValues[base+valIndex], blobs)
		if err != nil {
			return err
		}
		entryOffset := uint64(index) << valueMapEntryStrideShift
		entry := destEntries[entryOffset : entryOffset+uint64(ValueMapEntryStride)]
		binary.LittleEndian.PutUint32(entry, keyRef)
		binary.LittleEndian.PutUint32(entry[valueMapValueOffset:], valRef)
	}
	return nil
}

// valueWalkFrame records a suspended list or map.
//
// One frame covers every remaining sibling, including null values in a map.
type valueWalkFrame struct {
	// ref is the parent's 1-based node reference. Zero marks a saved depth.
	ref uint32

	// next is the next node or map entry index, or the depth when ref is zero.
	next uint32
}

// valueWalkWindow traverses one range of list slots or map entries.
//
// Only the parent and next index are kept when the walk goes down a level.
type valueWalkWindow struct {
	valueWalkFrame

	// end is the index after the last list slot or map entry of the window.
	end uint32

	// depth is the nesting depth of the values in the window, starting at 1.
	depth uint32

	// saved is the depth of the nearest suspended window, or zero when there is none.
	saved uint32

	// mapped reports that the window covers map entries and not list slots.
	mapped bool
}

// mapEntryOwners holds the ownership bitsets that map verification claims bits in.
type mapEntryOwners struct {
	// entries has one bit per map entry, set once a map has claimed it.
	entries []uint64

	// children has one bit per value node, set once a parent has claimed it.
	children []uint64
}

// ValueVerifier verifies dynamic value sections, single-owner tree structure and depth.
type ValueVerifier struct {
	// nodes borrows the verified _Value section bytes.
	nodes []byte

	// mapEntries borrows the verified _ValueMapEntry section bytes.
	mapEntries []byte

	// visitedHeap backs visited only when nodeCount exceeds StackDAGNodesMax.
	visitedHeap []uint64

	// childOwnedHeap backs childOwned only when nodeCount exceeds StackDAGNodesMax.
	childOwnedHeap []uint64

	// entryOwnedHeap backs entryOwned only when mapEntryCount exceeds StackDAGNodesMax.
	entryOwnedHeap []uint64

	// stackHeap holds frames after a walk has overflowed the inline stack.
	stackHeap []valueWalkFrame

	// visitedStack backs visited on the stack for frames up to 2,048 nodes.
	visitedStack [valueStackWords]uint64

	// childOwnedStack backs childOwned on the stack for frames up to 2,048 nodes.
	childOwnedStack [valueStackWords]uint64

	// entryOwnedStack backs entryOwned on the stack for frames up to 2,048 map entries.
	entryOwnedStack [valueStackWords]uint64

	// walkStack holds pending sibling windows for trees up to depth 256.
	walkStack [valueWalkStackCap]valueWalkFrame

	// stackLen counts live frames in walkStack when stackHeap is nil.
	stackLen int

	// nodeCount counts valid 16-byte nodes.
	nodeCount uint32

	// mapEntryCount counts valid 8-byte map entries.
	mapEntryCount uint32

	// blobCount records the frame's BlobSlab entry count for blob cursor checks.
	blobCount uint32

	// maxDepth caps dynamic value tree nesting.
	maxDepth uint32

	// strict enforces strict canonical blob and orphan node checks when true.
	strict bool
}

// Init checks every node and map entry in the _Value and _ValueMapEntry sections and gets
// v ready for VerifyRef and Finish.
//
// It checks sizes, padding, floats, key order and bounds. It also checks that no node and
// no map entry has more than one parent.
//
// Takes table (*ValueTable) which supplies the value sections and verified slabs.
// Takes limits (*VerifyLimits) which supplies MaxDepth, MaxSliceLength and
// MaxRecordsTotal.
// Takes seenStrings ([]uint64) which optionally records referenced StringSlab entries.
//
// Returns error which reports any structural, padding, float, sort or bounds violation.
//
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:borrows seenStrings claim=P-PERF-ZEROALLOC
//rocq:generator *ValueTable generateCodecTable inputs=all
//rocq:ensures result == nil ==> self.nodeCount == table.NodeCount && self.mapEntryCount == table.MapEntryCount && self.blobCount == table.BlobCount claim=P-VALUE-CODEC
//rocq:ensures result == nil ==> uint64(len(self.nodes)) == uint64(self.nodeCount)*uint64(ValueNodeStride) claim=P-VALUE-CODEC
//rocq:ensures result == nil ==> uint64(len(self.mapEntries)) == uint64(self.mapEntryCount)*uint64(ValueMapEntryStride) claim=P-VALUE-CODEC
//rocq:ensures result == nil ==> self.stackLen == 0 && len(self.stackHeap) == 0 && self.maxDepth > 0 claim=P-VALUE-CODEC
func (v *ValueVerifier) Init(table *ValueTable, limits *VerifyLimits, seenStrings []uint64) error {
	v.nodes = nil
	v.mapEntries = nil
	v.nodeCount = 0
	v.mapEntryCount = 0
	v.blobCount = 0
	v.stackLen = 0
	if v.stackHeap != nil {
		v.stackHeap = v.stackHeap[:0]
	}
	if table == nil {
		return ErrInvalidValue
	}
	effective := effectiveLimits(limits)
	if uint64(table.NodeCount)*uint64(ValueNodeStride) != uint64(len(table.Nodes)) {
		return ErrBoundsViolation
	}
	if uint64(table.MapEntryCount)*uint64(ValueMapEntryStride) != uint64(len(table.MapEntries)) {
		return ErrBoundsViolation
	}
	if uint64(table.NodeCount)+uint64(table.MapEntryCount) > effective.MaxRecordsTotal {
		return ErrLimitExceeded
	}

	v.nodes = table.Nodes
	v.mapEntries = table.MapEntries
	v.nodeCount = table.NodeCount
	v.mapEntryCount = table.MapEntryCount
	v.blobCount = table.BlobCount
	v.maxDepth = effective.MaxDepth
	v.strict = effective.Mode == VerifyStrictCanonical
	v.prepareEntryOwned(table.MapEntryCount)
	if table.NodeCount == 0 {
		return nil
	}

	words := bitsetWords(table.NodeCount)
	if words <= len(v.visitedStack) {
		v.visitedHeap = nil
		v.childOwnedHeap = nil
		clear(v.visitedStack[:words])
		clear(v.childOwnedStack[:words])
	} else {
		v.visitedHeap = reuseBitset(v.visitedHeap, words)
		v.childOwnedHeap = reuseBitset(v.childOwnedHeap, words)
	}

	for index := range table.NodeCount {
		if err := v.verifyNode(table, index, effective.MaxSliceLength, seenStrings); err != nil {
			v.nodes = nil
			v.mapEntries = nil
			v.nodeCount = 0
			v.mapEntryCount = 0
			v.blobCount = 0
			return err
		}
	}
	return nil
}

// VerifyRef verifies that ref is a valid, unshared root of a dynamic value tree within
// MaxDepth, advances blobCursor across visited ValueBytes nodes, and marks every node in
// the tree as visited.
//
// Takes ref (uint32) which is 0 for null or a 1-based node reference.
// Takes blobCursor (uint64) which holds the caller's sequential BlobSlab claim cursor.
//
// Returns uint64 which is the updated BlobSlab claim cursor.
// Returns error which reports invalid refs, cycles, blob order or depth errors.
//
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:ensures ref == 0 ==> result.1 == nil && result.0 == blobCursor claim=P-VALUE-CODEC
//rocq:ensures ref > self.nodeCount ==> result.1 != nil && result.0 == blobCursor claim=P-VALUE-CODEC
//rocq:ensures result.0 >= blobCursor claim=P-VALUE-CODEC
//rocq:ensures result.0 != blobCursor ==> result.0 <= uint64(self.blobCount) claim=P-VALUE-CODEC
func (v *ValueVerifier) VerifyRef(ref uint32, blobCursor uint64) (uint64, error) {
	if ref == 0 {
		return blobCursor, nil
	}
	if ref > v.nodeCount {
		return blobCursor, ErrBoundsViolation
	}
	if testBit(v.childOwnedWords(), ref-1) {
		return blobCursor, ErrCycleOrDAGBomb
	}
	return v.walkSubtree(ref, blobCursor, true)
}

// Finish verifies that any remaining unvisited nodes (such as newer-epoch values) are
// acyclic and within MaxDepth. In strict mode it rejects any node or map entry that no
// value uses.
//
// VerifyRef checks blob order for roots supplied by the caller. In compatible
// mode Finish has no external blob cursor for omitted roots, so it checks their
// structure and depth without enforcing a blob order.
//
// Returns error which reports hidden cycles, depth violations or strict orphan nodes and
// map entries.
//
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:ensures self.nodeCount == 0 && self.mapEntryCount == 0 ==> result == nil claim=P-VALUE-CODEC
//rocq:ensures self.nodeCount == 0 && self.mapEntryCount > 0 && self.strict ==> result != nil claim=P-VALUE-CODEC
func (v *ValueVerifier) Finish() error {
	if v.strict {
		if err := checkAllBitsSet(v.entryOwnedWords(), v.mapEntryCount, ErrNonCanonical); err != nil {
			return err
		}
	}
	if v.nodeCount == 0 {
		return nil
	}
	visited := v.visitedWords()
	childOwned := v.childOwnedWords()
	if v.strict {
		return checkAllBitsSet(visited, v.nodeCount, ErrNonCanonical)
	}
	for index := range v.nodeCount {
		if testBit(visited, index) || testBit(childOwned, index) {
			continue
		}
		if _, err := v.walkSubtree(index+1, 0, false); err != nil {
			return err
		}
	}
	return checkAllBitsSet(visited, v.nodeCount, ErrCycleOrDAGBomb)
}

// visitedWords returns the active visited bitset slice without self-referencing v.
//
// Returns []uint64 which holds one bit per value node.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures self.visitedHeap == nil ==> len(result) == valueStackWords claim=P-PERF-BITSET
//rocq:ensures self.visitedHeap != nil ==> len(result) == len(self.visitedHeap) claim=P-PERF-BITSET
func (v *ValueVerifier) visitedWords() []uint64 {
	if v.visitedHeap != nil {
		return v.visitedHeap
	}
	return v.visitedStack[:]
}

// entryOwnedWords returns the active map-entry-owned bitset slice.
//
// Returns []uint64 which holds one bit per map entry.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures self.entryOwnedHeap == nil ==> len(result) == valueStackWords claim=P-PERF-BITSET
//rocq:ensures self.entryOwnedHeap != nil ==> len(result) == len(self.entryOwnedHeap) claim=P-PERF-BITSET
func (v *ValueVerifier) entryOwnedWords() []uint64 {
	if v.entryOwnedHeap != nil {
		return v.entryOwnedHeap
	}
	return v.entryOwnedStack[:]
}

// prepareEntryOwned clears or allocates the map-entry-owned bitset for count entries.
//
// Takes count (uint32) which gives the number of map entries.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:generator uint32 generateCodecEntryCount inputs=all
//rocq:ensures count <= StackDAGNodesMax ==> self.entryOwnedHeap == nil claim=P-PERF-BITSET
//rocq:ensures count > StackDAGNodesMax ==> uint64(len(self.entryOwnedHeap)) == (uint64(count)+wordRoundingMask)/bitsPerWord claim=P-PERF-BITSET
func (v *ValueVerifier) prepareEntryOwned(count uint32) {
	words := bitsetWords(count)
	if words <= len(v.entryOwnedStack) {
		v.entryOwnedHeap = nil
		clear(v.entryOwnedStack[:words])
		return
	}
	v.entryOwnedHeap = reuseBitset(v.entryOwnedHeap, words)
}

// childOwnedWords returns the active child-owned bitset slice without self-referencing v.
//
// Returns []uint64 which holds one bit per value node.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures self.childOwnedHeap == nil ==> len(result) == valueStackWords claim=P-PERF-BITSET
//rocq:ensures self.childOwnedHeap != nil ==> len(result) == len(self.childOwnedHeap) claim=P-PERF-BITSET
func (v *ValueVerifier) childOwnedWords() []uint64 {
	if v.childOwnedHeap != nil {
		return v.childOwnedHeap
	}
	return v.childOwnedStack[:]
}

// pushFrame pushes frame onto the DFS stack, spilling to stackHeap only past 257 frames.
//
// Takes frame (valueWalkFrame) which holds a pending window or saved depth.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:ensures self.stackLen+len(self.stackHeap) == old(self.stackLen)+old(len(self.stackHeap))+1 claim=P-VALUE-CODEC
//rocq:ensures self.stackLen >= 0 && self.stackLen <= valueWalkStackCap claim=P-VALUE-CODEC
//rocq:ensures self.stackHeap != nil ==> self.stackLen == 0 claim=P-VALUE-CODEC
func (v *ValueVerifier) pushFrame(frame valueWalkFrame) {
	if v.stackHeap != nil {
		v.stackHeap = append(v.stackHeap, frame)
		return
	}
	if v.stackLen < len(v.walkStack) {
		v.walkStack[v.stackLen] = frame
		v.stackLen++
		return
	}
	v.spillFrames(frame)
}

// spillFrames moves a full inline stack to retained storage and adds frame on top.
//
// Later pushes reuse this buffer until append needs to grow it again.
//
// Takes frame (valueWalkFrame) which did not fit in the inline stack.
//
//rocq:grows
//rocq:inline callers=(*ValueVerifier).pushFrame claim=P-PERF-INLINE
//rocq:requires self.stackLen == valueWalkStackCap && self.stackHeap == nil claim=P-VALUE-CODEC
//rocq:ensures self.stackLen == 0 && len(self.stackHeap) == valueWalkStackCap + 1 claim=P-VALUE-CODEC
func (v *ValueVerifier) spillFrames(frame valueWalkFrame) {
	v.stackHeap = make([]valueWalkFrame, valueWalkStackCap+1, valueWalkStackCap*2)
	copy(v.stackHeap, v.walkStack[:])
	v.stackHeap[valueWalkStackCap] = frame
	v.stackLen = 0
}

// popFrame pops the top frame from the DFS stack.
//
// Returns valueWalkFrame which holds the last window or depth saved.
// Returns bool which reports whether a frame was available.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures result.1 == (old(self.stackLen)+old(len(self.stackHeap)) != 0) claim=P-VALUE-CODEC
//rocq:ensures self.stackLen+len(self.stackHeap) == max(0,old(self.stackLen)+old(len(self.stackHeap))-1) claim=P-VALUE-CODEC
//rocq:ensures !result.1 ==> result.0.ref == 0 && result.0.next == 0 claim=P-VALUE-CODEC
func (v *ValueVerifier) popFrame() (valueWalkFrame, bool) {
	if v.stackHeap != nil {
		if len(v.stackHeap) == 0 {
			return valueWalkFrame{}, false
		}
		last := len(v.stackHeap) - 1
		frame := v.stackHeap[last]
		v.stackHeap = v.stackHeap[:last]
		return frame, true
	}
	if v.stackLen == 0 {
		return valueWalkFrame{}, false
	}
	v.stackLen--
	return v.walkStack[v.stackLen], true
}

// verifyNode validates one 16-byte ValueNode at zero-based index.
//
// Takes table (*ValueTable) which supplies slab bounds and key lookups.
// Takes index (uint32) which selects the zero-based node index.
// Takes maxSliceLength (uint32) which caps list and map lengths.
// Takes seenStrings ([]uint64) which optionally records referenced StringSlab entries.
//
// Returns error which reports the first structural violation in the node.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows seenStrings claim=P-PERF-ZEROALLOC
func (v *ValueVerifier) verifyNode(table *ValueTable, index uint32, maxSliceLength uint32, seenStrings []uint64) error {
	node := v.nodeAt(index)
	head := binary.LittleEndian.Uint64(node[:])
	if ValueKind(node[0]) == ValueTime {
		return verifyTimeNode(head)
	}
	if head&valueHeadPadMask != 0 {
		return ErrNonCanonical
	}
	switch ValueKind(node[0]) {
	case ValueNull:
		if binary.LittleEndian.Uint64(node[valuePayloadOffset:]) != 0 {
			return ErrNonCanonical
		}
		return nil
	case ValueBool:
		return verifyBoolNode(node)
	case ValueInt, ValueUint:
		return nil
	case ValueFloat:
		if !IsCanonicalF64Bits(binary.LittleEndian.Uint64(node[valuePayloadOffset:])) {
			return ErrInvalidValue
		}
		return nil
	case ValueString:
		if err := verifySingleRefPayload(node, table.StringCount); err != nil {
			return err
		}
		markSeenStringBit(seenStrings, binary.LittleEndian.Uint32(node[valuePayloadOffset:]))
		return nil
	case ValueBytes:
		return verifySingleRefPayload(node, table.BlobCount)
	case ValueList:
		return v.verifyListNode(node, maxSliceLength)
	case ValueMap:
		return v.verifyMapNode(table.StringCount, node, maxSliceLength, seenStrings)
	default:
		return ErrInvalidValue
	}
}

// verifyListNode checks list range bounds, length cap and unique child ownership.
//
// Takes node (*[ValueNodeStride]byte) which is the 16-byte list node.
// Takes maxSliceLength (uint32) which caps the element count.
//
// Returns error which reports bounds, limit or duplicate ownership errors.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (v *ValueVerifier) verifyListNode(node *[ValueNodeStride]byte, maxSliceLength uint32) error {
	start := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
	count := binary.LittleEndian.Uint32(node[valueSecondWordOffset:])
	if count > maxSliceLength {
		return ErrLimitExceeded
	}
	if count == 0 {
		if start != 0 {
			return ErrBoundsViolation
		}
		return nil
	}
	if uint64(start)+uint64(count) > uint64(v.nodeCount) {
		return ErrBoundsViolation
	}
	childOwned := v.childOwnedWords()
	for offset := range count {
		if !claimBit(childOwned, start+offset) {
			return ErrCycleOrDAGBomb
		}
	}
	return nil
}

// verifyMapNode checks map entry bounds, key sorting, value refs and that no other map
// uses the same entries or values.
//
// Because PWK1 StringSlab entries are strictly sorted in bytewise order (with 0 as ""),
// strictly increasing StringRef values are equivalent to strictly increasing UTF-8 keys.
//
// Takes stringCount (uint32) which gives the verified StringSlab entry count.
// Takes node (*[ValueNodeStride]byte) which is the 16-byte map node.
// Takes maxSliceLength (uint32) which caps the entry count.
// Takes seenStrings ([]uint64) which optionally records referenced StringSlab entries.
//
// Returns error which reports bounds, limit, sort, ref or ownership errors.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows seenStrings claim=P-PERF-ZEROALLOC
func (v *ValueVerifier) verifyMapNode(stringCount uint32, node *[ValueNodeStride]byte, maxSliceLength uint32, seenStrings []uint64) error {
	start := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
	count := binary.LittleEndian.Uint32(node[valueSecondWordOffset:])
	if count > maxSliceLength {
		return ErrLimitExceeded
	}
	if count == 0 {
		if start != 0 {
			return ErrBoundsViolation
		}
		return nil
	}
	endIndex := uint64(start) + uint64(count)
	if endIndex > uint64(v.mapEntryCount) {
		return ErrBoundsViolation
	}

	entries := v.mapEntries[uint64(start)<<valueMapEntryStrideShift : endIndex<<valueMapEntryStrideShift]
	owners := mapEntryOwners{entries: v.entryOwnedWords(), children: v.childOwnedWords()}
	var previousKeyRef uint32
	for offset := range count {
		keyRef, err := v.claimMapEntry(stringCount, entries, owners, start+offset, offset)
		if err != nil {
			return err
		}
		if offset > 0 && keyRef <= previousKeyRef {
			return ErrUnsorted
		}
		previousKeyRef = keyRef
		markSeenStringBit(seenStrings, keyRef)
	}
	return nil
}

// claimMapEntry checks one map entry and claims it and its value for a single parent.
//
// Takes stringCount (uint32) which gives the verified StringSlab entry count.
// Takes entries ([]byte) which borrows the map's entry range.
// Takes owners (mapEntryOwners) which holds the ownership bitsets, fetched once per map.
// Takes entryIndex (uint32) which is the zero-based index of the entry in the table.
// Takes offset (uint32) which selects the entry inside the map.
//
// Returns uint32 which is the entry's key reference.
// Returns error which reports out-of-range references or a second parent.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (v *ValueVerifier) claimMapEntry(stringCount uint32, entries []byte, owners mapEntryOwners, entryIndex, offset uint32) (uint32, error) {
	if !claimBit(owners.entries, entryIndex) {
		return 0, ErrCycleOrDAGBomb
	}
	entryOffset := uint64(offset) << valueMapEntryStrideShift
	entry := entries[entryOffset : entryOffset+uint64(ValueMapEntryStride)]
	keyRef := binary.LittleEndian.Uint32(entry)
	valueRef := binary.LittleEndian.Uint32(entry[valueMapValueOffset:])
	if keyRef > stringCount || valueRef > v.nodeCount {
		return 0, ErrBoundsViolation
	}
	if valueRef != 0 && !claimBit(owners.children, valueRef-1) {
		return 0, ErrCycleOrDAGBomb
	}
	return keyRef, nil
}

// walkSubtree traverses a dynamic value tree iteratively from rootRef.
//
// The root is a single node. A non-empty container replaces the active window with its
// children. A window is suspended only if more siblings follow.
//
// Takes rootRef (uint32) which is a 1-based node index.
// Takes blobCursor (uint64) which tracks sequential BlobSlab claims.
// Takes trackBlobs (bool) which enables sequential blob cursor enforcement when true.
//
// Returns uint64 which is the updated blob cursor.
// Returns error which reports cycles, multiple owners, blob order, exceeded depth or a
// lost sibling window.
//
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
func (v *ValueVerifier) walkSubtree(rootRef uint32, blobCursor uint64, trackBlobs bool) (uint64, error) {
	visited := v.visitedWords()
	if !claimBit(visited, rootRef-1) {
		return blobCursor, ErrCycleOrDAGBomb
	}
	v.stackLen = 0
	v.stackHeap = v.stackHeap[:0]

	current := valueWalkWindow{
		valueWalkFrame: valueWalkFrame{ref: 0, next: rootRef - 1},
		end:            rootRef, depth: 1, saved: 0, mapped: false,
	}
	for current.next != current.end || current.saved != 0 {
		if current.next == current.end && !v.resumeWindow(&current) {
			return blobCursor, ErrInvalidValue
		}
		ref := v.nextChild(&current)
		if ref == 0 {
			continue
		}

		node := v.nodeAt(ref - 1)
		var err error
		switch ValueKind(node[0]) {
		case ValueBytes:
			if trackBlobs {
				blobCursor, err = v.claimBlobNode(node, blobCursor)
			}
		case ValueList, ValueMap:
			err = v.openWindow(&current, node, ref, visited)
		default:
			continue
		}
		if err != nil {
			return blobCursor, err
		}
	}
	return blobCursor, nil
}

// resumeWindow replaces a finished window with the nearest suspended one.
//
// A saved depth promises a suspended window. If none is left, the walk has lost siblings
// that nobody checked, so the values must not pass as verified.
//
// Takes current (*valueWalkWindow) which is a finished window with a saved depth.
//
// Returns bool which is false when no suspended window is left.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows current claim=P-VALUE-CODEC
func (v *ValueVerifier) resumeWindow(current *valueWalkWindow) bool {
	current.depth = current.saved
	current.valueWalkFrame, current.end, current.mapped, current.saved = v.nextFrame(current.saved - 1)
	return current.ref != 0
}

// nextChild consumes one slot of the active window.
//
// List slots always have their own node, but a null map entry has none.
//
// Takes current (*valueWalkWindow) which has at least one slot left.
//
// Returns uint32 which is the child's 1-based reference, or zero for a null map entry.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline callers=(*ValueVerifier).walkSubtree claim=P-PERF-INLINE
//rocq:borrows current claim=P-VALUE-CODEC
func (v *ValueVerifier) nextChild(current *valueWalkWindow) uint32 {
	index := current.next
	current.next++
	if current.mapped {
		return v.mapChild(index)
	}
	return index + 1
}

// openWindow makes the children of one container the active window.
//
// It claims the whole child range before it suspends any siblings. Empty containers leave
// the active window unchanged.
//
// Takes current (*valueWalkWindow) which is the active window to replace.
// Takes node (*[ValueNodeStride]byte) which is the 16-byte list or map node.
// Takes parent (uint32) which is the container's 1-based reference.
// Takes visited ([]uint64) which holds one bit per visited node.
//
// Returns error which reports exceeded depth or a child that was already visited.
//
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:borrows current claim=P-VALUE-CODEC
//rocq:borrows visited claim=P-VALUE-CODEC
func (v *ValueVerifier) openWindow(current *valueWalkWindow, node *[ValueNodeStride]byte, parent uint32, visited []uint64) error {
	count := binary.LittleEndian.Uint32(node[valueSecondWordOffset:])
	if count == 0 {
		return nil
	}
	start := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
	mapped := ValueKind(node[0]) == ValueMap
	if err := v.claimChildren(visited, start, count, current.depth, mapped); err != nil {
		return err
	}
	if current.next != current.end {
		v.saveFrame(current.valueWalkFrame, current.depth, current.saved)
		current.saved = current.depth
	}
	current.depth++
	current.valueWalkFrame = valueWalkFrame{ref: parent, next: start}
	current.end = start + count
	current.mapped = mapped
	return nil
}

// claimBlobNode validates a ValueBytes reference against the frame's sequential blob
// cursor.
//
// Takes node (*[ValueNodeStride]byte) which is the 16-byte ValueBytes node.
// Takes blobCursor (uint64) which holds the last claimed BlobRef.
//
// Returns uint64 which is the updated blob cursor.
// Returns error which reports out-of-order or out-of-bounds blob references.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows node claim=P-VALUE-CODEC
func (v *ValueVerifier) claimBlobNode(node *[ValueNodeStride]byte, blobCursor uint64) (uint64, error) {
	blobRef := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
	if blobRef == 0 {
		return blobCursor, nil
	}
	if blobRef > v.blobCount {
		return blobCursor, ErrBoundsViolation
	}
	if uint64(blobRef) != blobCursor+1 {
		if v.strict || uint64(blobRef) <= blobCursor {
			return blobCursor, ErrNonCanonical
		}
	}
	return uint64(blobRef), nil
}

// claimChildren marks every child of one container as visited, from last to first.
//
// All children are claimed before the walk visits the first one. A null value takes up a
// slot in a list. A null map entry has no child and adds no depth.
//
// Takes visited ([]uint64) which holds one bit per visited node.
// Takes start (uint32) which is the first list slot or map entry index.
// Takes count (uint32) which gives the number of slots or entries.
// Takes depth (uint32) which is the container's own nesting depth.
// Takes mapped (bool) which selects map entries when true and list slots when false.
//
// Returns error which reports exceeded depth or a child that was already visited.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows visited claim=P-VALUE-CODEC
func (v *ValueVerifier) claimChildren(visited []uint64, start, count, depth uint32, mapped bool) error {
	for offset := count; offset > 0; offset-- {
		child := start + offset
		if mapped {
			child = v.mapChild(child - 1)
			if child == 0 {
				continue
			}
		}
		if depth >= v.maxDepth {
			return ErrLimitExceeded
		}
		if !claimBit(visited, child-1) {
			return ErrCycleOrDAGBomb
		}
	}
	return nil
}

// mapChild reads the child reference at a previously verified map entry.
//
// Takes slot (uint32) which is the zero-based map entry index.
//
// Returns uint32 which is the child's 1-based reference, or zero for a null value.
//
//rocq:inline callers=(*ValueVerifier).claimChildren,(*ValueVerifier).nextChild claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (v *ValueVerifier) mapChild(slot uint32) uint32 {
	offset := uint64(slot) << valueMapEntryStrideShift
	entry := v.mapEntries[offset : offset+uint64(ValueMapEntryStride)]
	return binary.LittleEndian.Uint32(entry[valueMapValueOffset:])
}

// nextFrame removes the nearest pending sibling window from the stack.
//
// The parent node supplies the end index and kind. A depth marker replaces the default
// depth of the next enclosing window.
//
// Takes saved (uint32) which is the default depth of the next enclosing window.
//
// Returns valueWalkFrame which is the pending window, or zero when the stack is empty.
// Returns uint32 which is the index after the last slot of the window.
// Returns bool which reports whether the window covers map entries.
// Returns uint32 which is the depth of the next enclosing window.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures (result.0.ref == 0) == (old(self.stackLen)+old(len(self.stackHeap)) == 0) claim=P-VALUE-CODEC
//rocq:ensures result.0.ref == 0 ==> result.1 == 0 && !result.2 && result.3 == 0 claim=P-VALUE-CODEC
//rocq:ensures result.0.ref != 0 ==> result.0.next < result.1 && result.0.ref <= self.nodeCount claim=P-VALUE-CODEC
//rocq:ensures result.2 ==> result.1 <= self.mapEntryCount claim=P-VALUE-CODEC
//rocq:ensures !result.2 ==> result.1 <= self.nodeCount claim=P-VALUE-CODEC
func (v *ValueVerifier) nextFrame(saved uint32) (valueWalkFrame, uint32, bool, uint32) {
	for {
		frame, ok := v.popFrame()
		if !ok {
			return valueWalkFrame{}, 0, false, 0
		}
		if frame.ref == 0 {
			saved = frame.next
			continue
		}
		node := v.nodeAt(frame.ref - 1)
		end := binary.LittleEndian.Uint32(node[valuePayloadOffset:]) + binary.LittleEndian.Uint32(node[valueSecondWordOffset:])
		return frame, end, ValueKind(node[0]) == ValueMap, saved
	}
}

// nodeAt selects a complete node in a section whose length Init checked.
//
// Takes index (uint32) which is the zero-based node index, below nodeCount.
//
// Returns *[ValueNodeStride]byte which borrows the 16-byte node.
//
//rocq:inline callers=(*ValueVerifier).verifyNode,(*ValueVerifier).walkSubtree,(*ValueVerifier).nextFrame claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (v *ValueVerifier) nodeAt(index uint32) *[ValueNodeStride]byte {
	offset := uint64(index) << valueNodeStrideShift
	return (*[ValueNodeStride]byte)(v.nodes[offset : offset+uint64(ValueNodeStride)])
}

// saveFrame pushes the pending siblings of one window onto the stack.
//
// Adjacent saved windows differ in depth by one. A path that skipped levels needs just
// one extra slot for the previous depth, so long single-child paths use no extra stack.
//
// Takes frame (valueWalkFrame) which holds the parent and the next sibling.
// Takes depth (uint32) which is the nesting depth of the siblings.
// Takes saved (uint32) which is the depth of the previous saved window, or zero.
//
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:ensures uint64(depth) <= uint64(saved)+1 ==> self.stackLen+len(self.stackHeap) == old(self.stackLen)+old(len(self.stackHeap))+1 claim=P-VALUE-CODEC
//rocq:ensures uint64(depth) > uint64(saved)+1 ==> self.stackLen+len(self.stackHeap) == old(self.stackLen)+old(len(self.stackHeap))+2 claim=P-VALUE-CODEC
func (v *ValueVerifier) saveFrame(frame valueWalkFrame, depth, saved uint32) {
	pair := [2]valueWalkFrame{frame, {ref: 0, next: saved}}
	frames := pair[:1]
	if uint64(depth) > uint64(saved)+1 {
		frames = pair[:]
	}
	for _, pending := range frames {
		v.pushFrame(pending)
	}
}

// CollectValue walks value during the encode collect pass, interning strings, counting
// nodes/entries/blobs and enforcing VerifyLimits.
//
// Takes value (Value) which supplies the dynamic value to measure.
// Takes strings (*StringTable) which interns UTF-8 strings and map keys.
// Takes counts (*ValueCounts) which accumulates node, map entry and blob totals.
// Takes limits (*VerifyLimits) which supplies MaxDepth, MaxSliceLength and
// MaxRecordsTotal.
//
// Each dynamic value counts its own depth from 1, as ValueVerifier does. Invalid UTF-8 is
// not checked here: the StringTable policy and WriteSlab handle it.
//
// Returns error which reports invalid kinds, counter overflow or limit violations.
//
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-ZEROALLOC
//rocq:generator *ValueCounts generateCodecCounts inputs=all
//rocq:generator *StringTable generateCodecStrings inputs=all
//rocq:ensures counts.Nodes >= old(counts.Nodes) && counts.MapEntries >= old(counts.MapEntries) claim=P-VALUE-CODEC
//rocq:ensures counts.Blobs >= old(counts.Blobs) && counts.BlobBytes >= old(counts.BlobBytes) claim=P-VALUE-CODEC
//rocq:ensures value.kind == ValueNull ==> result == nil && counts.Nodes == old(counts.Nodes) && counts.MapEntries == old(counts.MapEntries) claim=P-VALUE-CODEC
//rocq:ensures result == nil && value.kind != ValueNull ==> counts.Nodes > old(counts.Nodes) claim=P-VALUE-CODEC
func CollectValue(value Value, strings *StringTable, counts *ValueCounts, limits *VerifyLimits) error {
	if value.kind == ValueNull {
		return nil
	}
	effective := effectiveLimits(limits)
	return collectValueNode(value, strings, counts, effective, 1, true)
}

// collectValueNode recursively measures one value node and its descendants.
//
// Takes value (Value) which supplies the node to measure.
// Takes strings (*StringTable) which interns UTF-8 strings and map keys.
// Takes counts (*ValueCounts) which accumulates totals.
// Takes limits (VerifyLimits) which supplies effective resource bounds.
// Takes depth (uint32) which tracks current tree depth.
// Takes countSelf (bool) which increments counts.Nodes when true (false for list slots).
//
// Returns error which reports invalid data or a limit violation.
//
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-ZEROALLOC
//rocq:generator *ValueCounts generateCodecCounts inputs=all
//rocq:generator *StringTable generateCodecStrings inputs=all
//rocq:generator VerifyLimits generateCodecLimits
//rocq:ensures counts.Nodes >= old(counts.Nodes) && counts.MapEntries >= old(counts.MapEntries) claim=P-VALUE-CODEC
//rocq:ensures counts.Blobs >= old(counts.Blobs) && counts.BlobBytes >= old(counts.BlobBytes) claim=P-VALUE-CODEC
//rocq:ensures depth > limits.MaxDepth ==> result != nil && counts.Nodes == old(counts.Nodes) claim=P-VALUE-CODEC
//rocq:ensures result == nil && countSelf ==> counts.Nodes > old(counts.Nodes) claim=P-VALUE-CODEC
func collectValueNode(
	value Value,
	strings *StringTable,
	counts *ValueCounts,
	limits VerifyLimits,
	depth uint32,
	countSelf bool,
) error {
	if depth > limits.MaxDepth {
		return ErrLimitExceeded
	}
	if countSelf {
		var ok bool
		counts.Nodes, ok = addValueRecords(counts.Nodes, counts.MapEntries, 1, limits.MaxRecordsTotal)
		if !ok {
			return ErrLimitExceeded
		}
	}
	switch value.kind {
	case ValueNull, ValueBool, ValueInt, ValueUint, ValueFloat:
		return nil
	case ValueTime:
		if !validValueTimeOffset(value.offset) {
			return ErrInvalidValue
		}
		return nil
	case ValueString:
		return collectValueString(value.text, strings, limits.MaxStringBytes)
	case ValueBytes:
		return collectValueBytes(value.bytes, counts, limits.MaxBlobBytes)
	case ValueList:
		return collectValueList(value.list, strings, counts, limits, depth)
	case ValueMap:
		return collectValueMap(value.entries, strings, counts, limits, depth)
	default:
		return ErrInvalidValue
	}
}

// collectValueString validates and interns one non-empty string payload.
//
// Takes text (string) which supplies the string to intern.
// Takes strings (*StringTable) which receives non-empty strings.
// Takes maxStringBytes (uint32) which caps string length.
//
// Returns error which reports size limit violations.
//
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-ZEROALLOC
//rocq:generator *StringTable generateCodecStrings inputs=all
//rocq:ensures (result == nil) == (uint64(len(text)) <= uint64(maxStringBytes)) claim=P-VALUE-CODEC
func collectValueString(text string, strings *StringTable, maxStringBytes uint32) error {
	if uint64(len(text)) > uint64(maxStringBytes) {
		return ErrLimitExceeded
	}
	if text == "" {
		return nil
	}
	strings.Intern(text)
	return nil
}

// collectValueMapKey validates and interns one non-empty map key without replacing UTF-8.
//
// Takes key (string) which supplies the map key to intern.
// Takes strings (*StringTable) which receives non-empty keys.
// Takes maxStringBytes (uint32) which caps key length.
//
// Returns error which reports size limit violations.
//
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:generator *StringTable generateCodecStrings inputs=all
//rocq:ensures (result == nil) == (uint64(len(key)) <= uint64(maxStringBytes)) claim=P-VALUE-CODEC
func collectValueMapKey(key string, strings *StringTable, maxStringBytes uint32) error {
	if uint64(len(key)) > uint64(maxStringBytes) {
		return ErrLimitExceeded
	}
	if key == "" {
		return nil
	}
	strings.InternKey(key)
	return nil
}

// collectValueBytes validates and counts one non-empty byte slice payload.
//
// Takes data ([]byte) which supplies the blob payload.
// Takes counts (*ValueCounts) which records blob count and bytes.
// Takes maxBlobBytes (uint32) which caps blob length.
//
// Returns error which reports size limit violations.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows data claim=P-PERF-ZEROALLOC
//rocq:generator *ValueCounts generateCodecCounts inputs=all
//rocq:ensures len(data) == 0 ==> result == nil && counts.Blobs == old(counts.Blobs) && counts.BlobBytes == old(counts.BlobBytes) claim=P-VALUE-CODEC
//rocq:ensures uint64(len(data)) > uint64(maxBlobBytes) ==> result != nil claim=P-VALUE-CODEC
//rocq:ensures len(data) > 0 && old(counts.Blobs) == math.MaxUint64 ==> result != nil claim=P-VALUE-CODEC
//rocq:ensures uint64(len(data)) > math.MaxUint64-old(counts.BlobBytes) ==> result != nil claim=P-VALUE-CODEC
//rocq:ensures result != nil ==> counts.Blobs == old(counts.Blobs) && counts.BlobBytes == old(counts.BlobBytes) claim=P-VALUE-CODEC
//rocq:ensures result == nil && len(data) > 0 ==> counts.Blobs == old(counts.Blobs)+1 && counts.BlobBytes == old(counts.BlobBytes)+uint64(len(data)) claim=P-VALUE-CODEC
func collectValueBytes(data []byte, counts *ValueCounts, maxBlobBytes uint32) error {
	if uint64(len(data)) > uint64(maxBlobBytes) {
		return ErrLimitExceeded
	}
	if len(data) == 0 {
		return nil
	}
	if counts.Blobs == math.MaxUint64 || uint64(len(data)) > math.MaxUint64-counts.BlobBytes {
		return ErrLimitExceeded
	}
	counts.Blobs++
	counts.BlobBytes += uint64(len(data))
	return nil
}

// collectValueList reserves contiguous child node counts and measures each element.
//
// Takes items ([]Value) which supplies list elements.
// Takes strings (*StringTable) which interns nested strings.
// Takes counts (*ValueCounts) which accumulates totals.
// Takes limits (VerifyLimits) which supplies effective resource bounds.
// Takes depth (uint32) which gives the list's own depth.
//
// Returns error which reports limit or child errors.
//
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:generator *ValueCounts generateCodecCounts inputs=all
//rocq:generator *StringTable generateCodecStrings inputs=all
//rocq:generator []Value generateConversionList inputs=all
//rocq:generator VerifyLimits generateCodecLimits
//rocq:ensures counts.Nodes >= old(counts.Nodes) && counts.MapEntries >= old(counts.MapEntries) claim=P-VALUE-CODEC
//rocq:ensures counts.Blobs >= old(counts.Blobs) && counts.BlobBytes >= old(counts.BlobBytes) claim=P-VALUE-CODEC
//rocq:ensures uint64(len(items)) > uint64(limits.MaxSliceLength) ==> result != nil && counts.Nodes == old(counts.Nodes) claim=P-VALUE-CODEC
//rocq:ensures result == nil ==> counts.Nodes >= old(counts.Nodes)+uint64(len(items)) claim=P-VALUE-CODEC
func collectValueList(
	items []Value,
	strings *StringTable,
	counts *ValueCounts,
	limits VerifyLimits,
	depth uint32,
) error {
	if uint64(len(items)) > uint64(limits.MaxSliceLength) {
		return ErrLimitExceeded
	}
	var ok bool
	counts.Nodes, ok = addValueRecords(counts.Nodes, counts.MapEntries, uint64(len(items)), limits.MaxRecordsTotal)
	if !ok {
		return ErrLimitExceeded
	}
	for index := range items {
		if err := collectValueNode(items[index], strings, counts, limits, depth+1, false); err != nil {
			return err
		}
	}
	return nil
}

// collectValueMap counts map entries, interns keys and measures non-null values.
//
// Takes entries (map[string]Value) which supplies map entries.
// Takes strings (*StringTable) which interns keys and nested strings.
// Takes counts (*ValueCounts) which accumulates totals.
// Takes limits (VerifyLimits) which supplies effective resource bounds.
// Takes depth (uint32) which gives the map's own depth.
//
// Returns error which reports limit or child errors.
//
//rocq:allocates 0 except=growth via=(*StringTable).replaceInvalidUTF8 claim=P-PERF-ZEROALLOC
//rocq:generator *ValueCounts generateCodecCounts inputs=all
//rocq:generator *StringTable generateCodecStrings inputs=all
//rocq:generator VerifyLimits generateCodecLimits
//rocq:ensures counts.Nodes >= old(counts.Nodes) && counts.MapEntries >= old(counts.MapEntries) claim=P-VALUE-CODEC
//rocq:ensures counts.Blobs >= old(counts.Blobs) && counts.BlobBytes >= old(counts.BlobBytes) claim=P-VALUE-CODEC
//rocq:ensures uint64(len(entries)) > uint64(limits.MaxSliceLength) ==> result != nil && counts.MapEntries == old(counts.MapEntries) claim=P-VALUE-CODEC
//rocq:ensures result == nil ==> counts.MapEntries >= old(counts.MapEntries)+uint64(len(entries)) claim=P-VALUE-CODEC
func collectValueMap(
	entries map[string]Value,
	strings *StringTable,
	counts *ValueCounts,
	limits VerifyLimits,
	depth uint32,
) error {
	if uint64(len(entries)) > uint64(limits.MaxSliceLength) {
		return ErrLimitExceeded
	}
	var ok bool
	counts.MapEntries, ok = addValueRecords(counts.MapEntries, counts.Nodes, uint64(len(entries)), limits.MaxRecordsTotal)
	if !ok {
		return ErrLimitExceeded
	}
	for key, item := range entries {
		if err := collectValueMapKey(key, strings, limits.MaxStringBytes); err != nil {
			return err
		}
		if item.kind == ValueNull {
			continue
		}
		if err := collectValueNode(item, strings, counts, limits, depth+1, true); err != nil {
			return err
		}
	}
	return nil
}

// verifyTimeNode checks a ValueTime node's padding before validating its zone offset.
//
// Every signed 64-bit nanosecond count represents a valid instant.
//
// Takes head (uint64) which holds the first eight bytes of the node.
//
// Returns error which is ErrNonCanonical for non-zero padding in bytes 1 to 3 or
// ErrInvalidValue for an offset outside the allowed range.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-VALUE-CODEC
//rocq:ensures head & valueTimeHeadPadMask != 0 ==> result != nil claim=P-VALUE-CODEC
//rocq:ensures head & valueTimeHeadPadMask == 0 ==> (result == nil) == (int32(head>>uint32Shift) >= -MaxValueTimeOffset && int32(head>>uint32Shift) <= MaxValueTimeOffset) claim=P-VALUE-CODEC
func verifyTimeNode(head uint64) error {
	if head&valueTimeHeadPadMask != 0 {
		return ErrNonCanonical
	}
	//nolint:gosec // The cast preserves the two's complement bits.
	if !validValueTimeOffset(int32(head >> uint32Shift)) {
		return ErrInvalidValue
	}
	return nil
}

// verifyBoolNode checks that a ValueBool node holds 0 or 1 with zero trailing padding.
//
// Takes node (*[ValueNodeStride]byte) which is the 16-byte ValueBool node.
//
// Returns error which reports invalid boolean bytes or non-zero padding.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows node claim=P-VALUE-CODEC
func verifyBoolNode(node *[ValueNodeStride]byte) error {
	payload := binary.LittleEndian.Uint64(node[valuePayloadOffset:])
	if payload <= 1 {
		return nil
	}
	if node[valuePayloadOffset] > 1 {
		return ErrInvalidValue
	}
	return ErrNonCanonical
}

// verifySingleRefPayload checks a 4-byte reference in bytes [8..12) and zero padding in
// bytes [12..16).
//
// Takes node (*[ValueNodeStride]byte) which is the 16-byte value node.
// Takes maxRef (uint32) which gives the maximum valid 1-based reference.
//
// Returns error which reports non-zero padding or out-of-range references.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows node claim=P-VALUE-CODEC
func verifySingleRefPayload(node *[ValueNodeStride]byte, maxRef uint32) error {
	if binary.LittleEndian.Uint32(node[valueSecondWordOffset:]) != 0 {
		return ErrNonCanonical
	}
	if binary.LittleEndian.Uint32(node[valuePayloadOffset:]) > maxRef {
		return ErrBoundsViolation
	}
	return nil
}

// effectiveLimits returns *limits when non-nil or DefaultVerifyLimits() otherwise.
//
// Takes limits (*VerifyLimits) which supplies caller-provided limits or nil.
//
// Returns VerifyLimits which holds non-zero effective bounds.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures result.MaxDepth != 0 && result.MaxSliceLength != 0 && result.MaxRecordsTotal != 0 claim=P-VALUE-CODEC
//rocq:ensures result.MaxStringBytes != 0 && result.MaxBlobBytes != 0 claim=P-VALUE-CODEC
func effectiveLimits(limits *VerifyLimits) VerifyLimits {
	if limits == nil {
		return DefaultVerifyLimits()
	}
	return limits.normalised()
}

// claimBit sets bit index in words and returns false if it was already set.
//
// Takes words ([]uint64) which stores the packed bitset.
// Takes index (uint32) which selects the zero-based bit.
//
// Returns bool which is true on the first claim and false on duplicates.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows words claim=P-PERF-ZEROALLOC
//rocq:generator []uint64 generateCodecWords inputs=all
//rocq:generator uint32 generateCodecBit inputs=all
//rocq:ensures result == ((old(words[index >> verifyBitsetShift]) & (uint64(1) << (index & verifyBitsetMask))) == 0) claim=P-PERF-BITSET
//rocq:ensures words[index >> verifyBitsetShift] == (old(words[index >> verifyBitsetShift]) | (uint64(1) << (index & verifyBitsetMask))) claim=P-PERF-BITSET
//rocq:ensures forall i in [0,len(words)): i != int(index >> verifyBitsetShift) ==> words[i] == old(words[i]) claim=P-PERF-BITSET
func claimBit(words []uint64, index uint32) bool {
	word := index >> verifyBitsetShift
	mask := uint64(1) << (index & verifyBitsetMask)
	if words[word]&mask != 0 {
		return false
	}
	words[word] |= mask
	return true
}

// markSeenStringBit sets the bit for a 1-based StringRef in seen when non-nil and in
// range.
//
// Takes seen ([]uint64) which tracks referenced StringSlab entries with 1-based bits.
// Takes stringRef (uint32) which is 0 for empty or a 1-based string reference.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:borrows seen claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-VALUE-CODEC
//rocq:ensures stringRef == 0 ==> (forall i in [0,len(seen)): seen[i] == old(seen[i])) claim=P-PERF-BITSET
//rocq:ensures int(stringRef >> verifyBitsetShift) >= len(seen) ==> (forall i in [0,len(seen)): seen[i] == old(seen[i])) claim=P-PERF-BITSET
//rocq:ensures forall i in [0,len(seen)): i != int(stringRef >> verifyBitsetShift) ==> seen[i] == old(seen[i]) claim=P-PERF-BITSET
//rocq:ensures forall i in [0,len(seen)): stringRef != 0 && i == int(stringRef >> verifyBitsetShift) ==> seen[i] == (old(seen[i]) | (uint64(1) << (stringRef & verifyBitsetMask))) claim=P-PERF-BITSET
func markSeenStringBit(seen []uint64, stringRef uint32) {
	if stringRef == 0 || len(seen) == 0 {
		return
	}
	word := int(stringRef >> verifyBitsetShift)
	if word >= 0 && word < len(seen) {
		seen[word] |= uint64(1) << (stringRef & verifyBitsetMask)
	}
}

// testBit reports whether bit index is set in words.
//
// Takes words ([]uint64) which stores the packed bitset.
// Takes index (uint32) which selects the zero-based bit.
//
// Returns bool which reports whether the bit is set.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows words claim=P-PERF-ZEROALLOC
//rocq:generator []uint64 generateCodecWords inputs=all
//rocq:generator uint32 generateCodecBit inputs=all
//rocq:ensures result == ((old(words[index >> verifyBitsetShift]) & (uint64(1) << (index & verifyBitsetMask))) != 0) claim=P-PERF-BITSET
func testBit(words []uint64, index uint32) bool {
	word := index >> verifyBitsetShift
	mask := uint64(1) << (index & verifyBitsetMask)
	return words[word]&mask != 0
}

// checkAllBitsSet verifies that bits [0, count) are all set in words, returning
// missingErr when any bit is clear.
//
// Takes words ([]uint64) which stores the packed bitset.
// Takes count (uint32) which specifies the number of leading bits to check.
// Takes missingErr (error) which is returned when any bit is zero.
//
// Returns error which is nil when all count bits are set, or missingErr otherwise.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows words claim=P-PERF-ZEROALLOC
//rocq:generator []uint64 generateCodecWords inputs=all
//rocq:generator uint32 generateCodecBit inputs=all
//rocq:ensures count == 0 ==> result == nil claim=P-PERF-BITSET
//rocq:ensures missingErr == nil ==> result == nil claim=P-PERF-BITSET
//rocq:ensures result != nil ==> count > 0 && missingErr != nil claim=P-PERF-BITSET
func checkAllBitsSet(words []uint64, count uint32, missingErr error) error {
	fullWords := count >> verifyBitsetShift
	for index := range fullWords {
		if words[index] != math.MaxUint64 {
			return missingErr
		}
	}
	if remainder := count & verifyBitsetMask; remainder > 0 {
		mask := (uint64(1) << remainder) - 1
		if words[fullWords]&mask != mask {
			return missingErr
		}
	}
	return nil
}

// writeValueBytesPayload appends data to blobs and writes its BlobRef into destination.
//
// Takes destination (*[ValueNodeStride]byte) which is the 16-byte node.
// Takes data ([]byte) which supplies the blob payload.
// Takes blobs (*BlobWriter) which appends non-empty payloads into BlobSlab.
//
// Returns error which reports any BlobWriter error.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows destination claim=P-VALUE-CODEC
//rocq:borrows data claim=P-PERF-ZEROALLOC
func writeValueBytesPayload(destination *[ValueNodeStride]byte, data []byte, blobs *BlobWriter) error {
	if len(data) == 0 {
		binary.LittleEndian.PutUint64(destination[valuePayloadOffset:], 0)
		return nil
	}
	if blobs == nil {
		return ErrBoundsViolation
	}
	ref := blobs.Append(data)
	binary.LittleEndian.PutUint64(destination[valuePayloadOffset:], uint64(ref))
	return blobs.Err()
}

// lookupFinalisedString finds the 1-based sorted slab rank of text in a finalised
// StringTable without mutating table state.
//
// Takes table (*StringTable) which holds sorted finalised strings.
// Takes text (string) which specifies the non-empty string to find.
//
// Returns uint32 which is the 1-based sorted slab rank, or 0 if absent.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func lookupFinalisedString(table *StringTable, text string) uint32 {
	if table == nil || len(text) == 0 {
		return 0
	}
	if !table.spilled {
		return searchStringEntries(table.inline[:min(table.inlineLength, inlineStringCapacity)], text)
	}
	if len(table.sortedKeys) > 0 {
		return searchSortedKeys(table.list, table.sortedKeys, text)
	}
	return searchStringEntries(table.list, text)
}

// searchStringEntries locates text in sorted stringEntry slice by binary search.
//
// Takes entries ([]stringEntry) which holds strictly sorted entries.
// Takes text (string) which specifies the string to find.
//
// Returns uint32 which is the 1-based rank, or 0 if absent.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func searchStringEntries(entries []stringEntry, text string) uint32 {
	low, high := 0, len(entries)
	for low < high {
		middle := int(uint(low+high) >> 1)
		if entries[middle].text < text {
			low = middle + 1
		} else {
			high = middle
		}
	}
	if low < len(entries) && entries[low].text == text {
		return uint32(low + 1)
	}
	return 0
}

// searchSortedKeys locates text in list indexed by sortedKeys by binary search.
//
// Takes list ([]stringEntry) which holds entries in first-seen order.
// Takes keys ([]stringSortKey) which indexes list in strictly sorted order.
// Takes text (string) which specifies the string to find.
//
// Returns uint32 which is the 1-based rank, or 0 if absent.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func searchSortedKeys(list []stringEntry, keys []stringSortKey, text string) uint32 {
	low, high := 0, len(keys)
	for low < high {
		middle := int(uint(low+high) >> 1)
		if list[keys[middle].ref].text < text {
			low = middle + 1
		} else {
			high = middle
		}
	}
	if low < len(keys) && list[keys[low].ref].text == text {
		return uint32(low + 1)
	}
	return 0
}

// reuseBitset returns a cleared bitset of words words, reusing words' storage when it is
// large enough.
//
// Takes bitset ([]uint64) which may hold storage from an earlier run.
// Takes words (int) which gives the needed word count.
//
// Returns []uint64 which is cleared and has length words.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:generator int generateCodecBitsetSize inputs=all
//rocq:ensures len(result) == words claim=P-PERF-BITSET
//rocq:ensures forall i in [0,len(result)): result[i] == 0 claim=P-PERF-BITSET
func reuseBitset(bitset []uint64, words int) []uint64 {
	if cap(bitset) < words {
		return growValueBitset(words)
	}
	bitset = bitset[:words]
	clear(bitset)
	return bitset
}

// growValueBitset supplies zeroed words when the retained bitmap is too small.
//
// Takes words (int) which gives the needed word count.
//
// Returns []uint64 which is cleared and has length words.
//
//rocq:grows
//rocq:inline callers=reuseBitset claim=P-PERF-INLINE
//rocq:requires words > 0 claim=P-PERF-BITSET
//rocq:generator int generateCodecBitsetSize inputs=all
//rocq:ensures len(result) == words && (forall i in [0,len(result)): result[i] == 0) claim=P-PERF-BITSET
func growValueBitset(words int) []uint64 { return make([]uint64, words) }

// valueSlotEnd checks that count slots from start fit in a section.
//
// The end must also fit in the 32-bit reference range.
//
// Takes start (uint32) which is the first free slot.
// Takes count (uint64) which gives the number of slots to reserve.
// Takes available (uint64) which gives the number of slots in the section.
//
// Returns uint32 which is the slot after the reservation, or zero if it does not fit.
// Returns bool which reports whether the reservation fits.
//
//rocq:inline callers=(*ValueWriter).writeListPayload,(*ValueWriter).writeMapPayload claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-VALUE-CODEC
//rocq:ensures result.1 == (count <= math.MaxUint32-uint64(start) && uint64(start)+count <= available) claim=P-VALUE-CODEC
//rocq:ensures result.1 ==> uint64(result.0) == uint64(start)+count claim=P-VALUE-CODEC
//rocq:ensures !result.1 ==> result.0 == 0 claim=P-VALUE-CODEC
func valueSlotEnd(start uint32, count, available uint64) (uint32, bool) {
	end := uint64(start) + count
	if end < uint64(start) || end > math.MaxUint32 || end > available {
		return 0, false
	}
	return uint32(end), true
}

// addValueRecords counts nodes and map entries against their shared limit.
//
// The new total is returned even if it is above the limit. A total that does not fit in
// 64 bits leaves used unchanged.
//
// Takes used (uint64) which is the current count of the records to add.
// Takes other (uint64) which is the current count of the other record kind.
// Takes count (uint64) which gives the number of records to add.
// Takes limit (uint64) which caps both counts together.
//
// Returns uint64 which is the new count of used records.
// Returns bool which reports whether both counts fit in the limit.
//
//rocq:inline callers=collectValueNode,collectValueList,collectValueMap claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-VALUE-CODEC
//rocq:ensures result.1 == (used <= limit && other <= limit-used && count <= limit-used-other) claim=P-VALUE-CODEC
//rocq:ensures count <= math.MaxUint64-used ==> result.0 == used+count claim=P-VALUE-CODEC
//rocq:ensures count > math.MaxUint64-used ==> !result.1 && result.0 == used claim=P-VALUE-CODEC
func addValueRecords(used, other, count, limit uint64) (uint64, bool) {
	if count > math.MaxUint64-used {
		return used, false
	}
	next := used + count
	return next, next <= limit && other <= limit-next
}
