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

	// valueWalkStackCap sizes the stack-allocated DFS stack. The stack holds every child
	// that is waiting to be visited, not one frame per level, so wide trees move to the heap
	// sooner than deep ones.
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
func (w *ValueWriter) Write(value Value, blobs *BlobWriter) (uint32, error) {
	if value.kind == ValueNull {
		return 0, nil
	}
	slot := w.NextNode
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
func (w *ValueWriter) writeIntoSlot(slot uint32, value Value, blobs *BlobWriter) error {
	offset := uint64(slot) << valueNodeStrideShift
	if offset+uint64(ValueNodeStride) > uint64(len(w.Nodes)) {
		return ErrBoundsViolation
	}
	destination := w.Nodes[offset : offset+uint64(ValueNodeStride)]
	binary.LittleEndian.PutUint64(destination, uint64(value.kind))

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
// Takes destination ([]byte) which is the 16-byte node slice.
// Takes text (string) which supplies the string value.
//
// Returns error which wraps ErrInvalidValue when CollectValue did not intern text.
func (w *ValueWriter) writeStringPayload(destination []byte, text string) error {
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
// Takes destination ([]byte) which is the 16-byte list node slice.
// Takes items ([]Value) which supplies the list elements.
// Takes blobs (*BlobWriter) which appends non-empty payloads into BlobSlab.
//
// Returns error which reports bounds or child encoding errors.
func (w *ValueWriter) writeListPayload(destination []byte, items []Value, blobs *BlobWriter) error {
	if len(items) == 0 {
		binary.LittleEndian.PutUint64(destination[valuePayloadOffset:], 0)
		return nil
	}
	count := uint32(len(items)) //nolint:gosec // bounded by MaxSliceLength during collect
	start := w.NextNode
	if (uint64(start)+uint64(count))<<valueNodeStrideShift > uint64(len(w.Nodes)) {
		return ErrBoundsViolation
	}
	w.NextNode += count
	binary.LittleEndian.PutUint32(destination[valuePayloadOffset:], start)
	binary.LittleEndian.PutUint32(destination[valueSecondWordOffset:], count)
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
// Takes destination ([]byte) which is the 16-byte map node slice.
// Takes entries (map[string]Value) which supplies the map entries.
// Takes blobs (*BlobWriter) which appends non-empty payloads into BlobSlab.
//
// Returns error which reports bounds or child encoding errors.
func (w *ValueWriter) writeMapPayload(destination []byte, entries map[string]Value, blobs *BlobWriter) error {
	entryCount := len(entries)
	if entryCount == 0 {
		binary.LittleEndian.PutUint64(destination[valuePayloadOffset:], 0)
		return nil
	}
	count := uint32(entryCount) //nolint:gosec // bounded by MaxSliceLength during collect
	start := w.NextMapEntry
	endByte := (uint64(start) + uint64(count)) << valueMapEntryStrideShift
	if endByte > uint64(len(w.MapEntries)) {
		return ErrBoundsViolation
	}
	w.NextMapEntry += count
	binary.LittleEndian.PutUint32(destination[valuePayloadOffset:], start)
	binary.LittleEndian.PutUint32(destination[valueSecondWordOffset:], count)

	base := len(w.mapOrder)
	w.mapOrder = slices.Grow(w.mapOrder, entryCount)
	w.mapValues = slices.Grow(w.mapValues, entryCount)
	localIndex := uint32(0)
	for key, entryValue := range entries {
		var keyRef uint32
		if key != "" {
			keyRef = lookupFinalisedString(w.Strings, key)
			if keyRef == 0 {
				w.mapOrder = w.mapOrder[:base]
				w.mapValues = w.mapValues[:base]
				return errValueStringNotCollected
			}
		}
		w.mapOrder = append(w.mapOrder, (uint64(keyRef)<<uint32Shift)|uint64(localIndex))
		w.mapValues = append(w.mapValues, entryValue)
		localIndex++
	}
	order := w.mapOrder[base : base+entryCount]
	slices.Sort(order)

	destEntries := w.MapEntries[uint64(start)<<valueMapEntryStrideShift : endByte]
	for index := range entryCount {
		packed := w.mapOrder[base+index]
		keyRef := uint32(packed >> uint32Shift)
		valIndex := int(uint32(packed & low32Mask))
		valRef, err := w.Write(w.mapValues[base+valIndex], blobs)
		if err != nil {
			w.mapOrder = w.mapOrder[:base]
			w.mapValues = w.mapValues[:base]
			return err
		}
		entryOffset := uint64(index) << valueMapEntryStrideShift
		binary.LittleEndian.PutUint32(destEntries[entryOffset:], keyRef)
		binary.LittleEndian.PutUint32(destEntries[entryOffset+valueMapValueOffset:], valRef)
	}
	w.mapOrder = w.mapOrder[:base]
	w.mapValues = w.mapValues[:base]
	return nil
}

// valueWalkFrame tracks one node during iterative tree depth and ownership verification.
type valueWalkFrame struct {
	// ref is the 1-based ValueNode reference.
	ref uint32

	// depth is the tree depth of ref (1 for a root dynamic value).
	depth uint32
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

	// stackHeap backs the DFS stack only when nesting exceeds valueWalkStackCap.
	stackHeap []valueWalkFrame

	// visitedStack backs visited on the stack for frames up to 2,048 nodes.
	visitedStack [valueStackWords]uint64

	// childOwnedStack backs childOwned on the stack for frames up to 2,048 nodes.
	childOwnedStack [valueStackWords]uint64

	// entryOwnedStack backs entryOwned on the stack for frames up to 2,048 map entries.
	entryOwnedStack [valueStackWords]uint64

	// walkStack backs the DFS stack on the stack for trees up to depth 256.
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
func (v *ValueVerifier) Init(table *ValueTable, limits *VerifyLimits, seenStrings []uint64) error {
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
	v.stackLen = 0
	if v.stackHeap != nil {
		v.stackHeap = v.stackHeap[:0]
	}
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
// Returns error which reports hidden cycles, depth violations or strict orphan nodes and
// map entries.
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
func (v *ValueVerifier) visitedWords() []uint64 {
	if v.visitedHeap != nil {
		return v.visitedHeap
	}
	return v.visitedStack[:]
}

// entryOwnedWords returns the active map-entry-owned bitset slice.
//
// Returns []uint64 which holds one bit per map entry.
func (v *ValueVerifier) entryOwnedWords() []uint64 {
	if v.entryOwnedHeap != nil {
		return v.entryOwnedHeap
	}
	return v.entryOwnedStack[:]
}

// prepareEntryOwned clears or allocates the map-entry-owned bitset for count entries.
//
// Takes count (uint32) which gives the number of map entries.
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
func (v *ValueVerifier) childOwnedWords() []uint64 {
	if v.childOwnedHeap != nil {
		return v.childOwnedHeap
	}
	return v.childOwnedStack[:]
}

// pushFrame pushes frame onto the DFS stack, spilling to stackHeap only past 257 frames.
//
// Takes frame (valueWalkFrame) which identifies the next node and depth.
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
	v.stackHeap = make([]valueWalkFrame, v.stackLen+1, v.stackLen*2)
	copy(v.stackHeap, v.walkStack[:v.stackLen])
	v.stackHeap[v.stackLen] = frame
	v.stackLen = 0
}

// popFrame pops the top frame from the DFS stack.
//
// Returns valueWalkFrame which holds the next node to visit.
// Returns bool which reports whether a frame was available.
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
func (v *ValueVerifier) verifyNode(table *ValueTable, index uint32, maxSliceLength uint32, seenStrings []uint64) error {
	offset := uint64(index) << valueNodeStrideShift
	node := v.nodes[offset : offset+uint64(ValueNodeStride)]
	head := binary.LittleEndian.Uint64(node)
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
// Takes node ([]byte) which is the 16-byte list node.
// Takes maxSliceLength (uint32) which caps the element count.
//
// Returns error which reports bounds, limit or duplicate ownership errors.
func (v *ValueVerifier) verifyListNode(node []byte, maxSliceLength uint32) error {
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
// Takes node ([]byte) which is the 16-byte map node.
// Takes maxSliceLength (uint32) which caps the entry count.
// Takes seenStrings ([]uint64) which optionally records referenced StringSlab entries.
//
// Returns error which reports bounds, limit, sort, ref or ownership errors.
func (v *ValueVerifier) verifyMapNode(stringCount uint32, node []byte, maxSliceLength uint32, seenStrings []uint64) error {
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
func (v *ValueVerifier) claimMapEntry(stringCount uint32, entries []byte, owners mapEntryOwners, entryIndex, offset uint32) (uint32, error) {
	if !claimBit(owners.entries, entryIndex) {
		return 0, ErrCycleOrDAGBomb
	}
	entryOffset := uint64(offset) << valueMapEntryStrideShift
	keyRef := binary.LittleEndian.Uint32(entries[entryOffset:])
	valueRef := binary.LittleEndian.Uint32(entries[entryOffset+valueMapValueOffset:])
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
// Takes rootRef (uint32) which is a 1-based node index.
// Takes blobCursor (uint64) which tracks sequential BlobSlab claims.
// Takes trackBlobs (bool) which enables sequential blob cursor enforcement when true.
//
// Returns uint64 which is the updated blob cursor.
// Returns error which reports cycles, multiple owners, blob order or exceeded depth.
func (v *ValueVerifier) walkSubtree(rootRef uint32, blobCursor uint64, trackBlobs bool) (uint64, error) {
	visited := v.visitedWords()
	if !claimBit(visited, rootRef-1) {
		return blobCursor, ErrCycleOrDAGBomb
	}
	v.stackLen = 0
	if v.stackHeap != nil {
		v.stackHeap = v.stackHeap[:0]
	}
	v.pushFrame(valueWalkFrame{ref: rootRef, depth: 1})
	for {
		frame, ok := v.popFrame()
		if !ok {
			return blobCursor, nil
		}
		if frame.depth > v.maxDepth {
			return blobCursor, ErrLimitExceeded
		}
		nextCursor, err := v.pushChildren(frame, visited, blobCursor, trackBlobs)
		if err != nil {
			return blobCursor, err
		}
		blobCursor = nextCursor
	}
}

// pushChildren enqueues every direct child of frame onto v.stack.
//
// Takes frame (valueWalkFrame) which identifies the current node and depth.
// Takes visited ([]uint64) which holds the verifier's visited node bitset.
// Takes blobCursor (uint64) which tracks sequential BlobSlab claims.
// Takes trackBlobs (bool) which enables sequential blob cursor enforcement when true.
//
// Returns uint64 which is the updated blob cursor.
// Returns error which reports cycles, blob order or depth limit violations.
func (v *ValueVerifier) pushChildren(frame valueWalkFrame, visited []uint64, blobCursor uint64, trackBlobs bool) (uint64, error) {
	offset := uint64(frame.ref-1) << valueNodeStrideShift
	node := v.nodes[offset : offset+uint64(ValueNodeStride)]
	nextDepth := frame.depth + 1
	switch ValueKind(node[0]) {
	case ValueBytes:
		if !trackBlobs {
			return blobCursor, nil
		}
		return v.claimBlobNode(node, blobCursor)
	case ValueList:
		return blobCursor, v.pushListChildren(node, visited, nextDepth)
	case ValueMap:
		return blobCursor, v.pushMapChildren(node, visited, nextDepth)
	default:
		return blobCursor, nil
	}
}

// claimBlobNode validates a ValueBytes reference against the frame's sequential blob
// cursor.
//
// Takes node ([]byte) which is the 16-byte ValueBytes node.
// Takes blobCursor (uint64) which holds the last claimed BlobRef.
//
// Returns uint64 which is the updated blob cursor.
// Returns error which reports out-of-order or out-of-bounds blob references.
func (v *ValueVerifier) claimBlobNode(node []byte, blobCursor uint64) (uint64, error) {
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

// pushListChildren enqueues all elements of a ValueList node onto the DFS stack in
// reverse order so LIFO pops visit elements in forward index order.
//
// Takes node ([]byte) which is the 16-byte list node.
// Takes visited ([]uint64) which holds the verifier's visited node bitset.
// Takes nextDepth (uint32) which gives the depth of each child element.
//
// Returns error which reports depth or cycle violations.
func (v *ValueVerifier) pushListChildren(node []byte, visited []uint64, nextDepth uint32) error {
	start := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
	count := binary.LittleEndian.Uint32(node[valueSecondWordOffset:])
	if count > 0 && nextDepth > v.maxDepth {
		return ErrLimitExceeded
	}
	for offset := count; offset > 0; offset-- {
		childRef := start + offset
		if !claimBit(visited, childRef-1) {
			return ErrCycleOrDAGBomb
		}
		v.pushFrame(valueWalkFrame{ref: childRef, depth: nextDepth})
	}
	return nil
}

// pushMapChildren enqueues all non-null values of a ValueMap node onto the DFS stack in
// reverse order so LIFO pops visit entries in sorted key order.
//
// Takes node ([]byte) which is the 16-byte map node.
// Takes visited ([]uint64) which holds the verifier's visited node bitset.
// Takes nextDepth (uint32) which gives the depth of each child value.
//
// Returns error which reports depth or cycle violations.
func (v *ValueVerifier) pushMapChildren(node []byte, visited []uint64, nextDepth uint32) error {
	start := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
	count := binary.LittleEndian.Uint32(node[valueSecondWordOffset:])
	for offset := count; offset > 0; offset-- {
		entryOffset := uint64(start+offset-1) << valueMapEntryStrideShift
		valRef := binary.LittleEndian.Uint32(v.mapEntries[entryOffset+valueMapValueOffset:])
		if valRef == 0 {
			continue
		}
		if nextDepth > v.maxDepth {
			return ErrLimitExceeded
		}
		if !claimBit(visited, valRef-1) {
			return ErrCycleOrDAGBomb
		}
		v.pushFrame(valueWalkFrame{ref: valRef, depth: nextDepth})
	}
	return nil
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
// Returns error which reports invalid kinds or limit violations.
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
		counts.Nodes++
		if counts.Nodes+counts.MapEntries > limits.MaxRecordsTotal {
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
func collectValueBytes(data []byte, counts *ValueCounts, maxBlobBytes uint32) error {
	if uint64(len(data)) > uint64(maxBlobBytes) {
		return ErrLimitExceeded
	}
	if len(data) == 0 {
		return nil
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
	counts.Nodes += uint64(len(items))
	if counts.Nodes+counts.MapEntries > limits.MaxRecordsTotal {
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
	counts.MapEntries += uint64(len(entries))
	if counts.Nodes+counts.MapEntries > limits.MaxRecordsTotal {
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
// Takes node ([]byte) which is the 16-byte ValueBool node.
//
// Returns error which reports invalid boolean bytes or non-zero padding.
func verifyBoolNode(node []byte) error {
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
// Takes node ([]byte) which is the 16-byte value node.
// Takes maxRef (uint32) which gives the maximum valid 1-based reference.
//
// Returns error which reports non-zero padding or out-of-range references.
func verifySingleRefPayload(node []byte, maxRef uint32) error {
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
func markSeenStringBit(seen []uint64, stringRef uint32) {
	if stringRef == 0 || len(seen) == 0 {
		return
	}
	word := int(stringRef >> verifyBitsetShift)
	if word < len(seen) {
		seen[word] |= uint64(1) << (stringRef & verifyBitsetMask)
	}
}

// testBit reports whether bit index is set in words.
//
// Takes words ([]uint64) which stores the packed bitset.
// Takes index (uint32) which selects the zero-based bit.
//
// Returns bool which reports whether the bit is set.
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
// Takes destination ([]byte) which is the 16-byte node slice.
// Takes data ([]byte) which supplies the blob payload.
// Takes blobs (*BlobWriter) which appends non-empty payloads into BlobSlab.
//
// Returns error which reports any BlobWriter error.
func writeValueBytesPayload(destination []byte, data []byte, blobs *BlobWriter) error {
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
func reuseBitset(bitset []uint64, words int) []uint64 {
	if cap(bitset) < words {
		return make([]uint64, words)
	}
	bitset = bitset[:words]
	clear(bitset)
	return bitset
}
