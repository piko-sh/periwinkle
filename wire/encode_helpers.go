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
	"math"
)

const (
	// internInitialCapacity sizes newly allocated intern maps to avoid immediate growth.
	internInitialCapacity = 32

	// dagVisitActive marks a vertex currently on the active DFS stack during encoding.
	dagVisitActive uint8 = 1

	// dagStackEntryWidth gives the wire byte factor that bounds the encoder DFS stack.
	dagStackEntryWidth uint64 = 4
)

// SlabDescriptorSpec describes a populated string or blob slab for frame layout.
type SlabDescriptorSpec struct {
	// Count gives the number of entries in the slab.
	Count uint64

	// ByteLength gives the encoded slab length in bytes.
	ByteLength uint64

	// ID identifies the slab section (SectionIDStringSlab or SectionIDBlobSlab).
	ID uint16

	// Slot gives the schema slot index for the slab.
	Slot uint16

	// Kind identifies the slab kind (SectionKindStringSlab or SectionKindBlobSlab).
	Kind uint8

	// Flags carries optional descriptor flags such as SectionFlagOffsets16.
	Flags uint8
}

// PendingFill queues one deferred record decode when recursion reaches the depth cap.
type PendingFill[T any] struct {
	// Output receives the decoded record value when the pending queue drains.
	Output *T

	// Index identifies the zero-based wire record to decode.
	Index uint32
}

// DAGEncodeGraph holds the type-independent traversal scratch slices shared by one cyclic
// DAG encoder component.
type DAGEncodeGraph struct {
	// Stack holds pending vertex IDs for the iterative depth-first traversal.
	Stack []uint32

	// VisitState tracks unvisited (0), active (1) and finished (2) states per vertex.
	VisitState []uint8

	// NodeKind identifies which vertex record type each vertex ID belongs to.
	NodeKind []uint8

	// NodeLocalIndex maps each vertex ID to its position within its typed pointer slice.
	NodeLocalIndex []uint32
}

// PushChild validates a child vertex against active cycles and pushes it when unvisited.
//
// Takes id (uint32) which identifies the interned child vertex.
//
// Returns error which is ErrCycleOrDAGBomb on a back edge or ErrLimitExceeded when the
// stack limit is reached.
//
//rocq:requires self != nil claim=P-CODEGEN-DET
func (g *DAGEncodeGraph) PushChild(id uint32) error {
	shouldPush, err := pushDAGChildCheck(g.VisitState, len(g.Stack), id)
	if err != nil {
		return err
	}
	if shouldPush {
		g.Stack = append(g.Stack, id)
	}
	return nil
}

// Reset clears the traversal slice lengths whilst retaining their backing storage.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:requires self != nil claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures len(self.Stack) == 0 && len(self.VisitState) == 0 && len(self.NodeKind) == 0 && len(self.NodeLocalIndex) == 0 claim=P-CODEGEN-DET
func (g *DAGEncodeGraph) Reset() {
	g.Stack = g.Stack[:0]
	g.VisitState = g.VisitState[:0]
	g.NodeKind = g.NodeKind[:0]
	g.NodeLocalIndex = g.NodeLocalIndex[:0]
}

// ReleaseOversized discards any traversal slice whose capacity exceeds maxCap.
//
// Takes maxCap (int) which sets the maximum retained element capacity.
// Takes released (*bool) which is set to true when any slice is released, or is nil.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:requires self != nil claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
func (g *DAGEncodeGraph) ReleaseOversized(maxCap int, released *bool) {
	ReleaseOversizedSlice(&g.Stack, maxCap, released)
	ReleaseOversizedSlice(&g.VisitState, maxCap, released)
	ReleaseOversizedSlice(&g.NodeKind, maxCap, released)
	ReleaseOversizedSlice(&g.NodeLocalIndex, maxCap, released)
}

// GrowFrameOutput allocates a zeroed frame suffix after start bytes of dst.
//
// The returned slice contains dst[:start] followed by need zeroed bytes.
//
// Takes dst ([]byte) which supplies the prefix bytes to preserve.
// Takes start (int) which counts the live prefix bytes in dst.
// Takes need (uint64) which counts the frame bytes to append.
//
// Returns []byte which holds the prefix and zeroed frame space on success.
// Returns error which is ErrLimitExceeded for an invalid prefix, an oversized v1 frame
// or an int overflow.
//
//go:noinline
//rocq:generator uint64 generateFrameGrowth
//rocq:borrows dst claim=P-CODEGEN-DET
//rocq:ensures start < 0 || start > len(dst) ==> result.1 != nil claim=P-CODEGEN-DET
//rocq:ensures need > MaxWireBytesV1 ==> result.0 == nil && result.1 != nil claim=P-CODEGEN-DET
//rocq:ensures result.1 != nil ==> result.0 == nil claim=P-CODEGEN-DET
//rocq:ensures result.1 == nil ==> uint64(len(result.0)) == uint64(start) + need claim=P-CODEGEN-DET
func GrowFrameOutput(dst []byte, start int, need uint64) ([]byte, error) {
	total, ok := frameGrowthSize(len(dst), start, need)
	if !ok {
		return nil, ErrLimitExceeded
	}
	capacity := total
	if cap(dst) <= math.MaxInt/2 && cap(dst)*2 > capacity {
		capacity = cap(dst) * 2
	}
	grown := make([]byte, total, capacity)
	copy(grown, dst[:start])
	return grown, nil
}

// frameGrowthSize returns the output length after a frame is added at start.
//
// The wire limit applies to the frame alone and not to the prefix before it.
//
// Takes length (int) which counts the bytes already in the output.
// Takes start (int) which gives the position of the frame, at most length.
// Takes need (uint64) which counts the frame bytes to append.
//
// Returns int which is start plus need, or zero if the frame does not fit.
// Returns bool which reports whether the frame meets the wire limit and fits in an int.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline callers=GrowFrameOutput claim=P-PERF-INLINE
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures result.1 ==> start >= 0 && start <= length && need <= MaxWireBytesV1 claim=P-CODEGEN-DET
//rocq:ensures result.1 ==> uint64(result.0) == uint64(start)+need && result.0 >= start claim=P-CODEGEN-DET
//rocq:ensures !result.1 ==> result.0 == 0 claim=P-CODEGEN-DET
func frameGrowthSize(length, start int, need uint64) (int, bool) {
	if start < 0 || start > length || need > MaxWireBytesV1 || need > uint64(math.MaxInt)-uint64(start) {
		return 0, false
	}
	return start + int(min(need, math.MaxInt)), true
}

// SaltedHeaderIDs computes the salted schema fingerprint and compatibility ID.
//
// Takes canonicalAST ([]byte) which supplies the canonical schema AST bytes.
// Takes lineageAST ([]byte) which supplies the lineage schema AST bytes.
// Takes salt ([]byte) which supplies the domain-separation salt.
//
// Returns [fingerprintSize]byte which is the salted schema fingerprint.
// Returns uint64 which is the salted schema compatibility ID.
//
//go:noinline
//rocq:borrows canonicalAST claim=P-CODEGEN-DET
//rocq:borrows lineageAST claim=P-CODEGEN-DET
//rocq:borrows salt claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
func SaltedHeaderIDs(canonicalAST, lineageAST, salt []byte) ([fingerprintSize]byte, uint64) {
	return SaltedFingerprint(canonicalAST, salt), SaltedCompatibilityID(lineageAST, salt)
}

// AppendSlabDescriptor appends one populated string or blob slab descriptor.
//
// An empty slab (Count == 0) leaves descriptors unchanged and returns written.
//
// Takes descriptors ([]SectionDescriptor) which receives the populated descriptor.
// Takes slots ([]uint16) which receives the corresponding schema slot.
// Takes written (int) which gives the next free entry index.
// Takes slab (SlabDescriptorSpec) which supplies the slab count, length, ID and flags.
//
// Returns int which is the updated descriptor count.
// Returns error which is ErrLimitExceeded or ErrInvalidDirectory on invalid input.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows descriptors claim=P-CODEGEN-DET
//rocq:borrows slots claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures slab.Count == 0 ==> result.0 == written && result.1 == nil claim=P-CODEGEN-DET
//rocq:ensures slab.Count > 0 && result.1 == nil ==> result.0 == written + 1 claim=P-CODEGEN-DET
func AppendSlabDescriptor(
	descriptors []SectionDescriptor,
	slots []uint16,
	written int,
	slab SlabDescriptorSpec,
) (int, error) {
	if slab.Count == 0 {
		return written, nil
	}
	if slab.ByteLength > MaxWireBytesV1 || slab.Count > math.MaxUint32 {
		return 0, ErrLimitExceeded
	}
	if written < 0 || written >= len(descriptors) || written >= len(slots) {
		return 0, ErrInvalidDirectory
	}
	descriptors[written] = SectionDescriptor{
		ByteOffset:   0,
		ByteLength:   uint32(slab.ByteLength),
		RecordCount:  uint32(slab.Count),
		RecordStride: 0,
		ID:           slab.ID,
		Kind:         slab.Kind,
		Flags:        slab.Flags,
	}
	slots[written] = slab.Slot
	return written + 1, nil
}

// BuildFrameDescriptors populates descriptors for non-empty record tables and fixed
// vectors from specs and per-slot counts.
//
// Slab slots in specs are skipped so callers can prepend string and blob slabs first.
//
// Takes specs ([]SectionSpec) which describes the schema slots in ascending ID order.
// Takes counts ([]uint64) which gives the planned entry count for each slot.
// Takes descriptors ([]SectionDescriptor) which receives each populated descriptor.
// Takes slots ([]uint16) which receives the schema slot index of each descriptor.
//
// Returns int which counts the descriptors written.
// Returns error which is ErrLimitExceeded when a table overflows v1 wire limits or
// ErrInvalidDirectory when slices are too short or a table stride is zero.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows specs claim=P-CODEGEN-DET
//rocq:borrows counts claim=P-CODEGEN-DET
//rocq:borrows descriptors claim=P-CODEGEN-DET
//rocq:borrows slots claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
//rocq:ensures len(counts) < len(specs) ==> result.1 != nil claim=P-CODEGEN-DET
//rocq:ensures result.1 == nil ==> result.0 >= 0 && result.0 <= len(specs) claim=P-CODEGEN-DET
func BuildFrameDescriptors(
	specs []SectionSpec,
	counts []uint64,
	descriptors []SectionDescriptor,
	slots []uint16,
) (int, error) {
	if len(counts) < len(specs) {
		return 0, ErrInvalidDirectory
	}
	written := 0
	for slot := range specs {
		spec := specs[slot]
		if spec.Kind != SectionKindRecordTable && spec.Kind != SectionKindFixedVector {
			continue
		}
		count := counts[slot]
		if count == 0 {
			continue
		}
		if spec.Stride == 0 {
			return 0, ErrInvalidDirectory
		}
		if count > MaxWireBytesV1/uint64(spec.Stride) {
			return 0, ErrLimitExceeded
		}
		if written >= len(descriptors) || written >= len(slots) {
			return 0, ErrInvalidDirectory
		}
		byteLength := count * uint64(spec.Stride)
		descriptors[written] = SectionDescriptor{
			ByteOffset:   0,
			ByteLength:   uint32(min(byteLength, math.MaxUint32)),
			RecordCount:  uint32(min(count, math.MaxUint32)),
			RecordStride: spec.Stride,
			ID:           spec.ID,
			Kind:         spec.Kind,
			Flags:        0,
		}
		slots[written] = uint16(slot)
		written++
	}
	return written, nil
}

// ResetSlice clears live elements and resets the slice length to zero whilst retaining
// its capacity.
//
// Takes slice (*[]T) which identifies the slice to clear and reset.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:requires slice != nil claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
func ResetSlice[T any](slice *[]T) {
	if len(*slice) > 0 {
		clear(*slice)
		*slice = (*slice)[:0]
	}
}

// ReleaseOversizedSlice sets the slice to nil without clearing its elements when its
// capacity exceeds maxCap.
//
// Takes slice (*[]T) which identifies the slice to inspect.
// Takes maxCap (int) which sets the maximum retained capacity.
// Takes released (*bool) which is set to true when the slice is released, or is nil.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:requires slice != nil claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
func ReleaseOversizedSlice[T any](slice *[]T, maxCap int, released *bool) {
	if cap(*slice) > maxCap {
		*slice = nil
		if released != nil {
			*released = true
		}
	}
}

// InternPtr assigns or looks up a one-based wire reference for item in seen and queue.
//
// Takes seen (*map[*T]uint32) which caches assigned references by pointer identity.
// Takes queue (*[]*T) which stores each distinct pointer in wire order.
// Takes item (*T) which is the non-nil record pointer to intern.
// Takes limit (uint32) which caps the number of interned pointers.
//
// Returns reference (uint32) which is the one-based wire index of item.
// Returns added (bool) which is true when item was newly appended to queue.
// Returns err (error) which is ErrInvalidValue for nil item or ErrLimitExceeded when
// queue reaches limit.
//
//rocq:requires seen != nil && queue != nil claim=P-CODEGEN-DET
//rocq:ensures item == nil ==> result.0 == 0 && !result.1 && result.2 != nil claim=P-CODEGEN-DET
func InternPtr[T any](seen *map[*T]uint32, queue *[]*T, item *T, limit uint32) (reference uint32, added bool, err error) {
	if item == nil {
		return 0, false, ErrInvalidValue
	}
	if *seen == nil {
		*seen = make(map[*T]uint32, internInitialCapacity)
	}
	if existing, ok := (*seen)[item]; ok {
		return existing, false, nil
	}
	if uint64(len(*queue)) >= uint64(limit) {
		return 0, false, ErrLimitExceeded
	}
	*queue = append(*queue, item)
	reference = uint32(min(uint64(len(*queue)), math.MaxUint32))
	(*seen)[item] = reference
	return reference, true, nil
}

// DAGIntern assigns or looks up a zero-based vertex ID for a cyclic DAG pointer.
//
// Takes graph (*DAGEncodeGraph) which holds the shared component traversal slices.
// Takes seen (*map[*T]uint32) which maps record pointers of type T to vertex IDs.
// Takes pointers (*[]*T) which stores interned pointers of type T by local index.
// Takes item (*T) which is the non-nil record pointer to intern.
// Takes kind (uint8) which identifies the vertex type within the DAG component.
//
// Returns uint32 which is the zero-based vertex ID across the component.
// Returns error which is ErrInvalidValue for nil item or ErrLimitExceeded when the
// component exceeds wire vertex limits.
//
//rocq:requires graph != nil && seen != nil && pointers != nil claim=P-CODEGEN-DET
//rocq:ensures item == nil ==> result.0 == 0 && result.1 != nil claim=P-CODEGEN-DET
func DAGIntern[T any](
	graph *DAGEncodeGraph,
	seen *map[*T]uint32,
	pointers *[]*T,
	item *T,
	kind uint8,
) (uint32, error) {
	if item == nil {
		return 0, ErrInvalidValue
	}
	if *seen == nil {
		*seen = make(map[*T]uint32, internInitialCapacity)
	}
	if id, ok := (*seen)[item]; ok {
		return id, nil
	}
	if uint64(len(graph.VisitState)) >= MaxWireBytesV1/wordSize {
		return 0, ErrLimitExceeded
	}
	id := uint32(min(uint64(len(graph.VisitState)), math.MaxUint32))
	(*seen)[item] = id
	local := uint32(min(uint64(len(*pointers)), math.MaxUint32))
	*pointers = append(*pointers, item)
	graph.VisitState = append(graph.VisitState, 0)
	graph.NodeKind = append(graph.NodeKind, kind)
	graph.NodeLocalIndex = append(graph.NodeLocalIndex, local)
	return id, nil
}

// BoolByte converts a Boolean value to its canonical wire byte (0 or 1).
//
// Takes value (bool) which supplies the Boolean to encode.
//
// Returns byte which is 1 for true and 0 for false.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures value ==> result == 1 claim=P-CODEGEN-DET
//rocq:ensures !value ==> result == 0 claim=P-CODEGEN-DET
//rocq:proof rocq/proofs/wire/BoolByte.v#BoolByte_contract
func BoolByte(value bool) byte {
	if value {
		return 1
	}
	return 0
}

// pushDAGChildCheck validates a child vertex against active cycles and stack bounds and
// reports whether the caller should push id onto its DFS stack.
//
// Takes visitState ([]uint8) which holds per-vertex DFS visit states.
// Takes stackLen (int) which gives the current DFS stack length.
// Takes id (uint32) which identifies the interned child vertex.
//
// Returns bool which is true when id is unvisited and should be pushed.
// Returns error which is ErrBoundsViolation, ErrCycleOrDAGBomb or ErrLimitExceeded.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows visitState claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures uint64(id) >= uint64(len(visitState)) ==> !result.0 && result.1 != nil claim=P-CODEGEN-DET
//rocq:ensures result.1 == nil && result.0 ==> uint64(id) < uint64(len(visitState)) && old(visitState[id]) == 0 claim=P-CODEGEN-DET
//rocq:proof rocq/proofs/wire/pushDAGChildCheck.v#pushDAGChildCheck_contract
func pushDAGChildCheck(visitState []uint8, stackLen int, id uint32) (bool, error) {
	if uint64(id) >= uint64(len(visitState)) {
		return false, ErrBoundsViolation
	}
	state := visitState[id]
	if state == dagVisitActive {
		return false, ErrCycleOrDAGBomb
	}
	if stackLen < 0 || uint64(stackLen) >= MaxWireBytesV1/dagStackEntryWidth {
		return false, ErrLimitExceeded
	}
	return state == 0, nil
}
