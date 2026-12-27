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
	"bytes"
	"encoding/binary"
	"iter"
	"math"
	"strconv"
	"time"
)

const (
	// ValueNodeStride is the fixed wire width in bytes of one dynamic value node.
	ValueNodeStride uint32 = 16

	// ValueMapEntryStride is the fixed wire width in bytes of one dynamic map entry.
	ValueMapEntryStride uint32 = 8

	// valueNodeStrideShift is log2(ValueNodeStride) for fast node offset calculation.
	valueNodeStrideShift = 4

	// valueMapEntryStrideShift is log2(ValueMapEntryStride) for fast map entry offsets.
	valueMapEntryStrideShift = 3

	// valuePayloadOffset locates the 8-byte payload inside a 16-byte value node.
	valuePayloadOffset = 8

	// valueSecondWordOffset locates the second 4-byte payload word inside a value node.
	valueSecondWordOffset = 12

	// valueMapValueOffset locates the 4-byte value reference inside an 8-byte map entry.
	valueMapValueOffset = 4

	// valueDecimalBase formats unknown ValueKind values in decimal.
	valueDecimalBase = 10

	// MaxValueTimeOffset limits the zone offset in seconds east or west of UTC.
	MaxValueTimeOffset = 24*60*60 - 1

	// valueTimeOffsetOffset locates the 4-byte zone offset inside a ValueTime node.
	valueTimeOffsetOffset = 4

	// valueTimeInvalidOffset marks a time or zone offset outside the wire range.
	valueTimeInvalidOffset int32 = math.MinInt32
)

// ValueKind discriminates the active variant of a dynamic Value or ValueView.
type ValueKind uint8

const (
	// ValueNull represents the JSON-like null value.
	ValueNull ValueKind = iota

	// ValueBool represents a boolean value.
	ValueBool

	// ValueInt represents a signed 64-bit integer value.
	ValueInt

	// ValueUint represents an unsigned 64-bit integer value.
	ValueUint

	// ValueFloat represents an IEEE-754 float64 value.
	ValueFloat

	// ValueString represents a UTF-8 string value.
	ValueString

	// ValueBytes represents a raw byte slice value.
	ValueBytes

	// ValueList represents an ordered sequence of dynamic values.
	ValueList

	// ValueMap represents a string-keyed map of dynamic values.
	ValueMap

	// ValueTime stores an instant and its original zone offset.
	ValueTime
)

var (
	// valueKindNames maps each valid ValueKind to its canonical display name.
	valueKindNames = [...]string{
		ValueNull:   "Null",
		ValueBool:   "Bool",
		ValueInt:    "Int",
		ValueUint:   "Uint",
		ValueFloat:  "Float",
		ValueString: "String",
		ValueBytes:  "Bytes",
		ValueList:   "List",
		ValueMap:    "Map",
		ValueTime:   "Time",
	}

	// earliestValueTime is the earliest time that int64 Unix nanoseconds can hold.
	earliestValueTime = time.Unix(0, math.MinInt64)

	// latestValueTime is the latest time that int64 Unix nanoseconds can hold.
	latestValueTime = time.Unix(0, math.MaxInt64)
)

// Valid reports whether k is one of the defined ValueKind constants.
//
// Returns bool which is true for ValueNull through ValueTime.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (k ValueKind) Valid() bool {
	return k <= ValueTime
}

// String returns the canonical name of k.
//
// Returns string which names the kind or formats an unknown value.
func (k ValueKind) String() string {
	if int(k) < len(valueKindNames) {
		return valueKindNames[k]
	}
	return "ValueKind(" + strconv.FormatUint(uint64(k), valueDecimalBase) + ")"
}

// Value holds an owned dynamic Periwinkle value shared across generated packages.
//
// The zero value of Value is ValueNull.
type Value struct {
	// entries stores map members when kind is ValueMap.
	entries map[string]Value

	// text stores UTF-8 string data when kind is ValueString.
	text string

	// bytes stores raw payload bytes when kind is ValueBytes.
	bytes []byte

	// list stores sequence elements when kind is ValueList.
	list []Value

	// bits holds a boolean, integer, float or Unix nanosecond count as raw bits.
	bits uint64

	// offset stores the zone offset in seconds when kind is ValueTime.
	offset int32

	// kind selects the active dynamic variant.
	kind ValueKind
}

// Kind returns the active dynamic variant of v.
//
// Returns ValueKind which identifies the stored value kind.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v Value) Kind() ValueKind {
	return v.kind
}

// AsBool returns the boolean payload when v has kind ValueBool.
//
// Returns bool which contains the boolean value.
// Returns bool which reports whether v is a ValueBool.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v Value) AsBool() (value, ok bool) {
	if v.kind != ValueBool {
		return false, false
	}
	return v.bits != 0, true
}

// AsInt returns the signed integer payload when v has kind ValueInt.
//
// Returns int64 which contains the signed integer value.
// Returns bool which reports whether v is a ValueInt.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v Value) AsInt() (int64, bool) {
	if v.kind != ValueInt {
		return 0, false
	}
	return int64(v.bits), true //nolint:gosec // two's complement int64 bit reinterpretation
}

// AsUint returns the unsigned integer payload when v has kind ValueUint.
//
// Returns uint64 which contains the unsigned integer value.
// Returns bool which reports whether v is a ValueUint.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v Value) AsUint() (uint64, bool) {
	if v.kind != ValueUint {
		return 0, false
	}
	return v.bits, true
}

// AsFloat returns the floating-point payload when v has kind ValueFloat.
//
// Returns float64 which contains the floating-point value.
// Returns bool which reports whether v is a ValueFloat.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v Value) AsFloat() (float64, bool) {
	if v.kind != ValueFloat {
		return 0, false
	}
	return math.Float64frombits(v.bits), true
}

// AsString returns the string payload when v has kind ValueString.
//
// Returns string which contains the UTF-8 string value.
// Returns bool which reports whether v is a ValueString.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v Value) AsString() (string, bool) {
	if v.kind != ValueString {
		return "", false
	}
	return v.text, true
}

// AsBytes returns the byte slice payload when v has kind ValueBytes.
//
// The slice is shared with v, so treat it as read-only.
//
// Returns []byte which contains the raw bytes.
// Returns bool which reports whether v is a ValueBytes.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v Value) AsBytes() ([]byte, bool) {
	if v.kind != ValueBytes {
		return nil, false
	}
	return v.bytes, true
}

// AsList returns the slice payload when v has kind ValueList.
//
// The slice is shared with v, so treat it as read-only.
//
// Returns []Value which contains the list elements.
// Returns bool which reports whether v is a ValueList.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v Value) AsList() ([]Value, bool) {
	if v.kind != ValueList {
		return nil, false
	}
	return v.list, true
}

// AsMap returns the map payload when v has kind ValueMap.
//
// The map is shared with v and may be nil for an empty map, so treat it as read-only.
//
// Returns map[string]Value which contains the key-value entries.
// Returns bool which reports whether v is a ValueMap.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v Value) AsMap() (map[string]Value, bool) {
	if v.kind != ValueMap {
		return nil, false
	}
	return v.entries, true
}

// AsTimeParts reads the stored instant and zone offset without constructing a
// time.Location. Invalid offsets and other value kinds return zeroes and false.
//
// Returns int64 which is the time in nanoseconds since the Unix epoch.
// Returns int32 which is the zone offset east of UTC in seconds.
// Returns bool which reports whether v is a ValueTime with a valid offset.
//
//rocq:inline callers=Value.AsTime claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v Value) AsTimeParts() (unixNanos int64, offsetSeconds int32, ok bool) {
	if v.kind != ValueTime || !validValueTimeOffset(v.offset) {
		return 0, 0, false
	}
	//nolint:gosec // The cast preserves the two's complement bits.
	return int64(v.bits), v.offset, true
}

// AsTime reads the instant and zone offset stored in v.
//
// Returns time.Time which uses a fixed zone for a non-zero offset and UTC for zero.
// Returns bool which reports whether v is a ValueTime with a valid offset.
func (v Value) AsTime() (time.Time, bool) {
	nanos, offset, ok := v.AsTimeParts()
	if !ok {
		return time.Time{}, false
	}
	return timeFromValueParts(nanos, offset), true
}

// ValueTable borrows the verified dynamic value sections and slab slices of one frame.
type ValueTable struct {
	// Nodes borrows the 16-byte ValueNode table bytes.
	Nodes []byte

	// MapEntries borrows the 8-byte sorted (StringRef, ValueRef) map entry table bytes.
	MapEntries []byte

	// StringOffsets borrows the frame's string slab offset table bytes.
	StringOffsets []byte

	// StringData borrows the frame's string slab UTF-8 payload bytes.
	StringData []byte

	// BlobOffsets borrows the frame's blob slab offset table bytes.
	BlobOffsets []byte

	// BlobData borrows the frame's blob slab payload bytes.
	BlobData []byte

	// NodeCount counts valid 16-byte nodes in Nodes.
	NodeCount uint32

	// MapEntryCount counts valid 8-byte entries in MapEntries.
	MapEntryCount uint32

	// StringCount counts entries in the frame's string slab.
	StringCount uint32

	// BlobCount counts entries in the frame's blob slab.
	BlobCount uint32

	// MaxDepth caps the nesting that ValueView.Decode follows.
	//
	// Zero selects DefaultMaxDepth. Set it to the MaxDepth used to verify the table.
	MaxDepth uint32

	// StringOffsets16 reports whether StringOffsets uses 16-bit entries.
	StringOffsets16 bool

	// BlobOffsets16 reports whether BlobOffsets uses 16-bit entries.
	BlobOffsets16 bool
}

// stringBytesAt returns the borrowed UTF-8 bytes for stringRef.
//
// Takes stringRef (uint32) which is a zero-or-1-based StringSlab reference.
//
// Returns []byte which borrows the UTF-8 string bytes or is nil for empty/invalid refs.
func (t *ValueTable) stringBytesAt(stringRef uint32) []byte {
	if t == nil {
		return nil
	}
	return lookupSplitSlabBytes(t.StringOffsets, t.StringData, t.StringCount, stringRef, t.StringOffsets16)
}

// blobBytesAt returns the borrowed raw bytes for blobRef.
//
// Takes blobRef (uint32) which is a zero-or-1-based BlobSlab reference.
//
// Returns []byte which borrows the blob bytes or is nil for empty/invalid refs.
func (t *ValueTable) blobBytesAt(blobRef uint32) []byte {
	if t == nil {
		return nil
	}
	return lookupSplitSlabBytes(t.BlobOffsets, t.BlobData, t.BlobCount, blobRef, t.BlobOffsets16)
}

// ValueView provides zero-copy read access to one verified dynamic value inside a frame.
type ValueView struct {
	// table borrows the frame's value and slab slices.
	table *ValueTable

	// ref is the 1-based node index in table.Nodes, or 0 for ValueNull.
	ref uint32
}

// valueDecoder copies a dynamic value tree out of a table within fixed budgets.
type valueDecoder struct {
	// table borrows the frame's value and slab slices.
	table *ValueTable

	// bytesLeft counts the string, key and byte slice bytes that may still be copied.
	bytesLeft uint64

	// nodesLeft counts the nodes that may still be visited.
	nodesLeft uint32

	// entriesLeft counts the map entries that may still be visited.
	entriesLeft uint32

	// maxDepth caps nesting, with the root at depth 1.
	maxDepth uint32
}

// Valid reports whether v refers to a null value or an in-bounds node with a known kind.
//
// Returns bool which is false for an out-of-bounds reference or an unknown kind tag.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (v ValueView) Valid() bool {
	if v.ref == 0 {
		return true
	}
	node := v.nodeSlice()
	return len(node) == int(ValueNodeStride) && ValueKind(node[0]).Valid()
}

// Kind identifies the dynamic value that v borrows.
//
// Returns ValueKind which is ValueNull for a missing node or an unknown kind.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (v ValueView) Kind() ValueKind {
	node := v.nodeSlice()
	if len(node) != int(ValueNodeStride) {
		return ValueNull
	}
	kind := ValueKind(node[0])
	if kind > ValueTime {
		return ValueNull
	}
	return kind
}

// AsBool reads a ValueBool payload without allocating.
//
// Returns bool which contains the boolean value.
// Returns bool which reports whether v is a ValueBool.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (v ValueView) AsBool() (value, ok bool) {
	node := v.nodeSlice()
	if len(node) != int(ValueNodeStride) || ValueKind(node[0]) != ValueBool {
		return false, false
	}
	return node[valuePayloadOffset] != 0, true
}

// AsInt reads a ValueInt payload without allocating.
//
// Returns int64 which contains the signed 64-bit integer.
// Returns bool which reports whether v is a ValueInt.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (v ValueView) AsInt() (int64, bool) {
	node := v.nodeSlice()
	if len(node) != int(ValueNodeStride) || ValueKind(node[0]) != ValueInt {
		return 0, false
	}
	return int64(binary.LittleEndian.Uint64(node[valuePayloadOffset:])), true //nolint:gosec // two's complement int64 bit reinterpretation
}

// AsUint reads a ValueUint payload without allocating.
//
// Returns uint64 which contains the unsigned 64-bit integer.
// Returns bool which reports whether v is a ValueUint.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (v ValueView) AsUint() (uint64, bool) {
	node := v.nodeSlice()
	if len(node) != int(ValueNodeStride) || ValueKind(node[0]) != ValueUint {
		return 0, false
	}
	return binary.LittleEndian.Uint64(node[valuePayloadOffset:]), true
}

// AsFloat reads a ValueFloat payload without allocating.
//
// Returns float64 which contains the IEEE-754 floating-point value.
// Returns bool which reports whether v is a ValueFloat.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (v ValueView) AsFloat() (float64, bool) {
	node := v.nodeSlice()
	if len(node) != int(ValueNodeStride) || ValueKind(node[0]) != ValueFloat {
		return 0, false
	}
	return math.Float64frombits(binary.LittleEndian.Uint64(node[valuePayloadOffset:])), true
}

// AsTimeParts reads a ValueTime payload without allocating.
//
// Returns int64 which is the time in nanoseconds since the Unix epoch.
// Returns int32 which is the zone offset east of UTC in seconds.
// Returns bool which reports whether v is a ValueTime with a valid offset.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (v ValueView) AsTimeParts() (unixNanos int64, offsetSeconds int32, ok bool) {
	node := v.nodeSlice()
	if len(node) != int(ValueNodeStride) || ValueKind(node[0]) != ValueTime {
		return 0, 0, false
	}
	offset := valueNodeTimeOffset(node)
	if !validValueTimeOffset(offset) {
		return 0, 0, false
	}
	//nolint:gosec // The cast preserves the two's complement bits.
	return int64(binary.LittleEndian.Uint64(node[valuePayloadOffset:])), offset, true
}

// AsTime reads the instant and zone offset from the frame.
//
// Returns time.Time which uses a fixed zone for a non-zero offset and UTC for zero.
// Returns bool which reports whether v is a ValueTime with a valid offset.
func (v ValueView) AsTime() (time.Time, bool) {
	nanos, offset, ok := v.AsTimeParts()
	if !ok {
		return time.Time{}, false
	}
	return timeFromValueParts(nanos, offset), true
}

// AsStringBytes returns the borrowed UTF-8 bytes of a ValueString without allocating.
//
// Returns []byte which borrows the frame string bytes.
// Returns bool which reports whether v is a ValueString.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
//rocq:borrows result.0 from=self claim=P-WIRE-CHECK
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (v ValueView) AsStringBytes() ([]byte, bool) {
	node := v.nodeSlice()
	if len(node) != int(ValueNodeStride) || ValueKind(node[0]) != ValueString {
		return nil, false
	}
	return v.table.stringBytesAt(binary.LittleEndian.Uint32(node[valuePayloadOffset:])), true
}

// AsString copies the string payload of a ValueString into an owned Go string.
//
// Returns string which contains the copied UTF-8 string.
// Returns bool which reports whether v is a ValueString.
//
//rocq:inline claim=P-PERF-INLINE
func (v ValueView) AsString() (string, bool) {
	raw, ok := v.AsStringBytes()
	return string(raw), ok
}

// AsBytes returns the borrowed raw bytes of a ValueBytes without allocating.
//
// Returns []byte which borrows the frame blob bytes.
// Returns bool which reports whether v is a ValueBytes.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
//rocq:borrows result.0 from=self claim=P-WIRE-CHECK
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (v ValueView) AsBytes() ([]byte, bool) {
	node := v.nodeSlice()
	if len(node) != int(ValueNodeStride) || ValueKind(node[0]) != ValueBytes {
		return nil, false
	}
	return v.table.blobBytesAt(binary.LittleEndian.Uint32(node[valuePayloadOffset:])), true
}

// ListLen returns the number of elements in a ValueList, or 0 for other kinds and for a
// list whose element range lies outside the table.
//
// Returns int which gives the list element count.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v ValueView) ListLen() int {
	_, count, ok := v.listRange()
	if !ok {
		return 0
	}
	return int(count)
}

// ListAt returns a zero-copy ValueView for element index of a ValueList.
//
// Takes index (int) which selects the zero-based element index.
//
// Returns ValueView which borrows the element or is ValueNull when out of range.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v ValueView) ListAt(index int) ValueView {
	start, count, ok := v.listRange()
	if !ok || index < 0 || uint64(index) >= uint64(count) {
		return ValueView{table: nil, ref: 0}
	}
	return ValueView{table: v.table, ref: start + uint32(index) + 1} //nolint:gosec // index < count and start+count <= NodeCount
}

// List returns an iterator over the elements of a ValueList in index order.
//
// The iterator yields nothing for other kinds.
//
// Returns iter.Seq[ValueView] which yields each element view.
func (v ValueView) List() iter.Seq[ValueView] {
	return func(yield func(ValueView) bool) {
		start, count, ok := v.listRange()
		if !ok {
			return
		}
		for index := range count {
			if !yield(ValueView{table: v.table, ref: start + index + 1}) {
				return
			}
		}
	}
}

// Map returns an iterator over the entries of a ValueMap in sorted key order.
//
// The iterator yields nothing for other kinds. Each key borrows the frame bytes.
//
// Returns iter.Seq2[[]byte, ValueView] which yields each key and value view.
func (v ValueView) Map() iter.Seq2[[]byte, ValueView] {
	return func(yield func([]byte, ValueView) bool) {
		entries, count := v.mapEntriesSlice()
		if count == 0 {
			return
		}
		table := v.table
		offsets := table.StringOffsets
		data := table.StringData
		stringCount := table.StringCount
		offsets16 := table.StringOffsets16
		for index := range count {
			offset := uint64(index) << valueMapEntryStrideShift
			keyRef := binary.LittleEndian.Uint32(entries[offset:])
			valRef := binary.LittleEndian.Uint32(entries[offset+valueMapValueOffset:])
			var entry ValueView
			if valRef != 0 {
				entry = ValueView{table: table, ref: valRef}
			}
			if !yield(lookupSplitSlabBytes(offsets, data, stringCount, keyRef, offsets16), entry) {
				return
			}
		}
	}
}

// MapLen returns the number of entries in a ValueMap, or 0 for other kinds and for a map
// whose entry range lies outside the table.
//
// Returns int which gives the map entry count.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v ValueView) MapLen() int {
	_, count := v.mapEntriesSlice()
	return count
}

// MapKeyBytesAt returns the borrowed UTF-8 key bytes of entry index in a ValueMap.
//
// Takes index (int) which selects the zero-based sorted entry index.
//
// Returns []byte which borrows the UTF-8 key bytes or is nil when out of range.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
//rocq:borrows result from=self claim=P-WIRE-CHECK
func (v ValueView) MapKeyBytesAt(index int) []byte {
	keyRef, _, ok := v.mapEntryAt(index)
	if !ok {
		return nil
	}
	return v.table.stringBytesAt(keyRef)
}

// MapKeyAt returns an owned copy of the key of entry index in a ValueMap.
//
// Takes index (int) which selects the zero-based sorted entry index.
//
// Returns string which contains the entry key or is empty when out of range.
//
//rocq:inline claim=P-PERF-INLINE
func (v ValueView) MapKeyAt(index int) string {
	return string(v.MapKeyBytesAt(index))
}

// MapValueAt returns a zero-copy ValueView for the value of entry index in a ValueMap.
//
// Takes index (int) which selects the zero-based sorted entry index.
//
// Returns ValueView which borrows the entry value or is ValueNull when out of range.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v ValueView) MapValueAt(index int) ValueView {
	_, valRef, ok := v.mapEntryAt(index)
	if !ok || valRef == 0 {
		return ValueView{table: nil, ref: 0}
	}
	return ValueView{table: v.table, ref: valRef}
}

// MapEntryBytesAt returns the borrowed UTF-8 key bytes and value view for entry index in
// a ValueMap with a single entry lookup.
//
// Takes index (int) which selects the zero-based sorted entry index.
//
// Returns []byte which borrows the UTF-8 key bytes or is nil when out of range.
// Returns ValueView which borrows the entry value or is ValueNull when out of range.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
//rocq:borrows result.0 from=self claim=P-WIRE-CHECK
func (v ValueView) MapEntryBytesAt(index int) ([]byte, ValueView) {
	keyRef, valRef, ok := v.mapEntryAt(index)
	if !ok {
		return nil, ValueView{table: nil, ref: 0}
	}
	key := v.table.stringBytesAt(keyRef)
	if valRef == 0 {
		return key, ValueView{table: nil, ref: 0}
	}
	return key, ValueView{table: v.table, ref: valRef}
}

// FindMapKey looks up key in a sorted ValueMap by binary search without allocating.
//
// Takes key (string) which specifies the UTF-8 key to look up.
//
// Returns ValueView which borrows the matching entry value.
// Returns bool which reports whether key was found.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func (v ValueView) FindMapKey(key string) (ValueView, bool) {
	entries, count := v.mapEntriesSlice()
	if count == 0 {
		return ValueView{table: nil, ref: 0}, false
	}
	table := v.table
	offsets := table.StringOffsets
	data := table.StringData
	stringCount := table.StringCount
	offsets16 := table.StringOffsets16
	low, high := 0, count
	for low < high {
		middle := int(uint(low+high) >> 1)
		entryOffset := middle << valueMapEntryStrideShift
		keyRef := binary.LittleEndian.Uint32(entries[entryOffset:])
		entryKey := lookupSplitSlabBytes(offsets, data, stringCount, keyRef, offsets16)
		order := CompareBytesString(entryKey, key)
		switch {
		case order < 0:
			low = middle + 1
		case order > 0:
			high = middle
		default:
			valRef := binary.LittleEndian.Uint32(entries[entryOffset+valueMapValueOffset:])
			if valRef == 0 {
				return ValueView{table: nil, ref: 0}, true
			}
			return ValueView{table: table, ref: valRef}, true
		}
	}
	return ValueView{table: nil, ref: 0}, false
}

// FindMapKeyBytes looks up key in a sorted ValueMap by binary search without allocating.
//
// Takes key ([]byte) which specifies the UTF-8 key bytes to look up.
//
// Returns ValueView which borrows the matching entry value.
// Returns bool which reports whether key was found.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
//rocq:borrows key claim=P-WIRE-CHECK
func (v ValueView) FindMapKeyBytes(key []byte) (ValueView, bool) {
	entries, count := v.mapEntriesSlice()
	if count == 0 {
		return ValueView{table: nil, ref: 0}, false
	}
	table := v.table
	offsets := table.StringOffsets
	data := table.StringData
	stringCount := table.StringCount
	offsets16 := table.StringOffsets16
	low, high := 0, count
	for low < high {
		middle := int(uint(low+high) >> 1)
		entryOffset := middle << valueMapEntryStrideShift
		keyRef := binary.LittleEndian.Uint32(entries[entryOffset:])
		order := bytes.Compare(lookupSplitSlabBytes(offsets, data, stringCount, keyRef, offsets16), key)
		switch {
		case order < 0:
			low = middle + 1
		case order > 0:
			high = middle
		default:
			valRef := binary.LittleEndian.Uint32(entries[entryOffset+valueMapValueOffset:])
			if valRef == 0 {
				return ValueView{table: nil, ref: 0}, true
			}
			return ValueView{table: table, ref: valRef}, true
		}
	}
	return ValueView{table: nil, ref: 0}, false
}

// Decode copies v and all of its descendants into an owned Value independent of the
// frame.
//
// Decode follows at most table.MaxDepth levels and visits each node and map entry of the
// table at most once, so a broken or unverified table cannot make it loop or allocate
// without bound. It stops at the first problem and returns what it decoded so far. For a
// view of a table that ValueVerifier accepted with the same MaxDepth, Decode never stops
// early. Use DecodeWithLimits to see the error and to cap the decoded bytes.
//
// Returns Value which owns all decoded strings, byte slices, lists and maps.
func (v ValueView) Decode() Value {
	if v.table == nil {
		return NullValue()
	}
	decoder := newValueDecoder(v.table, defaultLimitU32(v.table.MaxDepth, DefaultMaxDepth), math.MaxUint64)
	value, _ := decoder.decode(v.ref, 1)
	return value
}

// DecodeWithLimits copies v and all of its descendants into an owned Value and reports
// the first problem as an error.
//
// It visits each node and map entry of the table at most once, follows at most
// limits.MaxDepth levels (the root is level 1, as in ValueVerifier) and copies at most
// limits.MaxBytes bytes of strings, map keys and byte slices. A nil limits selects
// DefaultVerifyLimits.
//
// Takes limits (*VerifyLimits) which supplies MaxDepth and MaxBytes.
//
// Returns Value which owns the decoded value, or ValueNull on error.
// Returns error which wraps ErrLimitExceeded for depth or byte limits, ErrBoundsViolation
// for references outside the table, ErrCycleOrDAGBomb for shared or cyclic nodes, or
// ErrInvalidValue for an unknown kind.
func (v ValueView) DecodeWithLimits(limits *VerifyLimits) (Value, error) {
	if v.table == nil {
		return NullValue(), nil
	}
	effective := effectiveLimits(limits)
	decoder := newValueDecoder(v.table, effective.MaxDepth, effective.MaxBytes)
	value, err := decoder.decode(v.ref, 1)
	if err != nil {
		return NullValue(), err
	}
	return value, nil
}

// nodeSlice returns the 16-byte wire slice for v, or nil when v is null or out of range.
// Accessors check the full length so the compiler can eliminate payload bounds checks.
//
// A zero ref wraps round to math.MaxUint32 in v.ref-1, so the NodeCount check also
// handles ValueNull.
//
// Returns []byte which borrows the 16-byte node or is nil.
//
//rocq:inline callers=ValueView.Kind,ValueView.AsBool,ValueView.AsInt,ValueView.AsUint,ValueView.AsFloat,ValueView.AsTimeParts claim=P-PERF-INLINE
//rocq:inline callers=ValueView.AsStringBytes,ValueView.AsBytes,ValueView.listRange,ValueView.mapEntriesSlice,valueDecoder.decode,jsonValueWalk.appendValue claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows result from=self claim=P-WIRE-CHECK
func (v ValueView) nodeSlice() []byte {
	if v.table == nil || v.ref-1 >= v.table.NodeCount {
		return nil
	}
	offset := uint64(v.ref-1) << valueNodeStrideShift
	if offset+uint64(ValueNodeStride) > uint64(len(v.table.Nodes)) {
		return nil
	}
	return v.table.Nodes[offset : offset+uint64(ValueNodeStride)]
}

// listRange returns the child node range of a ValueList after checking it fits the table.
//
// Returns uint32 which is the zero-based index of the first child node.
// Returns uint32 which is the number of children.
// Returns bool which is false when v is not a ValueList or its range lies outside the
// table.
//
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (v ValueView) listRange() (start, count uint32, ok bool) {
	node := v.nodeSlice()
	if len(node) != int(ValueNodeStride) || ValueKind(node[0]) != ValueList {
		return 0, 0, false
	}
	start = binary.LittleEndian.Uint32(node[valuePayloadOffset:])
	count = binary.LittleEndian.Uint32(node[valueSecondWordOffset:])
	if !v.table.validNodeRange(start, count) {
		return 0, 0, false
	}
	return start, count, true
}

// mapEntriesSlice returns the contiguous 8-byte entry slice and entry count of a
// ValueMap.
//
// Returns []byte which borrows count*ValueMapEntryStride bytes from table.MapEntries.
// Returns int which gives the validated entry count, or zero if v is not a valid
// ValueMap.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (v ValueView) mapEntriesSlice() ([]byte, int) {
	node := v.nodeSlice()
	if len(node) != int(ValueNodeStride) || ValueKind(node[0]) != ValueMap {
		return nil, 0
	}
	start := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
	count := binary.LittleEndian.Uint32(node[valueSecondWordOffset:])
	entries, ok := v.table.mapEntryRange(start, count)
	if !ok {
		return nil, 0
	}
	return entries, int(count)
}

// mapEntryAt returns the (keyRef, valueRef) pair for map entry index, or false if
// invalid.
//
// Takes index (int) which selects the zero-based sorted entry index.
//
// Returns uint32 which is the entry's StringSlab key reference.
// Returns uint32 which is the entry's 1-based value node reference (0 for null).
// Returns bool which reports whether index was in bounds.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func (v ValueView) mapEntryAt(index int) (keyRef, valRef uint32, ok bool) {
	entries, count := v.mapEntriesSlice()
	if index < 0 || index >= count {
		return 0, 0, false
	}
	offset := index << valueMapEntryStrideShift
	keyRef = binary.LittleEndian.Uint32(entries[offset:])
	valRef = binary.LittleEndian.Uint32(entries[offset+valueMapValueOffset:])
	return keyRef, valRef, true
}

// validNodeRange reports whether count nodes starting at zero-based index start lie
// inside both NodeCount and the Nodes bytes.
//
// Takes start (uint32) which is the zero-based index of the first node.
// Takes count (uint32) which is the number of nodes.
//
// Returns bool which is true when the whole range is readable.
//
//rocq:inline callers=ValueView.listRange,valueDecoder.decodeList claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires self != nil claim=P-WIRE-CHECK
func (t *ValueTable) validNodeRange(start, count uint32) bool {
	end := uint64(start) + uint64(count)
	return end <= uint64(t.NodeCount) && end<<valueNodeStrideShift <= uint64(len(t.Nodes))
}

// mapEntryRange returns the bytes of count map entries starting at zero-based index
// start.
//
// Takes start (uint32) which is the zero-based index of the first entry.
// Takes count (uint32) which is the number of entries.
//
// Returns []byte which borrows the entries, or nil when count is zero or out of range.
// Returns bool which is false when the range lies outside MapEntryCount or MapEntries.
//
//rocq:inline callers=ValueView.mapEntriesSlice,valueDecoder.decodeMap claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires self != nil claim=P-WIRE-CHECK
//rocq:borrows result.0 from=self claim=P-WIRE-CHECK
func (t *ValueTable) mapEntryRange(start, count uint32) ([]byte, bool) {
	if count == 0 {
		return nil, false
	}
	end := uint64(start) + uint64(count)
	if end > uint64(t.MapEntryCount) {
		return nil, false
	}
	startByte := uint64(start) << valueMapEntryStrideShift
	endByte := end << valueMapEntryStrideShift
	if startByte > endByte || endByte > uint64(len(t.MapEntries)) {
		return nil, false
	}
	return t.MapEntries[startByte:endByte], true
}

// decode copies the node at ref and its descendants.
//
// Takes ref (uint32) which is 0 for null or a 1-based node reference.
// Takes depth (uint32) which gives the depth of ref.
//
// Returns Value which holds the decoded value, or the part decoded before an error.
// Returns error which reports the first limit, bounds, kind or time offset failure.
func (d *valueDecoder) decode(ref, depth uint32) (Value, error) {
	if ref == 0 {
		return NullValue(), nil
	}
	node := ValueView{table: d.table, ref: ref}.nodeSlice()
	if len(node) != int(ValueNodeStride) {
		return NullValue(), ErrBoundsViolation
	}
	if depth > d.maxDepth {
		return NullValue(), ErrLimitExceeded
	}
	if d.nodesLeft == 0 {
		return NullValue(), ErrCycleOrDAGBomb
	}
	d.nodesLeft--
	payload := binary.LittleEndian.Uint64(node[valuePayloadOffset:])
	switch ValueKind(node[0]) {
	case ValueNull:
		return NullValue(), nil
	case ValueBool:
		return BoolValue(node[valuePayloadOffset] != 0), nil
	case ValueInt, ValueUint, ValueFloat:
		return Value{entries: nil, text: "", bytes: nil, list: nil, bits: payload, offset: 0, kind: ValueKind(node[0])}, nil
	case ValueString:
		raw, err := d.stringBytes(uint32(payload)) //nolint:gosec // the low word holds the StringRef
		if err != nil || len(raw) == 0 {
			return StringValue(""), err
		}
		return StringValue(string(raw)), nil
	case ValueBytes:
		raw, err := d.blobBytes(uint32(payload)) //nolint:gosec // the low word holds the BlobRef
		if err != nil || len(raw) == 0 {
			return BytesValue(nil), err
		}
		return BytesValue(bytes.Clone(raw)), nil
	case ValueList:
		return d.decodeList(node, depth)
	case ValueMap:
		return d.decodeMap(node, depth)
	case ValueTime:
		offset := valueNodeTimeOffset(node)
		if !validValueTimeOffset(offset) {
			return NullValue(), ErrInvalidValue
		}
		return Value{entries: nil, text: "", bytes: nil, list: nil, bits: payload, offset: offset, kind: ValueTime}, nil
	default:
		return NullValue(), ErrInvalidValue
	}
}

// stringBytes resolves a StringRef and charges its length to the byte budget.
//
// Takes reference (uint32) which is 0 for empty or a 1-based StringSlab reference.
//
// Returns []byte which borrows the string bytes.
// Returns error which reports an out-of-range reference or an exhausted byte budget.
func (d *valueDecoder) stringBytes(reference uint32) ([]byte, error) {
	if reference > d.table.StringCount {
		return nil, ErrBoundsViolation
	}
	raw := d.table.stringBytesAt(reference)
	return raw, d.charge(uint64(len(raw)))
}

// blobBytes resolves a BlobRef and charges its length to the byte budget.
//
// Takes reference (uint32) which is 0 for empty or a 1-based BlobSlab reference.
//
// Returns []byte which borrows the blob bytes.
// Returns error which reports an out-of-range reference or an exhausted byte budget.
func (d *valueDecoder) blobBytes(reference uint32) ([]byte, error) {
	if reference > d.table.BlobCount {
		return nil, ErrBoundsViolation
	}
	raw := d.table.blobBytesAt(reference)
	return raw, d.charge(uint64(len(raw)))
}

// charge takes length bytes from the byte budget.
//
// Takes length (uint64) which counts the bytes to copy.
//
// Returns error which is ErrLimitExceeded when the budget is too small.
func (d *valueDecoder) charge(length uint64) error {
	if length > d.bytesLeft {
		return ErrLimitExceeded
	}
	d.bytesLeft -= length
	return nil
}

// decodeList decodes a ValueList node using its contiguous child range.
//
// Takes node ([]byte) which supplies the 16-byte list node.
// Takes depth (uint32) which gives the depth of the list node.
//
// Returns Value which holds the decoded list, or the part decoded before an error.
// Returns error which reports bounds, budget or child problems.
func (d *valueDecoder) decodeList(node []byte, depth uint32) (Value, error) {
	start := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
	count := binary.LittleEndian.Uint32(node[valueSecondWordOffset:])
	if count == 0 {
		return ListValue(), nil
	}
	if !d.table.validNodeRange(start, count) {
		return ListValue(), ErrBoundsViolation
	}
	if count > d.nodesLeft {
		return ListValue(), ErrCycleOrDAGBomb
	}
	items := make([]Value, count)
	for index := range count {
		item, err := d.decode(start+index+1, depth+1)
		items[index] = item
		if err != nil {
			return ListValue(items[:index+1]...), err
		}
	}
	return ListValue(items...), nil
}

// decodeMap decodes a ValueMap node using its contiguous entry range.
//
// Takes node ([]byte) which supplies the 16-byte map node.
// Takes depth (uint32) which gives the depth of the map node.
//
// Returns Value which holds the decoded map, or the part decoded before an error.
// Returns error which reports bounds, budget or child problems.
func (d *valueDecoder) decodeMap(node []byte, depth uint32) (Value, error) {
	start := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
	count := binary.LittleEndian.Uint32(node[valueSecondWordOffset:])
	if count == 0 {
		return MapValue(nil), nil
	}
	rawEntries, ok := d.table.mapEntryRange(start, count)
	if !ok {
		return MapValue(nil), ErrBoundsViolation
	}
	if count > d.entriesLeft {
		return MapValue(nil), ErrCycleOrDAGBomb
	}
	d.entriesLeft -= count
	entries := make(map[string]Value, count)
	for index := range count {
		entryOffset := uint64(index) << valueMapEntryStrideShift
		keyRef := binary.LittleEndian.Uint32(rawEntries[entryOffset:])
		valueRef := binary.LittleEndian.Uint32(rawEntries[entryOffset+valueMapValueOffset:])
		keyBytes, err := d.stringBytes(keyRef)
		if err != nil {
			return MapValue(entries), err
		}
		var key string
		if len(keyBytes) > 0 {
			key = string(keyBytes)
		}
		item, err := d.decode(valueRef, depth+1)
		entries[key] = item
		if err != nil {
			return MapValue(entries), err
		}
	}
	return MapValue(entries), nil
}

// NullValue constructs a ValueNull dynamic value.
//
// Returns Value which represents null.
func NullValue() Value {
	return Value{entries: nil, text: "", bytes: nil, list: nil, bits: 0, offset: 0, kind: ValueNull}
}

// BoolValue constructs a ValueBool dynamic value.
//
// Takes value (bool) which supplies the boolean value.
//
// Returns Value which stores value.
func BoolValue(value bool) Value {
	var bits uint64
	if value {
		bits = 1
	}
	return Value{entries: nil, text: "", bytes: nil, list: nil, bits: bits, offset: 0, kind: ValueBool}
}

// IntValue constructs a ValueInt dynamic value.
//
// Takes value (int64) which supplies the signed integer.
//
// Returns Value which stores value.
func IntValue(value int64) Value {
	//nolint:gosec // The cast preserves the two's complement bits.
	return Value{entries: nil, text: "", bytes: nil, list: nil, bits: uint64(value), offset: 0, kind: ValueInt}
}

// UintValue constructs a ValueUint dynamic value.
//
// Takes value (uint64) which supplies the unsigned integer.
//
// Returns Value which stores value.
func UintValue(value uint64) Value {
	return Value{entries: nil, text: "", bytes: nil, list: nil, bits: value, offset: 0, kind: ValueUint}
}

// FloatValue constructs a ValueFloat dynamic value.
//
// Takes value (float64) which supplies the floating-point number.
//
// Returns Value which stores value.
func FloatValue(value float64) Value {
	return Value{entries: nil, text: "", bytes: nil, list: nil, bits: math.Float64bits(value), offset: 0, kind: ValueFloat}
}

// StringValue constructs a ValueString dynamic value.
//
// Takes value (string) which supplies the UTF-8 string.
//
// Returns Value which stores value.
func StringValue(value string) Value {
	return Value{entries: nil, text: value, bytes: nil, list: nil, bits: 0, offset: 0, kind: ValueString}
}

// BytesValue constructs a ValueBytes dynamic value.
//
// The Value shares value without copying it, so do not change value afterwards.
//
// Takes value ([]byte) which supplies the raw bytes.
//
// Returns Value which stores value.
func BytesValue(value []byte) Value {
	return Value{entries: nil, text: "", bytes: value, list: nil, bits: 0, offset: 0, kind: ValueBytes}
}

// ListValue constructs a ValueList dynamic value.
//
// The Value shares items without copying it, so do not change items afterwards.
//
// Takes items (...Value) which supplies the list elements.
//
// Returns Value which stores items.
func ListValue(items ...Value) Value {
	return Value{entries: nil, text: "", bytes: nil, list: items, bits: 0, offset: 0, kind: ValueList}
}

// MapValue constructs a ValueMap dynamic value.
//
// The Value shares entries without copying it, so do not change entries afterwards.
//
// Takes entries (map[string]Value) which supplies the map entries.
//
// Returns Value which stores entries.
func MapValue(entries map[string]Value) Value {
	return Value{entries: entries, text: "", bytes: nil, list: nil, bits: 0, offset: 0, kind: ValueMap}
}

// TimeValue stores an instant and its zone offset as a ValueTime.
//
// The instant must fit in signed 64-bit Unix nanoseconds. The offset may be at most
// MaxValueTimeOffset seconds east or west of UTC. If either is out of range, AsTime
// reports false and encoding fails with ErrInvalidValue. Use ValueFromAny to get
// ErrValueUnsupported at conversion time.
//
// Takes value (time.Time) which supplies the instant and offset.
//
// Returns Value which has kind ValueTime even when the input is out of range.
func TimeValue(value time.Time) Value {
	nanos, offset, ok := valueTimeParts(value)
	if !ok {
		nanos, offset = 0, valueTimeInvalidOffset
	}
	return Value{
		entries: nil, text: "", bytes: nil, list: nil,
		bits:   uint64(nanos),
		offset: offset,
		kind:   ValueTime,
	}
}

// NewValueView wraps table and ref as a zero-copy ValueView.
//
// Takes table (*ValueTable) which borrows the frame's verified value tables and slabs.
// Takes ref (uint32) which is a 1-based node index or 0 for ValueNull.
//
// Returns ValueView which borrows the value at ref.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
func NewValueView(table *ValueTable, ref uint32) ValueView {
	if ref == 0 || table == nil {
		return ValueView{table: nil, ref: 0}
	}
	return ValueView{table: table, ref: ref}
}

// newValueDecoder creates a decoder whose node and entry budgets match the table size.
//
// Takes table (*ValueTable) which borrows the value sections and slabs.
// Takes maxDepth (uint32) which caps nesting.
// Takes maxBytes (uint64) which caps copied payload bytes.
//
// Returns valueDecoder which is ready to decode one root.
func newValueDecoder(table *ValueTable, maxDepth uint32, maxBytes uint64) valueDecoder {
	return valueDecoder{
		table:       table,
		bytesLeft:   maxBytes,
		nodesLeft:   table.NodeCount,
		entriesLeft: table.MapEntryCount,
		maxDepth:    maxDepth,
	}
}

// valueTimeParts splits a time into Unix nanoseconds and its zone offset in seconds.
//
// Takes value (time.Time) which supplies the time.
//
// Returns int64 which is the time in nanoseconds since the Unix epoch.
// Returns int32 which is the zone offset east of UTC in seconds.
// Returns bool which is false when the time or offset lies outside the wire range.
func valueTimeParts(value time.Time) (nanos int64, offset int32, ok bool) {
	if value.Before(earliestValueTime) || value.After(latestValueTime) {
		return 0, 0, false
	}
	_, zoneOffset := value.Zone()
	if zoneOffset < -MaxValueTimeOffset || zoneOffset > MaxValueTimeOffset {
		return 0, 0, false
	}
	return value.UnixNano(), int32(zoneOffset), true
}

// validValueTimeOffset checks whether a zone offset fits in a ValueTime.
//
// Takes offset (int32) which is the zone offset east of UTC in seconds.
//
// Returns bool which reports whether the magnitude is at most MaxValueTimeOffset.
//
//rocq:inline callers=Value.AsTimeParts,ValueView.AsTimeParts claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CHECK
//rocq:ensures result == (offset >= -86399 && offset <= 86399) claim=P-WIRE-CHECK
func validValueTimeOffset(offset int32) bool {
	return offset >= -MaxValueTimeOffset && offset <= MaxValueTimeOffset
}

// timeFromValueParts restores the instant at the stored zone offset.
//
// Takes nanos (int64) which is the time in nanoseconds since the Unix epoch.
// Takes offset (int32) which is the zone offset east of UTC in seconds.
//
// Returns time.Time which uses a fixed zone for a non-zero offset and UTC for zero.
func timeFromValueParts(nanos int64, offset int32) time.Time {
	instant := time.Unix(0, nanos)
	if offset == 0 {
		return instant.UTC()
	}
	return instant.In(time.FixedZone("", int(offset)))
}

// valueNodeTimeOffset reads the signed zone offset from a ValueTime node.
//
// Reading a node shorter than eight bytes causes a panic.
//
// Takes node ([]byte) which supplies the 16-byte node.
//
// Returns int32 which is the zone offset east of UTC in seconds.
func valueNodeTimeOffset(node []byte) int32 {
	//nolint:gosec // The cast preserves the two's complement bits.
	return int32(binary.LittleEndian.Uint32(node[valueTimeOffsetOffset:]))
}
