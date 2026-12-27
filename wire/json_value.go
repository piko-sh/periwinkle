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
	"strconv"
	"time"
)

const (
	// jsonTimeLayout formats the local date and time of a ValueTime without a zone.
	jsonTimeLayout = "2006-01-02T15:04:05.999999999"

	// secondsPerMinute converts zone offsets between seconds and minutes.
	secondsPerMinute = 60

	// minutesPerHour converts zone offsets between minutes and hours.
	minutesPerHour = 60

	// twoDigitBoundary is the smallest two-digit decimal number.
	twoDigitBoundary = 10
)

// appendWireDynamicValue reads a 4-byte dynamic value reference and formats it natively
// as JSON.
//
// Takes spec (*JSONTypeSpec) which stores the value node slot in TargetIndex and map
// entry slot in TargetSlot.
// Takes byteOffset (uint64) which locates the 4-byte reference in w.frame.Buffer.
// Takes destination ([]byte) which receives the appended JSON value.
// Takes depth (uint32) which tracks recursion depth.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds failures.
func (w *jsonWalker) appendWireDynamicValue(
	spec *JSONTypeSpec,
	byteOffset uint64,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	if byteOffset+verifyRefWidth > uint64(len(w.frame.Buffer)) {
		return nil, ErrBoundsViolation
	}
	ref := binary.LittleEndian.Uint32(w.frame.Buffer[byteOffset : byteOffset+verifyRefWidth])
	return w.appendDynamicValueByRef(spec, ref, destination, depth)
}

// appendDynamicValueByRef formats a dynamic value referenced by ref natively as JSON.
//
// The value counts its own nesting from 1, as ValueVerifier does, so a valid frame never
// fails here because of the depth of the record that holds the value. The whole path from
// the root record must still stay within MaxJSONDepth.
//
// Takes spec (*JSONTypeSpec) which locates the value node and map entry sections.
// Takes ref (uint32) which is 0 for null or a 1-based ValueNode index.
// Takes destination ([]byte) which receives the appended JSON value.
// Takes depth (uint32) which gives the depth of the record that holds the value.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds failures.
func (w *jsonWalker) appendDynamicValueByRef(
	spec *JSONTypeSpec,
	ref uint32,
	destination []byte,
	depth uint32,
) ([]byte, error) {
	if ref == 0 {
		destination = append(destination, jsonNullLiteral...)
		if len(destination) > w.maxBytes {
			return nil, ErrLimitExceeded
		}
		return destination, nil
	}
	table, err := w.buildValueTable(spec.TargetIndex, spec.TargetSlot)
	if err != nil {
		return nil, err
	}
	walk := jsonValueWalk{walker: w, table: &table, baseDepth: depth}
	return walk.appendValue(ref, destination, 1)
}

// buildValueTable constructs a ValueTable borrowing the frame's dynamic value sections.
//
// Takes nodeSlot (uint16) which indexes the _Value section in w.frame.Sections.
// Takes mapSlot (uint16) which indexes the _ValueMapEntry section in w.frame.Sections.
//
// Returns ValueTable which borrows the verified value sections and slabs.
// Returns error which reports invalid slots or out-of-bounds slices.
func (w *jsonWalker) buildValueTable(nodeSlot, mapSlot uint16) (ValueTable, error) {
	if int(nodeSlot) >= len(w.frame.Sections) || int(mapSlot) >= len(w.frame.Sections) {
		return ValueTable{}, ErrInvalidValue
	}
	nodes, err := w.sectionBytes(w.frame.Sections[nodeSlot])
	if err != nil {
		return ValueTable{}, err
	}
	mapEntries, err := w.sectionBytes(w.frame.Sections[mapSlot])
	if err != nil {
		return ValueTable{}, err
	}
	return ValueTable{
		Nodes:           nodes,
		MapEntries:      mapEntries,
		StringOffsets:   w.frame.StringOffsets,
		StringData:      w.frame.StringData,
		BlobOffsets:     w.frame.BlobOffsets,
		BlobData:        w.frame.BlobData,
		NodeCount:       w.frame.Sections[nodeSlot].Count,
		MapEntryCount:   w.frame.Sections[mapSlot].Count,
		StringCount:     w.frame.StringCount,
		BlobCount:       w.frame.BlobCount,
		MaxDepth:        w.maxDepth,
		StringOffsets16: w.frame.StringOffsets16,
		BlobOffsets16:   w.frame.BlobOffsets16,
	}, nil
}

// sectionBytes borrows the bytes of a present, non-empty section from w.frame.Buffer.
//
// Takes meta (SectionMeta) which locates the section.
//
// Returns []byte which borrows the section, or nil when it is absent or empty.
// Returns error which is ErrBoundsViolation when the section lies outside the buffer.
func (w *jsonWalker) sectionBytes(meta SectionMeta) ([]byte, error) {
	if !meta.Present || meta.ByteLength == 0 {
		return nil, nil
	}
	end := uint64(meta.Offset) + uint64(meta.ByteLength)
	if end > uint64(len(w.frame.Buffer)) {
		return nil, ErrBoundsViolation
	}
	return w.frame.Buffer[meta.Offset:end], nil
}

// jsonValueWalk formats one dynamic value tree as JSON.
type jsonValueWalk struct {
	// walker supplies the byte and depth limits.
	walker *jsonWalker

	// table borrows the value sections and slabs.
	table *ValueTable

	// baseDepth gives the depth of the record that holds the value.
	baseDepth uint32
}

// appendValue formats the node at ref within the depth and byte limits.
//
// Takes ref (uint32) which is 0 for null or a 1-based node reference.
// Takes destination ([]byte) which receives the appended JSON bytes.
// Takes depth (uint32) which gives the nesting depth of ref inside the value.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports a limit violation, invalid reference, kind or time offset.
func (j *jsonValueWalk) appendValue(ref uint32, destination []byte, depth uint32) ([]byte, error) {
	w := j.walker
	if depth > w.maxDepth {
		return nil, jsonLimitError(depth)
	}
	if uint64(j.baseDepth)+uint64(depth) > uint64(MaxJSONDepth) {
		return nil, ErrJSONDepthExceeded
	}
	if len(destination) > w.maxBytes {
		return nil, ErrLimitExceeded
	}
	if ref == 0 {
		return w.appendLimited(append(destination, jsonNullLiteral...))
	}
	view := ValueView{table: j.table, ref: ref}
	node := view.nodeSlice()
	if len(node) != int(ValueNodeStride) {
		return nil, ErrBoundsViolation
	}
	payload := binary.LittleEndian.Uint64(node[valuePayloadOffset:])
	switch ValueKind(node[0]) {
	case ValueNull:
		destination = append(destination, jsonNullLiteral...)
	case ValueBool:
		destination = strconv.AppendBool(destination, node[valuePayloadOffset] != 0)
	case ValueInt:
		destination = strconv.AppendInt(destination, int64(payload), jsonDecimalBase) //nolint:gosec // two's complement bit reinterpretation
	case ValueUint:
		destination = strconv.AppendUint(destination, payload, jsonDecimalBase)
	case ValueFloat:
		destination = appendScalarBitsJSON(destination, JSONKindF64, payload)
	case ValueTime:
		offset := valueNodeTimeOffset(node)
		if !validValueTimeOffset(offset) {
			return nil, ErrInvalidValue
		}
		//nolint:gosec // The cast preserves the two's complement bits.
		destination = appendJSONValueTime(destination, int64(payload), offset)
	case ValueString:
		raw, err := w.stringBytes(uint32(payload)) //nolint:gosec // the low word holds the StringRef
		if err != nil {
			return nil, err
		}
		return appendJSONStringLimit(destination, raw, w.maxBytes)
	case ValueBytes:
		raw, err := w.blobBytes(uint32(payload)) //nolint:gosec // the low word holds the BlobRef
		if err != nil {
			return nil, err
		}
		return appendJSONBase64Limit(destination, raw, w.maxBytes)
	case ValueList:
		return j.appendList(node, destination, depth)
	case ValueMap:
		return j.appendMap(node, destination, depth)
	default:
		return nil, ErrInvalidValue
	}
	return w.appendLimited(destination)
}

// appendList formats a ValueList node as a JSON array.
//
// Takes node ([]byte) which supplies the 16-byte list node.
// Takes destination ([]byte) which receives the JSON array.
// Takes depth (uint32) which gives the nesting depth of the list.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds problems.
func (j *jsonValueWalk) appendList(node []byte, destination []byte, depth uint32) ([]byte, error) {
	start := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
	count := binary.LittleEndian.Uint32(node[valueSecondWordOffset:])
	if count > 0 && !j.table.validNodeRange(start, count) {
		return nil, ErrBoundsViolation
	}
	destination = append(destination, '[')
	var err error
	for index := range count {
		if index > 0 {
			destination = append(destination, ',')
		}
		destination, err = j.appendValue(start+index+1, destination, depth+1)
		if err != nil {
			return nil, err
		}
	}
	return j.walker.appendLimited(append(destination, ']'))
}

// appendMap formats a ValueMap node as a JSON object in sorted key order.
//
// Takes node ([]byte) which supplies the 16-byte map node.
// Takes destination ([]byte) which receives the JSON object.
// Takes depth (uint32) which gives the nesting depth of the map.
//
// Returns []byte which contains the updated output buffer on success.
// Returns error which reports depth, byte or bounds problems.
func (j *jsonValueWalk) appendMap(node []byte, destination []byte, depth uint32) ([]byte, error) {
	start := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
	count := binary.LittleEndian.Uint32(node[valueSecondWordOffset:])
	var entries []byte
	if count > 0 {
		var ok bool
		entries, ok = j.table.mapEntryRange(start, count)
		if !ok {
			return nil, ErrBoundsViolation
		}
	}
	destination = append(destination, '{')
	for index := range count {
		if index > 0 {
			destination = append(destination, ',')
		}
		entryOffset := uint64(index) << valueMapEntryStrideShift
		keyRef := binary.LittleEndian.Uint32(entries[entryOffset:])
		valueRef := binary.LittleEndian.Uint32(entries[entryOffset+valueMapValueOffset:])
		keyBytes, err := j.walker.stringBytes(keyRef)
		if err != nil {
			return nil, err
		}
		destination, err = appendJSONStringLimit(destination, keyBytes, j.walker.maxBytes)
		if err != nil {
			return nil, err
		}
		destination = append(destination, ':')
		if valueRef == 0 {
			destination, err = j.walker.appendLimited(append(destination, jsonNullLiteral...))
		} else {
			destination, err = j.appendValue(valueRef, destination, depth+1)
		}
		if err != nil {
			return nil, err
		}
	}
	return j.walker.appendLimited(append(destination, '}'))
}

// appendLimited returns destination, or ErrLimitExceeded when it is longer than maxBytes.
//
// Takes destination ([]byte) which holds the output so far.
//
// Returns []byte which is destination when it fits.
// Returns error which is ErrLimitExceeded when destination is too long.
func (w *jsonWalker) appendLimited(destination []byte) ([]byte, error) {
	if len(destination) > w.maxBytes {
		return nil, ErrLimitExceeded
	}
	return destination, nil
}

// appendJSONValueTime appends a quoted RFC 3339 timestamp with nanosecond precision.
//
// RFC 3339 offsets use whole minutes. Truncating the offset towards zero and adjusting
// the local time by the same amount preserves the instant.
//
// Takes destination ([]byte) which receives the JSON string.
// Takes nanos (int64) which is the time in nanoseconds since the Unix epoch.
// Takes offset (int32) which is the zone offset east of UTC in seconds.
//
// Returns []byte which contains the updated output buffer.
func appendJSONValueTime(destination []byte, nanos int64, offset int32) []byte {
	minutes := int(offset) / secondsPerMinute
	local := time.Unix(0, nanos).UTC().Add(time.Duration(minutes*secondsPerMinute) * time.Second)
	destination = append(destination, '"')
	destination = local.AppendFormat(destination, jsonTimeLayout)
	if minutes == 0 {
		return append(destination, 'Z', '"')
	}
	sign := byte('+')
	if minutes < 0 {
		sign = '-'
		minutes = -minutes
	}
	destination = append(destination, sign)
	destination = appendTwoDigits(destination, minutes/minutesPerHour)
	destination = append(destination, ':')
	destination = appendTwoDigits(destination, minutes%minutesPerHour)
	return append(destination, '"')
}

// appendTwoDigits appends two decimal digits with a leading zero when needed.
//
// Takes destination ([]byte) which receives the digits.
// Takes number (int) which ranges from 0 to 99.
//
// Returns []byte which contains the updated output buffer.
func appendTwoDigits(destination []byte, number int) []byte {
	if number < twoDigitBoundary {
		destination = append(destination, '0')
	}
	return strconv.AppendInt(destination, int64(number), jsonDecimalBase)
}
