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

package digest

import (
	"piko.sh/periwinkle/wire"
)

// WriteValue encodes an owned wire.Value into d using canonical PWKD1 node tags.
//
// depth is the depth of the record that holds the value and is checked against
// d.MaxDepth(). The value then counts its own nesting from 1, as wire.ValueVerifier does,
// so a verified frame never fails here because of where the value sits.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes value (wire.Value) which supplies the dynamic value to digest.
// Takes depth (uint32) which gives the depth of the containing record.
func WriteValue(d *Digester, value wire.Value, depth uint32) {
	if !d.CheckDepth(depth) {
		return
	}
	writeValueNode(d, value, 1)
}

// WriteValueView encodes a zero-copy wire.ValueView into d using canonical PWKD1 node
// tags, matching WriteValue byte for byte.
//
// depth follows the same rules as in WriteValue.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes view (wire.ValueView) which borrows the verified dynamic value.
// Takes depth (uint32) which gives the depth of the containing record.
func WriteValueView(d *Digester, view wire.ValueView, depth uint32) {
	if !d.CheckDepth(depth) {
		return
	}
	writeValueViewNode(d, view, 1)
}

// writeValueNode encodes one owned value node and its descendants.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes value (wire.Value) which supplies the node.
// Takes depth (uint32) which gives the nesting depth inside the value, starting at 1.
func writeValueNode(d *Digester, value wire.Value, depth uint32) {
	if !d.CheckDepth(depth) {
		return
	}
	switch value.Kind() {
	case wire.ValueNull:
		d.Unit()
	case wire.ValueBool:
		boolean, _ := value.AsBool()
		d.Bool(boolean)
	case wire.ValueInt:
		number, _ := value.AsInt()
		d.Int(number)
	case wire.ValueUint:
		number, _ := value.AsUint()
		d.Uint(number)
	case wire.ValueFloat:
		number, _ := value.AsFloat()
		d.Float64(number)
	case wire.ValueString:
		text, _ := value.AsString()
		d.String(text)
	case wire.ValueBytes:
		raw, _ := value.AsBytes()
		d.Bytes(raw)
	case wire.ValueList:
		items, _ := value.AsList()
		d.List(len(items))
		for index := range items {
			writeValueNode(d, items[index], depth+1)
		}
	case wire.ValueTime:
		writeValueTime(d, value)
	case wire.ValueMap:
		entries, _ := value.AsMap()
		d.Map(len(entries))
		start, end := SortedKeys(d, entries)
		for position := start; position < end; position++ {
			key := d.KeyAt(position)
			d.MapKey(key)
			writeValueNode(d, entries[key], depth+1)
		}
		d.PopKeys(start)
	default:
		d.Fail(wire.ErrInvalidValue)
	}
}

// writeValueViewNode encodes one borrowed value node and its descendants.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes view (wire.ValueView) which borrows the node.
// Takes depth (uint32) which gives the nesting depth inside the value, starting at 1.
func writeValueViewNode(d *Digester, view wire.ValueView, depth uint32) {
	if !d.CheckDepth(depth) {
		return
	}
	switch view.Kind() {
	case wire.ValueNull:
		d.Unit()
	case wire.ValueBool:
		boolean, _ := view.AsBool()
		d.Bool(boolean)
	case wire.ValueInt:
		number, _ := view.AsInt()
		d.Int(number)
	case wire.ValueUint:
		number, _ := view.AsUint()
		d.Uint(number)
	case wire.ValueFloat:
		number, _ := view.AsFloat()
		d.Float64(number)
	case wire.ValueString:
		raw, _ := view.AsStringBytes()
		d.StringBytes(raw)
	case wire.ValueBytes:
		raw, _ := view.AsBytes()
		d.Bytes(raw)
	case wire.ValueTime:
		nanos, offset, ok := view.AsTimeParts()
		if !ok {
			d.Fail(wire.ErrInvalidValue)
			return
		}
		d.Time(nanos, offset)
	case wire.ValueList:
		count := view.ListLen()
		d.List(count)
		for index := range count {
			writeValueViewNode(d, view.ListAt(index), depth+1)
		}
	case wire.ValueMap:
		count := view.MapLen()
		d.Map(count)
		for index := range count {
			keyBytes, entryValue := view.MapEntryBytesAt(index)
			d.MapKeyBytes(keyBytes)
			writeValueViewNode(d, entryValue, depth+1)
		}
	default:
		d.Fail(wire.ErrInvalidValue)
	}
}

// writeValueTime writes a TIME node or records wire.ErrInvalidValue for an invalid time.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes value (wire.Value) which supplies the time.
func writeValueTime(d *Digester, value wire.Value) {
	instant, ok := value.AsTime()
	if !ok {
		d.Fail(wire.ErrInvalidValue)
		return
	}
	_, offset := instant.Zone()
	//nolint:gosec // AsTime bounds the offset by wire.MaxValueTimeOffset.
	d.Time(instant.UnixNano(), int32(offset))
}
