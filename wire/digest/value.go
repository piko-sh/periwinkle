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
//
//rocq:allocates 0 except=growth,indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures depth > d.maxDepth ==> d.err != nil && d.length == old(d.length) claim=P-DIGEST-GRAPH
//rocq:ensures old(d.err != nil) ==> d.err != nil && d.length == old(d.length) claim=P-DIGEST-GRAPH
//rocq:ensures d.err == nil ==> d.flushed || d.length > old(d.length) claim=P-DIGEST-ENCODE
//rocq:ensures len(d.keys) == old(len(d.keys)) claim=P-DIGEST-ENCODE
//rocq:generator params=d,value generateOwnedWriter
func WriteValue(d *Digester, value wire.Value, depth uint32) {
	if !d.CheckDepth(depth) {
		return
	}
	writeValueNode(d, &value, 1)
}

// WriteValueView encodes a zero-copy wire.ValueView into d using canonical PWKD1 node
// tags, matching WriteValue byte for byte.
//
// depth follows the same rules as in WriteValue.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes view (wire.ValueView) which borrows the verified dynamic value.
// Takes depth (uint32) which gives the depth of the containing record.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures depth > d.maxDepth ==> d.err != nil && d.length == old(d.length) claim=P-DIGEST-GRAPH
//rocq:ensures old(d.err != nil) ==> d.err != nil && d.length == old(d.length) claim=P-DIGEST-GRAPH
//rocq:ensures d.err == nil ==> d.flushed || d.length > old(d.length) claim=P-DIGEST-ENCODE
//rocq:ensures len(d.keys) == old(len(d.keys)) claim=P-DIGEST-ENCODE
//rocq:generator params=d,view generateViewWriter
func WriteValueView(d *Digester, view wire.ValueView, depth uint32) {
	if !d.CheckDepth(depth) {
		return
	}
	writeValueViewNode(d, view, 1)
}

// writeValueMap encodes an owned map in increasing key order.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes entries (map[string]wire.Value) which supplies the map entries.
// Takes depth (uint32) which gives the map's own depth inside the value.
func writeValueMap(d *Digester, entries map[string]wire.Value, depth uint32) {
	d.Map(len(entries))
	switch len(entries) {
	case 0:
	case 1:
		for key, entry := range entries {
			writeValueMapEntry(d, key, &entry, depth)
		}
	default:
		start, end := SortedKeys(d, entries)
		for position := start; position < end; position++ {
			if d.err != nil {
				break
			}
			key := d.KeyAt(position)
			entry := entries[key]
			writeValueMapEntry(d, key, &entry, depth)
		}
		d.PopKeys(start)
	}
}

// writeValueMapEntry encodes one map key and its value.
//
// A null value adds no depth, as in wire.ValueVerifier.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes key (string) which supplies the map key.
// Takes entry (*wire.Value) which supplies the map value.
// Takes depth (uint32) which gives the map's own depth inside the value.
func writeValueMapEntry(d *Digester, key string, entry *wire.Value, depth uint32) {
	d.MapKey(key)
	if entry.Kind() == wire.ValueNull {
		d.Unit()
		return
	}
	writeValueNode(d, entry, depth+1)
}

// writeValueList encodes an owned list in element order.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes items ([]wire.Value) which supplies the list elements.
// Takes depth (uint32) which gives the list's own depth inside the value.
func writeValueList(d *Digester, items []wire.Value, depth uint32) {
	d.List(len(items))
	for index := range items {
		if d.err != nil {
			break
		}
		writeValueNode(d, &items[index], depth+1)
	}
}

// writeValueViewList encodes a borrowed list in element order.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes view (wire.ValueView) which borrows the list.
// Takes depth (uint32) which gives the list's own depth inside the value.
func writeValueViewList(d *Digester, view wire.ValueView, depth uint32) {
	d.List(view.ListLen())
	for element := range view.List() {
		if d.err != nil {
			break
		}
		writeValueViewNode(d, element, depth+1)
	}
}

// writeValueViewMap encodes a borrowed map in its stored key order.
//
// A null value adds no depth, as in wire.ValueVerifier.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes view (wire.ValueView) which borrows the map.
// Takes depth (uint32) which gives the map's own depth inside the value.
func writeValueViewMap(d *Digester, view wire.ValueView, depth uint32) {
	d.Map(view.MapLen())
	for keyBytes, entryValue := range view.Map() {
		if d.err != nil {
			break
		}
		d.MapKeyBytes(keyBytes)
		if entryValue == (wire.ValueView{}) {
			d.Unit()
		} else if entryValue.Kind() == wire.ValueNull {
			if !entryValue.Valid() {
				d.Fail(wire.ErrInvalidValue)
				break
			}
			d.Unit()
		} else {
			writeValueViewNode(d, entryValue, depth+1)
		}
	}
}

// writeValueNode encodes one owned value node and its descendants.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes value (*wire.Value) which supplies the node and is never nil.
// Takes depth (uint32) which gives the nesting depth inside the value, starting at 1.
//
//rocq:allocates 0 except=growth,indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures depth > d.maxDepth ==> d.err != nil && d.length == old(d.length) claim=P-DIGEST-GRAPH
//rocq:ensures old(d.err != nil) ==> d.err != nil && d.length == old(d.length) claim=P-DIGEST-GRAPH
//rocq:ensures d.err == nil ==> d.flushed || d.length > old(d.length) claim=P-DIGEST-ENCODE
//rocq:ensures len(d.keys) == old(len(d.keys)) claim=P-DIGEST-ENCODE
//rocq:generator params=d,value generateOwnedNodeWriter
func writeValueNode(d *Digester, value *wire.Value, depth uint32) {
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
		writeValueList(d, items, depth)
	case wire.ValueTime:
		writeValueTime(d, value)
	case wire.ValueMap:
		entries, _ := value.AsMap()
		writeValueMap(d, entries, depth)
	default:
		d.Fail(wire.ErrInvalidValue)
	}
}

// writeValueViewNode encodes one borrowed value node and its descendants.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes view (wire.ValueView) which borrows the node.
// Takes depth (uint32) which gives the nesting depth inside the value, starting at 1.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures depth > d.maxDepth ==> d.err != nil && d.length == old(d.length) claim=P-DIGEST-GRAPH
//rocq:ensures old(d.err != nil) ==> d.err != nil && d.length == old(d.length) claim=P-DIGEST-GRAPH
//rocq:ensures d.err == nil ==> d.flushed || d.length > old(d.length) claim=P-DIGEST-ENCODE
//rocq:ensures len(d.keys) == old(len(d.keys)) claim=P-DIGEST-ENCODE
//rocq:generator params=d,view generateViewWriter
func writeValueViewNode(d *Digester, view wire.ValueView, depth uint32) {
	if !d.CheckDepth(depth) {
		return
	}
	switch view.Kind() {
	case wire.ValueNull:
		if !view.Valid() {
			d.Fail(wire.ErrInvalidValue)
			return
		}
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
		writeValueViewList(d, view, depth)
	case wire.ValueMap:
		writeValueViewMap(d, view, depth)
	default:
		d.Fail(wire.ErrInvalidValue)
	}
}

// writeValueTime writes a TIME node or records wire.ErrInvalidValue for an invalid time.
//
// Takes d (*Digester) which receives the PWKD1 node stream.
// Takes value (*wire.Value) which supplies the time.
//
//rocq:allocates 0 except=indirect claim=P-DIGEST-ZEROALLOC
//rocq:ensures d.err == nil ==> d.flushed || d.length == old(d.length) + 1 + float64Bytes + timeOffsetBytes claim=P-DIGEST-ENCODE
//rocq:ensures d.err == nil ==> d.length >= 1 && d.length <= bufferSize claim=P-DIGEST-ENCODE
func writeValueTime(d *Digester, value *wire.Value) {
	nanos, offset, ok := value.AsTimeParts()
	if !ok {
		d.Fail(wire.ErrInvalidValue)
		return
	}
	d.Time(nanos, offset)
}
