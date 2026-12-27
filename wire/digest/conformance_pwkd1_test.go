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
	"encoding/binary"
	"encoding/hex"
	"math"
	"time"

	"piko.sh/periwinkle/wire"
)

//rocq:conforms PWKD1 flow=valueParity draws=64
func conformPWKD1ValueParity(
	kind int,
	flag bool,
	signed int,
	negZero bool,
	offset int,
	text string,
) (ownedRefused bool, viewRefused bool, ownedHex string, viewHex string) {
	if kind < 0 || kind > 9 {
		return true, true, "", ""
	}
	var val wire.Value
	switch kind {
	case 0:
		val = wire.NullValue()
	case 1:
		val = wire.BoolValue(flag)
	case 2:
		val = wire.IntValue(int64(signed))
	case 3:
		val = wire.UintValue(uint64(signed & 0x7fffffff))
	case 4:
		f := float64(signed)
		if negZero {
			f = math.Copysign(0, -1)
		}
		val = wire.FloatValue(f)
	case 5:
		val = wire.StringValue(text)
	case 6:
		val = wire.BytesValue([]byte(text))
	case 7:
		clampedOffset := offset % (wire.MaxValueTimeOffset + 1)
		val = wire.TimeValue(time.Unix(0, int64(signed)).In(time.FixedZone("", clampedOffset)))
	case 8:
		val = wire.ListValue(wire.NullValue(), wire.BoolValue(flag), wire.IntValue(int64(signed)))
	default:
		entries := map[string]wire.Value{
			"a": wire.NullValue(),
			"b": wire.IntValue(int64(signed)),
		}
		if text != "" {
			entries[text] = wire.BoolValue(flag)
		}
		val = wire.MapValue(entries)
	}

	d := NewDigester()
	d.Begin(nil)
	WriteValue(d, val, 1)
	ownedSum, ownedErr := d.Sum()
	if ownedErr != nil {
		ownedRefused = true
	} else {
		ownedHex = hex.EncodeToString(ownedSum[:])
	}

	table, ref, buildErr := buildDigestTestValue(val)
	if buildErr != nil {
		viewRefused = true
		return ownedRefused, viewRefused, ownedHex, viewHex
	}
	d.Begin(nil)
	WriteValueView(d, wire.NewValueView(&table, ref), 1)
	viewSum, viewErr := d.Sum()
	if viewErr != nil {
		viewRefused = true
	} else {
		viewHex = hex.EncodeToString(viewSum[:])
	}
	return ownedRefused, viewRefused, ownedHex, viewHex
}

//rocq:conforms PWKD1 flow=nullMapDepth draws=0
func conformPWKD1NullMapDepth(maxDepth int) (collectAccepted bool, verifyAccepted bool, decodeAccepted bool, digestAccepted bool, jsonAccepted bool) {
	if maxDepth < 1 || maxDepth > 4 {
		return false, false, false, false, false
	}
	val := wire.MapValue(map[string]wire.Value{"k": wire.NullValue()})
	for depth := 1; depth < maxDepth; depth++ {
		val = wire.MapValue(map[string]wire.Value{"n": val})
	}
	limits := wire.DefaultVerifyLimits(wire.WithMaxDepth(uint32(maxDepth)))

	var stringsTable wire.StringTable
	var counts wire.ValueCounts
	collectAccepted = wire.CollectValue(val, &stringsTable, &counts, &limits) == nil
	if !collectAccepted {
		return false, false, false, false, false
	}

	table, ref, err := buildDigestTestValue(val)
	if err != nil {
		return collectAccepted, false, false, false, false
	}

	var verifier wire.ValueVerifier
	if initErr := verifier.Init(&table, &limits, nil); initErr == nil {
		if _, refErr := verifier.VerifyRef(ref, 0); refErr == nil {
			verifyAccepted = verifier.Finish() == nil
		}
	}

	view := wire.NewValueView(&table, ref)
	_, decodeErr := view.DecodeWithLimits(&limits)
	decodeAccepted = decodeErr == nil

	d := AcquireDigesterFor(nil, uint32(maxDepth))
	WriteValueView(d, view, 1)
	_, digestErr := d.Sum()
	ReleaseDigester(d)
	digestAccepted = digestErr == nil

	var rootRecord [8]byte
	binary.LittleEndian.PutUint32(rootRecord[:4], ref)
	frame := make([]byte, 0, len(rootRecord)+len(table.Nodes)+len(table.MapEntries))
	rootOff := uint32(len(frame))
	frame = append(frame, rootRecord[:]...)
	nodesOff := uint32(len(frame))
	frame = append(frame, table.Nodes...)
	mapsOff := uint32(len(frame))
	frame = append(frame, table.MapEntries...)

	sections := []wire.SectionMeta{
		{Offset: rootOff, ByteLength: 8, Count: 1, Stride: 8, Present: true},
		{Offset: nodesOff, ByteLength: uint32(len(table.Nodes)), Count: table.NodeCount, Stride: wire.ValueNodeStride, Present: true},
		{Offset: mapsOff, ByteLength: uint32(len(table.MapEntries)), Count: table.MapEntryCount, Stride: wire.ValueMapEntryStride, Present: true},
	}
	schemaDesc := wire.JSONSchema{
		Records: []wire.JSONRecordSpec{{
			Slot:  0,
			Cycle: -1,
			Fields: []wire.JSONFieldSpec{{
				Name:   "v",
				Offset: 0,
				Type:   wire.JSONTypeSpec{Kind: wire.JSONKindValue, TargetIndex: 1, TargetSlot: 2},
			}},
		}},
	}
	jsonFrame := wire.JSONFrame{
		Buffer:          frame,
		Sections:        sections,
		StringOffsets:   table.StringOffsets,
		StringData:      table.StringData,
		StringCount:     table.StringCount,
		StringOffsets16: table.StringOffsets16,
		BlobOffsets:     table.BlobOffsets,
		BlobData:        table.BlobData,
		BlobCount:       table.BlobCount,
		BlobOffsets16:   table.BlobOffsets16,
	}
	_, jsonErr := wire.AppendJSONFromSchema(&schemaDesc, &jsonFrame, 0, nil, 1<<20, uint32(maxDepth))
	jsonAccepted = jsonErr == nil
	return collectAccepted, verifyAccepted, decodeAccepted, digestAccepted, jsonAccepted
}
