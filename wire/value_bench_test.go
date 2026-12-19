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
	"fmt"
	"testing"
)

func buildBenchDynamicValue(mapKeys int) Value {
	entries := make(map[string]Value, mapKeys+4)
	for index := range mapKeys {
		key := fmt.Sprintf("field_%03d", index)
		switch index % 6 {
		case 0:
			entries[key] = IntValue(int64(index * -17))
		case 1:
			entries[key] = UintValue(uint64(index * 1000))
		case 2:
			entries[key] = FloatValue(float64(index) * 0.25)
		case 3:
			entries[key] = StringValue(fmt.Sprintf("value-payload-%03d", index))
		case 4:
			entries[key] = BoolValue(index%2 == 0)
		case 5:
			entries[key] = BytesValue([]byte{byte(index), byte(index + 1), byte(index + 2), byte(index + 3)})
		}
	}
	entries["nested_list"] = ListValue(
		NullValue(),
		IntValue(42),
		StringValue("nested-string"),
		MapValue(map[string]Value{
			"alpha": BoolValue(true),
			"beta":  UintValue(99),
			"gamma": StringValue("hello world"),
		}),
	)
	entries["nested_map"] = MapValue(map[string]Value{
		"a": IntValue(1),
		"b": IntValue(2),
		"c": ListValue(StringValue("x"), StringValue("y"), StringValue("z")),
		"d": BytesValue([]byte("binary-data-segment")),
	})
	return MapValue(entries)
}

func BenchmarkValueCollect(b *testing.B) {
	value := buildBenchDynamicValue(64)
	var stringsTable StringTable
	var counts ValueCounts
	b.ReportAllocs()
	for b.Loop() {
		stringsTable.Reset()
		counts = ValueCounts{}
		if err := CollectValue(value, &stringsTable, &counts, nil); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkValueWrite(b *testing.B) {
	value := buildBenchDynamicValue(64)
	var stringsTable StringTable
	var counts ValueCounts
	if err := CollectValue(value, &stringsTable, &counts, nil); err != nil {
		b.Fatal(err)
	}
	stringsTable.Finalise()
	nodes := make([]byte, counts.Nodes*uint64(ValueNodeStride))
	mapEntries := make([]byte, counts.MapEntries*uint64(ValueMapEntryStride))
	blobSlab := make([]byte, SlabLength16(counts.Blobs, counts.BlobBytes))
	var blobs BlobWriter
	var writer ValueWriter
	b.ReportAllocs()
	for b.Loop() {
		blobs.ResetWithFlags(blobSlab, counts.Blobs, SectionFlagOffsets16)
		writer.Reset()
		writer.Strings = &stringsTable
		writer.Nodes = nodes
		writer.MapEntries = mapEntries
		if _, err := writer.Write(value, &blobs); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkValueVerify(b *testing.B) {
	for _, size := range []int{8, 64} {
		value := buildBenchDynamicValue(size)
		table, ref := encodeTestValue(b, value, nil)
		strict := DefaultVerifyLimits(WithStrictCanonical())
		compat := DefaultVerifyLimits()
		var seen [8]uint64

		b.Run(fmt.Sprintf("Compat_%d", size), func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				var verifier ValueVerifier
				if err := verifier.Init(&table, &compat, nil); err != nil {
					b.Fatal(err)
				}
				if _, err := verifier.VerifyRef(ref, 0); err != nil {
					b.Fatal(err)
				}
				if err := verifier.Finish(); err != nil {
					b.Fatal(err)
				}
			}
		})

		b.Run(fmt.Sprintf("Strict_%d", size), func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				clear(seen[:])
				var verifier ValueVerifier
				if err := verifier.Init(&table, &strict, seen[:]); err != nil {
					b.Fatal(err)
				}
				if _, err := verifier.VerifyRef(ref, 0); err != nil {
					b.Fatal(err)
				}
				if err := verifier.Finish(); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkValueViewFindMapKey(b *testing.B) {
	for _, size := range []int{8, 64} {
		value := buildBenchDynamicValue(size)
		table, ref := encodeTestValue(b, value, nil)
		view := NewValueView(&table, ref)
		target := fmt.Sprintf("field_%03d", size/2)
		targetBytes := []byte(target)

		b.Run(fmt.Sprintf("String_%d", size), func(b *testing.B) {
			b.ReportAllocs()
			var sink ValueKind
			for b.Loop() {
				found, ok := view.FindMapKey(target)
				if !ok {
					b.Fatal("missing")
				}
				sink = found.Kind()
			}
			_ = sink
		})

		b.Run(fmt.Sprintf("Bytes_%d", size), func(b *testing.B) {
			b.ReportAllocs()
			var sink ValueKind
			for b.Loop() {
				found, ok := view.FindMapKeyBytes(targetBytes)
				if !ok {
					b.Fatal("missing")
				}
				sink = found.Kind()
			}
			_ = sink
		})
	}
}

func BenchmarkValueViewDecode(b *testing.B) {
	value := buildBenchDynamicValue(64)
	table, ref := encodeTestValue(b, value, nil)
	view := NewValueView(&table, ref)
	b.Run("Decode", func(b *testing.B) {
		b.ReportAllocs()
		var sink Value
		for b.Loop() {
			sink = view.Decode()
		}
		_ = sink
	})
	b.Run("DecodeWithLimits", func(b *testing.B) {
		b.ReportAllocs()
		var sink Value
		for b.Loop() {
			decoded, err := view.DecodeWithLimits(nil)
			if err != nil {
				b.Fatal(err)
			}
			sink = decoded
		}
		_ = sink
	})
}

func BenchmarkValueJSONRender(b *testing.B) {
	value := buildBenchDynamicValue(64)
	table, ref := encodeTestValue(b, value, nil)
	rootRecord := make([]byte, 8)
	rootRecord[0] = byte(ref)
	rootRecord[1] = byte(ref >> 8)
	rootRecord[2] = byte(ref >> 16)
	rootRecord[3] = byte(ref >> 24)
	buffer := make([]byte, 0, len(rootRecord)+len(table.Nodes)+len(table.MapEntries))
	buffer = append(buffer, rootRecord...)
	nodesOffset := uint32(len(buffer))
	buffer = append(buffer, table.Nodes...)
	mapOffset := uint32(len(buffer))
	buffer = append(buffer, table.MapEntries...)

	jsonSchema := JSONSchema{
		Records: []JSONRecordSpec{
			{
				Slot: 0,
				Fields: []JSONFieldSpec{
					{
						Name:   "Data",
						Offset: 0,
						Type: JSONTypeSpec{
							Kind:        JSONKindValue,
							TargetIndex: 1,
							TargetSlot:  2,
						},
					},
				},
			},
		},
	}
	jsonFrame := JSONFrame{
		Buffer: buffer,
		Sections: []SectionMeta{
			{Offset: 0, ByteLength: 8, Count: 1, Stride: 8, Present: true},
			{Offset: nodesOffset, ByteLength: uint32(len(table.Nodes)), Count: table.NodeCount, Stride: ValueNodeStride, Present: true},
			{Offset: mapOffset, ByteLength: uint32(len(table.MapEntries)), Count: table.MapEntryCount, Stride: ValueMapEntryStride, Present: true},
		},
		StringOffsets:   table.StringOffsets,
		StringData:      table.StringData,
		BlobOffsets:     table.BlobOffsets,
		BlobData:        table.BlobData,
		StringCount:     table.StringCount,
		BlobCount:       table.BlobCount,
		StringOffsets16: table.StringOffsets16,
		BlobOffsets16:   table.BlobOffsets16,
	}
	output := make([]byte, 0, 8192)
	b.ReportAllocs()
	for b.Loop() {
		var err error
		output, err = AppendJSONFromSchema(&jsonSchema, &jsonFrame, 0, output[:0], DefaultMaxJSONBytes, DefaultMaxDepth)
		if err != nil {
			b.Fatal(err)
		}
	}
}
