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
	"fmt"
	"testing"

	"piko.sh/periwinkle/wire"
)

func buildDigestBenchValue(b *testing.B) (wire.Value, wire.ValueTable, uint32) {
	b.Helper()
	entries := make(map[string]wire.Value, 32)
	for index := range 32 {
		key := fmt.Sprintf("k_%02d", index)
		switch index % 4 {
		case 0:
			entries[key] = wire.IntValue(int64(index))
		case 1:
			entries[key] = wire.StringValue(fmt.Sprintf("val-%02d", index))
		case 2:
			entries[key] = wire.BytesValue([]byte{byte(index), byte(index + 1)})
		case 3:
			entries[key] = wire.ListValue(wire.BoolValue(true), wire.UintValue(uint64(index)))
		}
	}
	value := wire.MapValue(entries)
	table, ref := encodeDigestTestValue(b, value)
	return value, table, ref
}

func BenchmarkDigestWriteValue(b *testing.B) {
	value, _, _ := buildDigestBenchValue(b)
	digester := AcquireDigester()
	defer ReleaseDigester(digester)
	b.ReportAllocs()
	for b.Loop() {
		digester.Begin(nil)
		WriteValue(digester, value, 0)
		if _, err := digester.Sum(); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkDigestWriteValueView(b *testing.B) {
	_, table, ref := buildDigestBenchValue(b)
	view := wire.NewValueView(&table, ref)
	digester := AcquireDigester()
	defer ReleaseDigester(digester)
	b.ReportAllocs()
	for b.Loop() {
		digester.Begin(nil)
		WriteValueView(digester, view, 0)
		if _, err := digester.Sum(); err != nil {
			b.Fatal(err)
		}
	}
}
