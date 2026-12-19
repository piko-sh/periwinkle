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

func buildTrustedBenchFrame(b *testing.B, sectionCount int) ([]byte, []SectionSpec, uint16) {
	b.Helper()
	specs := make([]SectionSpec, sectionCount)
	descriptors := make([]SectionDescriptor, sectionCount)
	for index := range sectionCount {
		sectionID := uint16(index + 2)
		specs[index] = SectionSpec{ID: sectionID, Kind: SectionKindRecordTable, Stride: 16, Strides: []uint32{16}}
		descriptors[index] = SectionDescriptor{ID: sectionID, Kind: SectionKindRecordTable, RecordCount: 1, RecordStride: 16, ByteLength: 16}
	}
	return buildTrustedFrame(b, descriptors, 2), specs, 2
}

func BenchmarkOpenTrustedDirectory(b *testing.B) {
	for _, count := range []int{3, 12} {
		frame, specs, rootID := buildTrustedBenchFrame(b, count)
		sections := make([]SectionMeta, count)
		b.Run(fmt.Sprintf("Sections_%d", count), func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := OpenTrustedDirectory(frame, specs, rootID, sections); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
