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
	"testing"

	"github.com/stretchr/testify/require"
)

func BenchmarkVerifyDAG(b *testing.B) {
	const count = 256
	spec := DAGSpec{
		Vertices:        []DAGNodeSpec{{Slot: 0, EdgeCount: 1}},
		Edges:           []DAGEdgeSpec{{TargetNode: -1, Kind: DAGEdgeRef}},
		AnchorSectionID: 2,
		AnchorIsRoot:    true,
	}
	buf := make([]byte, 4*count)
	for i := range count - 1 {
		binary.LittleEndian.PutUint32(buf[4*i:], uint32(i+2))
	}
	sections := []SectionMeta{{Count: count, ByteLength: 4 * count, Stride: 4, Present: true}}
	limits := DefaultVerifyLimits(WithMaxDepth(count), WithMaxDAGNodes(count))
	b.ReportAllocs()
	for b.Loop() {
		if err := VerifyDAG(buf, &limits, sections, &spec, nil); err != nil {
			require.NoError(b, err)
		}
	}
}

func BenchmarkVerifyStringRecords1(b *testing.B) {
	const records = 512
	const stride = 8
	buf := make([]byte, records*stride)
	for i := range records {
		binary.LittleEndian.PutUint32(buf[i*stride:], uint32(i%16+1))
	}
	meta := SectionMeta{Offset: 0, Count: records, ByteLength: uint32(len(buf)), Stride: stride, Present: true}
	spec := StringRecordSpec{
		Stride:      stride,
		SectionID:   2,
		StrOffsets:  [4]uint32{0},
		PadOffsets:  [4]uint32{4},
		PadLengths:  [4]uint32{4},
		PadCount:    1,
		BoundedMask: 0x555555,
		PaddingMask: 0xaaaaaa,
	}
	b.ReportAllocs()
	b.SetBytes(int64(len(buf)))
	for b.Loop() {
		if err := VerifyStringRecords1(buf, meta, spec, 32, nil, nil); err != nil {
			require.NoError(b, err)
		}
	}
}
