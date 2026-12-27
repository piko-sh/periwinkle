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

package zstd

import (
	"encoding/binary"
	"fmt"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/wire"
)

func benchmarkShuffledFrame(b *testing.B, records int) []byte {
	b.Helper()
	const stride = 24
	const headerSize = wire.HeaderSize
	const dirEnd = headerSize + wire.SectionDescriptorSize
	secLen := records * stride
	total := int(wire.Align8(uint64(dirEnd + secLen)))
	frame := make([]byte, total)
	copy(frame[:4], frameMagic)
	binary.LittleEndian.PutUint16(frame[4:], wire.FormatVersionV1)
	binary.LittleEndian.PutUint16(frame[6:], wire.FlagHasChecksum)
	binary.LittleEndian.PutUint32(frame[8:], uint32(total))
	binary.LittleEndian.PutUint16(frame[12:], 1)
	binary.LittleEndian.PutUint16(frame[14:], 2)
	desc := frame[headerSize:dirEnd]
	desc[0] = wire.SectionKindRecordTable
	binary.LittleEndian.PutUint16(desc[2:], 2)
	binary.LittleEndian.PutUint32(desc[4:], dirEnd)
	binary.LittleEndian.PutUint32(desc[8:], uint32(records))
	binary.LittleEndian.PutUint32(desc[12:], stride)
	for i := range records {
		row := frame[dirEnd+i*stride : dirEnd+(i+1)*stride]
		binary.LittleEndian.PutUint64(row[0:], uint64(i)*1000)
		binary.LittleEndian.PutUint64(row[8:], uint64(i)*7+13)
		binary.LittleEndian.PutUint64(row[16:], uint64(i%17))
	}
	crc := wire.ComputeCRC32C(frame)
	binary.LittleEndian.PutUint32(frame[24:28], crc)
	return frame
}

func BenchmarkCodecCompressDecompress(b *testing.B) {
	frame := benchmarkShuffledFrame(b, 512)
	limits := wire.DefaultVerifyLimits()
	for _, mode := range []struct {
		name     string
		shuffled bool
	}{
		{name: "Plain", shuffled: false},
		{name: "Shuffled", shuffled: true},
	} {
		b.Run(mode.name, func(b *testing.B) {
			var codec *Codec
			var err error
			if mode.shuffled {
				codec, err = NewShuffled(&limits)
			} else {
				codec, err = New(&limits)
			}
			require.NoError(b, err)
			defer func() { _ = codec.Close() }()

			compressed, err := codec.Compress(nil, frame)
			require.NoError(b, err)
			dst := make([]byte, 0, len(frame)*2)

			b.Run("Compress", func(b *testing.B) {
				b.ReportAllocs()
				b.SetBytes(int64(len(frame)))
				for b.Loop() {
					dst, err = codec.Compress(dst[:0], frame)
					if err != nil {
						require.NoError(b, err)
					}
				}
			})

			b.Run("Decompress", func(b *testing.B) {
				b.ReportAllocs()
				b.SetBytes(int64(len(frame)))
				for b.Loop() {
					dst, err = codec.Decompress(dst[:0], compressed)
					if err != nil {
						require.NoError(b, err)
					}
				}
			})
		})
	}
}

func BenchmarkShouldDeltaColumn(b *testing.B) {
	for _, size := range []int{256, 4096, 65536} {
		col := make([]byte, size)
		for i := range col {
			col[i] = byte(i * 3)
		}
		b.Run(fmt.Sprintf("Bytes_%d", size), func(b *testing.B) {
			b.ReportAllocs()
			b.SetBytes(int64(size))
			for b.Loop() {
				_ = shouldDeltaColumn(col)
			}
		})
	}
}
