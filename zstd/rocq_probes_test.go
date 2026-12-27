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
	"bytes"
	"encoding/binary"
	"errors"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/wire"
)

//rocq:agrees reference=linux/amd64@default claim=P-ZSTD-SIMD
//rocq:inverse probeDeltaDecodeBytes claim=P-ZSTD-SIMD
func probeDeltaEncodeBytes(input []byte) []byte {
	data := append([]byte(nil), input...)
	deltaEncodeBytes(data)
	return data
}

//rocq:agrees reference=linux/amd64@default claim=P-ZSTD-SIMD
func probeDeltaDecodeBytes(input []byte) []byte {
	data := append([]byte(nil), input...)
	deltaDecodeBytes(data)
	return data
}

//rocq:ensures result claim=P-ZSTD-SIMD
func probeDeltaRoundTrip(input []byte) bool {
	if len(input) > 4096 {
		input = input[:4096]
	}
	encoded := append([]byte(nil), input...)
	deltaEncodeBytes(encoded)
	portableEncoded := append([]byte(nil), input...)
	deltaEncodeBytesGo(portableEncoded)
	if !bytes.Equal(encoded, portableEncoded) {
		return false
	}
	decoded := append([]byte(nil), encoded...)
	deltaDecodeBytes(decoded)
	portableDecoded := append([]byte(nil), encoded...)
	deltaDecodeBytesGo(portableDecoded)
	return bytes.Equal(decoded, input) && bytes.Equal(portableDecoded, input)
}

//rocq:agrees reference=linux/amd64@default claim=P-ZSTD-SIMD
func probeTranspose(input []byte, rows, columns int) []byte {
	if rows <= 0 || columns <= 0 {
		return nil
	}
	if rows > 32 {
		rows = 32
	}
	if columns > 32 {
		columns = 32
	}
	total := rows * columns
	if len(input) < total {
		return nil
	}
	output := make([]byte, total)
	transpose(output, input[:total], rows, columns)
	return output
}

func generateTransposeStripArgs(seed byte, shapePick uint8) ([]byte, int, int) {
	shapes := [][2]int{
		{16, 32},
		{16, 48},
		{24, 32},
		{32, 32},
		{48, 32},
		{49, 35},
		{64, 24},
		{64, 32},
		{17, 33},
		{33, 17},
	}
	shape := shapes[int(shapePick)%len(shapes)]
	rows, columns := shape[0], shape[1]
	total := rows * columns
	input := make([]byte, total)
	for index := range input {
		input[index] = seed ^ byte(index*29+index>>2)
	}
	return input, rows, columns
}

//rocq:generator params=input,rows,columns generateTransposeStripArgs
//rocq:agrees reference=linux/amd64@default claim=P-ZSTD-SIMD
func probeTransposeStrip(input []byte, rows, columns int) []byte {
	if rows <= 0 || columns <= 0 || len(input) < rows*columns {
		return nil
	}
	total := rows * columns
	output := make([]byte, total)
	transpose(output, input[:total], rows, columns)
	return output
}

//rocq:ensures result claim=P-ZSTD-SIMD
func probeTransposeInvolution(seed byte, rowsRaw, columnsRaw uint16) bool {
	rows := int(rowsRaw%32) + 1
	columns := int(columnsRaw%maxShuffleStride) + 1
	total := rows * columns
	input := make([]byte, total)
	for index := range input {
		input[index] = seed ^ byte(index*31+index>>3)
	}
	shuffled := make([]byte, total)
	transpose(shuffled, input, rows, columns)

	portable := make([]byte, total)
	transposeGo(portable, input, rows, columns)
	if !bytes.Equal(shuffled, portable) {
		return false
	}
	restored := make([]byte, total)
	transpose(restored, shuffled, columns, rows)
	return bytes.Equal(restored, input)
}

//rocq:ensures result claim=P-ZSTD-FRAMING
func probeShuffleOffsets16RoundTrip(lengths []uint8) bool {
	if len(lengths) > 256 {
		lengths = lengths[:256]
	}
	table := make([]byte, (len(lengths)+1)*offsetWidth16)
	var offset uint16
	binary.LittleEndian.PutUint16(table[0:2], 0)
	for index, length := range lengths {
		offset += uint16(length)
		binary.LittleEndian.PutUint16(table[(index+1)*offsetWidth16:], offset)
	}
	shuffled := make([]byte, len(table))
	restored := make([]byte, len(table))
	shuffleOffsets16(shuffled, table)
	restoreOffsets16(restored, shuffled)
	if !bytes.Equal(restored, table) {
		return false
	}
	viaDispatch := make([]byte, len(table))
	restoredViaDispatch := make([]byte, len(table))
	shuffleOffsets(viaDispatch, table, true)
	restoreOffsets(restoredViaDispatch, viaDispatch, true)
	return bytes.Equal(viaDispatch, shuffled) && bytes.Equal(restoredViaDispatch, table)
}

//rocq:ensures result claim=P-ZSTD-FRAMING
func probeShuffleOffsets32RoundTrip(lengths []uint16) bool {
	if len(lengths) > 256 {
		lengths = lengths[:256]
	}
	table := make([]byte, (len(lengths)+1)*offsetWidth32)
	var offset uint32
	binary.LittleEndian.PutUint32(table[0:4], 0)
	for index, length := range lengths {
		offset += uint32(length)
		binary.LittleEndian.PutUint32(table[(index+1)*offsetWidth32:], offset)
	}
	shuffled := make([]byte, len(table))
	restored := make([]byte, len(table))
	shuffleOffsets32(shuffled, table)
	restoreOffsets32(restored, shuffled)
	if !bytes.Equal(restored, table) {
		return false
	}
	viaDispatch := make([]byte, len(table))
	restoredViaDispatch := make([]byte, len(table))
	shuffleOffsets(viaDispatch, table, false)
	restoreOffsets(restoredViaDispatch, viaDispatch, false)
	return bytes.Equal(viaDispatch, shuffled) && bytes.Equal(restoredViaDispatch, table)
}

func buildProbeStringSlab(entries []string, offsets16 bool) []byte {
	dataBytes := 0
	for _, entry := range entries {
		dataBytes += len(entry)
	}
	tableBytes := slabTableBytes(len(entries), offsets16)
	slab := make([]byte, tableBytes+dataBytes)
	position := 0
	for index, entry := range entries {
		copy(slab[tableBytes+position:], entry)
		position += len(entry)
		if offsets16 {
			binary.LittleEndian.PutUint16(slab[(index+1)*offsetWidth16:], uint16(position))
		} else {
			binary.LittleEndian.PutUint32(slab[(index+1)*offsetWidth32:], uint32(position))
		}
	}
	return slab
}

//rocq:ensures result claim=P-ZSTD-FRAMING
func probeFrontCodeModesRoundTrip(seed byte, modePick uint8, offsets16 bool) bool {
	var (
		entries  []string
		wantMode byte
	)
	prefixChar := byte('a' + (seed % 20))
	switch modePick % 4 {
	case 0:
		entries = make([]string, 20)
		for index := range entries {
			entries[index] = string([]byte{prefixChar, prefixChar + 1, '0' + byte(index/10), '0' + byte(index%10)})
		}
		wantMode = modeFrontCodedNibble
	case 1:
		shared := string(bytes.Repeat([]byte{prefixChar}, 18))
		entries = make([]string, 18)
		for index := range entries {
			entries[index] = shared + string([]byte{'_', '0' + byte(index/10), '0' + byte(index%10)})
		}
		wantMode = modeFrontCodedStringSlab
	case 2:
		shared := string(bytes.Repeat([]byte{prefixChar}, 260))
		entries = make([]string, 16)
		for index := range entries {
			entries[index] = shared + string([]byte{'-', '0' + byte(index/10), '0' + byte(index%10)})
		}
		wantMode = modeFrontCodedStringSlab
	default:
		entries = make([]string, 10)
		for index := range entries {
			entries[index] = string([]byte{prefixChar, '0' + byte(index)})
		}
		wantMode = modeOffsetsDelta
	}

	slab := buildProbeStringSlab(entries, offsets16)
	encoded := appendStringSlabSection(nil, slab, len(entries), offsets16)
	if len(encoded) == 0 || encoded[0] != wantMode {
		return false
	}
	var flags uint8
	if offsets16 {
		flags = wire.SectionFlagOffsets16
	}
	descriptor := wire.SectionDescriptor{
		ID:          wire.SectionIDStringSlab,
		Kind:        wire.SectionKindStringSlab,
		Flags:       flags,
		RecordCount: uint32(len(entries)),
		ByteLength:  uint32(len(slab)),
	}
	restored := make([]byte, len(slab))
	consumed, err := restoreSection(restored, encoded, descriptor)
	return err == nil && consumed == len(encoded) && bytes.Equal(restored, slab)
}

//rocq:ensures result claim=P-ZSTD-FRAMING
func probeFrontCodeHostileRestore(body []byte, countRaw uint8, offsets16 bool, modePick uint8) bool {
	count := uint32(countRaw%24) + minShuffleCount
	tableBytes := slabTableBytes(int(count), offsets16)
	sectionLength := tableBytes + 64
	var flags uint8
	if offsets16 {
		flags = wire.SectionFlagOffsets16
	}
	descriptor := wire.SectionDescriptor{
		ID:          wire.SectionIDStringSlab,
		Kind:        wire.SectionKindStringSlab,
		Flags:       flags,
		RecordCount: count,
		ByteLength:  uint32(sectionLength),
	}
	destination := make([]byte, sectionLength)
	var (
		consumed int
		err      error
	)
	switch modePick % 3 {
	case 0:
		consumed, err = restoreFrontCodedSection(destination, body, descriptor)
	case 1:
		consumed, err = restoreFrontCodedNibbleSection(destination, body, descriptor)
	default:
		consumed, err = restoreOffsetsDeltaSection(destination, body, descriptor)
	}
	if err != nil {
		return true
	}
	return consumed >= 1 && consumed <= 1+len(body)
}

//rocq:ensures result claim=P-ZSTD-LIFECYCLE
func probeCodecClosedRejectsOps(shuffled bool) bool {
	var zero Codec
	if _, err := zero.Compress(nil, nil); !errors.Is(err, ErrClosed) {
		return false
	}
	if _, err := zero.Decompress(nil, nil); !errors.Is(err, ErrClosed) {
		return false
	}
	var (
		codec *Codec
		err   error
	)
	if shuffled {
		codec, err = NewShuffled(nil)
	} else {
		codec, err = New(nil)
	}
	if err != nil {
		return false
	}
	if err := codec.Close(); err != nil {
		return false
	}
	if err := codec.Close(); err != nil {
		return false
	}
	_, compressErr := codec.Compress(nil, nil)
	_, decompressErr := codec.Decompress(nil, nil)
	return errors.Is(compressErr, ErrClosed) && errors.Is(decompressErr, ErrClosed)
}

func buildProbeMultiSectionFrame(payloadByte byte, offsets16 bool) ([]byte, bool) {
	stringsList := make([]string, 20)
	baseChar := byte('a' + (payloadByte % 20))
	for index := range stringsList {
		stringsList[index] = string([]byte{baseChar, baseChar + 1, '/', '0' + byte(index/10), '0' + byte(index%10)})
	}
	stringSlab := buildProbeStringSlab(stringsList, offsets16)

	const blobCount = 10
	const blobLen = 19
	blobSlabLen := slabTableBytes(blobCount, offsets16) + blobCount*blobLen

	var slabFlags uint8
	if offsets16 {
		slabFlags = wire.SectionFlagOffsets16
	}
	sections := []wire.SectionDescriptor{
		{
			ID:          wire.SectionIDStringSlab,
			Kind:        wire.SectionKindStringSlab,
			Flags:       slabFlags,
			RecordCount: uint32(len(stringsList)),
			ByteLength:  uint32(len(stringSlab)),
		},
		{
			ID:          wire.SectionIDBlobSlab,
			Kind:        wire.SectionKindBlobSlab,
			Flags:       slabFlags,
			RecordCount: blobCount,
			ByteLength:  uint32(blobSlabLen),
		},
		{
			ID:           wire.SectionIDFirstSchema,
			Kind:         wire.SectionKindRecordTable,
			RecordCount:  16,
			RecordStride: 24,
			ByteLength:   16 * 24,
		},
		{
			ID:           wire.SectionIDFirstSchema + 1,
			Kind:         wire.SectionKindFixedVector,
			RecordCount:  12,
			RecordStride: 4,
			ByteLength:   12 * 4,
		},
	}
	headerFlags := wire.FlagHasChecksum
	var offsets [4]uint32
	size, err := wire.LayoutFrameWithFlags(headerFlags, sections, []uint16{0, 1, 2, 3}, offsets[:], 0)
	if err != nil {
		return nil, false
	}
	frame := make([]byte, size)
	header := wire.Header{
		FormatVersion:   wire.FormatVersionV1,
		Flags:           headerFlags,
		SectionCount:    uint16(len(sections)),
		RootSectionID:   wire.SectionIDFirstSchema,
		TotalByteLength: uint32(size),
	}
	if err := wire.WriteFrameDirectory(frame, header, sections); err != nil {
		return nil, false
	}
	copy(frame[offsets[0]:], stringSlab)

	blobData := frame[offsets[1]:][:sections[1].ByteLength]
	var writer wire.BlobWriter
	writer.ResetWithFlags(blobData, blobCount, slabFlags)
	for index := range blobCount {
		entry := bytes.Repeat([]byte{payloadByte ^ byte(index)}, blobLen)
		writer.Append(entry)
	}
	if err := writer.Finish(); err != nil {
		return nil, false
	}

	records := frame[offsets[2]:][:sections[2].ByteLength]
	for row := range 16 {
		base := row * 24
		binary.LittleEndian.PutUint64(records[base:], uint64(row)*16+uint64(payloadByte))
		binary.LittleEndian.PutUint64(records[base+8:], uint64(row)^uint64(payloadByte))
		binary.LittleEndian.PutUint64(records[base+16:], uint64(row)*3+1)
	}
	vector := frame[offsets[3]:][:sections[3].ByteLength]
	for index := range 12 {
		binary.LittleEndian.PutUint32(vector[index*4:], uint32(index)*7+uint32(payloadByte))
	}

	header.PayloadCRC32C = wire.ComputeCRC32C(frame)
	if err := wire.WriteFrameHeader(frame, header); err != nil {
		return nil, false
	}
	return frame, true
}

//rocq:ensures result claim=P-ZSTD-FRAMING
func probeCodecRoundTripAndLimit(payloadByte byte, shuffled, offsets16 bool) bool {
	frame, ok := buildProbeMultiSectionFrame(payloadByte, offsets16)
	if !ok {
		return false
	}
	limits := wire.DefaultVerifyLimits(wire.WithMaxBytes(uint64(len(frame))), wire.WithVerifyChecksum(true))
	var (
		codec *Codec
		err   error
	)
	if shuffled {
		codec, err = NewShuffled(&limits)
	} else {
		codec, err = New(&limits)
	}
	if err != nil {
		return false
	}
	defer func() { _ = codec.Close() }()

	if shuffled {
		pws1, shuffleErr := codec.shuffle(frame)
		if shuffleErr != nil || !bytes.HasPrefix(pws1, []byte(shuffledMagic)) {
			return false
		}
	}

	compressed, err := codec.Compress(nil, frame)
	if err != nil || len(compressed) == 0 {
		return false
	}
	restored, err := codec.Decompress(nil, compressed)
	if err != nil || !bytes.Equal(restored, frame) {
		return false
	}
	tightLimits := wire.DefaultVerifyLimits(wire.WithMaxBytes(wire.HeaderSize))
	var tight *Codec
	if shuffled {
		tight, err = NewShuffled(&tightLimits)
	} else {
		tight, err = New(&tightLimits)
	}
	if err != nil {
		return false
	}
	defer func() { _ = tight.Close() }()
	_, limitErr := tight.Decompress(nil, compressed)
	return errors.Is(limitErr, wire.ErrLimitExceeded)
}

func TestRocqProbes(t *testing.T) {
	t.Parallel()

	sample := []byte{1, 3, 6, 10, 15, 21, 28, 36, 45}
	encoded := probeDeltaEncodeBytes(sample)
	require.Equal(t, sample, probeDeltaDecodeBytes(encoded), "delta round trip")
	require.True(t, probeDeltaRoundTrip(sample), "delta round trip probe failed")

	matrix := []byte{1, 2, 3, 4, 5, 6}
	want := []byte{1, 4, 2, 5, 3, 6}
	require.Equal(t, want, probeTranspose(matrix, 2, 3), "transpose")
	for shapePick := range uint8(10) {
		input, rows, cols := generateTransposeStripArgs(0x5c, shapePick)
		got := probeTransposeStrip(input, rows, cols)
		ref := make([]byte, rows*cols)
		transposeGo(ref, input, rows, cols)
		require.Equal(t, ref, got, "transpose strip shapePick=%d (%dx%d)", shapePick, rows, cols)
	}
	for _, columns := range []uint16{0, 1, 3, 7, 15, 23, 31, 63, 127, 255, 511} {
		require.True(t, probeTransposeInvolution(0x3c, 19, columns), "transpose involution failed for columns=%d", columns+1)
	}

	require.True(t, probeShuffleOffsets16RoundTrip([]uint8{0, 1, 5, 16, 255, 0, 12}), "shuffleOffsets16 round-trip probe failed")
	require.True(t, probeShuffleOffsets32RoundTrip([]uint16{0, 1, 255, 256, 4096, 65535, 3}), "shuffleOffsets32 round-trip probe failed")

	for _, offsets16 := range []bool{false, true} {
		for modePick := range uint8(4) {
			require.True(t, probeFrontCodeModesRoundTrip(0x2a, modePick, offsets16),
				"frontcode probe failed for modePick=%d offsets16=%t", modePick, offsets16)
		}
		for modePick := range uint8(3) {
			require.True(t, probeFrontCodeHostileRestore([]byte{0xff, 0x00, 0x01, 0x80}, 4, offsets16, modePick),
				"hostile frontcode restore probe failed for modePick=%d offsets16=%t", modePick, offsets16)
		}
	}

	require.True(t, probeCodecClosedRejectsOps(false), "closed codec probe failed")
	require.True(t, probeCodecClosedRejectsOps(true), "closed shuffled codec probe failed")
	for _, shuffled := range []bool{false, true} {
		for _, offsets16 := range []bool{false, true} {
			require.True(t, probeCodecRoundTripAndLimit(0x5a, shuffled, offsets16),
				"codec round-trip and limit probe failed for shuffled=%t offsets16=%t", shuffled, offsets16)
		}
	}
}
