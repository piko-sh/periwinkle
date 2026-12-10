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

package zstd_test

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"math/rand/v2"
	"slices"
	"testing"

	kzstd "github.com/klauspost/compress/zstd"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/wire"
	"piko.sh/periwinkle/zstd"
)

func shuffledCodec(t testing.TB, limits *wire.VerifyLimits, options ...zstd.Option) *zstd.Codec {
	t.Helper()
	codec, err := zstd.NewShuffled(limits, options...)
	require.NoError(t, err)
	t.Cleanup(func() {
		assert.NoError(t, codec.Close())
	})
	return codec
}

func decodeRawZstd(t testing.TB, compressed []byte) []byte {
	t.Helper()
	reader, err := kzstd.NewReader(nil, kzstd.WithDecoderConcurrency(1))
	require.NoError(t, err)
	defer reader.Close()
	raw, err := reader.DecodeAll(compressed, nil)
	require.NoError(t, err)
	return raw
}

func encodeRawZstd(t testing.TB, data []byte) []byte {
	t.Helper()
	writer, err := kzstd.NewWriter(nil, kzstd.WithEncoderConcurrency(1))
	require.NoError(t, err)
	defer writer.Close()
	return writer.EncodeAll(data, nil)
}

func buildStringSlab(stringsList []string, offsets16 bool) []byte {
	total := 0
	for _, s := range stringsList {
		total += len(s)
	}
	width := 4
	if offsets16 {
		width = 2
	}
	tableBytes := (len(stringsList) + 1) * width
	buf := make([]byte, tableBytes+total)
	pos := 0
	for i, s := range stringsList {
		copy(buf[tableBytes+pos:], s)
		pos += len(s)
		if offsets16 {
			binary.LittleEndian.PutUint16(buf[(i+1)*2:], uint16(pos))
		} else {
			binary.LittleEndian.PutUint32(buf[(i+1)*4:], uint32(pos))
		}
	}
	return buf
}

func batchFrame(t testing.TB, checksum bool) []byte {
	t.Helper()
	return batchFrameWithOptions(t, checksum, false)
}

func batchFrameWithOptions(t testing.TB, checksum, shortHeader bool) []byte {
	t.Helper()
	sections := []wire.SectionDescriptor{
		{
			ID: wire.SectionIDStringSlab, Kind: wire.SectionKindStringSlab, Flags: wire.SectionFlagOffsets16,
			RecordCount: 8, ByteLength: 18 + 8,
		},
		{
			ID: wire.SectionIDBlobSlab, Kind: wire.SectionKindBlobSlab, Flags: wire.SectionFlagOffsets16,
			RecordCount: 9, ByteLength: 20 + 9*257,
		},
		{
			ID: wire.SectionIDFirstSchema, Kind: wire.SectionKindRecordTable,
			RecordCount: 17, RecordStride: 24, ByteLength: 17 * 24,
		},
		{
			ID: wire.SectionIDFirstSchema + 1, Kind: wire.SectionKindFixedVector,
			RecordCount: 13, RecordStride: 2, ByteLength: 13 * 2,
		},
	}
	var headerFlags uint16
	if checksum {
		headerFlags |= wire.FlagHasChecksum
	}
	if shortHeader {
		headerFlags |= wire.FlagShortHeader
	}
	var offsets [4]uint32
	size, err := wire.LayoutFrameWithFlags(headerFlags, sections, []uint16{0, 1, 2, 3}, offsets[:], 0)
	require.NoError(t, err)
	frame := make([]byte, size)
	header := wire.Header{
		FormatVersion: wire.FormatVersionV1, Flags: headerFlags, SectionCount: 4,
		RootSectionID: wire.SectionIDFirstSchema, TotalByteLength: uint32(size),
	}
	require.NoError(t, wire.WriteFrameDirectory(frame, header, sections))
	for index, section := range sections {
		data := frame[offsets[index]:][:section.ByteLength]
		switch index {
		case 0:
			for i := range uint16(9) {
				binary.LittleEndian.PutUint16(data[2*i:], i)
			}
			copy(data[18:], "abcdefgh")
		case 1:
			var writer wire.BlobWriter
			writer.ResetWithFlags(data, uint64(section.RecordCount), wire.SectionFlagOffsets16)
			for i := range section.RecordCount {
				writer.Append(bytes.Repeat([]byte{byte(i + 1)}, 257))
			}
			require.NoError(t, writer.Finish())
		default:
			for i := range data {
				data[i] = byte(i % 251)
			}
		}
	}
	if checksum {
		binary.LittleEndian.PutUint32(frame[checksumOffset:checksumOffset+4], wire.ComputeCRC32C(frame))
	}
	return frame
}

func frameWithStringSlabAndTable(t testing.TB, stringsList []string, offsets16 bool, tableData []byte, rows, stride uint32, shortHeader bool) []byte {
	t.Helper()
	slab := buildStringSlab(stringsList, offsets16)
	var slabFlags uint8
	if offsets16 {
		slabFlags = wire.SectionFlagOffsets16
	}
	sections := []wire.SectionDescriptor{
		{
			ID: wire.SectionIDStringSlab, Kind: wire.SectionKindStringSlab, Flags: slabFlags,
			RecordCount: uint32(len(stringsList)), ByteLength: uint32(len(slab)),
		},
		{
			ID: wire.SectionIDFirstSchema, Kind: wire.SectionKindRecordTable,
			RecordCount: rows, RecordStride: stride, ByteLength: uint32(len(tableData)),
		},
	}
	var headerFlags uint16
	if shortHeader {
		headerFlags |= wire.FlagShortHeader
	} else {
		headerFlags |= wire.FlagHasChecksum
	}
	var offsets [2]uint32
	size, err := wire.LayoutFrameWithFlags(headerFlags, sections, []uint16{0, 1}, offsets[:], 0)
	require.NoError(t, err)
	frame := make([]byte, size)
	header := wire.Header{
		FormatVersion: wire.FormatVersionV1, Flags: headerFlags, SectionCount: 2,
		RootSectionID: wire.SectionIDFirstSchema, TotalByteLength: uint32(size),
	}
	require.NoError(t, wire.WriteFrameDirectory(frame, header, sections))
	copy(frame[offsets[0]:], slab)
	copy(frame[offsets[1]:], tableData)
	if !shortHeader {
		binary.LittleEndian.PutUint32(frame[checksumOffset:checksumOffset+4], wire.ComputeCRC32C(frame))
	}
	return frame
}

func TestShuffledCodecRoundTripsIntoDestinationAndRefusesUseAfterClose(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name        string
		checksum    bool
		shortHeader bool
	}{
		{name: "full header without checksum", checksum: false, shortHeader: false},
		{name: "full header with checksum", checksum: true, shortHeader: false},
		{name: "short header", checksum: false, shortHeader: true},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			frame := batchFrameWithOptions(t, testCase.checksum, testCase.shortHeader)
			original := slices.Clone(frame)
			options := []wire.VerifyOption{
				wire.WithMaxBytes(uint64(len(frame))),
				wire.WithStrictCanonical(),
				wire.WithRequireChecksum(testCase.checksum),
			}
			if testCase.shortHeader {
				options = append(options, wire.WithStrictShortHeader())
			}
			limits := wire.DefaultVerifyLimits(options...)
			codec := shuffledCodec(t, &limits)
			plain := testCodec(t, &limits)
			storage := make([]byte, 3, 3+codec.MaxCompressedSize())
			copy(storage, "abc")
			compressed, err := codec.Compress(storage, frame)
			require.NoError(t, err, "compress failed")
			require.GreaterOrEqual(t, len(compressed), len(storage), "compress shrank the destination")
			require.Equal(t, original, frame, "compress changed the input frame")
			require.Equal(t, "abc", string(compressed[:3]), "compress changed the destination prefix")
			require.Same(t, &storage[0], &compressed[0], "compress did not append into the destination")
			compressed = compressed[3:]
			got, err := plain.Decompress(nil, compressed)
			require.ErrorIs(t, err, wire.ErrInvalidMagic, "plain codec given PWS1")
			require.Nil(t, got, "plain codec returned %d bytes for PWS1", len(got))
			standard, err := plain.Compress(nil, frame)
			require.NoError(t, err)
			destination := make([]byte, 3, 3+len(frame))
			copy(destination, "xyz")
			for _, stream := range [][]byte{compressed, standard, compressed} {
				got, err := codec.Decompress(destination, stream)
				require.NoError(t, err, "restore failed")
				require.GreaterOrEqual(t, len(got), 3, "restore lost the destination prefix")
				require.Equal(t, original, got[3:], "restored frame changed")
				require.Equal(t, "xyz", string(got[:3]), "restore changed the destination prefix")
				require.Same(t, &destination[0], &got[0], "restore did not append into the destination")
			}
			clear(frame)
			clear(compressed)
			require.NoError(t, codec.Close())
			require.Equal(t, original, destination[3:cap(destination)], "restored bytes borrowed input or codec storage")
			got, err = codec.Compress(nil, original)
			require.ErrorIs(t, err, zstd.ErrClosed, "closed compression")
			require.Nil(t, got, "closed compression returned bytes")
			got, err = codec.Decompress(nil, standard)
			require.ErrorIs(t, err, zstd.ErrClosed, "closed decompression")
			require.Nil(t, got, "closed decompression returned bytes")
		})
	}
}

func TestShuffledStringSlabFrontCoding(t *testing.T) {
	t.Parallel()
	codec := shuffledCodec(t, nil)
	plain := testCodec(t, nil)

	shortStrings := make([]string, 64)
	for i := range shortStrings {
		shortStrings[i] = fmt.Sprintf("https://service.internal.example/api/v1/resource/item-%04d", i)
	}
	table := make([]byte, 16*8)
	shortFrame := frameWithStringSlabAndTable(t, shortStrings, true, table, 16, 8, false)
	compressedShort, err := codec.Compress(nil, shortFrame)
	require.NoError(t, err)
	rawShort := decodeRawZstd(t, compressedShort)
	dirEnd := wire.HeaderSize + 2*wire.SectionDescriptorSize
	require.Equal(t, byte(4), rawShort[dirEnd], "expected modeFrontCodedStringSlab (4)")
	require.Less(t, len(rawShort), len(shortFrame), "expected front-coded PWS1 to shrink vs PWK1")
	gotShort, err := codec.Decompress(nil, compressedShort)
	require.NoError(t, err, "short front-coded round trip failed")
	require.Equal(t, shortFrame, gotShort, "short front-coded round trip changed the frame")

	longStrings := make([]string, 256)
	longPrefix := string(bytes.Repeat([]byte("prefix-segment/"), 20))
	for i := range longStrings {
		longStrings[i] = fmt.Sprintf("%s%s-%04d", longPrefix, bytes.Repeat([]byte{'a' + byte(i%26)}, 260), i)
	}
	longFrame := frameWithStringSlabAndTable(t, longStrings, false, table, 16, 8, false)
	compressedLong, err := codec.Compress(nil, longFrame)
	require.NoError(t, err)
	plainLong, err := plain.Compress(nil, longFrame)
	require.NoError(t, err)
	rawLong := decodeRawZstd(t, compressedLong)
	require.Equal(t, byte(4), rawLong[dirEnd], "expected modeFrontCodedStringSlab (4) for 32-bit long slab")
	gotLong, err := codec.Decompress(nil, compressedLong)
	require.NoError(t, err, "32-bit long front-coded round trip failed")
	require.Equal(t, longFrame, gotLong, "32-bit long front-coded round trip changed the frame")
	if len(compressedLong) > len(plainLong) {
		t.Logf("long front-coded zstd=%d vs plain=%d", len(compressedLong), len(plainLong))
	}

	shortHdrFrame := frameWithStringSlabAndTable(t, shortStrings, true, table, 16, 8, true)
	compressedShortHdr, err := codec.Compress(nil, shortHdrFrame)
	require.NoError(t, err)
	rawShortHdr := decodeRawZstd(t, compressedShortHdr)
	require.Equal(t, byte(4), rawShortHdr[wire.ShortHeaderSize+2*wire.SectionDescriptorSize], "expected front-coding under FlagShortHeader")
	gotShortHdr, err := codec.Decompress(nil, compressedShortHdr)
	require.NoError(t, err, "short-header front-coded round trip failed")
	require.Equal(t, shortHdrFrame, gotShortHdr, "short-header front-coded round trip changed the frame")

	nonMono := slices.Clone(shortFrame)
	sec0, err := wire.ParseSectionDescriptor(nonMono[wire.HeaderSize:])
	require.NoError(t, err)
	binary.LittleEndian.PutUint16(nonMono[sec0.ByteOffset+4:], 1)
	binary.LittleEndian.PutUint32(nonMono[checksumOffset:checksumOffset+4], wire.ComputeCRC32C(nonMono))
	compressedNonMono, err := codec.Compress(nil, nonMono)
	require.NoError(t, err)
	rawNonMono := decodeRawZstd(t, compressedNonMono)
	require.Equal(t, byte(3), rawNonMono[dirEnd], "expected fallback to modeOffsetsDelta (3) for non-monotonic offsets")
	gotNonMono, err := codec.Decompress(nil, compressedNonMono)
	require.NoError(t, err, "non-monotonic StringSlab round trip failed")
	require.Equal(t, nonMono, gotNonMono, "non-monotonic StringSlab round trip changed the frame")

	rng := rand.NewChaCha8([32]byte{99})
	expandStrings := make([]string, 20)
	for i := range expandStrings {
		b := make([]byte, 300)
		_, _ = rng.Read(b)
		b[0] = byte('A' + i)
		expandStrings[i] = string(b)
	}
	expandFrame := frameWithStringSlabAndTable(t, expandStrings, true, table, 16, 8, false)
	compressedExpand, err := codec.Compress(nil, expandFrame)
	require.NoError(t, err)
	rawExpand := decodeRawZstd(t, compressedExpand)
	require.Equal(t, byte(3), rawExpand[dirEnd], "expected fallback to modeOffsetsDelta (3) when front-coding expands")
	gotExpand, err := codec.Decompress(nil, compressedExpand)
	require.NoError(t, err, "expanding fallback round trip failed")
	require.Equal(t, expandFrame, gotExpand, "expanding fallback round trip changed the frame")
}

func TestShuffledStringSlabNibbleFrontCoding(t *testing.T) {
	t.Parallel()
	codec := shuffledCodec(t, nil)
	table := make([]byte, 16*8)
	dirEnd := wire.HeaderSize + 2*wire.SectionDescriptorSize
	shortDirEnd := wire.ShortHeaderSize + 2*wire.SectionDescriptorSize

	shortNibble := make([]string, 64)
	for i := range shortNibble {
		shortNibble[i] = fmt.Sprintf("s%06d", i)
	}
	for _, offsets16 := range []bool{true, false} {
		for _, shortHeader := range []bool{false, true} {
			frame := frameWithStringSlabAndTable(t, shortNibble, offsets16, table, 16, 8, shortHeader)
			compressed, err := codec.Compress(nil, frame)
			require.NoError(t, err, "offsets16=%t shortHeader=%t compress", offsets16, shortHeader)
			raw := decodeRawZstd(t, compressed)
			modePos := dirEnd
			if shortHeader {
				modePos = shortDirEnd
			}
			require.Equal(t, byte(5), raw[modePos], "offsets16=%t shortHeader=%t mode", offsets16, shortHeader)
			got, err := codec.Decompress(nil, compressed)
			require.NoError(t, err, "offsets16=%t shortHeader=%t round trip failed", offsets16, shortHeader)
			require.Equal(t, frame, got, "offsets16=%t shortHeader=%t round trip changed the frame", offsets16, shortHeader)
		}
	}

	compactNibble := make([]string, 32)
	compactNibble[0] = "prefix-01234567"
	for i := 1; i < len(compactNibble); i++ {
		compactNibble[i] = fmt.Sprintf("prefix-01234567%c%04d", 'a'+byte(i%26), i)
	}
	compactFrame := frameWithStringSlabAndTable(t, compactNibble, true, table, 16, 8, false)
	compressedCompact, err := codec.Compress(nil, compactFrame)
	require.NoError(t, err)
	rawCompact := decodeRawZstd(t, compressedCompact)
	require.Equal(t, byte(5), rawCompact[dirEnd], "expected compacted modeFrontCodedNibble (5)")
	gotCompact, err := codec.Decompress(nil, compressedCompact)
	require.NoError(t, err, "compacted nibble round trip failed")
	require.Equal(t, compactFrame, gotCompact, "compacted nibble round trip changed the frame")

	lcp16Strings := make([]string, 20)
	for i := range lcp16Strings {
		lcp16Strings[i] = fmt.Sprintf("0123456789abcdef-%02d", i)
	}
	lcp16Frame := frameWithStringSlabAndTable(t, lcp16Strings, true, table, 16, 8, false)
	compLcp16, err := codec.Compress(nil, lcp16Frame)
	require.NoError(t, err)
	require.Equal(t, byte(4), decodeRawZstd(t, compLcp16)[dirEnd], "expected mode 4 when lcp >= 16")
	gotLcp16, err := codec.Decompress(nil, compLcp16)
	require.NoError(t, err, "lcp=16 mode 4 round trip failed")
	require.Equal(t, lcp16Frame, gotLcp16, "lcp=16 mode 4 round trip changed the frame")

	suffix16Strings := make([]string, 20)
	for i := range suffix16Strings {
		suffix16Strings[i] = fmt.Sprintf("%c0123456789abcde", 'a'+byte(i))
	}
	suffix16Frame := frameWithStringSlabAndTable(t, suffix16Strings, true, table, 16, 8, false)
	compSuffix16, err := codec.Compress(nil, suffix16Frame)
	require.NoError(t, err)
	require.Equal(t, byte(4), decodeRawZstd(t, compSuffix16)[dirEnd], "expected mode 4 when suffixLen >= 16")
	gotSuffix16, err := codec.Decompress(nil, compSuffix16)
	require.NoError(t, err, "suffix=16 mode 4 round trip failed")
	require.Equal(t, suffix16Frame, gotSuffix16, "suffix=16 mode 4 round trip changed the frame")

	compatFrame := frameWithStringSlabAndTable(t, shortNibble, true, table, 16, 8, false)
	_, err = wire.ParseSectionDescriptor(compatFrame[wire.HeaderSize:])
	require.NoError(t, err)
	sec1, err := wire.ParseSectionDescriptor(compatFrame[wire.HeaderSize+wire.SectionDescriptorSize:])
	require.NoError(t, err)
	pwsMode4 := make([]byte, 0, len(compatFrame))
	pwsMode4 = append(pwsMode4, "PWS1"...)
	pwsMode4 = append(pwsMode4, compatFrame[4:dirEnd]...)
	pwsMode4 = append(pwsMode4, 4)
	for i := 1; i < len(shortNibble); i++ {
		pwsMode4 = append(pwsMode4, 0)
	}
	for _, s := range shortNibble {
		pwsMode4 = append(pwsMode4, byte(len(s)))
	}
	for _, s := range shortNibble {
		pwsMode4 = append(pwsMode4, s...)
	}
	pwsMode4 = append(pwsMode4, 0)
	pwsMode4 = append(pwsMode4, compatFrame[sec1.ByteOffset:sec1.ByteOffset+sec1.ByteLength]...)
	gotCompat, err := codec.Decompress(nil, encodeRawZstd(t, pwsMode4))
	require.NoError(t, err, "backward-compatible mode 4 decode failed")
	require.Equal(t, compatFrame, gotCompat, "backward-compatible mode 4 decode changed the frame")
}

func TestAdaptiveColumnDeltaAndWideStrides(t *testing.T) {
	t.Parallel()
	codec := shuffledCodec(t, nil)
	plain := testCodec(t, nil)

	const rows = 512
	const stride = 24
	table := make([]byte, rows*stride)
	rng := rand.NewChaCha8([32]byte{7})
	ts := uint64(1_700_000_000_000_000_000)
	for i := range rows {
		off := i * stride
		ts += 1000 + uint64(i%7)
		binary.LittleEndian.PutUint64(table[off:], ts)
		binary.LittleEndian.PutUint64(table[off+8:], uint64(i)*3+100)
		table[off+16] = byte(i % 4)
	}
	monoFrame := frameWithStringSlabAndTable(t, []string{"a", "b"}, true, table, rows, stride, false)
	compressedMono, err := codec.Compress(nil, monoFrame)
	require.NoError(t, err)
	plainMono, err := plain.Compress(nil, monoFrame)
	require.NoError(t, err)
	require.Less(t, len(compressedMono), len(plainMono), "expected shuffled+delta < plain on monotonic table")
	rawMono := decodeRawZstd(t, compressedMono)
	sec0, _ := wire.ParseSectionDescriptor(monoFrame[wire.HeaderSize:])
	tableStart := wire.HeaderSize + 2*wire.SectionDescriptorSize + int(sec0.ByteLength)
	require.Equal(t, byte(2), rawMono[tableStart], "expected modeTransposedDelta (2)")
	mask := rawMono[tableStart+1 : tableStart+1+3]
	require.False(t, wire.AllZero(mask), "expected non-zero delta mask for monotonic timestamps, got %x", mask)
	gotMono, err := codec.Decompress(nil, compressedMono)
	require.NoError(t, err, "monotonic table round trip failed")
	require.Equal(t, monoFrame, gotMono, "monotonic table round trip changed the frame")

	randomTable := make([]byte, rows*stride)
	_, _ = rng.Read(randomTable)
	randFrame := frameWithStringSlabAndTable(t, []string{"a", "b"}, true, randomTable, rows, stride, false)
	compressedRand, err := codec.Compress(nil, randFrame)
	require.NoError(t, err)
	rawRand := decodeRawZstd(t, compressedRand)
	randMask := rawRand[tableStart+1 : tableStart+1+3]
	require.True(t, wire.AllZero(randMask), "expected zero delta mask for random bytes, got %x", randMask)
	gotRand, err := codec.Decompress(nil, compressedRand)
	require.NoError(t, err, "random table round trip failed")
	require.Equal(t, randFrame, gotRand, "random table round trip changed the frame")

	for _, wide := range []uint32{256, 512, 520} {
		wideTable := make([]byte, 16*int(wide))
		for i := range wideTable {
			wideTable[i] = byte((i / int(wide)) + (i % 13))
		}
		wideFrame := frameWithStringSlabAndTable(t, []string{"a"}, true, wideTable, 16, wide, false)
		comp, err := codec.Compress(nil, wideFrame)
		require.NoError(t, err, "stride %d compress failed", wide)
		raw := decodeRawZstd(t, comp)
		wantPWS1 := wide <= 512
		require.Equal(t, wantPWS1, bytes.HasPrefix(raw, []byte("PWS1")), "stride %d PWS1", wide)
		restored, err := codec.Decompress(nil, comp)
		require.NoError(t, err, "stride %d round trip failed", wide)
		require.Equal(t, wideFrame, restored, "stride %d round trip changed the frame", wide)
	}
}

func TestShuffledCodecFallsBackToPlainStreamWithoutEligibleSections(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		name string
		size int
	}{
		{name: "one-byte blob", size: 1},
		{name: "64 KiB blob", size: 64 << 10},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			plain, shuffled := testCodec(t, nil), shuffledCodec(t, nil)
			frame := frameWithBlob(t, bytes.Repeat([]byte{'a'}, testCase.size), true)
			want, err := plain.Compress(nil, frame)
			require.NoError(t, err)
			got, err := shuffled.Compress(nil, frame)
			require.NoError(t, err, "fallback failed")
			require.Equal(t, want, got, "fallback changed the stream")
		})
	}
}

func TestShuffledDecompressRestoresRawAndTransposedModes(t *testing.T) {
	t.Parallel()
	codec := shuffledCodec(t, nil)
	table := make([]byte, 16*8)
	for i := range table {
		table[i] = byte(i * 3)
	}
	frame := frameWithStringSlabAndTable(t, []string{"a"}, true, table, 16, 8, false)
	sec0, _ := wire.ParseSectionDescriptor(frame[wire.HeaderSize:])
	dirEnd := wire.HeaderSize + 2*wire.SectionDescriptorSize

	pwsRaw := make([]byte, 0, len(frame)+1)
	pwsRaw = append(pwsRaw, "PWS1"...)
	pwsRaw = append(pwsRaw, frame[4:dirEnd]...)
	pwsRaw = append(pwsRaw, frame[sec0.ByteOffset:sec0.ByteOffset+sec0.ByteLength]...)
	pwsRaw = append(pwsRaw, 0)
	pwsRaw = append(pwsRaw, table...)
	gotRaw, err := codec.Decompress(nil, encodeRawZstd(t, pwsRaw))
	require.NoError(t, err, "modeRaw restore failed")
	require.Equal(t, frame, gotRaw, "modeRaw restore changed the frame")

	transposed := make([]byte, len(table))
	for i, v := range table {
		transposed[(i%8)*16+i/8] = v
	}
	pwsTrans := make([]byte, 0, len(frame)+1)
	pwsTrans = append(pwsTrans, "PWS1"...)
	pwsTrans = append(pwsTrans, frame[4:dirEnd]...)
	pwsTrans = append(pwsTrans, frame[sec0.ByteOffset:sec0.ByteOffset+sec0.ByteLength]...)
	pwsTrans = append(pwsTrans, 1)
	pwsTrans = append(pwsTrans, transposed...)
	gotTrans, err := codec.Decompress(nil, encodeRawZstd(t, pwsTrans))
	require.NoError(t, err, "modeTransposed restore failed")
	require.Equal(t, frame, gotTrans, "modeTransposed restore changed the frame")
}

func TestShuffledDecompressRejectsMalformedPWS1Bodies(t *testing.T) {
	t.Parallel()
	frame := batchFrame(t, true)
	limits := wire.DefaultVerifyLimits(wire.WithRequireChecksum(true))
	codec := shuffledCodec(t, &limits)
	valid, err := codec.Compress(nil, frame)
	require.NoError(t, err)
	shuffled := decodeRawZstd(t, valid)

	badCount := slices.Clone(shuffled)
	binary.LittleEndian.PutUint32(badCount[wire.HeaderSize+8:], 0xffffffff)
	badChecksum := slices.Clone(shuffled)
	badChecksum[checksumOffset] ^= 1
	invalidMarker := slices.Clone(shuffled)
	copy(invalidMarker, "PWS2")
	empty := frameWithBlob(t, []byte("small"), true)
	copy(empty, "PWS1")
	trailingGarbage := append(slices.Clone(shuffled), 0x00)
	zeroSections := slices.Clone(shuffled)
	binary.LittleEndian.PutUint16(zeroSections[12:14], 0)
	unalignedTotal := slices.Clone(shuffled)
	binary.LittleEndian.PutUint32(unalignedTotal[8:12], uint32(len(frame)+1))
	badMode := slices.Clone(shuffled)
	badMode[wire.HeaderSize+4*wire.SectionDescriptorSize] = 99
	wrongKindMode := slices.Clone(shuffled)
	wrongKindMode[wire.HeaderSize+4*wire.SectionDescriptorSize] = 1
	frontCodeTooSmall := slices.Clone(shuffled)
	frontCodeTooSmall[wire.HeaderSize+4*wire.SectionDescriptorSize] = 4

	stringsList := make([]string, 16)
	for i := range stringsList {
		stringsList[i] = fmt.Sprintf("prefix-for-mode4-item-%02d", i)
	}
	fcFrame := frameWithStringSlabAndTable(t, stringsList, true, make([]byte, 8*8), 8, 8, false)
	fcCompressed, err := codec.Compress(nil, fcFrame)
	require.NoError(t, err)
	fcRaw := decodeRawZstd(t, fcCompressed)
	fcDirEnd := wire.HeaderSize + 2*wire.SectionDescriptorSize

	badLCP := slices.Clone(fcRaw)
	badLCP[fcDirEnd+1] = 250

	overlongVarint := slices.Clone(fcRaw[:fcDirEnd+1+15])
	overlongVarint = append(overlongVarint, 0xff, 0x80, 0x00)
	overlongVarint = append(overlongVarint, make([]byte, 100)...)

	overflowVarint := slices.Clone(fcRaw[:fcDirEnd+1+15])
	overflowVarint = append(overflowVarint, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01)

	nibbleStrings := make([]string, 16)
	for i := range nibbleStrings {
		nibbleStrings[i] = fmt.Sprintf("item-%02d", i)
	}
	nibbleFrame := frameWithStringSlabAndTable(t, nibbleStrings, true, make([]byte, 8*8), 8, 8, false)
	nibbleCompressed, err := codec.Compress(nil, nibbleFrame)
	require.NoError(t, err)
	nibbleRaw := decodeRawZstd(t, nibbleCompressed)

	nibbleTooSmall := slices.Clone(shuffled)
	nibbleTooSmall[wire.HeaderSize+4*wire.SectionDescriptorSize] = 5

	nibbleWrongKind := slices.Clone(shuffled)
	sec0Batch, _ := wire.ParseSectionDescriptor(frame[wire.HeaderSize:])
	nibbleWrongKind[wire.HeaderSize+4*wire.SectionDescriptorSize+1+int(sec0Batch.ByteLength)] = 5

	nibbleFirstLCP := slices.Clone(nibbleRaw)
	nibbleFirstLCP[fcDirEnd+1] |= 0x10

	nibbleBadLCP := slices.Clone(nibbleRaw)
	nibbleBadLCP[fcDirEnd+2] = 0xf0

	nibbleTruncPacked := slices.Clone(nibbleRaw[:fcDirEnd+1+8])
	nibbleTruncSuffix := slices.Clone(nibbleRaw[:fcDirEnd+1+16+1])

	nibbleSuffixOverflow := slices.Clone(nibbleRaw)
	for i := range 16 {
		nibbleSuffixOverflow[fcDirEnd+1+i] = 0x0f
	}

	nibbleShortTotal := slices.Clone(nibbleRaw)
	nibbleShortTotal[fcDirEnd+1+15] = 0x00

	sec3MaskPos := len(shuffled) - 26 - 1
	badMask := slices.Clone(shuffled)
	badMask[sec3MaskPos] |= 0x80

	testCases := []struct {
		want error
		name string
		data []byte
	}{
		{wire.ErrTruncated, "TruncatedMagic", shuffled[:4]},
		{wire.ErrTruncated, "TruncatedHeader", shuffled[:24]},
		{wire.ErrTruncated, "TruncatedDirectory", shuffled[:wire.HeaderSize+8]},
		{wire.ErrTruncated, "TruncatedPayload", shuffled[:len(shuffled)-1]},
		{wire.ErrInvalidMagic, "InvalidMarker", invalidMarker},
		{wire.ErrNonCanonical, "NoEligibleSection", empty},
		{wire.ErrNonCanonical, "ZeroSections", zeroSections},
		{wire.ErrBoundsViolation, "UnalignedTotal", unalignedTotal},
		{wire.ErrLimitExceeded, "BadRecordCount", badCount},
		{wire.ErrChecksumMismatch, "BadChecksum", badChecksum},
		{wire.ErrBoundsViolation, "TrailingGarbage", trailingGarbage},
		{wire.ErrNonCanonical, "InvalidMode", badMode},
		{wire.ErrNonCanonical, "WrongKindMode", wrongKindMode},
		{wire.ErrNonCanonical, "FrontCodeTooFewEntries", frontCodeTooSmall},
		{wire.ErrNonCanonical, "FrontCodeLCPExceedsPrev", badLCP},
		{wire.ErrNonCanonical, "FrontCodeOverlongVarint", overlongVarint},
		{wire.ErrBoundsViolation, "FrontCodeOverflowVarint", overflowVarint},
		{wire.ErrNonCanonical, "FrontCodeNibbleTooFewEntries", nibbleTooSmall},
		{wire.ErrNonCanonical, "FrontCodeNibbleWrongKind", nibbleWrongKind},
		{wire.ErrNonCanonical, "FrontCodeNibbleFirstLCPNonZero", nibbleFirstLCP},
		{wire.ErrNonCanonical, "FrontCodeNibbleLCPExceedsPrev", nibbleBadLCP},
		{wire.ErrTruncated, "FrontCodeNibbleTruncatedPacked", nibbleTruncPacked},
		{wire.ErrTruncated, "FrontCodeNibbleTruncatedSuffix", nibbleTruncSuffix},
		{wire.ErrBoundsViolation, "FrontCodeNibbleSuffixOverflow", nibbleSuffixOverflow},
		{wire.ErrBoundsViolation, "FrontCodeNibbleTotalMismatch", nibbleShortTotal},
		{wire.ErrNonCanonical, "UnusedDeltaMaskBits", badMask},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			prefix := []byte("prefix")
			got, err := codec.Decompress(prefix, encodeRawZstd(t, testCase.data))
			assert.ErrorIs(t, err, testCase.want)
			assert.Nil(t, got, "returned %d bytes", len(got))
			assert.Equal(t, "prefix", string(prefix), "changed the destination prefix")
		})
	}

	uncheckedLimits := wire.DefaultVerifyLimits(wire.WithVerifyChecksum(false))
	unchecked := shuffledCodec(t, &uncheckedLimits)
	got, err := unchecked.Decompress(nil, encodeRawZstd(t, badChecksum))
	frame[checksumOffset] ^= 1
	require.NoError(t, err, "disabled checksum comparison failed")
	require.Equal(t, frame, got, "disabled checksum comparison changed the frame")
	frame[checksumOffset] ^= 1
	got, err = codec.Decompress(nil, valid)
	require.NoError(t, err, "failed to recover after a rejected stream")
	require.Equal(t, frame, got, "wrong frame after a rejected stream")
}

func TestShuffledCodecEnforcesEveryVerifyLimit(t *testing.T) {
	t.Parallel()
	frame := batchFrame(t, true)
	codec := shuffledCodec(t, nil)
	compressed, err := codec.Compress(nil, frame)
	require.NoError(t, err)
	testCases := []struct {
		option wire.VerifyOption
		name   string
	}{
		{name: "bytes", option: wire.WithMaxBytes(uint64(len(frame) - 1))},
		{name: "sections", option: wire.WithMaxSections(3)},
		{name: "strings", option: wire.WithMaxStrings(7)},
		{name: "blobs", option: wire.WithMaxBlobs(8)},
		{name: "records", option: wire.WithMaxRecordsTotal(29)},
		{name: "record stride", option: wire.WithMaxRecordStride(23)},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			limits := wire.DefaultVerifyLimits(testCase.option)
			limited := shuffledCodec(t, &limits)
			got, err := limited.Compress(nil, frame)
			assert.ErrorIs(t, err, wire.ErrLimitExceeded, "compression")
			assert.Nil(t, got, "compression returned %d bytes", len(got))
			got, err = limited.Decompress(nil, compressed)
			assert.ErrorIs(t, err, wire.ErrLimitExceeded, "decompression")
			assert.Nil(t, got, "decompression returned %d bytes", len(got))
		})
	}
	smallLimits := wire.DefaultVerifyLimits(wire.WithMaxBytes(128))
	small := shuffledCodec(t, &smallLimits)
	corrupt := slices.Clone(compressed)
	corrupt[len(corrupt)-1] ^= 1
	got, err := small.Decompress(nil, corrupt)
	require.ErrorIs(t, err, wire.ErrLimitExceeded, "expected the size failure before a Zstandard checksum error")
	require.Nil(t, got, "corrupt oversized stream returned %d bytes", len(got))
}

func TestReusedShuffledCodecDoesNotAllocate(t *testing.T) {
	if raceEnabled {
		t.Skip("the race detector adds allocations of its own")
	}
	stringsList := make([]string, 32)
	for i := range stringsList {
		stringsList[i] = fmt.Sprintf("https://example.org/events/item-%04d", i)
	}
	nibbleStrings := make([]string, 32)
	for i := range nibbleStrings {
		nibbleStrings[i] = fmt.Sprintf("s%06d", i)
	}
	table := make([]byte, 64*24)
	for i := range 64 {
		binary.LittleEndian.PutUint64(table[i*24:], uint64(1_700_000_000+i*1000))
	}
	testCases := []struct {
		name  string
		frame []byte
	}{
		{"BatchFrame", batchFrame(t, true)},
		{"FrontCodedAndDelta", frameWithStringSlabAndTable(t, stringsList, true, table, 64, 24, false)},
		{"ShortHeaderFrontCoded", frameWithStringSlabAndTable(t, stringsList, true, table, 64, 24, true)},
		{"NibbleFrontCoded", frameWithStringSlabAndTable(t, nibbleStrings, true, table, 64, 24, false)},
		{"ShortHeaderNibble", frameWithStringSlabAndTable(t, nibbleStrings, true, table, 64, 24, true)},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			limits := wire.DefaultVerifyLimits(wire.WithMaxBytes(uint64(len(testCase.frame))))
			codec := shuffledCodec(t, &limits)
			compressed := make([]byte, 0, codec.MaxCompressedSize())
			decoded := make([]byte, 0, len(testCase.frame))
			cycle := func() {
				var err error
				compressed, err = codec.Compress(compressed[:0], testCase.frame)
				require.NoError(t, err)
				decoded, err = codec.Decompress(decoded[:0], compressed)
				require.NoError(t, err)
			}
			assert.Zero(t, testing.AllocsPerRun(50, cycle), "shuffled round trip allocated")
			require.Equal(t, testCase.frame, decoded, "shuffled round trip changed the frame")
		})
	}
}

func FuzzShuffledFrame(f *testing.F) {
	limits := wire.DefaultVerifyLimits(wire.WithMaxBytes(32 << 10))
	codec := shuffledCodec(f, &limits)
	writer, err := kzstd.NewWriter(nil, kzstd.WithEncoderConcurrency(1))
	require.NoError(f, err)
	defer writer.Close()
	reader, err := kzstd.NewReader(nil, kzstd.WithDecoderConcurrency(1))
	require.NoError(f, err)
	defer reader.Close()
	for _, checksum := range []bool{false, true} {
		compressed, err := codec.Compress(nil, batchFrame(f, checksum))
		require.NoError(f, err)
		data, err := reader.DecodeAll(compressed, nil)
		require.NoError(f, err)
		f.Add(data[4:])
	}
	stringsList := make([]string, 20)
	for i := range stringsList {
		stringsList[i] = fmt.Sprintf("fuzz-prefix-for-mode4-%03d", i)
	}
	fcCompressed, err := codec.Compress(nil, frameWithStringSlabAndTable(f, stringsList, true, make([]byte, 16*8), 16, 8, false))
	require.NoError(f, err)
	fcData, err := reader.DecodeAll(fcCompressed, nil)
	require.NoError(f, err)
	f.Add(fcData[4:])

	nibbleList := make([]string, 20)
	for i := range nibbleList {
		nibbleList[i] = fmt.Sprintf("s%06d", i)
	}
	nibbleCompressed, err := codec.Compress(nil, frameWithStringSlabAndTable(f, nibbleList, true, make([]byte, 16*8), 16, 8, false))
	require.NoError(f, err)
	nibbleData, err := reader.DecodeAll(nibbleCompressed, nil)
	require.NoError(f, err)
	f.Add(nibbleData[4:])
	f.Add([]byte{})
	f.Fuzz(func(t *testing.T, body []byte) {
		if len(body) > 32<<10 {
			return
		}
		data := append([]byte("PWS1"), body...)
		got, err := codec.Decompress(nil, writer.EncodeAll(data, nil))
		if err != nil {
			require.Nil(t, got, "partial output after error")
			return
		}
		_, err = wire.OpenDirectory(got, &limits)
		require.NoError(t, err)
		encoded, err := codec.Compress(nil, got)
		require.NoError(t, err)
		restored, err := codec.Decompress(nil, encoded)
		require.NoError(t, err, "round-trip failed")
		require.Equal(t, got, restored, "round-trip mismatch")
	})
}
