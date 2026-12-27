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
	"math"
	"slices"

	"piko.sh/periwinkle/wire"
)

const (
	// shuffledMagic marks the shuffled layout inside a Zstandard frame.
	shuffledMagic = "PWS1"

	// frameMagic identifies the restored Periwinkle frame.
	frameMagic = "PWK1"

	// minShuffleCount sets the minimum entry count for shuffling a section.
	minShuffleCount = 8

	// minFrontCodeCount sets the minimum string count for front-coding StringSlab.
	minFrontCodeCount = 16

	// maxShuffleStride caps the stride of records and vectors for shuffling.
	maxShuffleStride = 512

	// alignMask checks eight-byte alignment of frame lengths and record strides.
	alignMask = 7

	// bitsPerByte counts the delta-mask bits packed into one byte.
	bitsPerByte = 8

	// deltaMaskBitMask selects the bit position within one delta-mask byte.
	deltaMaskBitMask = 7

	// byteAlphabetSize counts all distinct values of an eight-bit byte.
	byteAlphabetSize = 256

	// renyiDeltaMultiplier scales the sum of squared byte delta frequencies.
	renyiDeltaMultiplier = 4

	// renyiRawMultiplier scales the sum of squared raw byte frequencies.
	renyiRawMultiplier = 5

	// modeRaw identifies an untransformed eligible section accepted only on decode.
	modeRaw byte = 0

	// modeTransposed identifies a transposed table or vector without a delta mask, accepted
	// only on decode.
	modeTransposed byte = 1

	// modeTransposedDelta stores a column bitmask followed by transposed bytes.
	modeTransposedDelta byte = 2

	// modeOffsetsDelta stores offset deltas followed by raw slab data.
	modeOffsetsDelta byte = 3

	// modeFrontCodedStringSlab stores shared prefix lengths, suffix lengths and suffix
	// bytes.
	modeFrontCodedStringSlab byte = 4

	// modeFrontCodedNibble stores packed 4-bit prefix and suffix lengths followed by suffix
	// bytes.
	modeFrontCodedNibble byte = 5

	// smallRestoreBytes is the largest frame restored without an early payload length check.
	//
	// A buffer of this size is cheap, and the section decoders can then report the exact
	// fault of a short payload.
	smallRestoreBytes = 64 << 10
)

// shuffle checks the directory and encodes eligible sections into the PWS1 stream.
//
// Takes frame ([]byte) which contains the original PWK1 message.
//
// Returns []byte which borrows frame if no section qualifies or the codec's scratch
// buffer otherwise.
// Returns error which reports a header, checksum or directory failure.
func (c *Codec) shuffle(frame []byte) ([]byte, error) {
	directory, err := wire.OpenDirectory(frame, &c.limits)
	if err != nil {
		return nil, err
	}
	header := directory.Header()
	if header.SectionCount == 0 {
		return frame, nil
	}
	headerSize := int(min(wire.HeaderByteSize(header.Flags), wire.HeaderSize))
	directoryEnd := headerSize + int(header.SectionCount)*wire.SectionDescriptorSize
	eligible, err := hasEligibleSection(frame[headerSize:directoryEnd], header.SectionCount)
	if err != nil || !eligible {
		return frame, err
	}
	output, err := c.encodeShuffled(frame, headerSize, directoryEnd, header.SectionCount)
	c.scratch = output
	if err != nil {
		return nil, err
	}
	return output, nil
}

// encodeShuffled writes the header, directory and transformed sections into scratch
// storage.
//
// The input must stay unchanged after directory verification.
//
// Takes frame ([]byte) which holds a directory-verified PWK1 frame.
// Takes headerSize (int) which gives the wire width of the header.
// Takes directoryEnd (int) which locates the end of the section directory.
// Takes count (uint16) which gives the number of directory entries.
//
// Returns []byte which holds the encoded PWS1 payload in the codec scratch buffer,
// including a partial payload on failure so the buffer can be reused.
// Returns error which reports an unreadable descriptor.
//
//rocq:no-narrowing claim=P-ZSTD-FRAMING
func (c *Codec) encodeShuffled(frame []byte, headerSize, directoryEnd int, count uint16) ([]byte, error) {
	capacity := uint64(len(frame)) + uint64(len(frame))>>pws1OverheadShift
	if capacity > math.MaxInt {
		return c.scratch[:0], wire.ErrLimitExceeded
	}
	output := slices.Grow(c.scratch[:0], int(capacity))
	output = append(output, shuffledMagic...)
	output = append(output, frame[len(shuffledMagic):directoryEnd]...)
	for index := range int(count) {
		descriptorOffset := headerSize + index*wire.SectionDescriptorSize
		section, err := wire.ParseSectionDescriptor(frame[descriptorOffset:])
		if err != nil {
			return output, err
		}
		start := int(section.ByteOffset)
		input := frame[start : start+int(section.ByteLength)]
		var appendErr error
		output, appendErr = appendEncodedSection(output, input, section)
		if appendErr != nil {
			return output, appendErr
		}
	}
	return output, nil
}

// restore checks the PWS1 directory before allocating space for the PWK1 frame.
//
// Restoration replaces the magic bytes in raw and may overwrite encoded columns. The
// restored frame must pass directory and checksum checks before it is returned.
//
// Takes destination ([]byte) which supplies the caller's prefix and spare capacity.
// Takes raw ([]byte) which holds the decompressed PWS1 stream in codec scratch storage.
//
// Returns []byte which holds the prefix and restored PWK1 frame, or nil on failure.
// Returns error which reports any truncation, bounds, directory or checksum error.
func (c *Codec) restore(destination, raw []byte) ([]byte, error) {
	header, headerSize, directoryEnd, err := parseShuffledHeader(raw, &c.limits)
	if err != nil {
		return nil, err
	}
	dirEndU64 := wire.HeaderByteSize(header.Flags) + uint64(header.SectionCount)*wire.SectionDescriptorSize
	minPayload, err := validateShuffledDirectory(raw[headerSize:directoryEnd], header.TotalByteLength, dirEndU64, &c.limits)
	if err != nil {
		return nil, err
	}
	if header.TotalByteLength > smallRestoreBytes && uint64(len(raw[directoryEnd:])) < minPayload {
		return nil, wire.ErrTruncated
	}
	if uint64(header.TotalByteLength) > math.MaxInt-uint64(len(destination)) {
		return nil, wire.ErrLimitExceeded
	}
	totalLen := int(header.TotalByteLength)
	prefixLen := len(destination)
	result := slices.Grow(destination, totalLen)[:prefixLen+totalLen]
	restored := result[prefixLen:]
	copy(restored[:directoryEnd], raw[:directoryEnd])
	if err := restoreSections(restored, raw[directoryEnd:], raw[headerSize:directoryEnd], header.SectionCount, directoryEnd); err != nil {
		return nil, err
	}
	if _, err := wire.OpenDirectory(restored, &c.limits); err != nil {
		return nil, err
	}
	return result, nil
}

// hasEligibleSection reports whether any descriptor qualifies for PWS1 encoding.
//
// Takes directory ([]byte) which holds count consecutive 16-byte descriptors.
// Takes count (uint16) which gives the number of descriptors.
//
// Returns bool which is true when at least one section qualifies.
// Returns error which reports an unreadable descriptor.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func hasEligibleSection(directory []byte, count uint16) (bool, error) {
	for index := range int(count) {
		section, err := wire.ParseSectionDescriptor(directory[index*wire.SectionDescriptorSize:])
		if err != nil {
			return false, err
		}
		if isShuffleEligible(section) {
			return true, nil
		}
	}
	return false, nil
}

// isShuffleEligible reports whether a checked section uses a PWS1 mode tag.
//
// Takes section (wire.SectionDescriptor) which describes the section layout.
//
// Returns bool which is true for eligible tables, fixed vectors and slabs.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
//rocq:nopanic claim=P-ZSTD-FRAMING
//rocq:ensures result ==> section.RecordCount >= minShuffleCount claim=P-ZSTD-FRAMING
//rocq:ensures result ==> section.Kind >= wire.SectionKindRecordTable && section.Kind <= wire.SectionKindFixedVector claim=P-ZSTD-FRAMING
//rocq:ensures section.RecordCount >= minShuffleCount && (section.Kind == wire.SectionKindStringSlab || section.Kind == wire.SectionKindBlobSlab) ==> result claim=P-ZSTD-FRAMING
//rocq:ensures result && section.Kind == wire.SectionKindRecordTable ==> section.RecordStride > 1 && section.RecordStride <= maxShuffleStride claim=P-ZSTD-FRAMING
//rocq:ensures result && section.Kind == wire.SectionKindFixedVector ==> section.RecordStride > 1 && section.RecordStride <= maxShuffleStride claim=P-ZSTD-FRAMING
//rocq:ensures !result && section.RecordCount >= minShuffleCount && section.RecordStride > 1 && section.RecordStride <= maxShuffleStride ==> section.Kind < 1 || section.Kind > 4 claim=P-ZSTD-FRAMING
//rocq:proof rocq/proofs/isShuffleEligible.v#isShuffleEligible_contract
func isShuffleEligible(section wire.SectionDescriptor) bool {
	if section.RecordCount < minShuffleCount {
		return false
	}
	switch section.Kind {
	case wire.SectionKindRecordTable, wire.SectionKindFixedVector:
		return section.RecordStride > 1 && section.RecordStride <= maxShuffleStride
	case wire.SectionKindStringSlab, wire.SectionKindBlobSlab:
		return true
	default:
		return false
	}
}

// appendEncodedSection appends one raw or transformed section to the PWS1 stream.
//
// Takes output ([]byte) which holds the PWS1 bytes encoded so far.
// Takes input ([]byte) which holds the original PWK1 section bytes.
// Takes section (wire.SectionDescriptor) which describes the section layout.
//
// Returns []byte which holds output with the encoded section appended.
// Returns error which reports wire.ErrLimitExceeded if the section overflows int.
func appendEncodedSection(output, input []byte, section wire.SectionDescriptor) ([]byte, error) {
	if !isShuffleEligible(section) {
		return append(output, input...), nil
	}
	switch section.Kind {
	case wire.SectionKindRecordTable, wire.SectionKindFixedVector:
		return appendTransposedSection(output, input, int(section.RecordCount), int(section.RecordStride))
	case wire.SectionKindStringSlab:
		return appendStringSlabSection(output, input, int(section.RecordCount), section.Flags&wire.SectionFlagOffsets16 != 0), nil
	case wire.SectionKindBlobSlab:
		return appendOffsetsDeltaSection(output, input, int(section.RecordCount), section.Flags&wire.SectionFlagOffsets16 != 0), nil
	default:
		return append(output, input...), nil
	}
}

// appendTransposedSection transposes a table directly into output with adaptive deltas.
//
// Takes output ([]byte) which holds the PWS1 bytes encoded so far.
// Takes input ([]byte) which holds the row-major table bytes.
// Takes rows (int) which counts the records or vector elements.
// Takes stride (int) which counts the bytes per row.
//
// Returns []byte which holds output with mode tag, delta bitmask and transformed bytes.
// Returns error which reports wire.ErrLimitExceeded if the section overflows int.
//
//rocq:requires stride >= 0 && stride <= maxShuffleStride && (rows <= 0 || stride <= 0 || len(input) >= rows * stride) claim=P-ZSTD-SIMD
func appendTransposedSection(output, input []byte, rows, stride int) ([]byte, error) {
	maskBytes := deltaMaskBytes(stride)
	start := len(output)
	if maskBytes < 0 || len(input) > math.MaxInt-1-maskBytes || start > math.MaxInt-(1+maskBytes+len(input)) {
		return output, wire.ErrLimitExceeded
	}
	total := 1 + maskBytes + len(input)
	output = slices.Grow(output, total)[:start+total]
	output[start] = modeTransposedDelta
	mask := output[start+1 : start+1+maskBytes]
	clear(mask)
	transposed := output[start+1+maskBytes:]
	transpose(transposed, input, rows, stride)
	applyAdaptiveDelta(mask, transposed, rows, stride)
	return output, nil
}

// checkShuffledHeaderPolicy rejects a header that breaks the frame policy before any
// buffer is allocated.
//
// This is only an early check. wire.OpenDirectory owns these rules and applies them to the
// restored frame afterwards.
//
// Takes header (wire.Header) which holds the parsed header fields.
// Takes limits (*wire.VerifyLimits) which supplies the checksum, fingerprint and mode
// rules.
//
// Returns error which is wire.ErrSchemaMismatch for a missing fingerprint or
// wire.ErrNonCanonical for a checksum or strict mode violation.
func checkShuffledHeaderPolicy(header wire.Header, limits *wire.VerifyLimits) error {
	if header.Flags&wire.FlagShortHeader != 0 && limits.RequireFingerprint {
		return wire.ErrSchemaMismatch
	}
	hasChecksum := header.Flags&wire.FlagHasChecksum != 0
	if !hasChecksum && (limits.RequireChecksum || header.PayloadCRC32C != 0) {
		return wire.ErrNonCanonical
	}
	if limits.Mode != wire.VerifyStrictCanonical {
		return nil
	}
	if hasChecksum != limits.RequireChecksum ||
		limits.SkipUTF8Check ||
		(header.Flags&wire.FlagShortHeader != 0) != limits.StrictShortHeader ||
		limits.StrictCompactRoot {
		return wire.ErrNonCanonical
	}
	return nil
}

// parseShuffledHeader replaces the PWS1 marker with PWK1 in place and checks the header
// and directory bounds.
//
// Takes raw ([]byte) which holds the decompressed PWS1 stream in mutable scratch storage.
// Takes limits (*wire.VerifyLimits) which supplies size and section count caps.
//
// Returns header (wire.Header) which holds the parsed header fields.
// Returns headerSize (int) which gives the header byte width (24 or 48).
// Returns directoryEnd (int) which gives the byte offset immediately after the directory.
// Returns err (error) which reports an invalid header, truncation, bounds failure or
// limit violation.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func parseShuffledHeader(raw []byte, limits *wire.VerifyLimits) (header wire.Header, headerSize, directoryEnd int, err error) {
	if len(raw) < wire.ShortHeaderSize {
		return wire.Header{}, 0, 0, wire.ErrTruncated
	}
	copy(raw, frameMagic)
	header, err = wire.ParseHeader(raw)
	if err != nil {
		return wire.Header{}, 0, 0, err
	}
	if uint64(header.TotalByteLength) > limits.MaxBytes || header.SectionCount > limits.MaxSections {
		return wire.Header{}, 0, 0, wire.ErrLimitExceeded
	}
	if header.SectionCount == 0 {
		return wire.Header{}, 0, 0, wire.ErrNonCanonical
	}
	if header.Flags&wire.FlagCompactRoot != 0 {
		return wire.Header{}, 0, 0, wire.ErrInvalidDirectory
	}
	if err := checkShuffledHeaderPolicy(header, limits); err != nil {
		return wire.Header{}, 0, 0, err
	}
	headerSize = int(min(wire.HeaderByteSize(header.Flags), wire.HeaderSize))
	dirEnd := uint64(headerSize) + uint64(header.SectionCount)*wire.SectionDescriptorSize
	if uint64(header.TotalByteLength) < dirEnd || header.TotalByteLength&alignMask != 0 {
		return wire.Header{}, 0, 0, wire.ErrBoundsViolation
	}
	if dirEnd > uint64(len(raw)) {
		return wire.Header{}, 0, 0, wire.ErrTruncated
	}
	return header, headerSize, int(min(dirEnd, math.MaxInt)), nil
}

// minShuffledSectionBytes returns the fewest PWS1 payload bytes that can encode section.
//
// The caller uses it to reject truncated frames before it allocates the restored frame.
//
// Takes section (wire.SectionDescriptor) which describes the checked section layout.
//
// Returns uint64 which counts the mode byte and the shortest possible body.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
//rocq:nopanic claim=P-ZSTD-FRAMING
func minShuffledSectionBytes(section wire.SectionDescriptor) uint64 {
	if !isShuffleEligible(section) {
		return uint64(section.ByteLength)
	}
	if section.Kind == wire.SectionKindStringSlab {
		return 1 + uint64(section.RecordCount)
	}
	return 1 + uint64(section.ByteLength)
}

// validateShuffledDirectory checks every descriptor before restoration reads section
// data.
//
// The aligned end of the final section must match the declared frame length. At least one
// section must qualify for shuffling.
//
// Takes directory ([]byte) which holds the raw section descriptors.
// Takes totalLength (uint32) which gives the declared restored frame byte length.
// Takes directoryEnd (uint64) which marks the first byte after the directory.
// Takes limits (*wire.VerifyLimits) which supplies per-section caps and mode.
//
// Returns uint64 which is the fewest PWS1 payload bytes that can encode all sections.
// Returns error which reports the first descriptor, bounds or limit violation, or
// wire.ErrNonCanonical for an invalid final length or no eligible section.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func validateShuffledDirectory(directory []byte, totalLength uint32, directoryEnd uint64, limits *wire.VerifyLimits) (uint64, error) {
	cursor := directoryEnd
	var minimumID uint32
	var totalRecords uint64
	var minPayload uint64
	hasEligible := false
	for offset := 0; offset < len(directory); offset += wire.SectionDescriptorSize {
		section, err := wire.ParseSectionDescriptor(directory[offset:])
		if err != nil {
			return 0, err
		}
		if err := wire.CheckSectionDescriptor(section, cursor, minimumID, uint64(totalLength), limits, &totalRecords); err != nil {
			return 0, err
		}
		hasEligible = hasEligible || isShuffleEligible(section)
		minPayload += minShuffledSectionBytes(section)
		minimumID = uint32(section.ID) + 1
		cursor = uint64(section.ByteOffset) + uint64(section.ByteLength)
	}
	if wire.Align8(cursor) != uint64(totalLength) || !hasEligible {
		return 0, wire.ErrNonCanonical
	}
	return minPayload, nil
}

// restoreSections decodes every section payload and zeroes alignment padding.
//
// Takes restored ([]byte) which receives the reconstructed PWK1 frame.
// Takes payload ([]byte) which holds the mutable PWS1 section payload stream.
// Takes directory ([]byte) which holds the validated 16-byte descriptors.
// Takes count (uint16) which gives the number of descriptors.
// Takes cursor (int) which starts at the byte immediately after the directory.
//
// Returns error which reports a truncated, corrupt or overlong section stream.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func restoreSections(restored, payload, directory []byte, count uint16, cursor int) error {
	remaining := payload
	position := cursor
	for index := range int(count) {
		section, err := wire.ParseSectionDescriptor(directory[index*wire.SectionDescriptorSize:])
		if err != nil {
			return err
		}
		start := int(section.ByteOffset)
		end := start + int(section.ByteLength)
		clear(restored[position:start])
		consumed, err := restoreSection(restored[start:end], remaining, section)
		if err != nil {
			return err
		}
		remaining = remaining[consumed:]
		position = end
	}
	clear(restored[position:])
	if len(remaining) != 0 {
		return wire.ErrBoundsViolation
	}
	return nil
}

// restoreSection decodes one section from payload into destination.
//
// Eligible sections also accept modeRaw and, for tables and vectors, modeTransposed. The
// encoder emits neither mode.
//
// Takes destination ([]byte) which receives the restored PWK1 section bytes.
// Takes payload ([]byte) which starts at this section's PWS1 bytes and may be mutated.
// Takes section (wire.SectionDescriptor) which describes the validated section layout.
//
// Returns int which counts the payload bytes consumed.
// Returns error which reports a truncated stream, invalid mode or corrupt section data.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func restoreSection(destination, payload []byte, section wire.SectionDescriptor) (int, error) {
	if !isShuffleEligible(section) {
		if len(payload) < len(destination) {
			return 0, wire.ErrTruncated
		}
		copy(destination, payload[:len(destination)])
		return len(destination), nil
	}
	if len(payload) == 0 {
		return 0, wire.ErrTruncated
	}
	mode := payload[0]
	body := payload[1:]
	switch mode {
	case modeRaw:
		if len(body) < len(destination) {
			return 0, wire.ErrTruncated
		}
		copy(destination, body[:len(destination)])
		return 1 + len(destination), nil
	case modeTransposed:
		return restoreTransposedSection(destination, body, section)
	case modeTransposedDelta:
		return restoreTransposedDeltaSection(destination, body, section)
	case modeOffsetsDelta:
		return restoreOffsetsDeltaSection(destination, body, section)
	case modeFrontCodedStringSlab:
		return restoreFrontCodedSection(destination, body, section)
	case modeFrontCodedNibble:
		return restoreFrontCodedNibbleSection(destination, body, section)
	default:
		return 0, wire.ErrNonCanonical
	}
}

// restoreTransposedSection restores the rows of a table or fixed vector without deltas.
//
// Takes destination ([]byte) which receives the row-major PWK1 bytes.
// Takes body ([]byte) which holds the transposed column bytes.
// Takes section (wire.SectionDescriptor) which describes the table dimensions.
//
// Returns int which counts the mode byte and consumed column bytes.
// Returns error which reports an invalid kind or truncated stream.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
//rocq:requires section.RecordStride == 0 || section.RecordCount == 0 || len(destination) >= section.RecordStride * section.RecordCount claim=P-ZSTD-SIMD
func restoreTransposedSection(destination, body []byte, section wire.SectionDescriptor) (int, error) {
	if section.Kind != wire.SectionKindRecordTable && section.Kind != wire.SectionKindFixedVector {
		return 0, wire.ErrNonCanonical
	}
	if len(body) < len(destination) {
		return 0, wire.ErrTruncated
	}
	transpose(destination, body[:len(destination)], int(section.RecordStride), int(section.RecordCount))
	return 1 + len(destination), nil
}

// restoreTransposedDeltaSection undoes the marked deltas in place and restores row order.
//
// Takes destination ([]byte) which receives the row-major PWK1 bytes.
// Takes body ([]byte) which holds the bitmask and mutable transposed bytes.
// Takes section (wire.SectionDescriptor) which describes the table dimensions.
//
// Returns int which counts the mode byte, mask and consumed column bytes.
// Returns error which reports an invalid kind, non-zero trailing mask bits or truncation.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
//rocq:requires section.RecordStride == 0 || section.RecordCount == 0 || len(destination) >= section.RecordStride * section.RecordCount claim=P-ZSTD-SIMD
func restoreTransposedDeltaSection(destination, body []byte, section wire.SectionDescriptor) (int, error) {
	if section.Kind != wire.SectionKindRecordTable && section.Kind != wire.SectionKindFixedVector {
		return 0, wire.ErrNonCanonical
	}
	stride := int(section.RecordStride)
	rows := int(section.RecordCount)
	maskBytes := deltaMaskBytes(stride)
	if len(body) < maskBytes || len(body)-maskBytes < len(destination) {
		return 0, wire.ErrTruncated
	}
	mask := body[:maskBytes]
	if trailingBits := stride & deltaMaskBitMask; trailingBits != 0 {
		unusedMask := byte(byteMaskValue) << trailingBits
		if mask[maskBytes-1]&unusedMask != 0 {
			return 0, wire.ErrNonCanonical
		}
	}
	data := body[maskBytes : maskBytes+len(destination)]
	if !wire.AllZero(mask) {
		undoColumnDeltas(mask, data, rows, stride)
	}
	transpose(destination, data, stride, rows)
	return 1 + maskBytes + len(destination), nil
}

// deltaMaskBytes counts the bytes needed for one bit per table column.
//
// Takes stride (int) which counts the columns in the transposed table.
//
// Returns int which gives ceil(stride / 8).
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
//rocq:nopanic claim=P-ZSTD-FRAMING
//rocq:requires stride >= 0 && stride <= maxShuffleStride claim=P-ZSTD-FRAMING
//rocq:ensures result >= 0 claim=P-ZSTD-FRAMING
//rocq:ensures result * bitsPerByte >= stride && (result - 1) * bitsPerByte < stride claim=P-ZSTD-FRAMING
//rocq:proof rocq/proofs/deltaMaskBytes.v#deltaMaskBytes_contract
func deltaMaskBytes(stride int) int {
	return (stride + deltaMaskBitMask) / bitsPerByte
}

// applyAdaptiveDelta replaces selected columns with wrapping byte differences in place.
//
// Takes mask ([]byte) which must start at zero and receives one bit per selected column.
// Takes transposed ([]byte) which holds stride columns of rows bytes each.
// Takes rows (int) which counts the bytes in each column.
// Takes stride (int) which counts the columns.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func applyAdaptiveDelta(mask, transposed []byte, rows, stride int) {
	for column := range stride {
		slice := transposed[column*rows : (column+1)*rows]
		if !shouldDeltaColumn(slice) {
			continue
		}
		mask[column/bitsPerByte] |= 1 << (column & deltaMaskBitMask)
		deltaEncodeBytes(slice)
	}
}

// firstDifferentByte finds the first byte after position 0 that differs from first.
//
// Takes sample ([]byte) which holds the bytes to scan.
// Takes first (byte) which is the value of the byte at position 0.
//
// Returns int which is the position of the byte, or 0 when every byte equals first.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func firstDifferentByte(sample []byte, first byte) int {
	const (
		wordBytes     = 8
		byteBroadcast = uint64(0x0101010101010101)
	)
	pattern := uint64(first) * byteBroadcast
	index := 1
	for index+wordBytes <= len(sample) {
		if binary.LittleEndian.Uint64(sample[index:]) != pattern {
			for sample[index] == first {
				index++
			}
			return index
		}
		index += wordBytes
	}
	for ; index < len(sample); index++ {
		if sample[index] != first {
			return index
		}
	}
	return 0
}

// accumulateDeltaHistograms counts raw byte values and wrapping byte differences in tail.
//
// Takes tail ([]byte) which holds the bytes to count.
// Takes previous (byte) which is the byte before tail.
// Takes rawCounts (*[byteAlphabetSize]uint16) which receives the count of each byte value.
// Takes deltaCounts (*[byteAlphabetSize]uint16) which receives the count of each
// difference.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func accumulateDeltaHistograms(
	tail []byte,
	previous byte,
	rawCounts, deltaCounts *[byteAlphabetSize]uint16,
) {
	const (
		chunkBytes    = 4
		chunkLast     = chunkBytes - 1
		byteBroadcast = 0x01010101
	)
	index := 0
	for index+chunkBytes <= len(tail) {
		chunk := tail[index : index+chunkBytes]
		b0 := chunk[0]
		if binary.LittleEndian.Uint32(chunk) == uint32(b0)*byteBroadcast {
			rawCounts[b0] += chunkBytes
			deltaCounts[b0-previous]++
			deltaCounts[0] += chunkBytes - 1
			previous = b0
			index += chunkBytes
			continue
		}
		b1 := chunk[1]
		b2 := chunk[2]
		b3 := chunk[chunkLast]
		rawCounts[b0]++
		rawCounts[b1]++
		rawCounts[b2]++
		rawCounts[b3]++
		d0 := b0 - previous
		d1 := b1 - b0
		d2 := b2 - b1
		d3 := b3 - b2
		if d0 == d1 && d1 == d2 && d2 == d3 {
			deltaCounts[d0] += chunkBytes
		} else {
			deltaCounts[d0]++
			deltaCounts[d1]++
			deltaCounts[d2]++
			deltaCounts[d3]++
		}
		previous = b3
		index += chunkBytes
	}
	for ; index < len(tail); index++ {
		current := tail[index]
		rawCounts[current]++
		deltaCounts[current-previous]++
		previous = current
	}
}

// shouldDeltaColumn compares how often byte values repeat before and after delta
// encoding.
//
// The sample covers at most the first 4,096 bytes. Each score sums the squared
// frequencies of the raw bytes or their wrapping differences. Both counts start at the
// second byte.
//
// Takes column ([]byte) which supplies the bytes in row order.
//
// Returns bool which is true when the delta score exceeds the raw score by more than 25%.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func shouldDeltaColumn(column []byte) bool {
	if len(column) < 2 {
		return false
	}
	const (
		deltaSampleLimit = 4096
		energyStep       = 4
		energyLast       = energyStep - 1
	)
	sample := column
	if len(sample) > deltaSampleLimit {
		sample = sample[:deltaSampleLimit]
	}
	first := sample[0]
	firstDiff := firstDifferentByte(sample, first)
	if firstDiff == 0 {
		return false
	}
	var rawCounts [byteAlphabetSize]uint16
	var deltaCounts [byteAlphabetSize]uint16
	prefixCount := uint16(min(uint64(max(firstDiff-1, 0)), math.MaxUint16))
	rawCounts[first] = prefixCount
	deltaCounts[0] = prefixCount
	accumulateDeltaHistograms(sample[firstDiff:], first, &rawCounts, &deltaCounts)
	var rawEnergy, deltaEnergy uint64
	for index := 0; index+energyStep <= byteAlphabetSize; index += energyStep {
		raw := rawCounts[index : index+energyStep]
		r0, r1, r2, r3 := uint64(raw[0]), uint64(raw[1]), uint64(raw[2]), uint64(raw[energyLast])
		rawEnergy += r0*r0 + r1*r1 + r2*r2 + r3*r3
		delta := deltaCounts[index : index+energyStep]
		d0, d1, d2, d3 := uint64(delta[0]), uint64(delta[1]), uint64(delta[2]), uint64(delta[energyLast])
		deltaEnergy += d0*d0 + d1*d1 + d2*d2 + d3*d3
	}
	return deltaEnergy*renyiDeltaMultiplier > rawEnergy*renyiRawMultiplier
}

// undoColumnDeltas restores marked columns in place via wrapping byte prefix sums.
//
// Takes mask ([]byte) which marks each delta-encoded column.
// Takes transposed ([]byte) which holds stride columns of rows bytes each.
// Takes rows (int) which counts the bytes in each column.
// Takes stride (int) which counts the columns.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func undoColumnDeltas(mask, transposed []byte, rows, stride int) {
	for column := range stride {
		if mask[column/bitsPerByte]&(1<<(column&deltaMaskBitMask)) == 0 {
			continue
		}
		slice := transposed[column*rows : (column+1)*rows]
		deltaDecodeBytes(slice)
	}
}
