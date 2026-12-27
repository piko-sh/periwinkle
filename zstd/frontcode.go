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
	// offsetWidth32 counts the bytes in a 32-bit slab offset.
	offsetWidth32 = 4

	// offsetWidth16 counts the bytes in a 16-bit slab offset.
	offsetWidth16 = 2

	// offsetByteBits counts the bits in one column of an offset difference.
	offsetByteBits = 8

	// offsetHighByte locates the most significant column of a 32-bit offset.
	offsetHighByte = offsetWidth32 - 1

	// maxInlineLength caps shared prefixes and marks escaped suffix lengths.
	maxInlineLength = 0xff

	// maxNibbleLength sets the exclusive upper bound for four-bit lengths.
	maxNibbleLength = 16

	// nibbleShift places the shared prefix length in the upper nibble.
	nibbleShift = 4

	// nibbleMask selects the four-bit suffix length from a packed byte.
	nibbleMask = 0x0f

	// byteMaskValue masks the lowest eight bits of an integer.
	byteMaskValue = 0xff
)

// slabOffsetWidth selects two-byte or four-byte offsets for slab reconstruction.
type slabOffsetWidth interface {
	[offsetWidth16]byte | [offsetWidth32]byte
}

// slabTableBytes returns the byte width of a slab's offset table.
//
// Takes count (int) which counts the entries in the slab.
// Takes offsets16 (bool) which selects two-byte instead of four-byte offsets.
//
// Returns int which equals (count + 1) multiplied by the offset width.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
//rocq:no-narrowing claim=P-ZSTD-FRAMING
//rocq:nopanic claim=P-ZSTD-FRAMING
//rocq:requires count >= 0 && ((offsets16 && count <= wire.MaxWireBytesV1/offsetWidth16-1) || (!offsets16 && count <= wire.MaxWireBytesV1/offsetWidth32-1)) claim=P-ZSTD-FRAMING
//rocq:ensures offsets16 ==> result == (count + 1) * offsetWidth16 claim=P-ZSTD-FRAMING
//rocq:ensures !offsets16 ==> result == (count + 1) * offsetWidth32 claim=P-ZSTD-FRAMING
//rocq:ensures result >= offsetWidth16 && result <= wire.MaxWireBytesV1 claim=P-ZSTD-FRAMING
//rocq:proof rocq/proofs/slabTableBytes.v#slabTableBytes_contract lane=effects
func slabTableBytes(count int, offsets16 bool) int {
	if offsets16 {
		return (count + 1) * offsetWidth16
	}
	return (count + 1) * offsetWidth32
}

// readSlabOffset reads a little-endian slab offset.
//
// The read panics if the selected entry does not fit in table.
//
// Takes table ([]byte) which holds the slab offset table.
// Takes index (int) which selects the zero-based offset entry.
// Takes offsets16 (bool) which selects 16-bit instead of 32-bit offsets.
//
// Returns uint32 which holds the decoded byte offset.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func readSlabOffset(table []byte, index int, offsets16 bool) uint32 {
	if offsets16 {
		return uint32(binary.LittleEndian.Uint16(table[index*offsetWidth16:]))
	}
	return binary.LittleEndian.Uint32(table[index*offsetWidth32:])
}

// writeSlabOffset clamps an offset to the unsigned range of Width and writes it in
// little-endian order.
//
// The write panics if out is shorter than one entry.
//
// Takes out ([]byte) which starts at the entry to write.
// Takes offset (int) which gives the byte offset to store.
//
// Returns []byte which aliases the remainder of out after the written entry.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func writeSlabOffset[Width slabOffsetWidth](out []byte, offset int) []byte {
	var width Width
	value := uint64(max(offset, 0))
	if len(width) == offsetWidth16 {
		binary.LittleEndian.PutUint16(out, uint16(min(value, math.MaxUint16)))
		return out[offsetWidth16:]
	}
	binary.LittleEndian.PutUint32(out, uint32(min(value, math.MaxUint32)))
	return out[offsetWidth32:]
}

// appendStringSlabSection front-codes slabs with at least 16 strings and valid offsets if
// the encoded body fits within the original section size. The mode byte is excluded from
// this comparison.
//
// Other slabs use offset deltas, which preserve even decreasing offsets.
//
// Takes output ([]byte) which holds the PWS1 bytes encoded so far.
// Takes input ([]byte) which holds the complete StringSlab section bytes.
// Takes count (int) which counts the strings in the slab.
// Takes offsets16 (bool) which reports whether the slab uses 16-bit offsets.
//
// Returns []byte which holds output with the encoded StringSlab appended.
//
//rocq:requires count >= 0 && ((offsets16 && count <= wire.MaxWireBytesV1/offsetWidth16-1) || (!offsets16 && count <= wire.MaxWireBytesV1/offsetWidth32-1)) claim=P-ZSTD-FRAMING
func appendStringSlabSection(output, input []byte, count int, offsets16 bool) []byte {
	tableBytes := slabTableBytes(count, offsets16)
	if count >= minFrontCodeCount {
		valid, maxLength := inspectStringSlabOffsets(input[:tableBytes], uint64(len(input[tableBytes:])), count, offsets16)
		if valid && maxLength < maxNibbleLength {
			return appendFrontCodedNibble(output, input, tableBytes, count, offsets16)
		}
		if valid && maxLength < maxInlineLength {
			return appendFrontCodedShort(output, input, tableBytes, count, offsets16)
		}
		if valid {
			if encoded, ok := appendFrontCodedLong(output, input, tableBytes, count, offsets16); ok {
				return encoded
			}
		}
	}
	return appendOffsetsDeltaSection(output, input, count, offsets16)
}

// appendOffsetsDeltaSection writes modeOffsetsDelta, delta offsets and raw slab bytes.
//
// Takes output ([]byte) which holds the PWS1 bytes encoded so far.
// Takes input ([]byte) which holds the complete slab section bytes.
// Takes count (int) which counts the entries in the slab.
// Takes offsets16 (bool) which reports whether the slab uses 16-bit offsets.
//
// Returns []byte which holds output with the encoded slab appended.
//
//rocq:requires count >= 0 && ((offsets16 && count <= wire.MaxWireBytesV1/offsetWidth16-1) || (!offsets16 && count <= wire.MaxWireBytesV1/offsetWidth32-1)) claim=P-ZSTD-FRAMING
func appendOffsetsDeltaSection(output, input []byte, count int, offsets16 bool) []byte {
	tableBytes := slabTableBytes(count, offsets16)
	start := len(output)
	total := 1 + len(input)
	output = slices.Grow(output, total)[:start+total]
	output[start] = modeOffsetsDelta
	shuffleOffsets(output[start+1:start+1+tableBytes], input[:tableBytes], offsets16)
	copy(output[start+1+tableBytes:], input[tableBytes:])
	return output
}

// inspectStringSlabOffsets verifies monotonic offsets from 0 to dataLength.
//
// Takes table ([]byte) which holds the raw offset table.
// Takes dataLength (uint64) which counts the slab payload bytes after the offset table.
// Takes count (int) which counts the strings in the slab.
// Takes offsets16 (bool) which reports whether offsets are 16-bit.
//
// Returns bool which reports whether the offsets span the payload without decreasing.
// Returns int which gives the longest string length in bytes, capped at math.MaxInt, or
// zero for invalid offsets.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func inspectStringSlabOffsets(table []byte, dataLength uint64, count int, offsets16 bool) (bool, int) {
	if readSlabOffset(table, 0, offsets16) != 0 {
		return false, 0
	}
	var previous uint32
	var maxLength uint32
	for index := 1; index <= count; index++ {
		current := readSlabOffset(table, index, offsets16)
		if current < previous {
			return false, 0
		}
		maxLength = max(maxLength, current-previous)
		previous = current
	}
	if uint64(previous) != dataLength {
		return false, 0
	}
	return true, int(min(uint64(maxLength), math.MaxInt))
}

// appendFrontCodedNibble packs the shared prefix and suffix lengths into one byte per
// string for strings shorter than 16 bytes.
//
// Takes output ([]byte) which holds the PWS1 bytes encoded so far.
// Takes input ([]byte) which holds the complete StringSlab bytes.
// Takes tableBytes (int) which gives the offset table length in bytes.
// Takes count (int) which counts the strings in the slab.
// Takes offsets16 (bool) which reports whether offsets are 16-bit.
//
// Returns []byte which holds output with the nibble-packed slab appended.
func appendFrontCodedNibble(output, input []byte, tableBytes, count int, offsets16 bool) []byte {
	table := input[:tableBytes]
	data := input[tableBytes:]
	headerBytes := 1 + count
	start := len(output)
	output = slices.Grow(output, headerBytes+len(data))[:start+headerBytes]
	output[start] = modeFrontCodedNibble
	packedOut := output[start+1 : start+headerBytes]
	var previous []byte
	for index := range count {
		begin := readSlabOffset(table, index, offsets16)
		end := readSlabOffset(table, index+1, offsets16)
		current := data[begin:end]
		prefix := 0
		if index > 0 {
			prefix = commonPrefixLength(previous, current)
		}
		suffixLength := len(current) - prefix
		packedOut[index] = (byte(prefix&nibbleMask) << nibbleShift) | byte(suffixLength&nibbleMask)
		output = append(output, current[prefix:]...)
		previous = current
	}
	return output
}

// appendFrontCodedShort front-codes strings shorter than 255 bytes. The lengths share one
// byte per string when every prefix and suffix fits in four bits.
//
// Takes output ([]byte) which holds the PWS1 bytes encoded so far.
// Takes input ([]byte) which holds the complete StringSlab bytes.
// Takes tableBytes (int) which gives the offset table length in bytes.
// Takes count (int) which counts the strings in the slab.
// Takes offsets16 (bool) which reports whether offsets are 16-bit.
//
// Returns []byte which holds output with the front-coded slab appended.
func appendFrontCodedShort(output, input []byte, tableBytes, count int, offsets16 bool) []byte {
	table := input[:tableBytes]
	data := input[tableBytes:]
	headerBytes := 2 * count
	start := len(output)
	output = slices.Grow(output, headerBytes+len(data))[:start+headerBytes]
	output[start] = modeFrontCodedStringSlab
	lcpOut := output[start+1 : start+count]
	lenOut := output[start+count : start+headerBytes]
	var previous []byte
	maxBits := 0
	for index := range count {
		begin := readSlabOffset(table, index, offsets16)
		end := readSlabOffset(table, index+1, offsets16)
		current := data[begin:end]
		prefix := 0
		if index > 0 {
			prefix = commonPrefixLength(previous, current)
			lcpOut[index-1] = byte(prefix & byteMaskValue)
		}
		suffixLength := len(current) - prefix
		maxBits |= prefix | suffixLength
		lenOut[index] = byte(suffixLength & byteMaskValue)
		output = append(output, current[prefix:]...)
		previous = current
	}
	if maxBits < maxNibbleLength {
		return compactFrontCodedToNibble(output, start, count)
	}
	return output
}

// compactFrontCodedToNibble packs the prefix and suffix lengths of a mode 4 section into
// a mode 5 header in place.
//
// Takes output ([]byte) which holds the completed mode-4 section at output[start:].
// Takes start (int) which locates the mode byte in output.
// Takes count (int) which counts the strings in the slab.
//
// Returns []byte which aliases output through the end of the compacted suffix data.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func compactFrontCodedToNibble(output []byte, start, count int) []byte {
	output[start] = modeFrontCodedNibble
	lcpOut := output[start+1 : start+count]
	lenOut := output[start+count : start+2*count]
	firstLength := lenOut[0] & nibbleMask
	for index := count - 1; index >= 1; index-- {
		output[start+1+index] = ((lcpOut[index-1] & nibbleMask) << nibbleShift) | (lenOut[index] & nibbleMask)
	}
	output[start+1] = firstLength
	suffixLength := len(output) - (start + 2*count)
	copy(output[start+1+count:], output[start+2*count:])
	return output[:start+1+count+suffixLength]
}

// appendFrontCodedLong front-codes a slab that contains strings of 255 bytes or more.
//
// If the encoded body would exceed len(input), the returned slice retains only the
// original prefix. The attempt can overwrite spare capacity beyond that prefix.
//
// Takes output ([]byte) which holds the PWS1 bytes encoded so far.
// Takes input ([]byte) which holds the complete StringSlab bytes.
// Takes tableBytes (int) which gives the offset table length in bytes.
// Takes count (int) which counts the strings in the slab.
// Takes offsets16 (bool) which reports whether offsets are 16-bit.
//
// Returns []byte which holds output with the front-coded slab appended on success.
// Returns bool which is false when offset-delta encoding is smaller.
func appendFrontCodedLong(output, input []byte, tableBytes, count int, offsets16 bool) ([]byte, bool) {
	table := input[:tableBytes]
	data := input[tableBytes:]
	start := len(output)
	output = slices.Grow(output, count)[:start+count]
	output[start] = modeFrontCodedStringSlab
	var previous []byte
	totalSuffix := 0
	for index := range count {
		begin := readSlabOffset(table, index, offsets16)
		end := readSlabOffset(table, index+1, offsets16)
		current := data[begin:end]
		prefix := 0
		if index > 0 {
			prefix = commonPrefixLength(previous, current)
			output[start+index] = byte(prefix & byteMaskValue)
		}
		suffixLength := len(current) - prefix
		totalSuffix += suffixLength
		output = appendSuffixLength(output, suffixLength)
		previous = current
	}
	encodedBody := (len(output) - start - 1) + totalSuffix
	if encodedBody > len(input) {
		return output[:start], false
	}
	output = slices.Grow(output, totalSuffix)
	for index := range count {
		begin := readSlabOffset(table, index, offsets16)
		end := readSlabOffset(table, index+1, offsets16)
		prefix := 0
		if index > 0 {
			prefix = int(output[start+index])
		}
		output = append(output, data[int(begin)+prefix:end]...)
	}
	return output, true
}

// appendSuffixLength writes lengths below 255 as one byte. Longer lengths use 0xFF
// followed by the unsigned varint for the excess over 255.
//
// Takes output ([]byte) which receives the encoded length.
// Takes length (int) which holds the non-negative suffix byte length.
//
// Returns []byte which holds output with the encoded length appended.
func appendSuffixLength(output []byte, length int) []byte {
	if length < maxInlineLength {
		return append(output, byte(length&byteMaskValue))
	}
	output = append(output, maxInlineLength)
	return binary.AppendUvarint(output, uint64(length-maxInlineLength))
}

// commonPrefixLength counts matching leading bytes between two strings, capped at 255.
//
// Takes previous ([]byte) which holds the preceding string.
// Takes current ([]byte) which holds the current string.
//
// Returns int which is in the range 0 to 255.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
//rocq:no-narrowing claim=P-ZSTD-FRAMING
//rocq:nopanic claim=P-ZSTD-FRAMING
//rocq:terminates claim=P-ZSTD-FRAMING
//rocq:ensures result >= 0 && result <= maxInlineLength claim=P-ZSTD-FRAMING
//rocq:ensures result <= len(previous) && result <= len(current) claim=P-ZSTD-FRAMING
//rocq:proof rocq/proofs/commonPrefixLength.v#commonPrefixLength_contract
func commonPrefixLength(previous, current []byte) int {
	limit := min(len(previous), len(current), maxInlineLength)
	for index := range limit {
		if previous[index] != current[index] {
			return index
		}
	}
	return limit
}

// restoreOffsetsDeltaSection decodes a slab encoded with modeOffsetsDelta.
//
// Takes destination ([]byte) which receives the restored slab section bytes.
// Takes body ([]byte) which holds delta offsets followed by raw payload bytes.
// Takes section (wire.SectionDescriptor) which describes the slab layout.
//
// Returns int which counts the mode byte and consumed slab bytes.
// Returns error which reports an invalid kind or truncated stream.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func restoreOffsetsDeltaSection(destination, body []byte, section wire.SectionDescriptor) (int, error) {
	if section.Kind != wire.SectionKindStringSlab && section.Kind != wire.SectionKindBlobSlab {
		return 0, wire.ErrNonCanonical
	}
	if len(body) < len(destination) {
		return 0, wire.ErrTruncated
	}
	offsets16 := section.Flags&wire.SectionFlagOffsets16 != 0
	tableBytes := slabTableBytes(int(section.RecordCount), offsets16)
	restoreOffsets(destination[:tableBytes], body[:tableBytes], offsets16)
	copy(destination[tableBytes:], body[tableBytes:len(destination)])
	return 1 + len(destination), nil
}

// restoreFrontCodedSection restores a front-coded string slab with at least 16 entries.
//
// Takes destination ([]byte) which receives the restored StringSlab section bytes.
// Takes body ([]byte) which holds shared prefix lengths, suffix lengths and suffix bytes.
// Takes section (wire.SectionDescriptor) which describes the validated StringSlab.
//
// Returns int which counts the mode byte and consumed front-coded bytes.
// Returns error which reports a non-canonical encoding, truncation or a bounds violation.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func restoreFrontCodedSection(destination, body []byte, section wire.SectionDescriptor) (int, error) {
	if section.Kind != wire.SectionKindStringSlab || section.RecordCount < minFrontCodeCount {
		return 0, wire.ErrNonCanonical
	}
	count := int(section.RecordCount)
	offsets16 := section.Flags&wire.SectionFlagOffsets16 != 0
	tableBytes := slabTableBytes(count, offsets16)
	destinationData := destination[tableBytes:]
	if len(body) < count-1 {
		return 0, wire.ErrTruncated
	}
	lcpBytes := body[:count-1]
	lenBytes, totalSuffix, err := scanSuffixLengths(body[count-1:], count, uint64(len(destinationData)))
	if err != nil {
		return 0, err
	}
	suffixStart := (count - 1) + lenBytes
	if len(body)-suffixStart < totalSuffix {
		return 0, wire.ErrTruncated
	}
	suffixLengths := body[count-1 : suffixStart]
	suffixData := body[suffixStart : suffixStart+totalSuffix]
	if err := reconstructStringSlab(
		destination[:tableBytes], destinationData,
		lcpBytes, suffixLengths, suffixData, offsets16,
	); err != nil {
		return 0, err
	}
	return 1 + suffixStart + totalSuffix, nil
}

// restoreFrontCodedNibbleSection restores a nibble-packed front-coded string slab with at
// least 16 entries.
//
// Takes destination ([]byte) which receives the restored StringSlab section bytes.
// Takes body ([]byte) which holds packed length bytes followed by suffix bytes.
// Takes section (wire.SectionDescriptor) which describes the validated StringSlab.
//
// Returns int which counts the mode byte and consumed front-coded bytes.
// Returns error which reports a non-canonical encoding, truncation or a bounds violation.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func restoreFrontCodedNibbleSection(destination, body []byte, section wire.SectionDescriptor) (int, error) {
	if section.Kind != wire.SectionKindStringSlab || section.RecordCount < minFrontCodeCount {
		return 0, wire.ErrNonCanonical
	}
	count := int(section.RecordCount)
	offsets16 := section.Flags&wire.SectionFlagOffsets16 != 0
	tableBytes := slabTableBytes(count, offsets16)
	destinationData := destination[tableBytes:]
	if len(body) < count {
		return 0, wire.ErrTruncated
	}
	packed := body[:count]
	var totalSuffix uint64
	for _, pair := range packed {
		totalSuffix += uint64(pair & nibbleMask)
	}
	if totalSuffix > uint64(len(destinationData)) {
		return 0, wire.ErrBoundsViolation
	}
	suffixBytes := int(min(totalSuffix, math.MaxInt))
	if len(body)-count < suffixBytes {
		return 0, wire.ErrTruncated
	}
	suffixData := body[count : count+suffixBytes]
	if err := reconstructStringSlabNibble(destination[:tableBytes], destinationData, packed, suffixData, offsets16); err != nil {
		return 0, err
	}
	return 1 + count + suffixBytes, nil
}

// scanSuffixLengths validates count encoded suffix lengths and totals their byte count.
//
// Takes data ([]byte) which starts at the first encoded suffix length.
// Takes count (int) which counts the strings to scan.
// Takes maxData (uint64) which caps the total suffix bytes.
//
// Returns consumedBytes (int) which counts the bytes consumed from data.
// Returns totalSuffixBytes (int) which gives the combined suffix length capped at
// math.MaxInt.
// Returns err (error) which reports truncation, non-canonical varints or overflow.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func scanSuffixLengths(data []byte, count int, maxData uint64) (consumedBytes, totalSuffixBytes int, err error) {
	position := 0
	var total uint64
	for range count {
		if position >= len(data) {
			return 0, 0, wire.ErrTruncated
		}
		first := data[position]
		suffixLength := uint64(first)
		consumed := 1
		if first == maxInlineLength {
			suffixLength, consumed, err = decodeEscapedSuffixLength(data[position+1:], maxData)
			if err != nil {
				return 0, 0, err
			}
		}
		if suffixLength > maxData-total {
			return 0, 0, wire.ErrBoundsViolation
		}
		total += suffixLength
		position += consumed
	}
	return position, int(min(total, math.MaxInt)), nil
}

// decodeEscapedSuffixLength reads a varint suffix length after a 0xFF escape byte.
//
// An incomplete or overflowing varint gives wire.ErrBoundsViolation. A redundant final
// zero byte gives wire.ErrNonCanonical before the length limit is checked.
//
// Takes escaped ([]byte) which starts at the first byte after 0xFF.
// Takes maxLength (uint64) which limits the decoded suffix length.
//
// Returns uint64 which holds the decoded suffix length.
// Returns int which counts the 0xFF escape byte and varint bytes consumed.
// Returns error which reports an invalid varint or excessive escaped length.
//
//go:noinline
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func decodeEscapedSuffixLength(escaped []byte, maxLength uint64) (uint64, int, error) {
	extra, read := binary.Uvarint(escaped)
	if read <= 0 {
		return 0, 0, wire.ErrBoundsViolation
	}
	if read > 1 && escaped[read-1] == 0 {
		return 0, 0, wire.ErrNonCanonical
	}
	if extra > maxLength || maxInlineLength > maxLength-extra {
		return 0, 0, wire.ErrBoundsViolation
	}
	return maxInlineLength + extra, 1 + read, nil
}

// reconstructStringSlab rebuilds the offsets and raw string bytes from shared prefixes
// and suffixes.
//
// Takes destinationOffsets ([]byte) which receives the restored offset table.
// Takes destinationData ([]byte) which receives the restored string payload bytes.
// Takes lcpBytes ([]byte) which holds count-1 prefix lengths.
// Takes suffixLengths ([]byte) which holds count validated encoded suffix lengths.
// Takes suffixData ([]byte) which holds the concatenated suffix bytes.
// Takes offsets16 (bool) which selects 16-bit instead of 32-bit offsets.
//
// Returns error which reports an invalid prefix, malformed suffix length or inconsistent
// byte counts.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func reconstructStringSlab(destinationOffsets, destinationData, lcpBytes, suffixLengths, suffixData []byte, offsets16 bool) error {
	if offsets16 {
		return reconstructStringSlabTyped[[offsetWidth16]byte](destinationOffsets, destinationData, lcpBytes, suffixLengths, suffixData)
	}
	return reconstructStringSlabTyped[[offsetWidth32]byte](destinationOffsets, destinationData, lcpBytes, suffixLengths, suffixData)
}

// reconstructStringSlabTyped specialises string slab reconstruction by offset width.
//
// Takes destinationOffsets ([]byte) which receives the restored offset table.
// Takes destinationData ([]byte) which receives the restored string payload bytes.
// Takes lcpBytes ([]byte) which holds count-1 prefix lengths.
// Takes suffixLengths ([]byte) which holds count validated encoded suffix lengths.
// Takes suffixData ([]byte) which holds the concatenated suffix bytes.
//
// Returns error which reports an invalid prefix, malformed suffix length or inconsistent
// byte counts.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func reconstructStringSlabTyped[Width slabOffsetWidth](
	destinationOffsets, destinationData, lcpBytes, suffixLengths, suffixData []byte,
) error {
	expectedData := len(destinationData)
	firstLength, lenPos, offsetOut, err := reconstructFirstFrontCoded[Width](destinationOffsets, destinationData, suffixLengths, suffixData)
	if err != nil {
		return err
	}
	prevStart, prevLength := 0, firstLength
	dataPos, suffixPos := firstLength, firstLength
	for _, rawLCP := range lcpBytes {
		prefix := int(rawLCP)
		if prefix > prevLength {
			return wire.ErrNonCanonical
		}
		if lenPos >= len(suffixLengths) {
			return wire.ErrTruncated
		}
		first := suffixLengths[lenPos]
		suffixLength, consumed := int(first), 1
		if first == maxInlineLength {
			rawLength, extraConsumed, decodeErr := decodeEscapedSuffixLength(suffixLengths[lenPos+1:], uint64(expectedData))
			if decodeErr != nil {
				return decodeErr
			}
			suffixLength = int(min(rawLength, math.MaxInt))
			consumed = extraConsumed
		}
		lenPos += consumed
		if !frontCodeFits(dataPos, expectedData, prefix, suffixPos, len(suffixData), suffixLength) {
			return wire.ErrBoundsViolation
		}
		copy(destinationData[dataPos:], destinationData[prevStart:prevStart+prefix])
		copy(destinationData[dataPos+prefix:], suffixData[suffixPos:suffixPos+suffixLength])
		prevStart = dataPos
		prevLength = prefix + suffixLength
		dataPos += prevLength
		suffixPos += suffixLength
		offsetOut = writeSlabOffset[Width](offsetOut, dataPos)
	}
	if dataPos != expectedData || suffixPos != len(suffixData) || lenPos != len(suffixLengths) {
		return wire.ErrBoundsViolation
	}
	return nil
}

// reconstructFirstFrontCoded restores the first string of a mode-4 slab and writes its
// starting and ending offsets.
//
// Takes destinationOffsets ([]byte) which receives offsets 0 and 1.
// Takes destinationData ([]byte) which receives the first string bytes.
// Takes suffixLengths ([]byte) which starts at the first encoded suffix length.
// Takes suffixData ([]byte) which starts at the first suffix bytes.
//
// Returns firstLength (int) which gives the length of the first string.
// Returns lenPos (int) which gives the next position in suffixLengths.
// Returns offsetOut ([]byte) which aliases destinationOffsets after its first two entries
// on success.
// Returns err (error) which reports truncation, an invalid varint or out-of-bounds copy.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func reconstructFirstFrontCoded[Width slabOffsetWidth](
	destinationOffsets, destinationData, suffixLengths, suffixData []byte,
) (firstLength, lenPos int, offsetOut []byte, err error) {
	if len(suffixLengths) == 0 {
		return 0, 0, nil, wire.ErrTruncated
	}
	expectedData := len(destinationData)
	first := suffixLengths[0]
	firstLength, lenPos = int(first), 1
	if first == maxInlineLength {
		rawLength, extraConsumed, decodeErr := decodeEscapedSuffixLength(suffixLengths[1:], uint64(expectedData))
		if decodeErr != nil {
			return 0, 0, nil, decodeErr
		}
		firstLength = int(min(rawLength, math.MaxInt))
		lenPos = extraConsumed
	}
	if firstLength > expectedData || firstLength > len(suffixData) {
		return 0, 0, nil, wire.ErrBoundsViolation
	}
	copy(destinationData, suffixData[:firstLength])
	offsetOut = writeSlabOffset[Width](destinationOffsets, 0)
	offsetOut = writeSlabOffset[Width](offsetOut, firstLength)
	return firstLength, lenPos, offsetOut, nil
}

// reconstructStringSlabNibble rebuilds the offsets and raw string bytes from
// nibble-packed prefix and suffix lengths.
//
// Takes destinationOffsets ([]byte) which receives the restored offset table.
// Takes destinationData ([]byte) which receives the restored string payload bytes.
// Takes packed ([]byte) which holds one packed (lcp<<4 | suffixLength) byte per string.
// Takes suffixData ([]byte) which holds the concatenated suffix bytes.
// Takes offsets16 (bool) which selects 16-bit instead of 32-bit offsets.
//
// Returns error which reports an invalid prefix or inconsistent byte counts.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func reconstructStringSlabNibble(destinationOffsets, destinationData, packed, suffixData []byte, offsets16 bool) error {
	if offsets16 {
		return reconstructStringSlabNibbleTyped[[offsetWidth16]byte](destinationOffsets, destinationData, packed, suffixData)
	}
	return reconstructStringSlabNibbleTyped[[offsetWidth32]byte](destinationOffsets, destinationData, packed, suffixData)
}

// reconstructStringSlabNibbleTyped specialises nibble-packed slab reconstruction by
// offset width.
//
// Takes destinationOffsets ([]byte) which receives the restored offset table.
// Takes destinationData ([]byte) which receives the restored string payload bytes.
// Takes packed ([]byte) which holds one packed (lcp<<4 | suffixLength) byte per string.
// Takes suffixData ([]byte) which holds the concatenated suffix bytes.
//
// Returns error which reports an invalid prefix or inconsistent byte counts.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func reconstructStringSlabNibbleTyped[Width slabOffsetWidth](destinationOffsets, destinationData, packed, suffixData []byte) error {
	offsetOut := writeSlabOffset[Width](destinationOffsets, 0)
	expectedData := len(destinationData)
	prevStart, prevLength := 0, 0
	dataPos, suffixPos := 0, 0
	for _, pair := range packed {
		prefix := int(pair >> nibbleShift)
		suffixLength := int(pair & nibbleMask)
		if prefix > prevLength {
			return wire.ErrNonCanonical
		}
		if !frontCodeFits(dataPos, expectedData, prefix, suffixPos, len(suffixData), suffixLength) {
			return wire.ErrBoundsViolation
		}
		copy(destinationData[dataPos:], destinationData[prevStart:prevStart+prefix])
		copy(destinationData[dataPos+prefix:], suffixData[suffixPos:suffixPos+suffixLength])
		prevStart = dataPos
		prevLength = prefix + suffixLength
		dataPos += prevLength
		suffixPos += suffixLength
		offsetOut = writeSlabOffset[Width](offsetOut, dataPos)
	}
	if dataPos != expectedData || suffixPos != len(suffixData) {
		return wire.ErrBoundsViolation
	}
	return nil
}

// frontCodeFits checks whether one reconstructed string fits in destination and suffix
// storage without integer overflow.
//
// Takes dataPos (int) which marks the current write position in destinationData.
// Takes expectedData (int) which gives the length of destinationData.
// Takes prefix (int) which counts bytes copied from the previous string.
// Takes suffixPos (int) which marks the current read position in suffixData.
// Takes suffixTotal (int) which gives the length of suffixData.
// Takes suffixLength (int) which counts bytes copied from suffixData.
//
// Returns bool which is true when both copies stay within bounds.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
//rocq:no-narrowing claim=P-ZSTD-FRAMING
//rocq:nopanic claim=P-ZSTD-FRAMING
//rocq:requires dataPos >= 0 && expectedData >= 0 && dataPos <= expectedData && prefix >= 0 && suffixPos >= 0 && suffixTotal >= 0 && suffixPos <= suffixTotal && suffixLength >= 0 claim=P-ZSTD-FRAMING
//rocq:ensures result == (prefix <= expectedData - dataPos && suffixLength <= expectedData - dataPos - prefix && suffixLength <= suffixTotal - suffixPos) claim=P-ZSTD-FRAMING
//rocq:ensures result ==> dataPos + prefix <= expectedData && dataPos + prefix + suffixLength <= expectedData && suffixPos + suffixLength <= suffixTotal claim=P-ZSTD-FRAMING
//rocq:proof rocq/proofs/frontCodeFits.v#frontCodeFits_contract lane=effects
func frontCodeFits(dataPos, expectedData, prefix, suffixPos, suffixTotal, suffixLength int) bool {
	remaining := expectedData - dataPos
	if prefix > remaining {
		return false
	}
	if suffixLength > remaining-prefix {
		return false
	}
	return suffixLength <= suffixTotal-suffixPos
}

// shuffleOffsets groups successive 16-bit or 32-bit offset differences by byte column.
//
// Takes output ([]byte) which receives the delta byte columns.
// Takes input ([]byte) which contains the little-endian offset table.
// Takes offsets16 (bool) which selects 16-bit instead of 32-bit offsets.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func shuffleOffsets(output, input []byte, offsets16 bool) {
	if offsets16 {
		shuffleOffsets16(output, input)
		return
	}
	shuffleOffsets32(output, input)
}

// restoreOffsets reconstructs little-endian 16-bit or 32-bit offsets from delta columns.
//
// Takes output ([]byte) which receives the original offset table.
// Takes input ([]byte) which holds equal-length columns in increasing byte order.
// Takes offsets16 (bool) which selects 16-bit instead of 32-bit offsets.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func restoreOffsets(output, input []byte, offsets16 bool) {
	if offsets16 {
		restoreOffsets16(output, input)
		return
	}
	restoreOffsets32(output, input)
}

// shuffleOffsets16 groups successive 16-bit offset differences into two byte columns.
//
// Subtraction wraps at 16 bits so even unchecked offsets round-trip identically.
//
// Takes output ([]byte) which receives the low and high byte columns.
// Takes input ([]byte) which contains the little-endian 16-bit offset table.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func shuffleOffsets16(output, input []byte) {
	count := len(input) / offsetWidth16
	if count == 0 {
		return
	}
	low := output[:count]
	high := output[count : offsetWidth16*count]
	source := input[:offsetWidth16*count]
	var previous uint16
	for len(low) > 0 && len(high) > 0 && len(source) >= offsetWidth16 {
		current := binary.LittleEndian.Uint16(source)
		difference := current - previous
		low[0] = byte(difference & byteMaskValue)
		high[0] = byte(difference >> offsetByteBits)
		previous = current
		low = low[1:]
		high = high[1:]
		source = source[offsetWidth16:]
	}
}

// restoreOffsets16 reconstructs little-endian 16-bit offsets from two delta columns.
//
// Takes output ([]byte) which receives the original 16-bit offset table.
// Takes input ([]byte) which holds two equal columns in increasing byte order.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func restoreOffsets16(output, input []byte) {
	count := len(input) / offsetWidth16
	if count == 0 {
		return
	}
	low := input[:count]
	high := input[count : offsetWidth16*count]
	destination := output[:offsetWidth16*count]
	var offset uint16
	if wire.AllZero(high) {
		for len(low) > 0 && len(destination) >= offsetWidth16 {
			offset += uint16(low[0])
			binary.LittleEndian.PutUint16(destination, offset)
			low = low[1:]
			destination = destination[offsetWidth16:]
		}
		return
	}
	for len(low) > 0 && len(high) > 0 && len(destination) >= offsetWidth16 {
		offset += uint16(low[0]) | uint16(high[0])<<offsetByteBits
		binary.LittleEndian.PutUint16(destination, offset)
		low = low[1:]
		high = high[1:]
		destination = destination[offsetWidth16:]
	}
}

// shuffleOffsets32 groups successive 32-bit offset differences into four byte columns.
//
// Subtraction wraps at 32 bits so even unchecked offsets round-trip identically.
//
// Takes output ([]byte) which receives the four byte columns.
// Takes input ([]byte) which contains the little-endian 32-bit offset table.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func shuffleOffsets32(output, input []byte) {
	count := len(input) / offsetWidth32
	if count == 0 {
		return
	}
	byte0 := output[:count]
	byte1 := output[count : 2*count]
	byte2 := output[2*count : offsetHighByte*count]
	byte3 := output[offsetHighByte*count : offsetWidth32*count]
	source := input[:offsetWidth32*count]
	var previous uint32
	for len(byte0) > 0 && len(byte1) > 0 && len(byte2) > 0 && len(byte3) > 0 && len(source) >= offsetWidth32 {
		current := binary.LittleEndian.Uint32(source)
		difference := current - previous
		byte0[0] = byte(difference & byteMaskValue)
		byte1[0] = byte((difference >> offsetByteBits) & byteMaskValue)
		byte2[0] = byte((difference >> (2 * offsetByteBits)) & byteMaskValue)
		byte3[0] = byte(difference >> (offsetHighByte * offsetByteBits))
		previous = current
		byte0 = byte0[1:]
		byte1 = byte1[1:]
		byte2 = byte2[1:]
		byte3 = byte3[1:]
		source = source[offsetWidth32:]
	}
}

// restoreOffsets32 reconstructs little-endian 32-bit offsets from four delta columns.
//
// Takes output ([]byte) which receives the original 32-bit offset table.
// Takes input ([]byte) which holds four equal columns in increasing byte order.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
func restoreOffsets32(output, input []byte) {
	count := len(input) / offsetWidth32
	if count == 0 {
		return
	}
	byte0 := input[:count]
	byte1 := input[count : 2*count]
	byte2 := input[2*count : offsetHighByte*count]
	byte3 := input[offsetHighByte*count : offsetWidth32*count]
	destination := output[:offsetWidth32*count]
	var offset uint32
	if wire.AllZero(input[count:]) {
		for len(byte0) > 0 && len(destination) >= offsetWidth32 {
			offset += uint32(byte0[0])
			binary.LittleEndian.PutUint32(destination, offset)
			byte0 = byte0[1:]
			destination = destination[offsetWidth32:]
		}
		return
	}
	for len(byte0) > 0 && len(byte1) > 0 && len(byte2) > 0 && len(byte3) > 0 && len(destination) >= offsetWidth32 {
		offset += uint32(byte0[0]) | uint32(byte1[0])<<offsetByteBits |
			uint32(byte2[0])<<(2*offsetByteBits) |
			uint32(byte3[0])<<(offsetHighByte*offsetByteBits)
		binary.LittleEndian.PutUint32(destination, offset)
		byte0 = byte0[1:]
		byte1 = byte1[1:]
		byte2 = byte2[1:]
		byte3 = byte3[1:]
		destination = destination[offsetWidth32:]
	}
}
