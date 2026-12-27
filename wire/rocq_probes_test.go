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
	"bytes"
	"encoding/binary"
	"encoding/json"
	"errors"
	"math"
	"slices"
	"strconv"
	"sync"
	"testing"
	"unicode/utf8"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

//rocq:generator VerifyLimits generateVerifyLimits
func generateVerifyLimits(
	maxBytes uint64,
	maxSections uint16,
	maxStrings uint32,
	strict bool,
	requireChecksum bool,
	verifyChecksum bool,
) VerifyLimits {
	mode := VerifyCompatible
	if strict {
		mode = VerifyStrictCanonical
	}
	return VerifyLimits{
		MaxBytes:        maxBytes,
		MaxSections:     maxSections,
		MaxStrings:      maxStrings,
		Mode:            mode,
		RequireChecksum: requireChecksum,
		VerifyChecksum:  verifyChecksum,
	}
}

//rocq:generator *VerifyLimits generateVerifyLimitsPtr
func generateVerifyLimitsPtr(
	maxBytes uint64,
	maxSections uint16,
	maxStrings uint32,
	strict bool,
	requireChecksum bool,
	verifyChecksum bool,
) *VerifyLimits {
	limits := generateVerifyLimits(maxBytes, maxSections, maxStrings, strict, requireChecksum, verifyChecksum)
	return &limits
}

//rocq:ensures result claim=P-WIRE-HEADER
func probeHeaderRoundTrip(
	compatibilityID uint64,
	totalLength uint32,
	crc uint32,
	flags uint16,
	sections uint16,
	rootID uint16,
	fingerprintByte byte,
) bool {
	var fingerprint [fingerprintSize]byte
	for index := range fingerprint {
		fingerprint[index] = fingerprintByte ^ byte(index)
	}
	flags &= FlagHasChecksum | FlagCompactRoot | FlagShortHeader
	if sections != 0 {
		flags &^= FlagCompactRoot
	}
	if flags&FlagShortHeader != 0 {
		flags &^= FlagHasChecksum
		crc = 0
		fingerprint = [fingerprintSize]byte{}
	}
	input := Header{
		SchemaCompatibilityID: compatibilityID,
		TotalByteLength:       totalLength,
		PayloadCRC32C:         crc,
		FormatVersion:         FormatVersionV1,
		Flags:                 flags,
		SectionCount:          sections,
		RootSectionID:         rootID,
		SchemaFingerprint:     fingerprint,
	}
	headerSize := int(HeaderByteSize(flags))
	short := make([]byte, headerSize-1)
	if !errors.Is(WriteFrameHeader(short, input), ErrTruncated) {
		return false
	}
	buffer := make([]byte, headerSize)
	if err := WriteFrameHeader(buffer, input); err != nil {
		return false
	}
	if _, err := ParseHeader(buffer[:headerSize-1]); !errors.Is(err, ErrTruncated) {
		return false
	}
	decoded, err := ParseHeader(buffer)
	if err != nil {
		return false
	}
	return decoded == input
}

//rocq:ensures result claim=P-WIRE-IDENTITY
func probeRequireFingerprintOption(strict bool, requireFingerprint bool) bool {
	if DefaultVerifyLimits().RequireFingerprint || (VerifyLimits{}).normalised().RequireFingerprint {
		return false
	}
	options := []VerifyOption{}
	if strict {
		options = append(options, WithStrictCanonical())
	}
	if requireFingerprint {
		options = append(options, WithRequireFingerprint())
	}
	limits := DefaultVerifyLimits(options...)
	if limits.RequireFingerprint != requireFingerprint || limits.normalised().RequireFingerprint != requireFingerprint {
		return false
	}
	wantMode := VerifyCompatible
	if strict {
		wantMode = VerifyStrictCanonical
	}
	return limits.Mode == wantMode
}

//rocq:ensures result claim=P-CODEGEN-UTF8POLICY,P-WIRE-CRC,P-CODEGEN-ENCODE-LIMITS
func probeEncodeOptionsPreserveFields(checksum bool, replace bool, saltByte byte) bool {
	if ApplyEncodeOptions().InvalidUTF8 != UTF8Reject {
		return false
	}
	policy := UTF8Reject
	if replace {
		policy = UTF8Replace
	}
	salt := []byte{saltByte}
	limits := WithEncodeLimits(DefaultVerifyLimits(WithMaxDepth(uint32(saltByte) + 1)))
	orders := [][]EncodeOption{
		{WithInvalidUTF8(policy), WithFingerprintSalt(salt), limits, WithChecksum(checksum)},
		{WithChecksum(checksum), limits, WithInvalidUTF8(policy), WithFingerprintSalt(salt)},
		{limits, WithFingerprintSalt(salt), WithChecksum(checksum), nil, WithInvalidUTF8(policy)},
	}
	for _, order := range orders {
		resolved := ApplyEncodeOptions(order...)
		if resolved.Checksum != checksum || resolved.InvalidUTF8 != policy {
			return false
		}
		if resolved.Limits == nil || resolved.Limits.MaxDepth != uint32(saltByte)+1 {
			return false
		}
		if len(resolved.FingerprintSalt) != 1 || resolved.FingerprintSalt[0] != saltByte {
			return false
		}
	}
	return true
}

//rocq:ensures result claim=P-WIRE-DIR
func probeSectionDescriptorRoundTrip(
	offset uint32,
	byteLength uint32,
	count uint32,
	stride uint32,
	sectionID uint16,
	kind uint8,
) bool {
	var flags uint8
	if kind == SectionKindRecordTable || kind == SectionKindFixedVector {
		if uint64(count)*uint64(stride) > low32Mask {
			return true
		}
		byteLength = uint32(uint64(count) * uint64(stride))
	} else {
		stride = 0
		if kind == SectionKindStringSlab || kind == SectionKindBlobSlab {
			flags = SectionFlagOffsets16
		}
	}
	input := SectionDescriptor{
		ByteOffset:   offset,
		ByteLength:   byteLength,
		RecordCount:  count,
		RecordStride: stride,
		ID:           sectionID,
		Kind:         kind,
		Flags:        flags,
	}
	var short [SectionDescriptorSize - 1]byte
	if !errors.Is(writeSectionDescriptor(short[:], input), ErrTruncated) {
		return false
	}
	if _, err := ParseSectionDescriptor(short[:]); !errors.Is(err, ErrTruncated) {
		return false
	}
	var buffer [SectionDescriptorSize]byte
	if err := writeSectionDescriptor(buffer[:], input); err != nil {
		return false
	}
	decoded, err := ParseSectionDescriptor(buffer[:])
	if err != nil {
		return false
	}
	return decoded == input
}

//rocq:compiler-differential reference=noopt claim=P-WIRE-FLOAT
//rocq:ensures result claim=P-WIRE-FLOAT
func probeCanonicalF32IdempotentAndFixedPoint(raw uint32) bool {
	value := math.Float32frombits(raw)
	canonicalBits := CanonicalF32Bits(value)
	if !IsCanonicalF32Bits(canonicalBits) {
		return false
	}
	if CanonicalF32Bits(math.Float32frombits(canonicalBits)) != canonicalBits {
		return false
	}
	if IsCanonicalF32Bits(raw) != (canonicalBits == raw) {
		return false
	}
	if CanonicalF32Bits(math.Float32frombits(negativeZero32Bits)) != 0 {
		return false
	}
	return true
}

//rocq:compiler-differential reference=noopt claim=P-WIRE-FLOAT
//rocq:ensures result claim=P-WIRE-FLOAT
func probeCanonicalF64IdempotentAndFixedPoint(raw uint64) bool {
	value := math.Float64frombits(raw)
	canonicalBits := CanonicalF64Bits(value)
	if !IsCanonicalF64Bits(canonicalBits) {
		return false
	}
	if CanonicalF64Bits(math.Float64frombits(canonicalBits)) != canonicalBits {
		return false
	}
	if IsCanonicalF64Bits(raw) != (canonicalBits == raw) {
		return false
	}
	if CanonicalF64Bits(math.Float64frombits(negativeZero64Bits)) != 0 {
		return false
	}
	return true
}

//rocq:ensures result claim=P-WIRE-PHASE0
func probeOpenHeaderHostileBytes(buffer []byte, strict, requireChecksum, verifyChecksum bool) bool {
	limits := DefaultVerifyLimits(
		WithRequireChecksum(requireChecksum),
		WithVerifyChecksum(verifyChecksum),
	)
	if strict {
		limits.Mode = VerifyStrictCanonical
	}
	header, err := OpenHeader(buffer, &limits)
	if err != nil {
		return true
	}
	if uint64(len(buffer)) < HeaderByteSize(header.Flags) || len(buffer)&7 != 0 {
		return false
	}
	if uint64(header.TotalByteLength) != uint64(len(buffer)) {
		return false
	}
	if header.FormatVersion != FormatVersionV1 {
		return false
	}
	if header.RootSectionID < SectionIDFirstSchema || header.RootSectionID == SectionIDReservedMax {
		return false
	}
	return true
}

//rocq:ensures result claim=P-WIRE-DIR
func probeOpenSectionHostileBytes(buffer []byte, sectionID uint16, strict bool) bool {
	limits := DefaultVerifyLimits()
	if strict {
		limits.Mode = VerifyStrictCanonical
	}
	slice, err := OpenSection(buffer, sectionID, &limits)
	if err != nil {
		return true
	}
	return slice.Descriptor.ID == sectionID && uint64(len(slice.Data)) == uint64(slice.Descriptor.ByteLength)
}

//rocq:ensures result claim=P-WIRE-CRC
func probeChecksumTamperDetection(payload []byte, flipPosition uint16, flipMask byte) bool {
	if len(payload) > 256 {
		payload = payload[:256]
	}
	buffer := make([]byte, HeaderSize, Align8(uint64(HeaderSize+len(payload))))
	buffer = append(buffer, payload...)
	buffer = padToWord(buffer)
	header := Header{
		FormatVersion:   FormatVersionV1,
		Flags:           FlagHasChecksum,
		TotalByteLength: uint32(len(buffer)),
		SectionCount:    0,
		RootSectionID:   SectionIDFirstSchema,
	}
	if err := WriteFrameHeader(buffer, header); err != nil {
		return false
	}
	header.PayloadCRC32C = ComputeCRC32C(buffer)
	if err := WriteFrameHeader(buffer, header); err != nil {
		return false
	}
	limits := DefaultVerifyLimits(WithRequireChecksum(true), WithVerifyChecksum(true))
	if err := VerifyChecksum(buffer, header, &limits); err != nil {
		return false
	}
	if flipMask == 0 {
		return true
	}
	index := int(flipPosition) % len(buffer)
	if index >= headerChecksumOffset && index < headerReservedOffset {
		index = 0
	}
	buffer[index] ^= flipMask
	return errors.Is(VerifyChecksum(buffer, header, &limits), ErrChecksumMismatch)
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
//rocq:cost meter(string_slab_entry) <= 2 * count claim=P-SLAB-STRING
//rocq:ensures result claim=P-SLAB-STRING,P-SLAB-LOOKUP,P-SLAB-DETACH,P-WIRE-LENGTHS
func probeStringSlabVerifyAndLookup(raw []byte, count uint8, skipUTF8 bool, maxStringBytes uint8) bool {
	if _, ok := StringBytesAt(raw, uint32(count), 0); !ok {
		return false
	}
	if _, ok := StringBytesAt(raw, uint32(count), uint32(count)+1); ok {
		return false
	}
	limits := VerifyLimits{MaxStringBytes: uint32(maxStringBytes), SkipUTF8Check: skipUTF8}
	err := verifyStringSlabDefaults(raw, uint32(count), skipUTF8)
	if err != nil {
		limitedErr := VerifyStringSlabLimits(raw, uint32(count), &limits)
		return limitedErr != nil && (errors.Is(limitedErr, err) || errors.Is(limitedErr, ErrLimitExceeded))
	}
	cloned := CloneStringSlab(raw, uint32(count))
	if cloned.Count() != uint32(count) && count > 0 {
		return false
	}
	mutated := slices.Clone(raw)
	for index := range mutated {
		mutated[index] ^= 0xFF
	}
	longest := 0
	for reference := uint32(1); reference <= uint32(count); reference++ {
		checked, ok := StringBytesAt(raw, uint32(count), reference)
		if !ok {
			return false
		}
		longest = max(longest, len(checked))
		unchecked := stringBytesUnchecked(raw, uint32(count), reference)
		if !bytes.Equal(checked, unchecked) {
			return false
		}
		if !bytes.Equal(cloned.Bytes(reference), checked) {
			return false
		}
		if cloned.Pinned(reference) != string(checked) {
			return false
		}
	}
	return lengthLimitAgrees(VerifyStringSlabLimits(raw, uint32(count), &limits), longest, maxStringBytes)
}

func lengthLimitAgrees(err error, longest int, limit uint8) bool {
	if limit == 0 || longest <= int(limit) {
		return err == nil
	}
	return errors.Is(err, ErrLimitExceeded)
}

//rocq:cost meter(blob_slab_entry) <= 2 * count claim=P-SLAB-BLOB
//rocq:ensures result claim=P-SLAB-BLOB,P-SLAB-LOOKUP,P-WIRE-LENGTHS
func probeBlobSlabVerifyAndLookup(raw []byte, count uint8, maxBlobBytes uint8) bool {
	if _, ok := BlobBytesAt(raw, uint32(count), 0); !ok {
		return false
	}
	if _, ok := BlobBytesAt(raw, uint32(count), uint32(count)+1); ok {
		return false
	}
	limits := VerifyLimits{MaxBlobBytes: uint32(maxBlobBytes)}
	if err := VerifyBlobSlabLimits(raw, uint32(count), nil); err != nil {
		limitedErr := VerifyBlobSlabLimits(raw, uint32(count), &limits)
		return limitedErr != nil && (errors.Is(limitedErr, err) || errors.Is(limitedErr, ErrLimitExceeded))
	}
	longest := 0
	for reference := uint32(1); reference <= uint32(count); reference++ {
		checked, ok := BlobBytesAt(raw, uint32(count), reference)
		if !ok {
			return false
		}
		longest = max(longest, len(checked))
		unchecked := stringBytesUnchecked(raw, uint32(count), reference)
		if !bytes.Equal(checked, unchecked) {
			return false
		}
	}
	return lengthLimitAgrees(VerifyBlobSlabLimits(raw, uint32(count), &limits), longest, maxBlobBytes)
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
//rocq:ensures result claim=P-SLAB-STRING,P-SLAB-LOOKUP,P-SLAB-DETACH,P-WIRE-LENGTHS
func probeStringSlab16VerifyAndLookup(raw []byte, count uint8, skipUTF8 bool, maxStringBytes uint8) bool {
	if _, ok := StringBytesAt16(raw, uint32(count), 0); !ok {
		return false
	}
	if _, ok := StringBytesAt16(raw, uint32(count), uint32(count)+1); ok {
		return false
	}
	limits := VerifyLimits{MaxStringBytes: uint32(maxStringBytes), SkipUTF8Check: skipUTF8}
	defaultLimits := VerifyLimits{SkipUTF8Check: skipUTF8}
	err := VerifyStringSlab(raw, uint32(count), SectionFlagOffsets16, &defaultLimits)
	if err != nil {
		limitedErr := VerifyStringSlab(raw, uint32(count), SectionFlagOffsets16, &limits)
		return limitedErr != nil && (errors.Is(limitedErr, err) || errors.Is(limitedErr, ErrLimitExceeded))
	}
	cloned := CloneStringSlabWithFlags(raw, uint32(count), SectionFlagOffsets16)
	if cloned.Count() != uint32(count) && count > 0 {
		return false
	}
	longest := 0
	for reference := uint32(1); reference <= uint32(count); reference++ {
		checked, ok := StringBytesAt16(raw, uint32(count), reference)
		if !ok {
			return false
		}
		longest = max(longest, len(checked))
		if !bytes.Equal(cloned.Bytes(reference), checked) {
			return false
		}
		if cloned.Pinned(reference) != string(checked) {
			return false
		}
	}
	return lengthLimitAgrees(VerifyStringSlab(raw, uint32(count), SectionFlagOffsets16, &limits), longest, maxStringBytes)
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
//rocq:ensures result claim=P-SLAB-BLOB,P-SLAB-LOOKUP,P-WIRE-LENGTHS
func probeBlobSlab16VerifyAndLookup(raw []byte, count uint8, maxBlobBytes uint8) bool {
	if _, ok := BlobBytesAt16(raw, uint32(count), 0); !ok {
		return false
	}
	if _, ok := BlobBytesAt16(raw, uint32(count), uint32(count)+1); ok {
		return false
	}
	limits := VerifyLimits{MaxBlobBytes: uint32(maxBlobBytes)}
	if err := VerifyBlobSlab(raw, uint32(count), SectionFlagOffsets16, nil); err != nil {
		limitedErr := VerifyBlobSlab(raw, uint32(count), SectionFlagOffsets16, &limits)
		return limitedErr != nil && (errors.Is(limitedErr, err) || errors.Is(limitedErr, ErrLimitExceeded))
	}
	longest := 0
	for reference := uint32(1); reference <= uint32(count); reference++ {
		checked, ok := BlobBytesAt16(raw, uint32(count), reference)
		if !ok {
			return false
		}
		longest = max(longest, len(checked))
	}
	return lengthLimitAgrees(VerifyBlobSlab(raw, uint32(count), SectionFlagOffsets16, &limits), longest, maxBlobBytes)
}

//rocq:ensures result claim=P-PERF-BITSET
func probeVerifyScratchBitset(firstCount, secondCount uint16) bool {
	var scratch VerifyScratch
	first := scratch.EnsureBits(uint32(firstCount))
	if firstCount == 0 {
		if len(first) != 0 {
			return false
		}
	} else {
		expectedWords := int((uint64(firstCount) + wordRoundingMask) / bitsPerWord)
		if len(first) != expectedWords {
			return false
		}
		for index := range first {
			if first[index] != 0 {
				return false
			}
			first[index] = 0xDEADBEEF
		}
	}
	capacityBeforeReset := cap(scratch.bits)
	scratch.Reset()
	if len(scratch.bits) != 0 || cap(scratch.bits) != capacityBeforeReset {
		return false
	}
	second := scratch.EnsureBits(uint32(secondCount))
	for index := range second {
		if second[index] != 0 {
			return false
		}
	}
	return true
}

//rocq:ensures result claim=P-PERF-ARENA
func probeDecodeArenaExact(firstCount, secondCount uint8) bool {
	var arena DecodeArena[uint32]
	first := arena.Exact(int(firstCount))
	if len(first) != int(firstCount) {
		return false
	}
	for index := range first {
		if first[index] != 0 {
			return false
		}
		first[index] = 0xDEADBEEF
	}
	capacityBefore := cap(arena.items)
	second := arena.Exact(int(secondCount))
	if len(second) != int(secondCount) {
		return false
	}
	if secondCount <= firstCount && cap(arena.items) != capacityBefore {
		return false
	}
	for index := range second {
		if second[index] != 0 {
			return false
		}
	}
	for index := len(second); index < len(first); index++ {
		if first[index] != 0 {
			return false
		}
	}
	arena.Reset()
	return len(arena.items) == 0 && cap(arena.items) <= maxRetainedDecodeArenaElements
}

//rocq:ensures result claim=P-PERF-ARENA
func probeBuildArenaReuse(firstCount, secondCount uint8) bool {
	var arena BuildArena[*uint32]
	marker := uint32(0xDEADBEEF)
	build := func() ([]*uint32, *(*uint32)) {
		first := arena.Make(int(firstCount))
		for index := range first {
			first[index] = &marker
		}
		second := arena.Make(int(secondCount) * 64)
		for index := range second {
			second[index] = &marker
		}
		single := arena.New()
		*single = &marker
		return first, single
	}
	first, single := build()
	if len(first) != int(firstCount) || cap(first) != int(firstCount) || *single != &marker {
		return false
	}
	arena.Reset()
	if arena.current != 0 || *single != nil {
		return false
	}
	for index := range first {
		if first[index] != nil {
			return false
		}
	}
	retained := 0
	for _, chunk := range arena.chunks {
		if len(chunk) != 0 {
			return false
		}
		retained += cap(chunk)
	}
	if retained > maxRetainedBuildArenaElements {
		return false
	}
	again, _ := build()
	if firstCount > 0 && &again[0] != &first[0] {
		return false
	}
	arena.Reset()
	return true
}

//rocq:ensures result claim=P-SLAB-DETACH
func probeDetachedStringsIsolation(secret byte) bool {
	if secret >= 0x80 {
		secret &= 0x7F
	}
	section := make([]byte, 9)
	binary.LittleEndian.PutUint32(section[0:4], 0)
	binary.LittleEndian.PutUint32(section[4:8], 1)
	section[8] = secret
	if err := verifyStringSlabDefaults(section, 1, false); err != nil {
		return false
	}
	detached := CloneStringSlab(section, 1)
	section[8] = ^secret
	got := detached.Bytes(1)
	return len(got) == 1 && got[0] == secret
}

//rocq:ensures result claim=P-PERF-STRINGTABLE,P-CODEGEN-UTF8POLICY
func probeStringTableRanksAndReset(count uint8, replace bool) bool {
	var table StringTable
	if replace {
		table.SetPolicy(UTF8Replace)
	}
	values := make([]string, count)
	references := make([]uint32, count)
	for index := range values {
		values[index] = string([]byte{'k', byte('a' + (int(count)-index)%26), byte('a' + index%26), 0xff})
		references[index] = table.Intern(values[index])
		if table.Intern(values[index]) != references[index] {
			return false
		}
		if !replace && table.InternKey(values[index]) != references[index] {
			return false
		}
	}
	if table.Intern("") != 0 || table.InternKey("") != 0 {
		return false
	}
	table.Finalise()
	slab := make([]byte, table.SlabLength())
	err := table.WriteSlab(slab)
	if count > 0 && !replace {
		located, ok := errors.AsType[*InvalidUTF8Error](table.DescribeError(err))
		if !errors.Is(err, ErrInvalidUTF8) || !ok {
			return false
		}
		if located.InternIndex != 1 || located.Offset != 3 || located.Length != len(values[0]) {
			return false
		}
	} else {
		flags := table.SlabFlags()
		if err != nil || VerifyStringSlab(slab, uint32(table.Len()), flags, nil) != nil {
			return false
		}
		ranks := table.Ranks()
		for index, reference := range references {
			text, ok := StringBytesAtFlags(slab, uint32(table.Len()), ranks[reference], flags)
			if !ok || !bytes.Equal(text, bytes.ToValidUTF8([]byte(values[index]), []byte("\uFFFD"))) {
				return false
			}
		}
	}
	table.Reset()
	for index := range table.inline {
		if table.inline[index].text != "" {
			return false
		}
	}
	return table.Len() == 0 && table.SlabLength() == 2 && table.SlabFlags() == SectionFlagOffsets16 && table.policy == UTF8Reject && !table.spilled
}

//rocq:ensures result claim=P-PERF-SLABWRITER,P-SLAB-BLOB
func probeBlobWriterSlab(first, second []byte, gap bool) bool {
	blobs := [][]byte{first, nil, second}
	if gap {
		blobs = append(blobs, nil)
	}
	var count, dataLength uint64
	for _, blob := range blobs {
		if len(blob) > 0 {
			count++
			dataLength += uint64(len(blob))
		}
	}
	slab := make([]byte, SlabLength(count, dataLength))
	var writer BlobWriter
	writer.Reset(slab, count)
	next := uint32(1)
	for _, blob := range blobs {
		reference := writer.Append(blob)
		if len(blob) == 0 {
			if reference != 0 {
				return false
			}
			continue
		}
		if reference != next {
			return false
		}
		next++
		got, ok := BlobBytesAt(slab, uint32(count), reference)
		if !ok || !bytes.Equal(got, blob) {
			return false
		}
	}
	return VerifyBlobSlabLimits(slab, uint32(count), nil) == nil
}

//rocq:ensures result claim=P-PERF-FRAME,P-WIRE-DIR
func probeLayoutFrameContiguous(first, second, third uint16) bool {
	descriptors := []SectionDescriptor{
		{ByteLength: uint32(first), ID: SectionIDStringSlab, Kind: SectionKindStringSlab},
		{ByteLength: uint32(second), ID: SectionIDBlobSlab, Kind: SectionKindBlobSlab},
		{ByteLength: uint32(third), ID: SectionIDFirstSchema, Kind: SectionKindRecordTable},
	}
	slots := []uint16{2, 0, 1}
	var sectionOffsets [3]uint32
	total, err := LayoutFrame(descriptors, slots, sectionOffsets[:], 0)
	if err != nil || total&7 != 0 {
		return false
	}
	cursor := uint64(HeaderSize + len(descriptors)*SectionDescriptorSize)
	for index, descriptor := range descriptors {
		if uint64(descriptor.ByteOffset) != Align8(cursor) || sectionOffsets[slots[index]] != descriptor.ByteOffset {
			return false
		}
		cursor = uint64(descriptor.ByteOffset) + uint64(descriptor.ByteLength)
	}
	output := make([]byte, total)
	header := Header{TotalByteLength: uint32(total), FormatVersion: FormatVersionV1, SectionCount: 3, RootSectionID: SectionIDFirstSchema}
	return total == Align8(cursor) && WriteFrameDirectory(output, header, descriptors) == nil
}

//rocq:ensures result claim=P-WIRE-DIR
func probeVerifyDirectoryHostileBytes(buffer []byte, sectionCount uint16, strict bool) bool {
	specs := []SectionSpec{
		{ID: SectionIDStringSlab, Kind: SectionKindStringSlab},
		{ID: SectionIDFirstSchema, Kind: SectionKindRecordTable, Stride: 16, Strides: []uint32{8, 16}},
		{ID: SectionIDFirstSchema + 1, Kind: SectionKindFixedVector, Stride: 4},
	}
	limits := DefaultVerifyLimits()
	if strict {
		limits.Mode = VerifyStrictCanonical
	}
	limits = limits.normalised()
	sections := make([]SectionMeta, len(specs))
	if VerifyDirectory(buffer, sectionCount, &limits, specs, sections, nil) != nil {
		return true
	}
	for index, section := range sections {
		if !section.Present {
			continue
		}
		end := uint64(section.Offset) + uint64(section.ByteLength)
		if end > uint64(len(buffer)) || section.Offset&7 != 0 {
			return false
		}
		if specs[index].Kind != SectionKindStringSlab && uint64(section.Count)*uint64(section.Stride) != uint64(section.ByteLength) {
			return false
		}
	}
	return uint64(len(buffer))&7 == 0
}

func TestRocqProbes(t *testing.T) {
	t.Parallel()

	require.True(t, probeHeaderRoundTrip(0x1122334455667788, 64, 0xCAFEBABE, FlagHasChecksum, 2, 2, 0xA5))
	require.True(t, probeHeaderRoundTrip(7, 80, 0, FlagCompactRoot, 0, 2, 0xA5))
	require.True(t, probeHeaderRoundTrip(9, 40, 0, FlagShortHeader, 1, 2, 0xA5))
	require.True(t, probeHeaderRoundTrip(11, 40, 0, FlagShortHeader|FlagCompactRoot, 0, 2, 0xA5))
	require.True(t, probeSectionDescriptorRoundTrip(64, 32, 4, 8, 2, SectionKindRecordTable))
	require.True(t, probeSectionDescriptorRoundTrip(64, 16, 2, 0, 0, SectionKindStringSlab))
	require.True(t, probeCanonicalF32IdempotentAndFixedPoint(negativeZero32Bits))
	require.True(t, probeCanonicalF32IdempotentAndFixedPoint(0x7FC00001))
	require.True(t, probeCanonicalF32IdempotentAndFixedPoint(0x3F800000))
	require.True(t, probeCanonicalF64IdempotentAndFixedPoint(negativeZero64Bits))
	require.True(t, probeCanonicalF64IdempotentAndFixedPoint(0x7FF8000000000001))
	require.True(t, probeCanonicalF64IdempotentAndFixedPoint(0x3FF0000000000000))
	require.True(t, probeOpenHeaderHostileBytes([]byte("short"), true, true, true))
	require.True(t, probeOpenSectionHostileBytes([]byte("PWK1"), 2, false))
	require.True(t, probeChecksumTamperDetection([]byte("hello world"), 5, 0x01))
	for _, checksum := range []bool{false, true} {
		require.True(t, probeEncodeOptionsPreserveFields(checksum, false, 0x5A))
		require.True(t, probeEncodeOptionsPreserveFields(checksum, true, 0xA5))
	}
	for _, strict := range []bool{false, true} {
		require.True(t, probeRequireFingerprintOption(strict, false))
		require.True(t, probeRequireFingerprintOption(strict, true))
	}

	validStringSlab := make([]byte, 12+3)
	binary.LittleEndian.PutUint32(validStringSlab[0:4], 0)
	binary.LittleEndian.PutUint32(validStringSlab[4:8], 1)
	binary.LittleEndian.PutUint32(validStringSlab[8:12], 3)
	copy(validStringSlab[12:], "abc")
	validStringSlab16 := make([]byte, 6+3)
	binary.LittleEndian.PutUint16(validStringSlab16[0:2], 0)
	binary.LittleEndian.PutUint16(validStringSlab16[2:4], 1)
	binary.LittleEndian.PutUint16(validStringSlab16[4:6], 3)
	copy(validStringSlab16[6:], "abc")
	for _, limit := range []uint8{0, 1, 2, 3} {
		require.True(t, probeStringSlabVerifyAndLookup(validStringSlab, 2, false, limit), "limit=%d", limit)
		require.True(t, probeBlobSlabVerifyAndLookup(validStringSlab, 2, limit), "limit=%d", limit)
		require.True(t, probeStringSlab16VerifyAndLookup(validStringSlab16, 2, false, limit), "limit=%d", limit)
		require.True(t, probeBlobSlab16VerifyAndLookup(validStringSlab16, 2, limit), "limit=%d", limit)
	}
	require.True(t, probeStringSlabVerifyAndLookup([]byte("short"), 2, false, 1))
	require.True(t, probeBlobSlabVerifyAndLookup([]byte("short"), 2, 1))
	require.True(t, probeStringSlab16VerifyAndLookup([]byte("short"), 2, false, 1))
	require.True(t, probeBlobSlab16VerifyAndLookup([]byte("short"), 2, 1))
	require.True(t, probeVerifyScratchBitset(129, 64))
	require.True(t, probeDecodeArenaExact(200, 17))
	require.True(t, probeDecodeArenaExact(3, 250))
	require.True(t, probeDecodeArenaExact(0, 0))
	require.True(t, probeBuildArenaReuse(200, 17))
	require.True(t, probeBuildArenaReuse(3, 250))
	require.True(t, probeBuildArenaReuse(0, 0))
	require.True(t, probeDetachedStringsIsolation('Z'))
	require.True(t, probeVerifyDirectoryHostileBytes([]byte("short"), 3, false))
	require.True(t, probeVerifyDirectoryHostileBytes(make([]byte, HeaderSize), 0, true))
	require.True(t, probeVerifyDirectoryHostileBytes(make([]byte, HeaderSize+SectionDescriptorSize), 1, false))
	require.True(t, probeLayoutFrameContiguous(0, 0, 8))
	require.True(t, probeLayoutFrameContiguous(13, 7, 24))
	require.True(t, probeBlobWriterSlab([]byte("abc"), nil, true))
	require.True(t, probeBlobWriterSlab(nil, []byte{0xff}, false))
	require.True(t, probeBlobWriterSlab([]byte("a"), []byte("bc"), false))
	for _, count := range []uint8{0, 1, 16, 17, 40} {
		require.True(t, probeStringTableRanksAndReset(count, false), "count=%d", count)
		require.True(t, probeStringTableRanksAndReset(count, true), "count=%d", count)
	}

	var dagScratch VerifyScratch
	graph := dagScratch.ensureDAGScratch(128)
	require.Len(t, graph.Depth, 128)
	require.Len(t, graph.Paths, 128)
	require.Len(t, graph.InDegree, 128)
	require.Len(t, graph.Order, 128)
	require.Len(t, graph.Visited, 2)
	dagScratch.Reset()

	limits := generateVerifyLimits(0, 0, 0, true, false, true)
	require.Equal(t, limits.normalised(), limits.normalised().normalised())

	require.Equal(t, []byte{1, 0, 0, 0, 2, 0, 0, 0}, probePutScalarVectorU32([]uint32{1, 2}))
	require.Equal(t, []uint32{1, 2}, probeReadScalarVectorU32([]byte{1, 0, 0, 0, 2, 0, 0, 0}))
	require.Equal(t, []byte{0xff, 0x01}, probeScalarVectorI8([]int8{-1, 1}))
	require.Equal(t, []byte{0x00, 0xff}, probeScalarVectorU8([]uint8{0, 255}))
	require.Equal(t, []byte{0xfe, 0xff, 0x34, 0x12}, probeScalarVectorI16([]int16{-2, 0x1234}))
	require.Equal(t, []byte{0xcd, 0xab}, probeScalarVectorU16([]uint16{0xabcd}))
	require.Equal(t, []byte{0xff, 0xff, 0xff, 0xff}, probeScalarVectorI32([]int32{-1}))
	require.Equal(t, []byte{0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff}, probeScalarVectorI64([]int64{-2}))
	require.Equal(t, []byte{0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01}, probeScalarVectorU64([]uint64{0x0102030405060708}))
	require.Len(t, probeScalarVectorF32([]float32{math.Float32frombits(negativeZero32Bits), math.Float32frombits(0x7fc00123)}), 8)
	require.Len(t, probeScalarVectorF64([]float64{math.Float64frombits(negativeZero64Bits), math.Float64frombits(0x7ff8000000001234)}), 16)
	require.True(t, probeScalarVectorAllTypesRoundTrip([]byte{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16}, 0x7f800001, 0xfff8000000000007))
	require.Equal(t, probeIsolatesDecodeArena(0x5EC1E7A1, 12), probeIsolatesDecodeArena(0x1BADC0DE, 12))
	require.Equal(t, probeIsolatesBuildArena(0x5EC1E7A1, 12), probeIsolatesBuildArena(0x1BADC0DE, 12))
	require.Equal(t, probeIsolatesStringTable("secret-alpha", false), probeIsolatesStringTable("secret-omega", false))
	require.Equal(t, probeIsolatesStringTable("secret-alpha", true), probeIsolatesStringTable("secret-omega", true))
	require.Equal(t, probeIsolatesVerifyScratch(0x5EC1E7A1, 65), probeIsolatesVerifyScratch(0x1BADC0DE, 65))
	require.True(t, probeMapIdentityConsistency(1, 2))
	require.True(t, probeVerifiedRecordPrefixSound(make([]byte, 8*RecordBlockSize), 10, 0x3, 0xc))
	validOffsets32 := make([]byte, (64+1)*slabEntrySize)
	for index := 1; index <= 64; index++ {
		binary.LittleEndian.PutUint32(validOffsets32[index*int(slabEntrySize):], uint32(index*3))
	}
	require.Equal(t, validBlobOffsetsReference(validOffsets32, 64*3, 3), probeValidBlobOffsetsEquiv(validOffsets32, 64*3, 3))
	require.Equal(t, validBlobOffsetsReference(validOffsets32, 64*3, 2), probeValidBlobOffsetsEquiv(validOffsets32, 64*3, 2))
	require.Equal(t, validBlobOffsetsReference(validOffsets32[:12], 0, 1), probeValidBlobOffsetsEquiv(validOffsets32[:12], 0, 1))
	validOffsets16 := make([]byte, (32+1)*slabEntrySize16)
	for index := 1; index <= 32; index++ {
		binary.LittleEndian.PutUint16(validOffsets16[index*int(slabEntrySize16):], uint16(index*3))
	}
	require.Equal(t, validBlobOffsets16Reference(validOffsets16, 32*3, 3), probeValidBlobOffsets16Equiv(validOffsets16, 32*3, 3))
	require.Equal(t, validBlobOffsets16Reference(validOffsets16, 32*3, 2), probeValidBlobOffsets16Equiv(validOffsets16, 32*3, 2))
	require.Equal(t, validBlobOffsets16Reference(validOffsets16[:8], 0, 1), probeValidBlobOffsets16Equiv(validOffsets16[:8], 0, 1))
	prefixTable := make([]byte, 48*RecordBlockSize)
	require.Equal(t, verifiedRecordPrefixReference(prefixTable, 10, 0x3, 0xc), probeVerifiedRecordPrefixEquiv(prefixTable, 10, 0x3, 0xc))
	binary.LittleEndian.PutUint32(prefixTable[0:4], 11)
	require.Equal(t, verifiedRecordPrefixReference(prefixTable, 10, 0x3, 0xc), probeVerifiedRecordPrefixEquiv(prefixTable, 10, 0x3, 0xc))
	require.True(t, probeValidUTF8MatchesStdlib([]byte("hello world")))
	require.True(t, probeValidUTF8MatchesStdlib([]byte{0xff, 0xfe, 'a'}))
	require.True(t, probeComputeCRC32CSkipsChecksumBytes([]byte("payload"), 0x11223344, 0xAABBCCDD))
	for mutation := range uint8(8) {
		require.True(t, probeOpenHeaderStructuredMutations(0x1234, FlagHasChecksum, mutation), "mutation=%d", mutation)
	}
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
//rocq:ensures result claim=P-SLAB-STRING,P-SAFE-UNSAFE
func probeValidUTF8MatchesStdlib(data []byte) bool {
	if ValidUTF8(data) != utf8.Valid(data) {
		return false
	}
	long := make([]byte, 0, 64+len(data))
	for range 8 {
		long = append(long, "abcdefgh"...)
	}
	long = append(long, data...)
	return ValidUTF8(long) == utf8.Valid(long)
}

//rocq:ensures result claim=P-WIRE-CRC
func probeComputeCRC32CSkipsChecksumBytes(payload []byte, firstCRC, secondCRC uint32) bool {
	if len(payload) > 256 {
		payload = payload[:256]
	}
	buffer := make([]byte, HeaderSize, Align8(uint64(HeaderSize+len(payload))))
	buffer = append(buffer, payload...)
	buffer = padToWord(buffer)
	header := Header{
		FormatVersion:   FormatVersionV1,
		Flags:           FlagHasChecksum,
		TotalByteLength: uint32(len(buffer)),
		PayloadCRC32C:   firstCRC,
		SectionCount:    0,
		RootSectionID:   SectionIDFirstSchema,
	}
	if err := WriteFrameHeader(buffer, header); err != nil {
		return false
	}
	firstSum := ComputeCRC32C(buffer)
	header.PayloadCRC32C = secondCRC
	if err := WriteFrameHeader(buffer, header); err != nil {
		return false
	}
	secondSum := ComputeCRC32C(buffer)
	if firstSum != secondSum {
		return false
	}
	header.PayloadCRC32C = firstSum
	if err := WriteFrameHeader(buffer, header); err != nil {
		return false
	}
	limits := DefaultVerifyLimits(WithRequireChecksum(true), WithVerifyChecksum(true))
	if VerifyChecksum(buffer, header, &limits) != nil {
		return false
	}
	header.PayloadCRC32C = firstSum ^ 1
	return errors.Is(VerifyChecksum(buffer, header, &limits), ErrChecksumMismatch)
}

//rocq:ensures result claim=P-WIRE-PHASE0,P-WIRE-HEADER
func probeOpenHeaderStructuredMutations(compatibilityID uint64, flags uint16, mutation uint8) bool {
	flags &= FlagHasChecksum | FlagCompactRoot
	buffer := make([]byte, HeaderSize)
	header := Header{
		SchemaCompatibilityID: compatibilityID,
		FormatVersion:         FormatVersionV1,
		Flags:                 flags,
		TotalByteLength:       uint32(len(buffer)),
		SectionCount:          0,
		RootSectionID:         SectionIDFirstSchema,
	}
	if err := WriteFrameHeader(buffer, header); err != nil {
		return false
	}
	if flags&FlagHasChecksum != 0 {
		header.PayloadCRC32C = ComputeCRC32C(buffer)
		if err := WriteFrameHeader(buffer, header); err != nil {
			return false
		}
	}
	limits := DefaultVerifyLimits(WithVerifyChecksum(true))
	if _, err := OpenHeader(buffer, &limits); err != nil {
		return false
	}
	switch mutation % 8 {
	case 0:
		buffer[0] ^= 0xFF
	case 1:
		buffer[4] ^= 0x01
	case 2:
		buffer[7] |= 0x80
	case 3:
		buffer = buffer[:HeaderSize-1]
	case 4:
		buffer = append(buffer, 0)
	case 5:
		binary.LittleEndian.PutUint32(buffer[8:12], uint32(len(buffer)+8))
	case 6:
		binary.LittleEndian.PutUint16(buffer[14:16], 0)
	default:
		header.Flags &^= FlagHasChecksum
		header.PayloadCRC32C = 0
		_ = WriteFrameHeader(buffer, header)
		limits.RequireChecksum = true
	}
	_, err := OpenHeader(buffer, &limits)
	return err != nil
}

//rocq:ensures result claim=P-SAFE-UNSAFE
func probeVerifiedRecordPrefixSound(table []byte, limit, bounded, padding uint32) bool {
	verified := verifiedRecordBlockPrefix(table, limit, bounded, padding)
	if verified < 0 || verified > len(table) || verified%RecordBlockSize != 0 {
		return false
	}
	bounded &= (1 << 24) - 1
	padding &= (1 << 24) - 1
	for base := 0; base < verified; base += RecordBlockSize {
		for wordIndex := range uint32(24) {
			bit := uint32(1) << wordIndex
			if (bounded|padding)&bit == 0 {
				continue
			}
			word := binary.LittleEndian.Uint32(table[base+int(wordIndex)*4:])
			if bounded&bit != 0 && word > limit {
				return false
			}
			if padding&bit != 0 && word != 0 {
				return false
			}
		}
	}
	return true
}

func validBlobOffsetsReference(offsets []byte, dataLength, maxEntryBytes uint32) bool {
	const entrySize = int(slabEntrySize)
	if !simdActiveForTest() ||
		len(offsets) < (minVectorBlobEntries+1)*entrySize ||
		len(offsets)%entrySize != 0 ||
		binary.LittleEndian.Uint32(offsets[:entrySize]) != 0 ||
		binary.LittleEndian.Uint32(offsets[len(offsets)-entrySize:]) != dataLength {
		return false
	}
	previous := uint32(0)
	for offset := entrySize; offset < len(offsets); offset += entrySize {
		end := binary.LittleEndian.Uint32(offsets[offset : offset+entrySize])
		if end <= previous || uint64(end)-uint64(previous) > uint64(maxEntryBytes) {
			return false
		}
		previous = end
	}
	return true
}

//rocq:equiv validBlobOffsetsReference claim=P-SLAB-BLOB,P-SAFE-UNSAFE
func probeValidBlobOffsetsEquiv(offsets []byte, dataLength, maxEntryBytes uint32) bool {
	return validBlobOffsets(offsets, dataLength, maxEntryBytes)
}

func validBlobOffsets16Reference(offsets []byte, dataLength, maxEntryBytes uint16) bool {
	const entrySize = int(slabEntrySize16)
	if !simdActiveForTest() ||
		len(offsets) < (minVectorBlobEntries16+1)*entrySize ||
		len(offsets)%entrySize != 0 ||
		binary.LittleEndian.Uint16(offsets[:entrySize]) != 0 ||
		binary.LittleEndian.Uint16(offsets[len(offsets)-entrySize:]) != dataLength {
		return false
	}
	previous := uint16(0)
	for offset := entrySize; offset < len(offsets); offset += entrySize {
		end := binary.LittleEndian.Uint16(offsets[offset : offset+entrySize])
		if end <= previous || uint32(end)-uint32(previous) > uint32(maxEntryBytes) {
			return false
		}
		previous = end
	}
	return true
}

//rocq:equiv validBlobOffsets16Reference claim=P-SLAB-BLOB,P-SAFE-UNSAFE
func probeValidBlobOffsets16Equiv(offsets []byte, dataLength, maxEntryBytes uint16) bool {
	return validBlobOffsets16(offsets, dataLength, maxEntryBytes)
}

func verifiedRecordPrefixReference(table []byte, limit, bounded, padding uint32) int {
	n := simdRecordPrefixLengthForTest(len(table))
	if n == 0 {
		return 0
	}
	bounded &= (1 << (RecordBlockSize / verifyRefWidth)) - 1
	padding &= (1 << (RecordBlockSize / verifyRefWidth)) - 1
	for base := 0; base < n; base += RecordBlockSize {
		for wordIndex := range uint32(RecordBlockSize / verifyRefWidth) {
			bit := uint32(1) << wordIndex
			if (bounded|padding)&bit == 0 {
				continue
			}
			word := binary.LittleEndian.Uint32(table[base+int(wordIndex)*verifyRefWidth:])
			if bounded&bit != 0 && word > limit {
				return 0
			}
			if padding&bit != 0 && word != 0 {
				return 0
			}
		}
	}
	return n
}

//rocq:equiv verifiedRecordPrefixReference claim=P-SAFE-UNSAFE
func probeVerifiedRecordPrefixEquiv(table []byte, limit, bounded, padding uint32) int {
	return verifiedRecordPrefix(table, limit, bounded, padding)
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
func probePutScalarVectorU32(source []uint32) []byte {
	if len(source) > 64 {
		source = source[:64]
	}
	destination := make([]byte, len(source)*4)
	PutScalarVector(destination, source)
	return destination
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
func probeReadScalarVectorU32(source []byte) []uint32 {
	count := min(len(source)/4, 64)
	destination := make([]uint32, count)
	ReadScalarVector(destination, source[:count*4])
	return destination
}

func roundTripScalarVectorBytes[T VectorNumber](source []T, width int) []byte {
	if len(source) > 64 {
		source = source[:64]
	}
	encoded := make([]byte, len(source)*width)
	PutScalarVector(encoded, source)
	decoded := make([]T, len(source))
	ReadScalarVector(decoded, encoded)
	reencoded := make([]byte, len(source)*width)
	PutScalarVector(reencoded, decoded)
	if !bytes.Equal(encoded, reencoded) {
		return nil
	}
	return encoded
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
func probeScalarVectorI8(source []int8) []byte {
	return roundTripScalarVectorBytes(source, 1)
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
func probeScalarVectorU8(source []uint8) []byte {
	return roundTripScalarVectorBytes(source, 1)
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
func probeScalarVectorI16(source []int16) []byte {
	return roundTripScalarVectorBytes(source, 2)
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
func probeScalarVectorU16(source []uint16) []byte {
	return roundTripScalarVectorBytes(source, 2)
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
func probeScalarVectorI32(source []int32) []byte {
	return roundTripScalarVectorBytes(source, 4)
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
func probeScalarVectorI64(source []int64) []byte {
	return roundTripScalarVectorBytes(source, 8)
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
func probeScalarVectorU64(source []uint64) []byte {
	return roundTripScalarVectorBytes(source, 8)
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
func probeScalarVectorF32(source []float32) []byte {
	return roundTripScalarVectorBytes(source, 4)
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
func probeScalarVectorF64(source []float64) []byte {
	return roundTripScalarVectorBytes(source, 8)
}

//rocq:ensures result claim=P-SAFE-UNSAFE
func probeScalarVectorAllTypesRoundTrip(raw []byte, f32Bits uint32, f64Bits uint64) bool {
	if len(raw) > 64 {
		raw = raw[:64]
	}
	count1 := len(raw)
	i8 := make([]int8, count1)
	u8 := make([]uint8, count1)
	ReadScalarVector(i8, raw)
	ReadScalarVector(u8, raw)
	out1 := make([]byte, count1)
	PutScalarVector(out1, i8)
	if !bytes.Equal(out1, raw) {
		return false
	}
	PutScalarVector(out1, u8)
	if !bytes.Equal(out1, raw) {
		return false
	}

	count2 := len(raw) / 2
	i16 := make([]int16, count2)
	u16 := make([]uint16, count2)
	ReadScalarVector(i16, raw[:count2*2])
	ReadScalarVector(u16, raw[:count2*2])
	out2 := make([]byte, count2*2)
	PutScalarVector(out2, i16)
	if !bytes.Equal(out2, raw[:count2*2]) {
		return false
	}
	PutScalarVector(out2, u16)
	if !bytes.Equal(out2, raw[:count2*2]) {
		return false
	}

	count4 := len(raw) / 4
	i32 := make([]int32, count4)
	ReadScalarVector(i32, raw[:count4*4])
	out4 := make([]byte, count4*4)
	PutScalarVector(out4, i32)
	if !bytes.Equal(out4, raw[:count4*4]) {
		return false
	}

	count8 := len(raw) / 8
	i64 := make([]int64, count8)
	u64 := make([]uint64, count8)
	ReadScalarVector(i64, raw[:count8*8])
	ReadScalarVector(u64, raw[:count8*8])
	out8 := make([]byte, count8*8)
	PutScalarVector(out8, i64)
	if !bytes.Equal(out8, raw[:count8*8]) {
		return false
	}
	PutScalarVector(out8, u64)
	if !bytes.Equal(out8, raw[:count8*8]) {
		return false
	}

	f32Source := []float32{
		math.Float32frombits(negativeZero32Bits),
		math.Float32frombits(0x7FC00001),
		math.Float32frombits(0x7F800001),
		math.Float32frombits(f32Bits),
	}
	f32Bytes := make([]byte, len(f32Source)*4)
	PutScalarVector(f32Bytes, f32Source)
	f32Decoded := make([]float32, len(f32Source))
	ReadScalarVector(f32Decoded, f32Bytes)
	for index := range f32Source {
		if math.Float32bits(f32Decoded[index]) != math.Float32bits(f32Source[index]) {
			return false
		}
	}

	f64Source := []float64{
		math.Float64frombits(negativeZero64Bits),
		math.Float64frombits(0x7FF8000000000001),
		math.Float64frombits(0x7FF0000000000001),
		math.Float64frombits(f64Bits),
	}
	f64Bytes := make([]byte, len(f64Source)*8)
	PutScalarVector(f64Bytes, f64Source)
	f64Decoded := make([]float64, len(f64Source))
	ReadScalarVector(f64Decoded, f64Bytes)
	for index := range f64Source {
		if math.Float64bits(f64Decoded[index]) != math.Float64bits(f64Source[index]) {
			return false
		}
	}
	return true
}

var (
	probeDecodeArenaPool = sync.Pool{New: func() any { return &DecodeArena[uint64]{} }}
	probeBuildArenaPool  = sync.Pool{New: func() any { return &BuildArena[uint64]{} }}
	probeStringTablePool = sync.Pool{New: func() any { return &StringTable{} }}
	probeScratchPool     = sync.Pool{New: func() any { return &VerifyScratch{} }}
)

func getPoolItem[T any](pool *sync.Pool) *T {
	if item, ok := pool.Get().(*T); ok && item != nil {
		return item
	}
	return new(T)
}

//rocq:isolates secret claim=P-PERF-ARENA
func probeIsolatesDecodeArena(secret uint64, count uint8) uint64 {
	length := int(count%32) + 1
	writer := getPoolItem[DecodeArena[uint64]](&probeDecodeArenaPool)
	values := writer.Exact(length)
	for index := range values {
		values[index] = secret ^ uint64(index+1)
	}
	writer.Reset()
	probeDecodeArenaPool.Put(writer)

	reader := getPoolItem[DecodeArena[uint64]](&probeDecodeArenaPool)
	observed := reader.Exact(length)
	var digest uint64
	for _, item := range observed {
		digest ^= item
	}
	reader.Reset()
	probeDecodeArenaPool.Put(reader)
	return digest
}

//rocq:isolates secret claim=P-PERF-ARENA
func probeIsolatesBuildArena(secret uint64, count uint8) uint64 {
	length := int(count%32) + 1
	writer := getPoolItem[BuildArena[uint64]](&probeBuildArenaPool)
	*writer.New() = secret
	values := writer.Make(length)
	for index := range values {
		values[index] = secret ^ uint64(index+1)
	}
	writer.Reset()
	probeBuildArenaPool.Put(writer)

	reader := getPoolItem[BuildArena[uint64]](&probeBuildArenaPool)
	var digest uint64
	digest ^= *reader.New()
	for _, item := range reader.Make(length) {
		digest ^= item
	}
	reader.Reset()
	probeBuildArenaPool.Put(reader)
	return digest
}

//rocq:isolates secret claim=P-SLAB-STRING
func probeIsolatesStringTable(secret string, spilled bool) string {
	writer := getPoolItem[StringTable](&probeStringTablePool)
	writer.Reset()
	writer.Intern(secret)
	if spilled {
		for index := range 24 {
			writer.Intern("tenant-" + strconv.Itoa(index) + "-" + secret)
		}
	}
	writer.Finalise()
	writerSlab := make([]byte, writer.SlabLength())
	_ = writer.WriteSlab(writerSlab)
	writer.Reset()
	probeStringTablePool.Put(writer)

	reader := getPoolItem[StringTable](&probeStringTablePool)
	reader.Reset()
	reader.Intern("public-b")
	reader.Intern("public-a")
	reader.Finalise()
	readerSlab := make([]byte, reader.SlabLength())
	_ = reader.WriteSlab(readerSlab)
	summary := strconv.Itoa(reader.Len()) + ":" + string(readerSlab)
	reader.Reset()
	probeStringTablePool.Put(reader)
	return summary
}

//rocq:isolates secret claim=P-PERF-BITSET
func probeIsolatesVerifyScratch(secret uint64, count uint8) uint64 {
	nodes := uint32(count%64) + 1
	writer := getPoolItem[VerifyScratch](&probeScratchPool)
	bits := writer.EnsureBits(nodes)
	for index := range bits {
		bits[index] = secret ^ uint64(index+1)
	}
	graph := writer.ensureDAGScratch(nodes)
	for index := range graph.Depth {
		graph.Depth[index] = uint16(secret)
		graph.Paths[index] = secret
		graph.InDegree[index] = uint32(secret >> 16)
		graph.Order[index] = uint32(secret >> 32)
	}
	for index := range graph.Visited {
		graph.Visited[index] = secret
	}
	writer.Reset()
	probeScratchPool.Put(writer)

	reader := getPoolItem[VerifyScratch](&probeScratchPool)
	var digest uint64
	for _, word := range reader.EnsureBits(nodes) {
		digest ^= word
	}
	observed := reader.ensureDAGScratch(nodes)
	for index := range observed.Depth {
		digest ^= uint64(observed.Depth[index]) ^ observed.Paths[index] ^ uint64(observed.InDegree[index]) ^ uint64(observed.Order[index])
	}
	for _, word := range observed.Visited {
		digest ^= word
	}
	reader.Reset()
	probeScratchPool.Put(reader)
	return digest
}

//rocq:agrees reference=linux/amd64@default claim=P-SAFE-UNSAFE
func probeMapIdentityConsistency(firstValue, secondValue int) bool {
	var empty map[int]int
	first := map[int]int{1: firstValue}
	alias := first
	second := map[int]int{1: secondValue}
	return MapIdentity(empty) == 0 &&
		MapIdentity(first) != 0 &&
		MapIdentity(first) == MapIdentity(alias) &&
		MapIdentity(first) != MapIdentity(second)
}

func generateHeaderForInverse(
	compatibilityID uint64,
	totalLength uint32,
	crc uint32,
	flags uint8,
	sectionCount uint16,
	rootSectionID uint16,
	fingerprintByte byte,
) Header {
	headerFlags := uint16(flags) & (FlagHasChecksum | FlagCompactRoot | FlagShortHeader)
	if headerFlags&FlagCompactRoot != 0 {
		sectionCount = 0
	}
	var fingerprint [fingerprintSize]byte
	if headerFlags&FlagShortHeader != 0 {
		headerFlags &^= FlagHasChecksum
		crc = 0
	} else {
		fingerprint[0] = fingerprintByte
	}
	return Header{
		SchemaCompatibilityID: compatibilityID,
		TotalByteLength:       totalLength,
		PayloadCRC32C:         crc,
		FormatVersion:         FormatVersionV1,
		Flags:                 headerFlags,
		SectionCount:          sectionCount,
		RootSectionID:         rootSectionID,
		SchemaFingerprint:     fingerprint,
	}
}

func generateSectionDescriptorForInverse(
	byteOffset uint32,
	byteLength uint32,
	recordCount uint32,
	recordStride uint32,
	sectionID uint16,
	kind uint8,
	offsets16 bool,
) SectionDescriptor {
	var flags uint8
	if kind == SectionKindRecordTable || kind == SectionKindFixedVector {
		byteLength = recordCount * recordStride
	} else {
		recordStride = 0
		if offsets16 && (kind == SectionKindStringSlab || kind == SectionKindBlobSlab) {
			flags = SectionFlagOffsets16
		}
	}
	return SectionDescriptor{
		ByteOffset:   byteOffset,
		ByteLength:   byteLength,
		RecordCount:  recordCount,
		RecordStride: recordStride,
		ID:           sectionID,
		Kind:         kind,
		Flags:        flags,
	}
}

//rocq:generator Header generateHeaderForInverse
//rocq:requires header.FormatVersion == FormatVersionV1 claim=P-WIRE-HEADER
//rocq:requires (header.Flags &^ (FlagHasChecksum | FlagCompactRoot | FlagShortHeader)) == 0 claim=P-WIRE-HEADER
//rocq:requires (header.Flags & FlagCompactRoot) == 0 || header.SectionCount == 0 claim=P-WIRE-HEADER
//rocq:requires (header.Flags & FlagShortHeader) == 0 || ((header.Flags & FlagHasChecksum) == 0 && header.PayloadCRC32C == 0) claim=P-WIRE-HEADER
//rocq:inverse ParseHeader claim=P-WIRE-HEADER
func encodeHeaderForInverse(header Header) []byte {
	output := make([]byte, HeaderByteSize(header.Flags))
	if err := WriteFrameHeader(output, header); err != nil {
		return nil
	}
	return output
}

//rocq:generator SectionDescriptor generateSectionDescriptorForInverse
//rocq:requires descriptor.Flags == 0 || (descriptor.Flags == SectionFlagOffsets16 && (descriptor.Kind == SectionKindStringSlab || descriptor.Kind == SectionKindBlobSlab)) claim=P-WIRE-DIR
//rocq:requires (descriptor.Kind == SectionKindRecordTable || descriptor.Kind == SectionKindFixedVector) ==> descriptor.ByteLength == descriptor.RecordCount * descriptor.RecordStride claim=P-WIRE-DIR
//rocq:requires (descriptor.Kind != SectionKindRecordTable && descriptor.Kind != SectionKindFixedVector) ==> descriptor.RecordStride == 0 claim=P-WIRE-DIR
//rocq:inverse ParseSectionDescriptor claim=P-WIRE-DIR
func encodeSectionDescriptorForInverse(descriptor SectionDescriptor) []byte {
	output := make([]byte, SectionDescriptorSize)
	if err := writeSectionDescriptor(output, descriptor); err != nil {
		return nil
	}
	return output
}

func TestHeaderAndSectionDescriptorInverseProbes(t *testing.T) {
	t.Parallel()

	for _, flags := range []uint8{0, uint8(FlagHasChecksum), uint8(FlagCompactRoot), uint8(FlagShortHeader), uint8(FlagShortHeader | FlagCompactRoot)} {
		header := generateHeaderForInverse(0x0123456789ABCDEF, 128, 0xDEADBEEF, flags, 3, SectionIDFirstSchema, 0xA5)
		decodedHeader, err := ParseHeader(encodeHeaderForInverse(header))
		require.NoError(t, err)
		assert.Equal(t, header, decodedHeader)
	}

	for _, kind := range []uint8{SectionKindRecordTable, SectionKindStringSlab, SectionKindBlobSlab, SectionKindFixedVector} {
		for _, offsets16 := range []bool{false, true} {
			descriptor := generateSectionDescriptorForInverse(96, 32, 4, 8, SectionIDFirstSchema, kind, offsets16)
			decodedDescriptor, err := ParseSectionDescriptor(encodeSectionDescriptorForInverse(descriptor))
			require.NoError(t, err)
			assert.Equal(t, descriptor, decodedDescriptor)
		}
	}
}

func isCanonicalF32BitsReference(raw uint32) bool {
	if raw == negativeZero32Bits {
		return false
	}
	if raw&exponentMask32 == exponentMask32 && raw&fractionMask32 != 0 {
		return raw == canonicalNaN32Bits
	}
	return true
}

func isCanonicalF64BitsReference(raw uint64) bool {
	if raw == negativeZero64Bits {
		return false
	}
	if raw&exponentMask64 == exponentMask64 && raw&fractionMask64 != 0 {
		return raw == canonicalNaN64Bits
	}
	return true
}

//rocq:equiv isCanonicalF32BitsReference claim=P-WIRE-FLOAT
func isCanonicalF32BitsForEquivalence(raw uint32) bool {
	return IsCanonicalF32Bits(raw)
}

//rocq:equiv isCanonicalF64BitsReference claim=P-WIRE-FLOAT
func isCanonicalF64BitsForEquivalence(raw uint64) bool {
	return IsCanonicalF64Bits(raw)
}

func equalJSONStringOutput(left, right []byte) bool {
	if !json.Valid(left) || !json.Valid(right) {
		return false
	}
	var decodedLeft, decodedRight string
	if err := json.Unmarshal(left, &decodedLeft); err != nil {
		return false
	}
	if err := json.Unmarshal(right, &decodedRight); err != nil {
		return false
	}
	return decodedLeft == decodedRight
}

func marshalJSONStringReference(input string) []byte {
	encoded, err := json.Marshal(input)
	if err != nil {
		return nil
	}
	return encoded
}

//rocq:equiv marshalJSONStringReference compare=equalJSONStringOutput claim=P-WIRE-JSON
func appendJSONStringForEquivalence(input string) []byte {
	return appendJSONString(nil, []byte(input))
}

func stringsStrictlyAscendingReference(previous, current []byte, _, _ byte) bool {
	return bytes.Compare(previous, current) < 0
}

//rocq:requires len(previous) > 0 && len(current) > 0 && previousFirstByte == previous[0] && currentFirstByte == current[0] claim=P-SLAB-STRING
//rocq:equiv stringsStrictlyAscendingReference claim=P-SLAB-STRING
func stringsStrictlyAscendingForEquivalence(previous, current []byte, previousFirstByte, currentFirstByte byte) bool {
	return stringsStrictlyAscending(previous, current, previousFirstByte, currentFirstByte)
}

//rocq:agrees reference=linux/amd64@default claim=P-PERF-ZEROALLOC
func probeScalarVectorU16Agrees(values []uint16, extra uint8) ([]uint16, bool) {
	if len(values) > 64 {
		values = values[:64]
	}
	buf := make([]byte, len(values)*2+int(extra%8))
	if err := PutScalarVector(buf, values); err != nil {
		return nil, false
	}
	out := make([]uint16, len(values))
	if err := ReadScalarVector(out, buf); err != nil {
		return nil, false
	}
	return out, true
}

//rocq:agrees reference=linux/amd64@default claim=P-PERF-ZEROALLOC
func probeScalarVectorU32Agrees(values []uint32, extra uint8) ([]uint32, bool) {
	if len(values) > 64 {
		values = values[:64]
	}
	buf := make([]byte, len(values)*4+int(extra%8))
	if err := PutScalarVector(buf, values); err != nil {
		return nil, false
	}
	out := make([]uint32, len(values))
	if err := ReadScalarVector(out, buf); err != nil {
		return nil, false
	}
	return out, true
}

//rocq:agrees reference=linux/amd64@default claim=P-PERF-ZEROALLOC
func probeScalarVectorU64Agrees(values []uint64, extra uint8) ([]uint64, bool) {
	if len(values) > 64 {
		values = values[:64]
	}
	buf := make([]byte, len(values)*8+int(extra%8))
	if err := PutScalarVector(buf, values); err != nil {
		return nil, false
	}
	out := make([]uint64, len(values))
	if err := ReadScalarVector(out, buf); err != nil {
		return nil, false
	}
	return out, true
}

//rocq:agrees reference=linux/amd64@default claim=P-PERF-ZEROALLOC
func probeScalarVectorF64Agrees(rawBits []uint64, extra uint8) ([]uint64, bool) {
	if len(rawBits) > 64 {
		rawBits = rawBits[:64]
	}
	values := make([]float64, len(rawBits))
	for i, bits := range rawBits {
		values[i] = math.Float64frombits(bits)
	}
	buf := make([]byte, len(values)*8+int(extra%8))
	if err := PutScalarVector(buf, values); err != nil {
		return nil, false
	}
	out := make([]float64, len(values))
	if err := ReadScalarVector(out, buf); err != nil {
		return nil, false
	}
	outBits := make([]uint64, len(out))
	for i, v := range out {
		outBits[i] = math.Float64bits(v)
	}
	return outBits, true
}

//rocq:agrees reference=linux/amd64@default claim=P-SLAB-STRING
func probeVerifyStringSlabAgrees(raw []byte, count uint16, offsets16, skipUTF8 bool) string {
	var flags uint8
	if offsets16 {
		flags = SectionFlagOffsets16
	}
	limits := DefaultVerifyLimits(WithSkipUTF8Check(skipUTF8))
	err := VerifyStringSlab(raw, uint32(count%16), flags, &limits)
	if err == nil {
		return ""
	}
	return err.Error()
}

//rocq:agrees reference=linux/amd64@default claim=P-SLAB-STRING
func probeValidUTF8StringAgrees(input string) bool {
	return ValidUTF8String(input)
}

//rocq:agrees reference=linux/amd64@default claim=P-PERF-STRINGTABLE
func probeHashStringAgrees(input string, key0, key1 uint64) uint64 {
	keys := stringHashKeys{key0 | 1, key1 | 1, (key0 ^ key1) | 1, (key0 + key1) | 1}
	return hashString(input, &keys)
}

func generateStringRecordsArgs(seed byte, countRaw uint8, fieldPick uint8) ([]byte, SectionMeta, uint32, StringRecordSpec, int) {
	fieldCount := int(fieldPick%4) + 1
	stride := uint32(16)
	count := uint32(countRaw%24) + 1
	table := make([]byte, int(count)*int(stride))
	var spec StringRecordSpec
	spec.Stride = stride
	for i := range fieldCount {
		spec.StrOffsets[i] = uint32(i * 4)
	}
	for row := range int(count) {
		base := row * int(stride)
		for i := range fieldCount {
			ref := uint32((int(seed) + row + i) % 5)
			binary.LittleEndian.PutUint32(table[base+int(spec.StrOffsets[i]):], ref)
		}
	}
	var mask uint32
	for start := uint32(0); start < RecordBlockSize; start += stride {
		for i := range fieldCount {
			mask |= uint32(1) << ((start + spec.StrOffsets[i]) / 4)
		}
	}
	spec.BoundedMask = mask
	meta := SectionMeta{
		Offset:     0,
		ByteLength: uint32(len(table)),
		Count:      count,
		Stride:     stride,
		Present:    true,
	}
	return table, meta, 4, spec, fieldCount
}

//rocq:generator params=table,meta,stringCount,spec,fieldCount generateStringRecordsArgs
//rocq:agrees reference=linux/amd64@default claim=P-CODEGEN-STRING-RECORDS
//rocq:nopanic claim=P-CODEGEN-STRING-RECORDS
func probeVerifyStringRecordsAgrees(table []byte, meta SectionMeta, stringCount uint32, spec StringRecordSpec, fieldCount int) bool {
	var used [2]uint64
	var err error
	switch fieldCount {
	case 1:
		err = VerifyStringRecords1(table, meta, spec, stringCount, used[:], nil)
	case 2:
		err = VerifyStringRecords2(table, meta, spec, stringCount, used[:], nil)
	case 3:
		err = VerifyStringRecords3(table, meta, spec, stringCount, used[:], nil)
	default:
		err = VerifyStringRecords4(table, meta, spec, stringCount, used[:], nil)
	}
	return err == nil
}

func generateDAGArgs(edgeBitmask uint16, maxDepth, maxPaths uint8) ([]byte, SectionMeta, VerifyLimits) {
	const count = 4
	const stride = 8
	buf := make([]byte, count*stride)
	for node := range count {
		child := uint32(0)
		if (edgeBitmask>>uint(node))&1 != 0 && node+1 < count {
			child = uint32(node + 2)
		}
		binary.LittleEndian.PutUint32(buf[node*stride:], child)
	}
	meta := SectionMeta{Offset: 0, ByteLength: uint32(len(buf)), Count: count, Stride: stride, Present: true}
	limits := VerifyLimits{
		MaxDepth:            uint32(maxDepth % 6),
		MaxDAGNodes:         16,
		MaxDAGExpandedPaths: uint64(maxPaths % 8),
		Mode:                VerifyCompatible,
	}
	return buf, meta, limits
}

//rocq:generator params=buf,meta,limits generateDAGArgs
//rocq:nopanic claim=P-CODEGEN-GRAPH
func probeVerifyDAGNoPanic(buf []byte, meta SectionMeta, limits VerifyLimits) bool {
	spec := DAGSpec{
		Vertices:        []DAGNodeSpec{{Slot: 0, EdgeStart: 0, EdgeCount: 1}},
		Edges:           []DAGEdgeSpec{{FieldOffset: 0, MinStride: 8, TargetVertex: 0, TargetNode: -1, Kind: DAGEdgeRef}},
		AnchorSectionID: SectionIDFirstSchema,
		AnchorIsRoot:    true,
	}
	err := VerifyDAG(buf, &limits, []SectionMeta{meta}, &spec, nil)
	if limits.MaxDAGExpandedPaths == 0 {
		return errors.Is(err, ErrCycleOrDAGBomb)
	}
	return err == nil || errors.Is(err, ErrLimitExceeded) || errors.Is(err, ErrCycleOrDAGBomb)
}

func generateCheckDescriptorArgs(offset, byteLength, count, stride uint32, id uint16, kind uint8, flags uint8) (SectionDescriptor, uint64, VerifyLimits) {
	descriptor := SectionDescriptor{
		ByteOffset:   offset,
		ByteLength:   byteLength,
		RecordCount:  count,
		RecordStride: stride,
		ID:           id,
		Kind:         kind % 4,
		Flags:        flags & 3,
	}
	limits := DefaultVerifyLimits()
	return descriptor, uint64(HeaderSize) + 1024, limits
}

//rocq:generator params=descriptor,frameLength,limits generateCheckDescriptorArgs
//rocq:nopanic claim=P-WIRE-DIR
func probeCheckSectionDescriptorNoPanic(descriptor SectionDescriptor, frameLength uint64, limits VerifyLimits) bool {
	var totalRecords uint64
	err := CheckSectionDescriptor(descriptor, 0, HeaderSize, frameLength, &limits, &totalRecords)
	return err == nil || err != nil
}

func TestBatch7BWireProbes(t *testing.T) {
	t.Parallel()

	u16, ok := probeScalarVectorU16Agrees([]uint16{1, 2, 65535}, 3)
	require.True(t, ok)
	require.Equal(t, []uint16{1, 2, 65535}, u16)
	u32, ok := probeScalarVectorU32Agrees([]uint32{1, 0xdeadbeef}, 1)
	require.True(t, ok)
	require.Equal(t, []uint32{1, 0xdeadbeef}, u32)
	u64, ok := probeScalarVectorU64Agrees([]uint64{1, math.MaxUint64}, 5)
	require.True(t, ok)
	require.Equal(t, []uint64{1, math.MaxUint64}, u64)
	f64, ok := probeScalarVectorF64Agrees([]uint64{0, negativeZero64Bits, canonicalNaN64Bits}, 2)
	require.True(t, ok)
	require.Equal(t, []uint64{0, negativeZero64Bits, canonicalNaN64Bits}, f64)

	_ = probeVerifyStringSlabAgrees([]byte{0, 0, 0, 0}, 0, false, false)
	require.True(t, probeValidUTF8StringAgrees("hello"))
	require.Equal(t, probeHashStringAgrees("abc", 1, 2), probeHashStringAgrees("abc", 1, 2))

	for fieldPick := range uint8(4) {
		table, meta, stringCount, spec, fc := generateStringRecordsArgs(1, 12, fieldPick)
		require.True(t, probeVerifyStringRecordsAgrees(table, meta, stringCount, spec, fc))
	}
	for _, maxPaths := range []uint8{0, 1, 4} {
		buf, meta, limits := generateDAGArgs(0x7, 4, maxPaths)
		require.True(t, probeVerifyDAGNoPanic(buf, meta, limits))
	}
	desc, frameLen, limits := generateCheckDescriptorArgs(HeaderSize, 64, 8, 8, SectionIDFirstSchema, SectionKindRecordTable, 0)
	require.True(t, probeCheckSectionDescriptorNoPanic(desc, frameLen, limits))
}
