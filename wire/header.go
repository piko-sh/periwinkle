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
	"crypto/sha256"
	"encoding/binary"
	"hash/crc32"
)

const (
	// FormatVersionV1 is the Periwinkle v1 binary wire format version.
	FormatVersionV1 uint16 = 1

	// HeaderSize is the exact byte width of the full Periwinkle v1 message header.
	HeaderSize = 48

	// ShortHeaderSize gives the byte width of a short v1 header.
	ShortHeaderSize = 24

	// SectionDescriptorSize gives the byte width of a directory entry.
	SectionDescriptorSize = 16

	// FlagHasChecksum reports whether the header holds a Castagnoli CRC32C checksum.
	FlagHasChecksum uint16 = 0x0001

	// FlagCompactRoot places the root just after the header with no directory.
	FlagCompactRoot uint16 = 0x0002

	// FlagShortHeader selects a 24-byte header without a fingerprint or checksum.
	FlagShortHeader uint16 = 0x0004

	// SectionFlagOffsets16 selects 16-bit offsets in a string or blob slab.
	SectionFlagOffsets16 uint8 = 0x01

	// SectionKindRecordTable identifies a fixed-stride 8-byte aligned record arena.
	SectionKindRecordTable uint8 = 1

	// SectionKindStringSlab identifies the sorted deduplicated UTF-8 string slab.
	SectionKindStringSlab uint8 = 2

	// SectionKindBlobSlab identifies the sequential owned binary blob slab.
	SectionKindBlobSlab uint8 = 3

	// SectionKindFixedVector marks a fixed-stride vector of scalars or structs.
	SectionKindFixedVector uint8 = 4

	// SectionIDStringSlab is the fixed directory identifier for StringSlab.
	SectionIDStringSlab uint16 = 0

	// SectionIDBlobSlab is the fixed directory identifier for BlobSlab.
	SectionIDBlobSlab uint16 = 1

	// SectionIDFirstSchema is the first section ID available to schema types.
	SectionIDFirstSchema uint16 = 2

	// SectionIDReservedMax is a reserved directory identifier that is never valid.
	SectionIDReservedMax uint16 = 0xFFFF

	// alignMask selects the low bits of an offset within an eight-byte word.
	alignMask uint64 = 7

	// wordSize gives the wire alignment in bytes.
	wordSize = 8

	// headerVersionOffset locates the format version in the header.
	headerVersionOffset = 4

	// headerFlagsOffset locates the flags in the header.
	headerFlagsOffset = 6

	// headerTotalLengthOffset locates the frame length in the header.
	headerTotalLengthOffset = 8

	// headerSectionCountOffset locates the directory entry count in the header.
	headerSectionCountOffset = 12

	// headerRootSectionOffset locates the root section ID in the header.
	headerRootSectionOffset = 14

	// headerCompatibilityIDOffset locates the schema compatibility ID in the header.
	headerCompatibilityIDOffset = 16

	// headerChecksumOffset locates the CRC32C checksum in the full header.
	headerChecksumOffset = 24

	// headerReservedOffset locates the reserved bytes in the full header.
	headerReservedOffset = 28

	// headerFingerprintOffset locates the schema fingerprint in the full header.
	headerFingerprintOffset = 32

	// headerFingerprintEnd marks the first byte after the schema fingerprint.
	headerFingerprintEnd = 48

	// descriptorKindOffset locates the section kind in the descriptor.
	descriptorKindOffset = 0

	// descriptorFlagsOffset locates the section flags byte in the descriptor.
	descriptorFlagsOffset = 1

	// descriptorIDOffset locates the section ID in the descriptor.
	descriptorIDOffset = 2

	// descriptorByteOffsetOffset locates the section start in the descriptor.
	descriptorByteOffsetOffset = 4

	// descriptorRecordCountOffset locates the entry count in the descriptor.
	descriptorRecordCountOffset = 8

	// descriptorLengthOrStrideOffset locates the stride for tables and vectors or the byte
	// length for other sections.
	descriptorLengthOrStrideOffset = 12

	// magic holds the 4-byte ASCII prefix of every Periwinkle v1 frame.
	magic = "PWK1"

	// magicWord stores magic in the low 32 bits of a little-endian word.
	magicWord uint64 = 0x314b5750

	// magicSize gives the byte width of the frame signature.
	magicSize = len(magic)

	// fingerprintSize counts SHA-256 bytes in a schema fingerprint.
	fingerprintSize = 16

	// uint16Shift positions the flags above the format version.
	uint16Shift = 16

	// uint48Shift positions the root section ID above the section count.
	uint48Shift = 48
)

var (
	// castagnoliTable stores the lookup table for CRC32C checksums.
	castagnoliTable = crc32.MakeTable(crc32.Castagnoli)
)

// Header holds the fields of a full or short Periwinkle v1 header.
type Header struct {
	// SchemaCompatibilityID identifies a group of compatible schema revisions.
	SchemaCompatibilityID uint64

	// TotalByteLength counts all bytes in the frame, including padding.
	TotalByteLength uint32

	// PayloadCRC32C covers the frame except the checksum field when enabled and is zero
	// otherwise.
	PayloadCRC32C uint32

	// FormatVersion identifies the wire format.
	FormatVersion uint16

	// Flags records optional features such as FlagHasChecksum.
	Flags uint16

	// SectionCount counts explicit descriptors and is zero for a compact root.
	SectionCount uint16

	// RootSectionID identifies the record table containing the root.
	RootSectionID uint16

	// SchemaFingerprint identifies the exact revision and is zero for short headers.
	SchemaFingerprint [fingerprintSize]byte
}

// SectionDescriptor represents a decoded 16-byte section directory descriptor.
type SectionDescriptor struct {
	// ByteOffset locates the section start relative to the start of the frame.
	ByteOffset uint32

	// ByteLength counts the section bytes excluding alignment padding.
	ByteLength uint32

	// RecordCount counts records, vector elements or slab entries.
	RecordCount uint32

	// RecordStride gives the width of a fixed entry in bytes and is zero for slabs.
	RecordStride uint32

	// ID identifies the section within the frame.
	ID uint16

	// Kind selects the layout of the section contents.
	Kind uint8

	// Flags records optional per-section flags such as SectionFlagOffsets16.
	Flags uint8
}

// SectionSlice pairs borrowed section bytes with their validated descriptor.
type SectionSlice struct {
	// Data borrows the section bytes and has no spare capacity.
	Data []byte

	// Descriptor describes the borrowed section.
	Descriptor SectionDescriptor
}

// HeaderByteSize returns the wire byte width of a header with the given flags.
//
// Takes flags (uint16) which holds the header feature bits.
//
// Returns uint64 which is ShortHeaderSize (24) when FlagShortHeader is set and HeaderSize
// (48) otherwise.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-HEADER
//rocq:ensures (flags & FlagShortHeader) != 0 ==> result == ShortHeaderSize claim=P-WIRE-HEADER
//rocq:ensures (flags & FlagShortHeader) == 0 ==> result == HeaderSize claim=P-WIRE-HEADER
//rocq:proof rocq/proofs/wire/HeaderByteSize.v#HeaderByteSize_contract
func HeaderByteSize(flags uint16) uint64 {
	if flags&FlagShortHeader != 0 {
		return ShortHeaderSize
	}
	return HeaderSize
}

// Align8 rounds a byte offset up to an eight-byte boundary.
//
// Takes value (uint64) which gives the unaligned offset.
//
// Returns uint64 which gives the aligned offset or zero if rounding overflows.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:compiler-differential reference=noopt claim=P-WIRE-ALIGN
//rocq:idempotent claim=P-WIRE-ALIGN
//rocq:nopanic claim=P-WIRE-ALIGN
//rocq:ensures (result & alignMask) == 0 claim=P-WIRE-ALIGN
//rocq:ensures value <= MaxWireBytesV1 ==> result >= value && result < value + wordSize claim=P-WIRE-ALIGN
//rocq:ensures value <= rocq.maxu(64) - alignMask ==> result >= value && result < value + wordSize claim=P-WIRE-ALIGN
func Align8(value uint64) uint64 {
	return (value + alignMask) &^ alignMask
}

// AllZero reports whether every byte in data equals 0x00.
//
// Takes data ([]byte) which supplies the bytes to check.
//
// Returns bool which is true for empty input and for any sequence of zero bytes.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-PHASE0
//rocq:borrows data claim=P-WIRE-PHASE0
//rocq:nopanic claim=P-WIRE-PHASE0
//rocq:terminates claim=P-WIRE-PHASE0
//rocq:ensures len(data) == 0 ==> result claim=P-WIRE-PHASE0
//rocq:ensures result == (forall index in [0, len(data)): old(data[index]) == 0) claim=P-WIRE-PHASE0
//rocq:proof rocq/proofs/wire/AllZero.v#AllZero_contract
func AllZero(data []byte) bool {
	offset := 0
	for offset <= len(data)-wordSize {
		if binary.LittleEndian.Uint64(data[offset:offset+wordSize]) != 0 {
			return false
		}
		offset += wordSize
	}
	for ; offset < len(data); offset++ {
		if data[offset] != 0 {
			return false
		}
	}
	return true
}

// ComputeCRC32C computes the Castagnoli checksum, skipping bytes 24 through 27.
//
// Takes buffer ([]byte) which supplies the bytes available for the checksum.
//
// Returns uint32 which holds the checksum, even for a partial frame.
//
//rocq:allocates 0 except=indirect claim=P-PERF-ZEROALLOC
//rocq:borrows buffer claim=P-WIRE-CRC
func ComputeCRC32C(buffer []byte) uint32 {
	if len(buffer) <= headerChecksumOffset {
		return crc32.Checksum(buffer, castagnoliTable)
	}
	crc := crc32.Update(0, castagnoliTable, buffer[:headerChecksumOffset])
	if len(buffer) <= headerReservedOffset {
		return crc
	}
	return crc32.Update(crc, castagnoliTable, buffer[headerReservedOffset:])
}

// VerifyChecksum checks the checksum policy and verifies CRC32C when enabled and present.
//
// A clear checksum flag requires a zero checksum field. When verification is enabled and
// the flag is set, the buffer must contain a complete header and match the declared
// length before the CRC32C comparison.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes header (Header) which supplies the declared length, flags and checksum.
// Takes limits (*VerifyLimits) which controls checksum presence and verification, or nil
// for defaults.
//
// Returns error which is ErrNonCanonical for a policy violation, ErrBoundsViolation for
// inconsistent length or ErrChecksumMismatch for a CRC32C mismatch.
//
//rocq:allocates 0 except=indirect claim=P-PERF-ZEROALLOC
//rocq:borrows buffer claim=P-WIRE-CRC
//rocq:ensures (header.Flags & FlagHasChecksum) == 0 && header.PayloadCRC32C != 0 ==> result != nil claim=P-WIRE-CRC
func VerifyChecksum(buffer []byte, header Header, limits *VerifyLimits) error {
	var fallback VerifyLimits
	active := ResolveVerifyLimits(limits, &fallback)
	return verifyChecksum(buffer, &header, active)
}

// ParseHeader decodes a v1 header without checking the directory or frame length.
//
// With at least 24 bytes available, invalid magic, version or flags take precedence over
// a truncated full header. A short header yields a zero fingerprint and checksum.
//
// Takes buffer ([]byte) which starts with a 48-byte full or 24-byte short header.
//
// Returns Header which contains the parsed header or its zero value on failure.
// Returns error which reports truncation, invalid magic, an unsupported version or flags,
// or non-zero reserved bytes.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:borrows buffer claim=P-WIRE-HEADER
//rocq:ensures len(buffer) < ShortHeaderSize ==> result.1 != nil claim=P-WIRE-HEADER
//rocq:ensures result.1 == nil ==> result.0.FormatVersion == FormatVersionV1 claim=P-WIRE-HEADER
func ParseHeader(buffer []byte) (Header, error) {
	var header Header
	err := parseHeader(buffer, &header)
	return header, err
}

// OpenHeaderNormalisedAndVerifyChecksumInto checks the header before verifying the
// optional CRC32C using already-normalised limits.
//
// Callers must pass non-nil activeLimits from ResolveVerifyLimits and a non-nil header. A
// failure can leave header populated.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes activeLimits (*VerifyLimits) which supplies normalised validation settings.
// Takes header (*Header) which receives the parsed header on success.
//
// Returns error which reports the first header or checksum failure.
//
//rocq:allocates 0 except=indirect claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-PHASE0
//rocq:borrows buffer claim=P-WIRE-PHASE0
//rocq:requires activeLimits != nil && header != nil claim=P-WIRE-PHASE0
func OpenHeaderNormalisedAndVerifyChecksumInto(buffer []byte, activeLimits *VerifyLimits, header *Header) error {
	if err := openHeaderNormalised(buffer, activeLimits, header); err != nil {
		return err
	}
	if header.Flags&FlagHasChecksum != 0 && activeLimits.VerifyChecksum {
		return verifyBufferCRC32C(buffer, header.PayloadCRC32C)
	}
	return nil
}

// OpenHeaderAndVerifyChecksumInto checks the header before verifying the optional CRC32C.
//
// The check leaves limits unchanged. A failure can leave header populated. Passing a nil
// header can cause a panic.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes limits (*VerifyLimits) which controls header and checksum validation, or nil for
// defaults.
// Takes header (*Header) which receives the parsed header on success.
//
// Returns error which reports the first header or checksum failure.
//
//rocq:allocates 0 except=indirect claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-PHASE0
//rocq:borrows buffer claim=P-WIRE-PHASE0
//rocq:requires header != nil claim=P-WIRE-PHASE0
func OpenHeaderAndVerifyChecksumInto(buffer []byte, limits *VerifyLimits, header *Header) error {
	var fallback VerifyLimits
	active := ResolveVerifyLimits(limits, &fallback)
	return OpenHeaderNormalisedAndVerifyChecksumInto(buffer, active, header)
}

// OpenHeaderInto checks the frame length, header, checksum policy and directory bounds.
//
// The check leaves limits unchanged and skips the CRC32C comparison. A failure can leave
// header populated. Passing a nil header can cause a panic.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes limits (*VerifyLimits) which controls header validation, or nil for defaults.
// Takes header (*Header) which receives the parsed header on success.
//
// Returns error which reports an invalid header, exceeded limit or truncated directory.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-PHASE0
//rocq:borrows buffer claim=P-WIRE-PHASE0
//rocq:requires header != nil claim=P-WIRE-PHASE0
func OpenHeaderInto(buffer []byte, limits *VerifyLimits, header *Header) error {
	var fallback VerifyLimits
	active := ResolveVerifyLimits(limits, &fallback)
	return openHeaderNormalised(buffer, active, header)
}

// OpenHeaderAndVerifyChecksum checks the header before verifying the optional CRC32C.
//
// Nil limits enable checksum verification by default. The check leaves non-nil limits
// unchanged.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes limits (*VerifyLimits) which controls header and checksum validation, or nil for
// defaults.
//
// Returns Header which contains the parsed header or its zero value on failure.
// Returns error which reports the first header or checksum failure.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 except=indirect claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-PHASE0
//rocq:borrows buffer claim=P-WIRE-PHASE0
func OpenHeaderAndVerifyChecksum(buffer []byte, limits *VerifyLimits) (header Header, err error) {
	if err = OpenHeaderAndVerifyChecksumInto(buffer, limits, &header); err != nil {
		header = Header{}
	}
	return header, err
}

// OpenHeader checks the frame length, header, checksum policy and directory bounds.
//
// The check takes constant time and leaves the checksum and section contents unchecked.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes limits (*VerifyLimits) which controls the frame size, section count and checksum
// policy, or nil for defaults.
//
// Returns Header which contains the parsed header or its zero value on failure.
// Returns error which reports an invalid header, exceeded limit or truncated directory.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-PHASE0
//rocq:borrows buffer claim=P-WIRE-PHASE0
func OpenHeader(buffer []byte, limits *VerifyLimits) (header Header, err error) {
	if err = OpenHeaderInto(buffer, limits, &header); err != nil {
		header = Header{}
	}
	return header, err
}

// ParseSectionDescriptor decodes the first directory entry in buffer.
//
// For tables and vectors, ByteLength holds RecordCount times RecordStride modulo 2^32.
// Check the full 64-bit product before using an unverified descriptor.
//
// Takes buffer ([]byte) which starts with a 16-byte section descriptor.
//
// Returns SectionDescriptor which contains the decoded fields or their zero values on
// failure.
// Returns error which is ErrTruncated for short input or ErrUnsupportedFlags for invalid
// section flags.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:borrows buffer claim=P-WIRE-DIR
//rocq:nopanic claim=P-WIRE-DIR
//rocq:ensures len(buffer) < SectionDescriptorSize ==> result.1 != nil claim=P-WIRE-DIR
//rocq:ensures result.1 == nil ==> result.0.Flags == 0 || (result.0.Flags == SectionFlagOffsets16 && (result.0.Kind == SectionKindStringSlab || result.0.Kind == SectionKindBlobSlab)) claim=P-WIRE-DIR
//rocq:ensures result.1 == nil && result.0.Kind != SectionKindRecordTable && result.0.Kind != SectionKindFixedVector ==> result.0.RecordStride == 0 claim=P-WIRE-DIR
func ParseSectionDescriptor(buffer []byte) (SectionDescriptor, error) {
	if len(buffer) < SectionDescriptorSize {
		return SectionDescriptor{}, ErrTruncated
	}
	_ = buffer[SectionDescriptorSize-1]
	kind := buffer[descriptorKindOffset]
	flags := buffer[descriptorFlagsOffset]
	if !validSectionFlags(kind, flags) {
		return SectionDescriptor{}, ErrUnsupportedFlags
	}
	id := binary.LittleEndian.Uint16(buffer[descriptorIDOffset:])
	byteOffset := binary.LittleEndian.Uint32(buffer[descriptorByteOffsetOffset:])
	recordCount := binary.LittleEndian.Uint32(buffer[descriptorRecordCountOffset:])
	rawLength := binary.LittleEndian.Uint32(buffer[descriptorLengthOrStrideOffset:])
	byteLength := rawLength
	var recordStride uint32
	if kind == SectionKindRecordTable || kind == SectionKindFixedVector {
		recordStride = rawLength
		byteLength = recordCount * rawLength
	}
	return SectionDescriptor{
		ByteOffset:   byteOffset,
		ByteLength:   byteLength,
		RecordCount:  recordCount,
		RecordStride: recordStride,
		ID:           id,
		Kind:         kind,
		Flags:        flags,
	}, nil
}

// OpenSection checks the header, optional checksum and entire directory before borrowing
// a section.
//
// Keep buffer unchanged while using the result. Validate section contents before
// unchecked access.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes sectionID (uint16) which identifies the requested section.
// Takes limits (*VerifyLimits) which controls size limits and verification policy, or nil
// for defaults.
//
// Returns SectionSlice which borrows the requested bytes from the frame on success.
// Returns error which reports a verification failure or ErrInvalidDirectory for a missing
// section.
//
//rocq:allocates 0 except=indirect claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:borrows result.0 from=buffer claim=P-WIRE-DIR
func OpenSection(buffer []byte, sectionID uint16, limits *VerifyLimits) (SectionSlice, error) {
	var fallback VerifyLimits
	active := ResolveVerifyLimits(limits, &fallback)
	var header Header
	if err := openHeaderNormalised(buffer, active, &header); err != nil {
		return SectionSlice{}, err
	}
	if header.Flags&FlagHasChecksum != 0 && active.VerifyChecksum {
		if err := verifyBufferCRC32C(buffer, header.PayloadCRC32C); err != nil {
			return SectionSlice{}, err
		}
	}
	return scanDirectoryForSection(buffer, &header, sectionID, active)
}

// WriteFrameHeader writes the 48-byte full header or 24-byte short header without
// validating its fields.
//
// Takes destination ([]byte) which receives the encoded bytes at the start of the slice.
// Takes header (Header) which supplies the fields to write.
//
// Returns error which is ErrTruncated when destination is shorter than the header.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-HEADER
//rocq:ensures (header.Flags & FlagShortHeader) != 0 && len(destination) < ShortHeaderSize ==> result != nil claim=P-WIRE-HEADER
//rocq:ensures (header.Flags & FlagShortHeader) == 0 && len(destination) < HeaderSize ==> result != nil claim=P-WIRE-HEADER
//rocq:ensures (header.Flags & FlagShortHeader) != 0 && len(destination) >= ShortHeaderSize ==> result == nil claim=P-WIRE-HEADER
//rocq:ensures (header.Flags & FlagShortHeader) == 0 && len(destination) >= HeaderSize ==> result == nil claim=P-WIRE-HEADER
func WriteFrameHeader(destination []byte, header Header) error {
	if header.Flags&FlagShortHeader != 0 {
		if len(destination) < ShortHeaderSize {
			return ErrTruncated
		}
		writeShortHeaderPrefix((*[ShortHeaderSize]byte)(destination), &header)
		return nil
	}
	if len(destination) < HeaderSize {
		return ErrTruncated
	}
	full := (*[HeaderSize]byte)(destination)
	writeShortHeaderPrefix((*[ShortHeaderSize]byte)(full[:ShortHeaderSize]), &header)
	binary.LittleEndian.PutUint64(full[headerChecksumOffset:], uint64(header.PayloadCRC32C))
	copy(full[headerFingerprintOffset:], header.SchemaFingerprint[:])
	return nil
}

// WriteFrameHeaderUnchecked writes the header without checking the destination length.
//
// A nil header or fewer than HeaderByteSize(header.Flags) bytes causes a panic. A short
// destination can leave the first 24 bytes of a full header written.
//
// Takes destination ([]byte) which receives the encoded header bytes.
// Takes header (*Header) which supplies the header fields.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires header != nil claim=P-WIRE-HEADER
func WriteFrameHeaderUnchecked(destination []byte, header *Header) {
	writeShortHeaderPrefix((*[ShortHeaderSize]byte)(destination), header)
	if header.Flags&FlagShortHeader == 0 {
		full := (*[HeaderSize]byte)(destination)
		binary.LittleEndian.PutUint64(full[headerChecksumOffset:], uint64(header.PayloadCRC32C))
		copy(full[headerFingerprintOffset:], header.SchemaFingerprint[:])
	}
}

// SaltedFingerprint hashes the canonical schema followed by salt.
//
// Takes canonicalAST ([]byte) which encodes the exact schema revision.
// Takes salt ([]byte) which supplies the optional hash suffix.
//
// Returns [fingerprintSize]byte which contains the first 16 bytes of the SHA-256 digest.
func SaltedFingerprint(canonicalAST, salt []byte) [fingerprintSize]byte {
	sum := saltedSHA256(canonicalAST, salt)
	var output [fingerprintSize]byte
	copy(output[:], sum[:fingerprintSize])
	return output
}

// SaltedCompatibilityID hashes the schema lineage followed by salt.
//
// Takes lineageAST ([]byte) which encodes the schema lineage.
// Takes salt ([]byte) which supplies the optional hash suffix.
//
// Returns uint64 which decodes the first eight SHA-256 digest bytes in little-endian
// order.
func SaltedCompatibilityID(lineageAST, salt []byte) uint64 {
	sum := saltedSHA256(lineageAST, salt)
	return binary.LittleEndian.Uint64(sum[:wordSize])
}

// verifyChecksum checks the checksum policy and verifies CRC32C when enabled and present.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes header (*Header) which supplies the parsed frame header.
// Takes limits (*VerifyLimits) which controls checksum presence and verification.
//
// Returns error which reports a policy violation, inconsistent length or checksum
// mismatch.
//
//rocq:allocates 0 except=indirect claim=P-PERF-ZEROALLOC
//rocq:requires header != nil && limits != nil claim=P-WIRE-CRC
func verifyChecksum(buffer []byte, header *Header, limits *VerifyLimits) error {
	hasChecksum := header.Flags&FlagHasChecksum != 0
	if err := checkChecksumFlagPolicy(hasChecksum, limits.Mode, limits.RequireChecksum); err != nil {
		return err
	}
	if !hasChecksum {
		if header.PayloadCRC32C != 0 {
			return ErrNonCanonical
		}
		return nil
	}
	if !limits.VerifyChecksum {
		return nil
	}
	if len(buffer) < HeaderSize || uint64(len(buffer)) != uint64(header.TotalByteLength) {
		return ErrBoundsViolation
	}
	if ComputeCRC32C(buffer) != header.PayloadCRC32C {
		return ErrChecksumMismatch
	}
	return nil
}

// parseHeader decodes a v1 header into caller storage after checking its fixed fields.
//
// Takes buffer ([]byte) which starts with the frame header.
// Takes header (*Header) which receives the parsed fields on success.
//
// Returns error which reports the first invalid field or a truncated header.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:requires header != nil claim=P-WIRE-HEADER
func parseHeader(buffer []byte, header *Header) error {
	if len(buffer) < ShortHeaderSize {
		return ErrTruncated
	}
	prefix := (*[ShortHeaderSize]byte)(buffer[:ShortHeaderSize])
	if uint64(binary.LittleEndian.Uint32(prefix[:magicSize])) != magicWord {
		return ErrInvalidMagic
	}
	version := binary.LittleEndian.Uint16(prefix[headerVersionOffset:headerFlagsOffset])
	if version != FormatVersionV1 {
		return ErrUnsupportedVersion
	}
	flags := binary.LittleEndian.Uint16(prefix[headerFlagsOffset:headerTotalLengthOffset])
	sectionCount := binary.LittleEndian.Uint16(prefix[headerSectionCountOffset:headerRootSectionOffset])
	if flags&^FlagHasChecksum != 0 {
		if flags&^(FlagHasChecksum|FlagCompactRoot|FlagShortHeader) != 0 ||
			(flags&FlagCompactRoot != 0 && sectionCount != 0) ||
			(flags&(FlagShortHeader|FlagHasChecksum) == FlagShortHeader|FlagHasChecksum) {
			return ErrUnsupportedFlags
		}
	}
	if flags&FlagShortHeader != 0 {
		header.SchemaCompatibilityID = binary.LittleEndian.Uint64(prefix[headerCompatibilityIDOffset:ShortHeaderSize])
		header.TotalByteLength = binary.LittleEndian.Uint32(prefix[headerTotalLengthOffset:headerSectionCountOffset])
		header.PayloadCRC32C = 0
		header.FormatVersion = version
		header.Flags = flags
		header.SectionCount = sectionCount
		header.RootSectionID = binary.LittleEndian.Uint16(prefix[headerRootSectionOffset:headerCompatibilityIDOffset])
		header.SchemaFingerprint = [fingerprintSize]byte{}
		return nil
	}
	if len(buffer) < HeaderSize {
		return ErrTruncated
	}
	raw := (*[HeaderSize]byte)(buffer[:HeaderSize])
	if binary.LittleEndian.Uint32(raw[headerReservedOffset:headerFingerprintOffset]) != 0 {
		return ErrNonCanonical
	}
	header.SchemaCompatibilityID = binary.LittleEndian.Uint64(raw[headerCompatibilityIDOffset:headerChecksumOffset])
	header.TotalByteLength = binary.LittleEndian.Uint32(raw[headerTotalLengthOffset:headerSectionCountOffset])
	header.PayloadCRC32C = binary.LittleEndian.Uint32(raw[headerChecksumOffset:headerReservedOffset])
	header.FormatVersion = version
	header.Flags = flags
	header.SectionCount = sectionCount
	header.RootSectionID = binary.LittleEndian.Uint16(raw[headerRootSectionOffset:headerCompatibilityIDOffset])
	copy(header.SchemaFingerprint[:], raw[headerFingerprintOffset:headerFingerprintEnd])
	return nil
}

// verifyBufferCRC32C compares the frame's CRC32C with the stored checksum.
//
// Takes buffer ([]byte) which holds the full frame.
// Takes expected (uint32) which gives the checksum from the header.
//
// Returns error which is ErrChecksumMismatch if the checksums differ.
//
//go:noinline
func verifyBufferCRC32C(buffer []byte, expected uint32) error {
	if ComputeCRC32C(buffer) != expected {
		return ErrChecksumMismatch
	}
	return nil
}

// openHeaderNormalised checks the frame length, header, checksum policy and directory
// bounds against normalised limits.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes normalised (*VerifyLimits) which supplies the effective limits and policy.
// Takes header (*Header) which receives the parsed fields and may be set on failure.
//
// Returns error which reports an invalid header, exceeded limit or truncated directory.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-PHASE0
//rocq:requires normalised != nil && header != nil claim=P-WIRE-PHASE0
func openHeaderNormalised(buffer []byte, normalised *VerifyLimits, header *Header) error {
	totalLength := uint64(len(buffer))
	if totalLength < ShortHeaderSize {
		return ErrTruncated
	}
	if totalLength > normalised.MaxBytes || totalLength > MaxWireBytesV1 {
		return ErrLimitExceeded
	}
	if totalLength&alignMask != 0 {
		return ErrNonCanonical
	}
	if err := parseHeader(buffer, header); err != nil {
		return err
	}
	return validateHeaderPhase0(header, totalLength, normalised)
}

// validSectionFlags checks the flags for a section kind.
//
// Takes kind (uint8) which identifies the section layout.
// Takes flags (uint8) which holds the descriptor's flag bits.
//
// Returns bool which accepts zero for any kind and SectionFlagOffsets16 only for string
// and blob slabs.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-DIR
//rocq:ensures flags == 0 ==> result claim=P-WIRE-DIR
//rocq:ensures flags != 0 && flags != SectionFlagOffsets16 ==> !result claim=P-WIRE-DIR
//rocq:ensures flags == SectionFlagOffsets16 ==> result == (kind == SectionKindStringSlab || kind == SectionKindBlobSlab) claim=P-WIRE-DIR
//rocq:proof rocq/proofs/wire/validSectionFlags.v#validSectionFlags_contract
func validSectionFlags(kind, flags uint8) bool {
	if flags == 0 {
		return true
	}
	return flags == SectionFlagOffsets16 && (kind == SectionKindStringSlab || kind == SectionKindBlobSlab)
}

// writeShortHeaderPrefix writes the first 24 bytes shared by short and full headers.
//
// Takes raw (*[ShortHeaderSize]byte) which receives the encoded header prefix.
// Takes header (*Header) which supplies the header fields.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:requires raw != nil && header != nil claim=P-WIRE-HEADER
func writeShortHeaderPrefix(raw *[ShortHeaderSize]byte, header *Header) {
	binary.LittleEndian.PutUint64(
		raw[:],
		magicWord|uint64(header.FormatVersion)<<uint32Shift|uint64(header.Flags)<<uint48Shift,
	)
	binary.LittleEndian.PutUint64(
		raw[headerTotalLengthOffset:],
		uint64(header.TotalByteLength)|
			uint64(header.SectionCount)<<uint32Shift|
			uint64(header.RootSectionID)<<uint48Shift,
	)
	binary.LittleEndian.PutUint64(raw[headerCompatibilityIDOffset:], header.SchemaCompatibilityID)
}

// writeSectionDescriptor writes a 16-byte section descriptor.
//
// Takes destination ([]byte) which receives the encoded bytes at the start of the slice.
// Takes descriptor (SectionDescriptor) which supplies the fields to write without
// validation.
//
// Returns error which is ErrTruncated when destination is shorter than
// SectionDescriptorSize.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-DIR
//rocq:ensures len(destination) < SectionDescriptorSize ==> result != nil claim=P-WIRE-DIR
//rocq:ensures len(destination) >= SectionDescriptorSize ==> result == nil claim=P-WIRE-DIR
func writeSectionDescriptor(destination []byte, descriptor SectionDescriptor) error {
	lengthOrStride := descriptor.ByteLength
	if descriptor.Kind == SectionKindRecordTable || descriptor.Kind == SectionKindFixedVector {
		lengthOrStride = descriptor.RecordStride
	}
	if encodeSectionDescriptorCore(
		destination,
		uint64(descriptor.Kind)|uint64(descriptor.Flags)<<bitsPerByte|uint64(descriptor.ID)<<uint16Shift|uint64(descriptor.ByteOffset)<<uint32Shift,
		uint64(descriptor.RecordCount)|uint64(lengthOrStride)<<uint32Shift,
	) {
		return nil
	}
	return ErrTruncated
}

// encodeSectionDescriptorCore writes two packed 64-bit section descriptor words into
// destination.
//
// Takes destination ([]byte) which receives the encoded descriptor at index zero.
// Takes word0 (uint64) which holds the first eight descriptor bytes.
// Takes word1 (uint64) which holds the second eight descriptor bytes.
//
// Returns bool which is true when destination has at least SectionDescriptorSize bytes.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-DIR
//rocq:ensures result == (len(destination) >= SectionDescriptorSize) claim=P-WIRE-DIR
//rocq:proof rocq/proofs/wire/encodeSectionDescriptorCore.v#encodeSectionDescriptorCore_contract
func encodeSectionDescriptorCore(destination []byte, word0, word1 uint64) bool {
	if len(destination) < SectionDescriptorSize {
		return false
	}
	binary.LittleEndian.PutUint64(destination, word0)
	binary.LittleEndian.PutUint64(destination[descriptorRecordCountOffset:], word1)
	return true
}

// saltedSHA256 hashes data followed by optional salt using SHA-256.
//
// Takes data ([]byte) which supplies the bytes to hash.
// Takes salt ([]byte) which supplies the optional hash suffix.
//
// Returns [sha256.Size]byte which holds the complete digest.
func saltedSHA256(data, salt []byte) [sha256.Size]byte {
	if len(salt) == 0 {
		return sha256.Sum256(data)
	}
	hasher := sha256.New()
	_, _ = hasher.Write(data)
	_, _ = hasher.Write(salt)
	var sum [sha256.Size]byte
	hasher.Sum(sum[:0])
	return sum
}

// checkChecksumFlagPolicy checks whether the checksum flag is permitted.
//
// Strict mode requires the flag to match requireChecksum exactly. Compatible mode allows
// either flag when the checksum is optional.
//
// Takes hasChecksum (bool) which reports whether the header sets FlagHasChecksum.
// Takes mode (VerifyMode) which selects compatible or strict canonical verification.
// Takes requireChecksum (bool) which requires a checksum when true.
//
// Returns error which is ErrNonCanonical when the flag violates the policy.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-CRC
//rocq:ensures mode == VerifyStrictCanonical ==> (result == nil) == (hasChecksum == requireChecksum) claim=P-WIRE-CRC
//rocq:ensures mode != VerifyStrictCanonical && requireChecksum && !hasChecksum ==> result != nil claim=P-WIRE-CRC
//rocq:ensures mode != VerifyStrictCanonical && !requireChecksum ==> result == nil claim=P-WIRE-CRC
//rocq:proof rocq/proofs/wire/checkChecksumFlagPolicy.v#checkChecksumFlagPolicy_contract
func checkChecksumFlagPolicy(hasChecksum bool, mode VerifyMode, requireChecksum bool) error {
	if mode == VerifyStrictCanonical {
		if hasChecksum != requireChecksum {
			return ErrNonCanonical
		}
		return nil
	}
	if requireChecksum && !hasChecksum {
		return ErrNonCanonical
	}
	return nil
}

// validateHeaderPhase0 checks header fields and directory bounds.
//
// Takes header (*Header) which supplies the parsed frame header.
// Takes totalLength (uint64) which gives the actual frame length.
// Takes limits (*VerifyLimits) which supplies the normalised verification settings.
//
// Returns error which reports an invalid header, exceeded limit or truncated directory.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-PHASE0
//rocq:requires header != nil && limits != nil claim=P-WIRE-PHASE0
func validateHeaderPhase0(
	header *Header,
	totalLength uint64,
	limits *VerifyLimits,
) error {
	if err := validateHeaderPhase0Identity(
		header.TotalByteLength,
		totalLength,
		header.SectionCount,
		limits.MaxSections,
		header.RootSectionID,
	); err != nil {
		return err
	}
	if err := validateHeaderStrictFlags(
		header.Flags,
		uint8(limits.Mode),
		limits.SkipUTF8Check,
		limits.StrictCompactRoot,
		limits.StrictShortHeader,
	); err != nil {
		return err
	}
	if err := validateHeaderChecksumPolicy(
		header.Flags,
		header.PayloadCRC32C,
		uint8(limits.Mode),
		limits.RequireFingerprint,
		limits.RequireChecksum,
	); err != nil {
		return err
	}
	return validateHeaderDirectoryBounds(
		header.Flags,
		header.SectionCount,
		totalLength,
	)
}

// validateHeaderPhase0Identity checks frame length, section limit and root section ID.
//
// Takes totalByteLength (uint32) which holds the byte length declared in the header.
// Takes totalLength (uint64) which gives the actual wire frame byte length.
// Takes sectionCount (uint16) which holds the declared directory entry count.
// Takes maxSections (uint16) which limits the directory entry count.
// Takes rootSectionID (uint16) which holds the declared root section identifier.
//
// Returns error which is nil on success or a sentinel error describing the violation.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-PHASE0
//rocq:nopanic claim=P-WIRE-PHASE0
//rocq:ensures result == nil ==> uint64(totalByteLength) == totalLength && sectionCount <= maxSections claim=P-WIRE-PHASE0
//rocq:ensures result == nil ==> rootSectionID >= SectionIDFirstSchema && rootSectionID != SectionIDReservedMax claim=P-WIRE-PHASE0
//rocq:ensures uint64(totalByteLength) != totalLength ==> result == ErrBoundsViolation claim=P-WIRE-PHASE0
//rocq:proof rocq/proofs/wire/Phase0Identity.v#validateHeaderPhase0Identity_contract
func validateHeaderPhase0Identity(
	totalByteLength uint32,
	totalLength uint64,
	sectionCount, maxSections, rootSectionID uint16,
) error {
	if uint64(totalByteLength) != totalLength {
		return ErrBoundsViolation
	}
	if sectionCount > maxSections {
		return ErrLimitExceeded
	}
	if rootSectionID < SectionIDFirstSchema || rootSectionID == SectionIDReservedMax {
		return ErrInvalidDirectory
	}
	return nil
}

// validateHeaderStrictFlags checks the verification mode and strict layout flags.
//
// Takes flags (uint16) which holds the parsed header feature bits.
// Takes mode (uint8) which selects compatible or strict canonical verification.
// Takes skipUTF8 (bool) which allows unchecked UTF-8 in compatible mode.
// Takes strictCompact (bool) which requires a compact root in strict mode.
// Takes strictShort (bool) which requires a short header in strict mode.
//
// Returns error which is nil on success or ErrInvalidValue / ErrNonCanonical on failure.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-PHASE0
//rocq:nopanic claim=P-WIRE-PHASE0
//rocq:ensures result == nil ==> mode <= uint8(VerifyStrictCanonical) claim=P-WIRE-PHASE0
//rocq:ensures result == nil && mode == uint8(VerifyStrictCanonical) ==> !skipUTF8 claim=P-WIRE-PHASE0
//rocq:ensures result == nil && mode == uint8(VerifyStrictCanonical) ==> ((flags & FlagCompactRoot) != 0) == strictCompact claim=P-WIRE-PHASE0
//rocq:ensures result == nil && mode == uint8(VerifyStrictCanonical) ==> ((flags & FlagShortHeader) != 0) == strictShort claim=P-WIRE-PHASE0
//rocq:proof rocq/proofs/wire/Phase0StrictFlags.v#validateHeaderStrictFlags_contract
func validateHeaderStrictFlags(
	flags uint16,
	mode uint8,
	skipUTF8, strictCompact, strictShort bool,
) error {
	if mode > uint8(VerifyStrictCanonical) {
		return ErrInvalidValue
	}
	if mode == uint8(VerifyStrictCanonical) {
		compact := flags&FlagCompactRoot != 0
		short := flags&FlagShortHeader != 0
		if skipUTF8 || compact != strictCompact || short != strictShort {
			return ErrNonCanonical
		}
	}
	return nil
}

// validateHeaderChecksumPolicy checks fingerprint and checksum policy rules.
//
// Takes flags (uint16) which holds the parsed header feature bits.
// Takes payloadCRC32C (uint32) which holds the header checksum field.
// Takes mode (uint8) which selects compatible or strict canonical verification.
// Takes requireFingerprint (bool) which rejects short headers without a fingerprint.
// Takes requireChecksum (bool) which requires a checksum and forbids one when false in
// strict mode.
//
// Returns error which is nil on success or ErrSchemaMismatch / ErrNonCanonical on
// failure.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-PHASE0
//rocq:nopanic claim=P-WIRE-PHASE0
//rocq:ensures result == nil ==> (flags & FlagShortHeader) == 0 || !requireFingerprint claim=P-WIRE-PHASE0
//rocq:ensures result == nil ==> (flags & FlagHasChecksum) != 0 || payloadCRC32C == 0 claim=P-WIRE-PHASE0
//rocq:ensures result == nil && requireChecksum ==> (flags & FlagHasChecksum) != 0 claim=P-WIRE-PHASE0
//rocq:ensures result == nil && mode == uint8(VerifyStrictCanonical) ==> ((flags & FlagHasChecksum) != 0) == requireChecksum claim=P-WIRE-PHASE0
//rocq:proof rocq/proofs/wire/Phase0.v#validateHeaderChecksumPolicy_contract
func validateHeaderChecksumPolicy(
	flags uint16,
	payloadCRC32C uint32,
	mode uint8,
	requireFingerprint, requireChecksum bool,
) error {
	if flags&FlagShortHeader != 0 && requireFingerprint {
		return ErrSchemaMismatch
	}
	hasChecksum := flags&FlagHasChecksum != 0
	if mode == uint8(VerifyStrictCanonical) && hasChecksum != requireChecksum {
		return ErrNonCanonical
	}
	if requireChecksum && !hasChecksum {
		return ErrNonCanonical
	}
	if !hasChecksum && payloadCRC32C != 0 {
		return ErrNonCanonical
	}
	return nil
}

// validateHeaderDirectoryBounds checks that the header and section directory fit within
// totalLength bytes.
//
// Takes flags (uint16) which selects the short or full header byte width.
// Takes sectionCount (uint16) which holds the declared directory entry count.
// Takes totalLength (uint64) which gives the actual wire frame byte length.
//
// Returns error which is nil when the directory fits or ErrTruncated.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-PHASE0
//rocq:nopanic claim=P-WIRE-PHASE0
//rocq:ensures result == nil || result == ErrTruncated claim=P-WIRE-PHASE0
//rocq:ensures result == nil && (flags & FlagShortHeader) != 0 ==> ShortHeaderSize + uint64(sectionCount)*SectionDescriptorSize <= totalLength claim=P-WIRE-PHASE0
//rocq:ensures result == nil && (flags & FlagShortHeader) == 0 ==> HeaderSize + uint64(sectionCount)*SectionDescriptorSize <= totalLength claim=P-WIRE-PHASE0
//rocq:proof rocq/proofs/wire/Phase0DirectoryBounds.v#validateHeaderDirectoryBounds_contract
func validateHeaderDirectoryBounds(flags, sectionCount uint16, totalLength uint64) error {
	headerSize := HeaderByteSize(flags)
	directoryEnd := headerSize + uint64(sectionCount)*uint64(SectionDescriptorSize)
	if directoryEnd > totalLength {
		return ErrTruncated
	}
	return nil
}

// validateSectionBoundsCore checks that a section follows the preceding bytes and fits in
// the frame.
//
// Takes cursor (uint64) which marks the end of the preceding bytes before alignment.
// Takes offset (uint64) which gives the declared section start.
// Takes byteLength (uint64) which counts the section bytes excluding padding.
// Takes totalLength (uint64) which gives the available frame length.
//
// Returns uint64 which gives the exclusive section end or zero on failure.
// Returns bool which reports whether alignment and bounds are valid.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:nopanic claim=P-WIRE-DIR
//rocq:ensures result.1 ==> (offset & alignMask) == 0 && offset >= cursor && offset < cursor + wordSize claim=P-WIRE-DIR
//rocq:ensures result.1 ==> offset <= totalLength && byteLength <= totalLength - offset claim=P-WIRE-DIR
//rocq:ensures result.1 ==> result.0 == offset + byteLength && result.0 <= totalLength claim=P-WIRE-DIR
//rocq:proof rocq/proofs/wire/validateSectionBoundsCore.v#validateSectionBoundsCore_contract
func validateSectionBoundsCore(cursor, offset, byteLength, totalLength uint64) (uint64, bool) {
	if cursor > MaxWireBytesV1 || totalLength > MaxWireBytesV1 {
		return 0, false
	}
	aligned := (cursor + alignMask) &^ alignMask
	if aligned > totalLength || offset != aligned {
		return 0, false
	}
	if byteLength > totalLength-offset {
		return 0, false
	}
	return offset + byteLength, true
}

// decodeSectionDescriptor reads a 16-byte descriptor without checking its flags byte.
//
// Table and vector lengths wrap at 32 bits. Directory verification checks the full 64-bit
// product of RecordCount and RecordStride.
//
// Takes raw (*[SectionDescriptorSize]byte) which holds the descriptor bytes.
//
// Returns SectionDescriptor which holds the decoded fields.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:requires raw != nil claim=P-WIRE-DIR
func decodeSectionDescriptor(raw *[SectionDescriptorSize]byte) (descriptor SectionDescriptor) {
	descriptor.Kind = raw[descriptorKindOffset]
	descriptor.Flags = raw[descriptorFlagsOffset]
	descriptor.ID = binary.LittleEndian.Uint16(raw[descriptorIDOffset:])
	descriptor.ByteOffset = binary.LittleEndian.Uint32(raw[descriptorByteOffsetOffset:])
	descriptor.RecordCount = binary.LittleEndian.Uint32(raw[descriptorRecordCountOffset:])
	descriptor.ByteLength = binary.LittleEndian.Uint32(raw[descriptorLengthOrStrideOffset:])
	if descriptor.Kind == SectionKindRecordTable || descriptor.Kind == SectionKindFixedVector {
		descriptor.RecordStride = descriptor.ByteLength
		descriptor.ByteLength = descriptor.RecordCount * descriptor.RecordStride
	}
	return descriptor
}
