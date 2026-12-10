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
)

// Directory provides access to the checked section directory of one frame.
//
// Keep the borrowed frame unchanged and, for memory-mapped frames, mapped while the
// directory or any borrowed section is in use. A Directory supports concurrent reads. The
// zero Directory holds no sections.
type Directory struct {
	// buffer borrows the whole checked frame.
	buffer []byte

	// header holds the checked frame header.
	header Header
}

// Header returns the checked frame header.
//
// Returns Header which is the zero Header for the zero Directory.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:requires self != nil claim=P-WIRE-DIR
func (d *Directory) Header() Header {
	return d.header
}

// Section finds a section by ID, using binary search for explicit descriptors.
//
// Takes sectionID (uint16) which identifies the requested section.
//
// Returns SectionSlice which borrows the requested bytes from the frame on success.
// Returns error which is ErrInvalidDirectory when the frame has no such section.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:nopanic claim=P-WIRE-DIR
//rocq:requires self != nil claim=P-WIRE-DIR
func (d *Directory) Section(sectionID uint16) (SectionSlice, error) {
	buffer := d.buffer
	headerSize := uint32(min(HeaderByteSize(d.header.Flags), HeaderSize))
	if d.header.SectionCount == 0 {
		if d.header.Flags&FlagCompactRoot != 0 {
			return compactRootSection(buffer, uint64(headerSize), d.header.RootSectionID, sectionID, d.header.TotalByteLength-headerSize)
		}
		return SectionSlice{}, ErrInvalidDirectory
	}
	index, ok := findSectionDescriptorIndex(buffer, headerSize, d.header.SectionCount, sectionID)
	if !ok {
		return SectionSlice{}, ErrInvalidDirectory
	}
	start := uint64(headerSize) + uint64(index)*SectionDescriptorSize
	if start > uint64(len(buffer)) {
		return SectionSlice{}, ErrInvalidDirectory
	}
	entry := buffer[start:]
	if len(entry) < SectionDescriptorSize {
		return SectionSlice{}, ErrInvalidDirectory
	}
	raw := (*[SectionDescriptorSize]byte)(entry)
	descriptor := decodeSectionDescriptor(raw)
	offset := uint(descriptor.ByteOffset)
	end := offset + uint(descriptor.ByteLength)
	if end > uint(len(buffer)) || offset > end {
		return SectionSlice{}, ErrInvalidDirectory
	}
	return SectionSlice{
		Data:       buffer[offset:end:end],
		Descriptor: descriptor,
	}, nil
}

// OpenDirectory checks the header, configured checksum and entire section directory.
//
// The directory must contain a root record table with at least one record. Use a
// generated opener to check section contents against a schema.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes limits (*VerifyLimits) which controls size limits and verification policy, or nil
// for defaults.
//
// Returns Directory which borrows the frame on success.
// Returns error which reports the first header, checksum or directory failure.
//
//rocq:allocates 0 except=indirect claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:borrows result.0 from=buffer claim=P-WIRE-DIR
func OpenDirectory(buffer []byte, limits *VerifyLimits) (Directory, error) {
	var fallback VerifyLimits
	active := ResolveVerifyLimits(limits, &fallback)
	var header Header
	if err := openHeaderNormalised(buffer, active, &header); err != nil {
		return Directory{}, err
	}
	if header.Flags&FlagHasChecksum != 0 && active.VerifyChecksum {
		if err := verifyBufferCRC32C(buffer, header.PayloadCRC32C); err != nil {
			return Directory{}, err
		}
	}
	if _, err := scanDirectoryForSection(buffer, &header, header.RootSectionID, active); err != nil {
		return Directory{}, err
	}
	return Directory{buffer: buffer, header: header}, nil
}

// findSectionDescriptorIndex locates the explicit descriptor matching sectionID by binary
// search over ascending section identifiers.
//
// Takes buffer ([]byte) which holds the checked wire frame.
// Takes headerSize (uint32) which gives the byte length of the frame header.
// Takes sectionCount (uint16) which counts the explicit directory descriptors.
// Takes sectionID (uint16) which identifies the requested section.
//
// Returns uint32 which gives the matched zero-based descriptor index or zero when absent.
// Returns bool which reports whether a matching descriptor was found.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:borrows buffer claim=P-WIRE-DIR
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:nopanic claim=P-WIRE-DIR
//rocq:terminates claim=P-WIRE-DIR
//rocq:ensures !result.1 ==> result.0 == 0 claim=P-WIRE-DIR
//rocq:ensures result.1 ==> result.0 < uint32(sectionCount) claim=P-WIRE-DIR
//rocq:ensures result.1 ==> uint64(headerSize) + uint64(result.0)*SectionDescriptorSize + SectionDescriptorSize <= uint64(len(buffer)) claim=P-WIRE-DIR
//rocq:ensures result.1 ==> uint16(old(buffer)[uint64(headerSize)+uint64(result.0)*SectionDescriptorSize+descriptorIDOffset]) == (sectionID & 0xFF) claim=P-WIRE-DIR
//rocq:ensures result.1 ==> uint16(old(buffer)[uint64(headerSize)+uint64(result.0)*SectionDescriptorSize+descriptorIDOffset+1]) == (sectionID >> 8) claim=P-WIRE-DIR
//rocq:proof rocq/proofs/wire/DirectorySearch.v#findSectionDescriptorIndex_contract
func findSectionDescriptorIndex(buffer []byte, headerSize uint32, sectionCount uint16, sectionID uint16) (uint32, bool) {
	var low uint32
	high := uint32(sectionCount)
	//rocq:decreases high - low
	for low < high {
		middle := (low + high) >> 1
		entry := buffer[min(uint64(headerSize)+uint64(middle)*SectionDescriptorSize, uint64(len(buffer))):]
		if len(entry) < SectionDescriptorSize {
			break
		}
		identifier := binary.LittleEndian.Uint16(entry[descriptorIDOffset:])
		if identifier < sectionID {
			low = middle + 1
		} else if identifier > sectionID {
			high = middle
		} else {
			return middle, true
		}
	}
	return 0, false
}
