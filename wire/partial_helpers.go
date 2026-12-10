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
	"math"
)

// PartialOpenConfig holds schema identity and root metadata for partial directory and
// section openers.
type PartialOpenConfig struct {
	// Specs describes the schema's sections in ascending ID order.
	Specs []SectionSpec

	// UnreachableSlots lists slots forbidden in strict mode for the selected root.
	UnreachableSlots []uint16

	// CompatibilityID is the expected schema compatibility ID.
	CompatibilityID uint64

	// Fingerprint is the expected schema fingerprint for full headers.
	Fingerprint [fingerprintSize]byte

	// RootSectionID is the expected root section ID.
	RootSectionID uint16

	// RootSlot is the slot index of the root section in Specs.
	RootSlot uint16

	// StringSlot is the slot index of the string slab, or negative when unused.
	StringSlot int16

	// BlobSlot is the slot index of the blob slab, or negative when unused.
	BlobSlot int16

	// RequireSingleRoot rejects root record counts other than one when true.
	RequireSingleRoot bool
}

// PartialSectionCore holds the frame slices, descriptor and slab slices shared by
// generated section views without storing the schema-sized sections array.
//
// Embedding PartialSectionCore in a generated section view promotes the standard
// metadata, record-byte and slab-lookup methods without exporting internal fields.
type PartialSectionCore struct {
	// buffer borrows the complete verified wire frame.
	buffer []byte

	// data borrows the opened section bytes without spare capacity.
	data []byte

	// stringSection borrows the string slab bytes when present.
	stringSection []byte

	// blobSection borrows the blob slab bytes when present.
	blobSection []byte

	// descriptor describes the opened section.
	descriptor SectionDescriptor

	// stringCount counts entries in the string slab.
	stringCount uint32

	// blobCount counts entries in the blob slab.
	blobCount uint32

	// stringFlags carries validated string slab descriptor flags.
	stringFlags uint8

	// blobFlags carries validated blob slab descriptor flags.
	blobFlags uint8
}

// SectionID returns the wire section ID of the opened section.
//
// Returns uint16 which identifies the section in the frame directory.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:requires self != nil claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result == self.descriptor.ID claim=P-CODEGEN-VIEWSHARE
func (s *PartialSectionCore) SectionID() uint16 {
	return s.descriptor.ID
}

// Kind returns the wire section kind of the opened section.
//
// Returns uint8 which identifies the section layout kind.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:requires self != nil claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result == self.descriptor.Kind claim=P-CODEGEN-VIEWSHARE
func (s *PartialSectionCore) Kind() uint8 {
	return s.descriptor.Kind
}

// Count returns the record, element or slab entry count of the opened section.
//
// Returns uint32 which counts the entries in the section.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:requires self != nil claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result == self.descriptor.RecordCount claim=P-CODEGEN-VIEWSHARE
func (s *PartialSectionCore) Count() uint32 {
	return s.descriptor.RecordCount
}

// Stride returns the fixed entry stride in bytes, or zero for a slab section.
//
// Returns uint32 which gives the byte width per entry.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:requires self != nil claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result == self.descriptor.RecordStride claim=P-CODEGEN-VIEWSHARE
func (s *PartialSectionCore) Stride() uint32 {
	return s.descriptor.RecordStride
}

// Bytes returns the borrowed section bytes without spare capacity.
//
// Returns []byte which aliases the opened section within the frame.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:borrows result from=self claim=P-CODEGEN-VIEWSHARE
//rocq:requires self != nil claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
func (s *PartialSectionCore) Bytes() []byte {
	return s.data
}

// RecordBytesAt returns the borrowed bytes of one record or fixed vector element.
//
// Takes index (uint32) which selects the zero-based entry.
//
// Returns []byte which aliases the entry without spare capacity when valid.
// Returns bool which reports whether index is within the section bounds.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:borrows result.0 from=self claim=P-CODEGEN-VIEWSHARE
//rocq:requires self != nil claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures cap(result.0) == len(result.0) claim=P-CODEGEN-VIEWSHARE
//rocq:ensures !result.1 ==> len(result.0) == 0 claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result.1 ==> uint64(len(result.0)) == uint64(self.descriptor.RecordStride) claim=P-CODEGEN-VIEWSHARE
func (s *PartialSectionCore) RecordBytesAt(index uint32) ([]byte, bool) {
	if index >= s.descriptor.RecordCount || s.descriptor.RecordStride == 0 {
		return nil, false
	}
	offset := uint64(index) * uint64(s.descriptor.RecordStride)
	end := offset + uint64(s.descriptor.RecordStride)
	if end > uint64(len(s.data)) {
		return nil, false
	}
	return s.data[offset:end:end], true
}

// StringBytesAt borrows one string slab entry by its one-based reference.
//
// Takes reference (uint32) which identifies a one-based string entry or zero.
//
// Returns []byte which aliases the string bytes or is nil for zero or an invalid ref.
// Returns bool which reports whether reference is zero or in bounds.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-LOOKUP
//rocq:borrows result.0 from=self claim=P-SLAB-LOOKUP
//rocq:requires self != nil claim=P-SLAB-LOOKUP
//rocq:nopanic claim=P-SLAB-LOOKUP
//rocq:ensures cap(result.0) == len(result.0) claim=P-SLAB-LOOKUP
//rocq:ensures reference == 0 ==> len(result.0) == 0 && result.1 claim=P-SLAB-LOOKUP
func (s *PartialSectionCore) StringBytesAt(reference uint32) ([]byte, bool) {
	return StringBytesAtFlags(s.stringSection, s.stringCount, reference, s.stringFlags)
}

// BlobBytesAt borrows one blob slab entry by its one-based reference.
//
// Takes reference (uint32) which identifies a one-based blob entry or zero.
//
// Returns []byte which aliases the blob bytes or is nil for zero or an invalid ref.
// Returns bool which reports whether reference is zero or in bounds.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-LOOKUP
//rocq:borrows result.0 from=self claim=P-SLAB-LOOKUP
//rocq:requires self != nil claim=P-SLAB-LOOKUP
//rocq:nopanic claim=P-SLAB-LOOKUP
//rocq:ensures cap(result.0) == len(result.0) claim=P-SLAB-LOOKUP
//rocq:ensures reference == 0 ==> len(result.0) == 0 && result.1 claim=P-SLAB-LOOKUP
func (s *PartialSectionCore) BlobBytesAt(reference uint32) ([]byte, bool) {
	return BlobBytesAtFlags(s.blobSection, s.blobCount, reference, s.blobFlags)
}

// OpenDirectoryBase verifies the header, checksum, schema identity and section directory
// into sections without escaping sections to the heap.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes limits (*VerifyLimits) which supplies verification settings, or nil for defaults.
// Takes config (*PartialOpenConfig) which supplies expected schema and root metadata.
// Takes sections ([]SectionMeta) which receives verified section metadata by slot.
//
// Returns error which reports the first header, checksum, identity or directory failure.
//
//rocq:allocates 0 except=indirect claim=P-PERF-ZEROALLOC
//rocq:borrows buffer claim=P-CODEGEN-VIEWSHARE
//rocq:ensures config == nil ==> result != nil claim=P-CODEGEN-VIEWSHARE
func OpenDirectoryBase(
	buffer []byte,
	limits *VerifyLimits,
	config *PartialOpenConfig,
	sections []SectionMeta,
) error {
	if config == nil {
		return ErrInvalidValue
	}
	var fallback VerifyLimits
	active := ResolveVerifyLimits(limits, &fallback)
	var header Header
	if err := OpenHeaderNormalisedAndVerifyChecksumInto(buffer, active, &header); err != nil {
		return err
	}
	if header.RootSectionID != config.RootSectionID {
		return ErrInvalidDirectory
	}
	exact := active.Mode == VerifyStrictCanonical || active.RequireFingerprint
	fullHeader := header.Flags&FlagShortHeader == 0
	if header.SchemaCompatibilityID != config.CompatibilityID || (exact && fullHeader && header.SchemaFingerprint != config.Fingerprint) {
		return ErrSchemaMismatch
	}
	if err := VerifyDirectory(buffer, header.SectionCount, active, config.Specs, sections, nil); err != nil {
		return err
	}
	return checkPartialRootSections(config, active.Mode == VerifyStrictCanonical, sections)
}

// OpenSectionBase verifies the frame directory and opens one section into out.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes sectionID (uint16) which identifies the section to open.
// Takes limits (*VerifyLimits) which supplies verification settings, or nil for defaults.
// Takes config (*PartialOpenConfig) which supplies expected schema and root metadata.
// Takes sections ([]SectionMeta) which receives verified section metadata by slot.
// Takes out (*PartialSectionCore) which receives the opened section view state.
//
// Returns error which reports header, checksum, identity, directory or missing-section
// failures.
//
//rocq:allocates 0 except=indirect claim=P-PERF-ZEROALLOC
//rocq:ensures config == nil || out == nil ==> result != nil claim=P-CODEGEN-VIEWSHARE
func OpenSectionBase(
	buffer []byte,
	sectionID uint16,
	limits *VerifyLimits,
	config *PartialOpenConfig,
	sections []SectionMeta,
	out *PartialSectionCore,
) error {
	if err := OpenDirectoryBase(buffer, limits, config, sections); err != nil {
		return err
	}
	return InitPartialSection(buffer, sectionID, config, sections, out)
}

// InitPartialSection populates out from an already-verified sections directory slice.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes sectionID (uint16) which identifies the section to open.
// Takes config (*PartialOpenConfig) which supplies section specs and slab slot indices.
// Takes sections ([]SectionMeta) which holds verified directory metadata by slot.
// Takes out (*PartialSectionCore) which receives the opened section state.
//
// Returns error which is ErrInvalidDirectory when sectionID is unknown or absent.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures config == nil || out == nil ==> result != nil claim=P-CODEGEN-VIEWSHARE
func InitPartialSection(
	buffer []byte,
	sectionID uint16,
	config *PartialOpenConfig,
	sections []SectionMeta,
	out *PartialSectionCore,
) error {
	if config == nil || out == nil {
		return ErrInvalidValue
	}
	slot, ok := findSpecSlot(config.Specs, sectionID)
	if !ok || slot >= len(sections) || !sections[slot].Present {
		return ErrInvalidDirectory
	}
	meta := sections[slot]
	offset := uint64(meta.Offset)
	end := offset + uint64(meta.ByteLength)
	if end > uint64(len(buffer)) {
		return ErrInvalidDirectory
	}
	*out = PartialSectionCore{
		buffer:        buffer,
		data:          buffer[offset:end:end],
		stringSection: nil,
		blobSection:   nil,
		descriptor: SectionDescriptor{
			ByteOffset:   meta.Offset,
			ByteLength:   meta.ByteLength,
			RecordCount:  meta.Count,
			RecordStride: meta.Stride,
			ID:           sectionID,
			Kind:         config.Specs[slot].Kind,
			Flags:        meta.Flags,
		},
		stringCount: 0,
		blobCount:   0,
		stringFlags: 0,
		blobFlags:   0,
	}
	attachPartialSlabs(buffer, config, sections, out)
	return nil
}

// PartialRecordRawAt validates and borrows the epoch-0 bytes of record index from an
// opened section view.
//
// Takes section (*PartialSectionCore) which supplies the opened section and frame buffer.
// Takes expectedSectionID (uint16) which identifies the expected record table section ID.
// Takes index (uint32) which selects the zero-based record index.
// Takes minStride (uint32) which gives the record's epoch-0 byte width.
//
// Returns raw ([]byte) which borrows minStride bytes starting at offset.
// Returns offset (uint32) which locates the record from the start of the frame.
// Returns stride (uint32) which gives the record's actual wire stride.
// Returns ok (bool) which reports whether the record exists and fits in buffer.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:borrows result.0 from=section claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures section == nil ==> !result.3 claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result.3 ==> uint64(len(result.0)) == uint64(minStride) claim=P-CODEGEN-VIEWSHARE
func PartialRecordRawAt(
	section *PartialSectionCore,
	expectedSectionID uint16,
	index, minStride uint32,
) (raw []byte, offset, stride uint32, ok bool) {
	if section == nil || section.descriptor.ID != expectedSectionID ||
		index >= section.descriptor.RecordCount || section.descriptor.RecordStride < minStride {
		return nil, 0, 0, false
	}
	start := uint64(section.descriptor.ByteOffset) + uint64(index)*uint64(section.descriptor.RecordStride)
	end := start + uint64(minStride)
	if end > uint64(len(section.buffer)) || start > math.MaxUint32 {
		return nil, 0, 0, false
	}
	return section.buffer[start:end], uint32(min(start, math.MaxUint32)), section.descriptor.RecordStride, true
}

// PartialRefRawAt validates and borrows the epoch-0 bytes of a referenced record.
//
// Takes section (*PartialSectionCore) which supplies the frame buffer.
// Takes targetMeta (SectionMeta) which locates the target record table.
// Takes reference (uint32) which holds the one-based target record reference.
// Takes minStride (uint32) which gives the target record's epoch-0 byte width.
//
// Returns raw ([]byte) which borrows minStride bytes starting at offset.
// Returns offset (uint32) which locates the record from the start of the frame.
// Returns stride (uint32) which gives the target record's actual wire stride.
// Returns ok (bool) which reports whether reference is non-zero and in bounds.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:borrows result.0 from=section claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures section == nil || reference == 0 || !targetMeta.Present ==> !result.3 claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result.3 ==> uint64(len(result.0)) == uint64(minStride) claim=P-CODEGEN-VIEWSHARE
func PartialRefRawAt(
	section *PartialSectionCore,
	targetMeta SectionMeta,
	reference, minStride uint32,
) (raw []byte, offset, stride uint32, ok bool) {
	if section == nil || reference == 0 || !targetMeta.Present ||
		reference > targetMeta.Count || targetMeta.Stride < minStride {
		return nil, 0, 0, false
	}
	start := uint64(targetMeta.Offset) + uint64(reference-1)*uint64(targetMeta.Stride)
	end := start + uint64(minStride)
	if end > uint64(len(section.buffer)) || start > math.MaxUint32 {
		return nil, 0, 0, false
	}
	return section.buffer[start:end], uint32(min(start, math.MaxUint32)), targetMeta.Stride, true
}

// PartialEpochBytes borrows the extension bytes for an append-only epoch when present.
//
// Takes section (*PartialSectionCore) which supplies the frame buffer.
// Takes recordOffset (uint32) which locates the start of the record in the frame.
// Takes recordStride (uint32) which gives the record's actual wire stride.
// Takes epochStart (uint32) which gives the start offset of the epoch within the record.
// Takes epochEnd (uint32) which gives the exclusive end offset of the epoch.
//
// Returns []byte which borrows the epoch bytes when present and in bounds.
// Returns bool which is false when the record predates the epoch or exceeds the frame.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:borrows result.0 from=section claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures section == nil || recordStride < epochEnd || epochStart > epochEnd ==> !result.1 claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result.1 ==> uint64(len(result.0)) == uint64(epochEnd) - uint64(epochStart) claim=P-CODEGEN-VIEWSHARE
func PartialEpochBytes(
	section *PartialSectionCore,
	recordOffset, recordStride, epochStart, epochEnd uint32,
) ([]byte, bool) {
	if section == nil || recordStride < epochEnd || epochStart > epochEnd {
		return nil, false
	}
	start := uint64(recordOffset) + uint64(epochStart)
	end := uint64(recordOffset) + uint64(epochEnd)
	if end > uint64(len(section.buffer)) {
		return nil, false
	}
	return section.buffer[start:end], true
}

// PartialSliceRange decodes and validates an 8-byte (start, count) slice field against
// targetMeta.
//
// Takes raw8 ([]byte) which supplies the eight little-endian bytes of the slice field.
// Takes targetMeta (SectionMeta) which locates the target section.
//
// Returns start (uint32) which gives the first element index, or zero on failure.
// Returns count (uint32) which gives the element count, or zero on failure.
// Returns ok (bool) which reports whether the slice range is valid.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:borrows raw8 claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures len(raw8) < verifySliceFieldWidth ==> !result.2 claim=P-CODEGEN-VIEWSHARE
//rocq:ensures !result.2 ==> result.0 == 0 && result.1 == 0 claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result.2 && result.1 == 0 ==> result.0 == 0 claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result.2 && result.1 > 0 ==> targetMeta.Present && uint64(result.0) + uint64(result.1) <= uint64(targetMeta.Count) claim=P-CODEGEN-VIEWSHARE
//rocq:proof rocq/proofs/wire/PartialSliceRange.v#PartialSliceRange_contract
func PartialSliceRange(raw8 []byte, targetMeta SectionMeta) (start, count uint32, ok bool) {
	if len(raw8) < verifySliceFieldWidth {
		return 0, 0, false
	}
	start = binary.LittleEndian.Uint32(raw8[:verifyRefWidth])
	count = binary.LittleEndian.Uint32(raw8[verifyRefWidth:verifySliceFieldWidth])
	if count == 0 {
		if start != 0 {
			return 0, 0, false
		}
		return 0, 0, true
	}
	if !targetMeta.Present || uint64(start)+uint64(count) > uint64(targetMeta.Count) {
		return 0, 0, false
	}
	return start, count, true
}

// PartialStringBytesAt borrows a string slab entry from section without copying.
//
// Partial opening checks the slab's placement but not its entries, so the bytes are
// bounds-checked but may hold invalid UTF-8. Use full verification when the text must be
// valid.
//
// Takes section (*PartialSectionCore) which holds the opened string slab.
// Takes reference (uint32) which selects a one-based string entry or zero.
//
// Returns []byte which aliases the string bytes or is nil for zero or an invalid ref.
// Returns bool which reports whether reference is zero or in bounds.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-LOOKUP
//rocq:borrows result.0 from=section claim=P-SLAB-LOOKUP
//rocq:nopanic claim=P-SLAB-LOOKUP
//rocq:ensures section == nil ==> len(result.0) == 0 && !result.1 claim=P-SLAB-LOOKUP
//rocq:ensures cap(result.0) == len(result.0) claim=P-SLAB-LOOKUP
func PartialStringBytesAt(section *PartialSectionCore, reference uint32) ([]byte, bool) {
	if section == nil {
		return nil, false
	}
	return StringBytesAtFlags(section.stringSection, section.stringCount, reference, section.stringFlags)
}

// PartialStringAt copies a string slab entry from section into a Go string.
//
// Partial opening checks the slab's placement but not its entries, so the string is
// bounds-checked but may hold invalid UTF-8. Use full verification when the text must be
// valid.
//
// Takes section (*PartialSectionCore) which holds the opened string slab.
// Takes reference (uint32) which selects a one-based string entry or zero.
//
// Returns string which contains the decoded entry or is empty for zero or an error.
// Returns bool which reports whether reference is zero or in bounds.
//
//rocq:no-narrowing claim=P-SLAB-LOOKUP
//rocq:borrows section claim=P-SLAB-LOOKUP
//rocq:nopanic claim=P-SLAB-LOOKUP
//rocq:ensures section == nil ==> result.0 == "" && !result.1 claim=P-SLAB-LOOKUP
func PartialStringAt(section *PartialSectionCore, reference uint32) (string, bool) {
	raw, ok := PartialStringBytesAt(section, reference)
	if !ok {
		return "", false
	}
	return string(raw), true
}

// PartialBlobBytesAt borrows a blob slab entry from section without copying.
//
// Takes section (*PartialSectionCore) which holds the opened blob slab.
// Takes reference (uint32) which selects a one-based blob entry or zero.
//
// Returns []byte which aliases the blob bytes or is nil for zero or an invalid ref.
// Returns bool which reports whether reference is zero or in bounds.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-LOOKUP
//rocq:borrows result.0 from=section claim=P-SLAB-LOOKUP
//rocq:nopanic claim=P-SLAB-LOOKUP
//rocq:ensures section == nil ==> len(result.0) == 0 && !result.1 claim=P-SLAB-LOOKUP
//rocq:ensures cap(result.0) == len(result.0) claim=P-SLAB-LOOKUP
func PartialBlobBytesAt(section *PartialSectionCore, reference uint32) ([]byte, bool) {
	if section == nil {
		return nil, false
	}
	return BlobBytesAtFlags(section.blobSection, section.blobCount, reference, section.blobFlags)
}

// PartialReferenceValid reports whether reference names a valid one-based record in slot.
//
// Takes sections ([]SectionMeta) which holds verified directory metadata by slot.
// Takes slot (uint16) which selects the target section slot.
// Takes slotOK (bool) which reports whether the target section ID mapped to a valid slot.
// Takes reference (uint32) which holds the one-based record reference.
//
// Returns bool which is true when slot is present and 1 <= reference <= count.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:borrows sections claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures !slotOK || reference == 0 ==> !result claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result ==> slotOK && int(slot) < len(sections) && old(sections[slot].Present) && reference > 0 && reference <= old(sections[slot].Count) claim=P-CODEGEN-VIEWSHARE
//rocq:proof rocq/proofs/wire/PartialReferenceValid.v#PartialReferenceValid_contract
func PartialReferenceValid(sections []SectionMeta, slot uint16, slotOK bool, reference uint32) bool {
	if !slotOK || int(slot) >= len(sections) || !sections[slot].Present {
		return false
	}
	return reference > 0 && reference <= sections[slot].Count
}

// PartialSliceValid reports whether [start, start+count) is a valid slice range in slot.
//
// Takes sections ([]SectionMeta) which holds verified directory metadata by slot.
// Takes slot (uint16) which selects the target section slot.
// Takes slotOK (bool) which reports whether the target section ID mapped to a valid slot.
// Takes start (uint32) which gives the first element index.
// Takes count (uint32) which gives the element count.
//
// Returns bool which is true for canonical empty slices or in-bounds present slices.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:borrows sections claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:ensures count == 0 ==> result == (start == 0) claim=P-CODEGEN-VIEWSHARE
//rocq:ensures count > 0 && !slotOK ==> !result claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result && count > 0 ==> slotOK && int(slot) < len(sections) && old(sections[slot].Present) && uint64(start)+uint64(count) <= uint64(old(sections[slot].Count)) claim=P-CODEGEN-VIEWSHARE
//rocq:proof rocq/proofs/wire/PartialSliceValid.v#PartialSliceValid_contract
func PartialSliceValid(sections []SectionMeta, slot uint16, slotOK bool, start, count uint32) bool {
	if count == 0 {
		return start == 0
	}
	if !slotOK || int(slot) >= len(sections) || !sections[slot].Present {
		return false
	}
	return uint64(start)+uint64(count) <= uint64(sections[slot].Count)
}

// checkPartialRootSections verifies root presence, root count and unreachable sections.
//
// Takes config (*PartialOpenConfig) which specifies the root slot and forbidden slots.
// Takes strict (bool) which rejects unreachable sections when true.
// Takes sections ([]SectionMeta) which holds verified directory metadata by slot.
//
// Returns error which is ErrInvalidDirectory for a missing root or ErrNonCanonical for an
// invalid root count or unreachable section.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:borrows config claim=P-CODEGEN-VIEWSHARE
//rocq:borrows sections claim=P-CODEGEN-VIEWSHARE
//rocq:requires config != nil claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:terminates claim=P-CODEGEN-VIEWSHARE
func checkPartialRootSections(config *PartialOpenConfig, strict bool, sections []SectionMeta) error {
	if int(config.RootSlot) >= len(sections) || !sections[config.RootSlot].Present || sections[config.RootSlot].Count == 0 {
		return ErrInvalidDirectory
	}
	if config.RequireSingleRoot && sections[config.RootSlot].Count != 1 {
		return ErrNonCanonical
	}
	if !strict {
		return nil
	}
	for _, slot := range config.UnreachableSlots {
		if int(slot) < len(sections) && sections[slot].Present {
			return ErrNonCanonical
		}
	}
	return nil
}

// findSpecSlot performs binary search for sectionID in ascending specs.
//
// Takes specs ([]SectionSpec) which lists schema slots in strictly ascending ID order.
// Takes sectionID (uint16) which identifies the target section.
//
// Returns int which is the matching slot index or zero when absent.
// Returns bool which reports whether sectionID exists in specs.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-VIEWSHARE
//rocq:borrows specs claim=P-CODEGEN-VIEWSHARE
//rocq:nopanic claim=P-CODEGEN-VIEWSHARE
//rocq:terminates claim=P-CODEGEN-VIEWSHARE
//rocq:ensures !result.1 ==> result.0 == 0 claim=P-CODEGEN-VIEWSHARE
//rocq:ensures result.1 ==> result.0 >= 0 && result.0 < len(specs) && specs[result.0].ID == sectionID claim=P-CODEGEN-VIEWSHARE
func findSpecSlot(specs []SectionSpec, sectionID uint16) (int, bool) {
	low, high := 0, len(specs)
	//rocq:decreases high - low
	for low < high {
		middle := low + (high-low)/2
		if specs[middle].ID == sectionID {
			return middle, true
		}
		if specs[middle].ID < sectionID {
			low = middle + 1
		} else {
			high = middle
		}
	}
	return 0, false
}

// attachPartialSlabs binds present string and blob slab slices onto out.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes config (*PartialOpenConfig) which supplies the slab slot indices.
// Takes sections ([]SectionMeta) which holds verified directory metadata by slot.
// Takes out (*PartialSectionCore) which receives the slab slices and metadata.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-SLAB-LOOKUP
//rocq:borrows config claim=P-SLAB-LOOKUP
//rocq:borrows sections claim=P-SLAB-LOOKUP
//rocq:requires config != nil && out != nil claim=P-SLAB-LOOKUP
//rocq:nopanic claim=P-SLAB-LOOKUP
func attachPartialSlabs(buffer []byte, config *PartialOpenConfig, sections []SectionMeta, out *PartialSectionCore) {
	if config.StringSlot >= 0 && int(config.StringSlot) < len(sections) {
		meta := sections[config.StringSlot]
		if meta.Present {
			start := uint64(meta.Offset)
			end := start + uint64(meta.ByteLength)
			if end <= uint64(len(buffer)) {
				out.stringSection = buffer[start:end]
				out.stringCount = meta.Count
				out.stringFlags = meta.Flags
			}
		}
	}
	if config.BlobSlot >= 0 && int(config.BlobSlot) < len(sections) {
		meta := sections[config.BlobSlot]
		if meta.Present {
			start := uint64(meta.Offset)
			end := start + uint64(meta.ByteLength)
			if end <= uint64(len(buffer)) {
				out.blobSection = buffer[start:end]
				out.blobCount = meta.Count
				out.blobFlags = meta.Flags
			}
		}
	}
}
