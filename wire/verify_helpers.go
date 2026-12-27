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
	"errors"
	"math"
)

const (
	// verifyBitsetShift divides a bit index by 64 to locate its bitset word.
	verifyBitsetShift = 6

	// verifyBitsetMask selects the bit position within a 64-bit bitset word.
	verifyBitsetMask uint32 = 63

	// verifySmallStringMax limits the 16-word stack bitset fast path.
	verifySmallStringMax uint32 = 1024

	// verifySmallBitsetWords counts the words in the small stack bitset.
	verifySmallBitsetWords = 16

	// verifySmallBitsetMask wraps word indices within the 16-word bitset.
	verifySmallBitsetMask = verifySmallBitsetWords - 1

	// verifyThirdItem indexes the fourth element or third field in unrolled loops.
	verifyThirdItem = 3

	// verifyGroupRecords counts the records checked per unrolled loop step.
	verifyGroupRecords = 4

	// verifyMaxStringGroupFields caps the string fields in a grouped record.
	verifyMaxStringGroupFields = 4

	// verifyRefWidth gives the wire byte width of a 32-bit reference.
	verifyRefWidth = 4

	// verifySliceFieldWidth gives the wire byte width of a (start, count) pair.
	verifySliceFieldWidth = 8

	// verifyBoolGroupBytes gives the byte width of four packed uint64 words.
	verifyBoolGroupBytes = 32

	// verifyNonBoolBits marks any bit above bit 0 in each byte of a uint64 word.
	verifyNonBoolBits uint64 = 0xfefefefefefefefe

	// verifyWideStringBlockMask selects all 24 uint32 words in a 96-byte SIMD block.
	verifyWideStringBlockMask uint32 = 1<<(RecordBlockSize/verifyRefWidth) - 1

	// verifyEnumWidth1 gives the byte width of an 8-bit enum value.
	verifyEnumWidth1 = 1

	// verifyEnumWidth2 gives the byte width of a 16-bit enum value.
	verifyEnumWidth2 = 2

	// verifyEnumWidth4 gives the byte width of a 32-bit enum value.
	verifyEnumWidth4 = 4

	// verifyEnumWidth8 gives the byte width of a 64-bit enum value.
	verifyEnumWidth8 = 8

	// verifyStringRefOOBMessage reports an out-of-bounds string reference.
	verifyStringRefOOBMessage = "string reference out of bounds"

	// verifyOrphanStringMessage reports an unreferenced string slab entry.
	verifyOrphanStringMessage = "orphan string in StringSlab"

	// verifyRecordPadMessage reports non-zero padding inside a record.
	verifyRecordPadMessage = "non-zero record padding"

	// verifySliceOOBMessage reports a slice reference outside its target section.
	verifySliceOOBMessage = "slice reference out of bounds"

	// verifyRequiredRefZeroMessage reports a zero reference in a required field.
	verifyRequiredRefZeroMessage = "required record reference is zero"

	// verifyRecordRefOOBMessage reports a record reference past the section count.
	verifyRecordRefOOBMessage = "record reference out of bounds"
)

// VerifySite locates a field or element check for verification diagnostics.
type VerifySite struct {
	// Diagnostic receives failure details when non-nil.
	Diagnostic *VerifyDiagnostic

	// ByteOffset locates the checked field or element in the frame.
	ByteOffset uint64

	// RecordIndex identifies the checked record or vector element.
	RecordIndex uint32

	// SectionID identifies the section containing the checked entry.
	SectionID uint16
}

// StringRecordSpec describes a single-epoch record whose verification checks cover only
// string references and zero padding.
type StringRecordSpec struct {
	// PadOffsets lists the byte offsets of up to four padding ranges.
	PadOffsets [verifyMaxStringGroupFields]uint32

	// PadLengths lists the byte lengths matching PadOffsets.
	PadLengths [verifyMaxStringGroupFields]uint32

	// StrOffsets lists the byte offsets of string reference fields in declaration order.
	StrOffsets [verifyMaxStringGroupFields]uint32

	// Stride gives the record's epoch-0 byte width.
	Stride uint32

	// BoundedMask selects string reference words in a 96-byte SIMD block.
	BoundedMask uint32

	// PaddingMask selects padding words in a 96-byte SIMD block.
	PaddingMask uint32

	// SectionID identifies the record section in verification diagnostics.
	SectionID uint16

	// PadCount counts active entries in PadOffsets and PadLengths.
	PadCount uint8
}

// FailVerify records verification details when diagnostic is non-nil and returns err.
//
// Takes diagnostic (*VerifyDiagnostic) which receives the failure details, or is nil.
// Takes phase (VerifyPhase) which identifies the verification stage.
// Takes sectionID (uint16) which identifies the affected section.
// Takes byteOffset (uint64) which locates the violation in the frame.
// Takes recordIndex (uint32) which identifies the zero-based record or element index.
// Takes message (string) which describes the failed check.
// Takes err (error) which is the sentinel error to return.
//
// Returns error which is err.
//
//go:noinline
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures result == err claim=P-CODEGEN-DET
func FailVerify(
	diagnostic *VerifyDiagnostic,
	phase VerifyPhase,
	sectionID uint16,
	byteOffset uint64,
	recordIndex uint32,
	message string,
	err error,
) error {
	if diagnostic != nil {
		*diagnostic = VerifyDiagnostic{
			Message:     message,
			ByteOffset:  byteOffset,
			RecordIndex: recordIndex,
			SectionID:   sectionID,
			Phase:       phase,
		}
	}
	return err
}

// CheckOrphanStrings verifies that every non-empty string slab entry was marked in seen.
//
// Bit zero represents the empty string and always counts as used.
//
// Takes seen ([]uint64) which holds one reference bit per string index.
// Takes stringMeta (SectionMeta) which describes the string slab section.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which is ErrNonCanonical when any string slab entry is unreferenced.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
//rocq:ensures stringMeta.Count == 0 ==> result == nil claim=P-CODEGEN-DET
func CheckOrphanStrings(seen []uint64, stringMeta SectionMeta, diagnostic *VerifyDiagnostic) error {
	if stringMeta.Count <= verifyBitsetMask && len(seen) > 0 && ^seen[0]&((uint64(1)<<(stringMeta.Count+1))-2) == 0 {
		return nil
	}
	return checkOrphanStringsSlow(seen, stringMeta, diagnostic)
}

// VerifyOwnedCursors rejects unclaimed entries in owned sections during strict checks.
//
// Compatible mode allows gaps left by unknown fields and returns nil immediately.
//
// Takes strict (bool) which enables strict canonical completeness checks.
// Takes specs ([]SectionSpec) which describes each schema section slot.
// Takes owned ([]bool) which marks slots subject to owned cursor completeness.
// Takes sections ([]SectionMeta) which holds the verified directory metadata by slot.
// Takes ownedCursor ([]uint64) which holds the claimed entry count per slot.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which is ErrNonCanonical when any owned section has orphan entries.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows specs claim=P-CODEGEN-DET
//rocq:borrows owned claim=P-CODEGEN-DET
//rocq:borrows sections claim=P-CODEGEN-DET
//rocq:borrows ownedCursor claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
//rocq:ensures !strict ==> result == nil claim=P-CODEGEN-DET
func VerifyOwnedCursors(
	strict bool,
	specs []SectionSpec,
	owned []bool,
	sections []SectionMeta,
	ownedCursor []uint64,
	diagnostic *VerifyDiagnostic,
) error {
	if !strict {
		return nil
	}
	return verifyOwnedCursorsStrict(specs, owned, sections, ownedCursor, diagnostic)
}

// VerifySharedCursors rejects unclaimed entries in shared tables during strict checks.
//
// Compatible mode allows unreferenced shared records and returns nil immediately.
//
// Takes strict (bool) which enables strict canonical completeness checks.
// Takes specs ([]SectionSpec) which describes each schema section slot.
// Takes shared ([]bool) which marks slots subject to shared cursor completeness.
// Takes sections ([]SectionMeta) which holds the verified directory metadata by slot.
// Takes sharedCursor ([]uint64) which holds the claimed record count per slot.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which is ErrNonCanonical when any shared table has orphan records.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows specs claim=P-CODEGEN-DET
//rocq:borrows shared claim=P-CODEGEN-DET
//rocq:borrows sections claim=P-CODEGEN-DET
//rocq:borrows sharedCursor claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
//rocq:ensures !strict ==> result == nil claim=P-CODEGEN-DET
func VerifySharedCursors(
	strict bool,
	specs []SectionSpec,
	shared []bool,
	sections []SectionMeta,
	sharedCursor []uint64,
	diagnostic *VerifyDiagnostic,
) error {
	if !strict {
		return nil
	}
	limit := min(len(specs), len(shared), len(sections), len(sharedCursor))
	for slot := range limit {
		if !shared[slot] {
			continue
		}
		if sharedCursor[slot] != uint64(sections[slot].Count) {
			return FailVerify(diagnostic, PhaseRecords, specs[slot].ID, uint64(sections[slot].Offset), 0, "orphan records in shared table", ErrNonCanonical)
		}
	}
	return nil
}

// CheckOwnedSlice validates an 8-byte (start, count) slice descriptor and updates cursor.
//
// Pass a nil cursor when ownership order is verified separately (such as same-tree
// slices).
//
// Takes raw8 ([]byte) which supplies the eight little-endian bytes of the slice field.
// Takes targetCount (uint32) which gives the element count of the target section.
// Takes cursor (*uint64) which tracks the next unused target entry, or is nil.
// Takes maxSliceLength (uint32) which caps the element count of one collection.
// Takes strict (bool) which requires exact cursor alignment when true.
// Takes site (VerifySite) which locates the field for diagnostics.
//
// Returns error which reports non-canonical empty slices, out-of-bounds ranges, limit
// violations or aliased/out-of-order ownership.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows raw8 claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures len(raw8) < verifySliceFieldWidth ==> result != nil claim=P-CODEGEN-DET
func CheckOwnedSlice(
	raw8 []byte,
	targetCount uint32,
	cursor *uint64,
	maxSliceLength uint32,
	strict bool,
	site VerifySite,
) error {
	_, _, err := CheckOwnedSliceRange(raw8, targetCount, cursor, maxSliceLength, strict, site)
	return err
}

// CheckOwnedSliceRange validates an 8-byte slice descriptor and returns its start and
// count.
//
// Pass a nil cursor when ownership order is verified separately.
//
// Takes raw8 ([]byte) which supplies the eight little-endian bytes of the slice field.
// Takes targetCount (uint32) which gives the element count of the target section.
// Takes cursor (*uint64) which tracks the next unused target entry, or is nil.
// Takes maxSliceLength (uint32) which caps the element count of one collection.
// Takes strict (bool) which requires exact cursor alignment when true.
// Takes site (VerifySite) which locates the field for diagnostics.
//
// Returns start (uint32) which gives the zero-based first element index.
// Returns count (uint32) which gives the number of elements in the slice.
// Returns err (error) which reports the first bounds, limit or ownership violation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows raw8 claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures len(raw8) < verifySliceFieldWidth ==> result.2 != nil claim=P-CODEGEN-DET
//rocq:ensures result.2 == nil && result.1 == 0 ==> result.0 == 0 claim=P-CODEGEN-DET
//rocq:ensures result.2 == nil && result.1 > 0 ==> uint64(result.0) + uint64(result.1) <= uint64(targetCount) && result.1 <= maxSliceLength claim=P-CODEGEN-DET
func CheckOwnedSliceRange(
	raw8 []byte,
	targetCount uint32,
	cursor *uint64,
	maxSliceLength uint32,
	strict bool,
	site VerifySite,
) (start, count uint32, err error) {
	var currentCursor uint64
	hasCursor := cursor != nil
	if hasCursor {
		currentCursor = *cursor
	}
	start, count, err = validateOwnedSliceRange(raw8, targetCount, maxSliceLength, currentCursor, hasCursor && strict)
	if err != nil {
		emptyRange := len(raw8) >= verifySliceFieldWidth && binary.LittleEndian.Uint32(raw8[verifyRefWidth:verifySliceFieldWidth]) == 0
		return 0, 0, FailVerify(site.Diagnostic, PhaseRecords, site.SectionID, site.ByteOffset, site.RecordIndex, ownedSliceErrorMessage(err, emptyRange), err)
	}
	if hasCursor && count > 0 {
		*cursor = uint64(start) + uint64(count)
	}
	return start, count, nil
}

// CheckOwnedRef validates a one-based owned record reference and advances cursor.
//
// Pass a nil cursor when ownership order is verified separately (such as same-tree
// references).
//
// Takes reference (uint32) which holds the one-based target record reference.
// Takes targetCount (uint32) which gives the record count of the target section.
// Takes cursor (*uint64) which tracks the next unused target record, or is nil.
// Takes optional (bool) which permits a zero reference when true.
// Takes strict (bool) which requires exact sequential order when true.
// Takes site (VerifySite) which locates the field for diagnostics.
//
// Returns error which reports a missing required reference, an out-of-bounds reference or
// an out-of-order owned claim.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures reference == 0 && optional ==> result == nil claim=P-CODEGEN-DET
//rocq:ensures reference == 0 && !optional ==> result != nil claim=P-CODEGEN-DET
//rocq:ensures reference > targetCount ==> result != nil claim=P-CODEGEN-DET
func CheckOwnedRef(
	reference, targetCount uint32,
	cursor *uint64,
	optional, strict bool,
	site VerifySite,
) error {
	var currentCursor uint64
	hasCursor := cursor != nil
	if hasCursor {
		currentCursor = *cursor
	}
	if err := validateOwnedRef(reference, targetCount, currentCursor, hasCursor, optional, strict); err != nil {
		return FailVerify(site.Diagnostic, PhaseRecords, site.SectionID, site.ByteOffset, site.RecordIndex, ownedRefErrorMessage(err), err)
	}
	if hasCursor && reference != 0 {
		*cursor = uint64(reference)
	}
	return nil
}

// CheckSharedRef validates a one-based shared record reference and advances cursor in
// strict mode.
//
// Pass a nil cursor for DAG vertices whose order is checked by VerifyDAG.
//
// Takes reference (uint32) which holds the one-based target record reference.
// Takes targetCount (uint32) which gives the record count of the target section.
// Takes cursor (*uint64) which tracks the next first-seen shared index, or is nil.
// Takes optional (bool) which permits a zero reference when true.
// Takes strict (bool) which checks canonical first-seen order when true.
// Takes site (VerifySite) which locates the field for diagnostics.
//
// Returns error which reports a missing required reference, an out-of-bounds reference or
// a shared reference outside canonical encounter order.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures reference == 0 && optional ==> result == nil claim=P-CODEGEN-DET
//rocq:ensures reference == 0 && !optional ==> result != nil claim=P-CODEGEN-DET
//rocq:ensures reference > targetCount ==> result != nil claim=P-CODEGEN-DET
func CheckSharedRef(
	reference, targetCount uint32,
	cursor *uint64,
	optional, strict bool,
	site VerifySite,
) error {
	var currentCursor uint64
	hasCursor := cursor != nil
	if hasCursor {
		currentCursor = *cursor
	}
	advance, err := validateSharedRef(reference, targetCount, currentCursor, hasCursor, optional, strict)
	if err != nil {
		return FailVerify(site.Diagnostic, PhaseRecords, site.SectionID, site.ByteOffset, site.RecordIndex, sharedRefErrorMessage(err), err)
	}
	if advance {
		*cursor++
	}
	return nil
}

// CheckStringRef validates a one-based string slab reference and marks it in seen.
//
// Takes reference (uint32) which holds the string slab reference (zero for empty).
// Takes stringCount (uint32) which gives the number of entries in the string slab.
// Takes seen ([]uint64) which records referenced string indices when non-nil.
// Takes site (VerifySite) which locates the field for diagnostics.
//
// Returns error which is ErrBoundsViolation when reference exceeds stringCount.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures reference <= stringCount ==> result == nil claim=P-CODEGEN-DET
//rocq:ensures reference > stringCount ==> result != nil claim=P-CODEGEN-DET
func CheckStringRef(reference, stringCount uint32, seen []uint64, site VerifySite) error {
	if err := validateStringRef(reference, stringCount, seen); err != nil {
		return FailVerify(site.Diagnostic, PhaseRecords, site.SectionID, site.ByteOffset, site.RecordIndex, verifyStringRefOOBMessage, err)
	}
	return nil
}

// CheckBlobRef validates a one-based blob slab reference and advances cursor.
//
// Takes reference (uint32) which holds the blob slab reference (zero for empty).
// Takes blobCount (uint32) which gives the number of entries in the blob slab.
// Takes cursor (*uint64) which tracks the next unused blob entry, or is nil.
// Takes strict (bool) which requires exact sequential order when true.
// Takes site (VerifySite) which locates the field for diagnostics.
//
// Returns error which reports an out-of-bounds or non-sequential blob reference.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures reference == 0 ==> result == nil claim=P-CODEGEN-DET
//rocq:ensures reference > blobCount ==> result != nil claim=P-CODEGEN-DET
func CheckBlobRef(reference, blobCount uint32, cursor *uint64, strict bool, site VerifySite) error {
	var currentCursor uint64
	hasCursor := cursor != nil
	if hasCursor {
		currentCursor = *cursor
	}
	if err := validateBlobRef(reference, blobCount, currentCursor, hasCursor, strict); err != nil {
		message := "non-sequential blob reference"
		if errors.Is(err, ErrBoundsViolation) {
			message = "blob reference out of bounds"
		}
		return FailVerify(site.Diagnostic, PhaseRecords, site.SectionID, site.ByteOffset, site.RecordIndex, message, err)
	}
	if hasCursor && reference != 0 {
		*cursor = uint64(reference)
	}
	return nil
}

// VerifyStringVector checks every string reference in a fixed vector and marks seen.
//
// When seen is nil, large vectors use verifyWideStringVector as a fast path.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes meta (SectionMeta) which locates the string vector section.
// Takes sectionID (uint16) which identifies the vector section in diagnostics.
// Takes stringCount (uint32) which gives the number of entries in the string slab.
// Takes seen ([]uint64) which records referenced string indices when non-nil.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which is ErrBoundsViolation for an out-of-bounds string reference.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows buffer claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
//rocq:ensures !meta.Present || meta.Count == 0 ==> result == nil claim=P-CODEGEN-DET
func VerifyStringVector(
	buffer []byte,
	meta SectionMeta,
	sectionID uint16,
	stringCount uint32,
	seen []uint64,
	diagnostic *VerifyDiagnostic,
) error {
	if !meta.Present || meta.Count == 0 {
		return nil
	}
	if seen == nil && verifyWideStringVector(buffer, meta, stringCount) {
		return nil
	}
	vector, ok := sectionSliceBytes(buffer, meta)
	if !ok {
		return FailVerify(diagnostic, PhaseRecords, sectionID, uint64(meta.Offset), 0, "string vector reference out of bounds", ErrBoundsViolation)
	}
	elementOffset := uint64(meta.Offset)
	//rocq:decreases len(vector)
	for index := uint32(0); len(vector) >= verifyRefWidth; index++ {
		reference := binary.LittleEndian.Uint32(vector[:verifyRefWidth])
		if reference > stringCount {
			return FailVerify(diagnostic, PhaseRecords, sectionID, elementOffset, index, "string vector reference out of bounds", ErrBoundsViolation)
		}
		if seen != nil {
			word := reference >> verifyBitsetShift
			if uint64(word) < uint64(len(seen)) {
				seen[word] |= uint64(1) << (reference & verifyBitsetMask)
			}
		}
		vector = vector[verifyRefWidth:]
		elementOffset += verifyRefWidth
	}
	return nil
}

// VerifyRefVector checks every one-based record reference in a fixed reference vector.
//
// Pass a non-nil sharedCursor to enforce canonical first-seen order in strict mode.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes meta (SectionMeta) which locates the reference vector section.
// Takes sectionID (uint16) which identifies the vector section in diagnostics.
// Takes targetCount (uint32) which gives the record count of the target table.
// Takes sharedCursor (*uint64) which tracks first-seen shared targets, or is nil.
// Takes strict (bool) which enables canonical shared-order checks when true.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which reports a zero, out-of-bounds or out-of-order reference.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows buffer claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
//rocq:ensures !meta.Present || meta.Count == 0 ==> result == nil claim=P-CODEGEN-DET
func VerifyRefVector(
	buffer []byte,
	meta SectionMeta,
	sectionID uint16,
	targetCount uint32,
	sharedCursor *uint64,
	strict bool,
	diagnostic *VerifyDiagnostic,
) error {
	return verifyUint32Vector(buffer, meta, targetCount, sharedCursor, strict, false, VerifySite{
		Diagnostic:  diagnostic,
		ByteOffset:  uint64(meta.Offset),
		RecordIndex: 0,
		SectionID:   sectionID,
	})
}

// VerifyBlobVector checks consecutive blob references in a fixed vector of byte slices.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes meta (SectionMeta) which locates the blob reference vector section.
// Takes sectionID (uint16) which identifies the vector section in diagnostics.
// Takes blobCount (uint32) which gives the number of entries in the blob slab.
// Takes ownedCursor (*uint64) which tracks the next unused blob entry, or is nil.
// Takes strict (bool) which requires exact sequential order when true.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which reports an out-of-bounds or non-sequential blob reference.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows buffer claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
//rocq:ensures !meta.Present || meta.Count == 0 ==> result == nil claim=P-CODEGEN-DET
func VerifyBlobVector(
	buffer []byte,
	meta SectionMeta,
	sectionID uint16,
	blobCount uint32,
	ownedCursor *uint64,
	strict bool,
	diagnostic *VerifyDiagnostic,
) error {
	return verifyUint32Vector(buffer, meta, blobCount, ownedCursor, strict, true, VerifySite{
		Diagnostic:  diagnostic,
		ByteOffset:  uint64(meta.Offset),
		RecordIndex: 0,
		SectionID:   sectionID,
	})
}

// VerifyBoolVector checks that every byte in a Boolean vector is zero or one.
//
// Packed 32-byte and 8-byte loops accelerate valid vectors before the byte tail reports
// the exact index of any invalid entry.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes meta (SectionMeta) which locates the Boolean vector section.
// Takes sectionID (uint16) which identifies the vector section in diagnostics.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which is ErrInvalidValue when any byte exceeds one.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows buffer claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
//rocq:ensures !meta.Present || meta.Count == 0 ==> result == nil claim=P-CODEGEN-DET
func VerifyBoolVector(buffer []byte, meta SectionMeta, sectionID uint16, diagnostic *VerifyDiagnostic) error {
	if !meta.Present || meta.Count == 0 {
		return nil
	}
	vector, ok := sectionSliceBytes(buffer, meta)
	if !ok {
		return FailVerify(diagnostic, PhaseRecords, sectionID, uint64(meta.Offset), 0, "invalid bool in vector", ErrBoundsViolation)
	}
	if badIndex, valid := verifyBoolVectorBytes(vector); !valid {
		return FailVerify(diagnostic, PhaseRecords, sectionID, uint64(meta.Offset)+uint64(badIndex), badIndex, "invalid bool in vector", ErrInvalidValue)
	}
	return nil
}

// VerifyEnumVector checks every enumeration value in a fixed vector against valid.
//
// Open enumerations pass immediately outside strict mode. Element values are read in
// little-endian order using meta.Stride (1, 2, 4 or 8 bytes) and passed as raw unsigned
// bits to valid.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes meta (SectionMeta) which locates the enum vector section.
// Takes sectionID (uint16) which identifies the vector section in diagnostics.
// Takes open (bool) which selects open-enum semantics when true.
// Takes strict (bool) which rejects unknown open enum values when true.
// Takes valid (func(uint64) bool) which reports whether a raw element value is valid.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which is ErrInvalidValue for any rejected enum entry.
//
//rocq:allocates 0 except=indirect claim=P-PERF-ZEROALLOC
//rocq:borrows buffer claim=P-CODEGEN-DET
//rocq:ensures !meta.Present || meta.Count == 0 || (open && !strict) ==> result == nil claim=P-CODEGEN-DET
func VerifyEnumVector(
	buffer []byte,
	meta SectionMeta,
	sectionID uint16,
	open, strict bool,
	valid func(uint64) bool,
	diagnostic *VerifyDiagnostic,
) error {
	if !meta.Present || meta.Count == 0 || (open && !strict) {
		return nil
	}
	if valid == nil {
		return FailVerify(diagnostic, PhaseRecords, sectionID, uint64(meta.Offset), 0, "invalid enum in vector", ErrInvalidValue)
	}
	vector, ok := sectionSliceBytes(buffer, meta)
	if !ok {
		return FailVerify(diagnostic, PhaseRecords, sectionID, uint64(meta.Offset), 0, "invalid enum in vector", ErrBoundsViolation)
	}
	message := "invalid enum in vector"
	if open {
		message = "unknown open enum in vector"
	}
	stride := int(meta.Stride)
	if stride != verifyEnumWidth1 && stride != verifyEnumWidth2 && stride != verifyEnumWidth4 && stride != verifyEnumWidth8 {
		return FailVerify(diagnostic, PhaseRecords, sectionID, uint64(meta.Offset), 0, message, ErrInvalidValue)
	}
	elementOffset := uint64(meta.Offset)
	for index := uint32(0); len(vector) >= stride; index++ {
		if !valid(readEnumBits(vector, stride)) {
			return FailVerify(diagnostic, PhaseRecords, sectionID, elementOffset, index, message, ErrInvalidValue)
		}
		vector = vector[stride:]
		elementOffset += uint64(meta.Stride)
	}
	return nil
}

// VerifyStringRecords1 checks padding and one string reference per record.
//
// Missing and empty tables pass. For a nonempty table, an invalid layout or a smaller
// table stride fails with ErrInvalidValue before any record is read.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes meta (SectionMeta) which locates the record table.
// Takes spec (StringRecordSpec) which describes the stride, padding and string offset.
// Takes stringCount (uint32) which gives the number of entries in the string slab.
// Takes seen ([]uint64) which marks referenced strings in strict mode, or is nil.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which reports an invalid layout or stride, an out-of-bounds table or the
// first padding or string reference violation in record order.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows buffer claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
//rocq:ensures !meta.Present || meta.Count == 0 ==> result == nil claim=P-CODEGEN-DET
//rocq:ensures meta.Present && meta.Count != 0 && (spec.Stride == 0 || meta.Stride < spec.Stride) ==> result != nil claim=P-CODEGEN-STRING-RECORDS
func VerifyStringRecords1(
	buffer []byte,
	meta SectionMeta,
	spec StringRecordSpec,
	stringCount uint32,
	seen []uint64,
	diagnostic *VerifyDiagnostic,
) error {
	return verifyStringRecordsN(buffer, meta, &spec, 1, stringCount, seen, diagnostic)
}

// VerifyStringRecords2 checks padding and two string references per record.
//
// Missing and empty tables pass. For a nonempty table, an invalid layout or a smaller
// table stride fails with ErrInvalidValue before any record is read.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes meta (SectionMeta) which locates the record table.
// Takes spec (StringRecordSpec) which describes the stride, padding and string offsets.
// Takes stringCount (uint32) which gives the number of entries in the string slab.
// Takes seen ([]uint64) which marks referenced strings in strict mode, or is nil.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which reports an invalid layout or stride, an out-of-bounds table or the
// first padding or string reference violation in record order.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows buffer claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
//rocq:ensures !meta.Present || meta.Count == 0 ==> result == nil claim=P-CODEGEN-DET
//rocq:ensures meta.Present && meta.Count != 0 && (spec.Stride == 0 || meta.Stride < spec.Stride) ==> result != nil claim=P-CODEGEN-STRING-RECORDS
func VerifyStringRecords2(
	buffer []byte,
	meta SectionMeta,
	spec StringRecordSpec,
	stringCount uint32,
	seen []uint64,
	diagnostic *VerifyDiagnostic,
) error {
	return verifyStringRecordsN(buffer, meta, &spec, 2, stringCount, seen, diagnostic)
}

// VerifyStringRecords3 checks padding and three string references per record.
//
// Missing and empty tables pass. For a nonempty table, an invalid layout or a smaller
// table stride fails with ErrInvalidValue before any record is read.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes meta (SectionMeta) which locates the record table.
// Takes spec (StringRecordSpec) which describes the stride, padding and string offsets.
// Takes stringCount (uint32) which gives the number of entries in the string slab.
// Takes seen ([]uint64) which marks referenced strings in strict mode, or is nil.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which reports an invalid layout or stride, an out-of-bounds table or the
// first padding or string reference violation in record order.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows buffer claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
//rocq:ensures !meta.Present || meta.Count == 0 ==> result == nil claim=P-CODEGEN-DET
//rocq:ensures meta.Present && meta.Count != 0 && (spec.Stride == 0 || meta.Stride < spec.Stride) ==> result != nil claim=P-CODEGEN-STRING-RECORDS
func VerifyStringRecords3(
	buffer []byte,
	meta SectionMeta,
	spec StringRecordSpec,
	stringCount uint32,
	seen []uint64,
	diagnostic *VerifyDiagnostic,
) error {
	return verifyStringRecordsN(buffer, meta, &spec, verifyThirdItem, stringCount, seen, diagnostic)
}

// VerifyStringRecords4 checks padding and four string references per record.
//
// Missing and empty tables pass. For a nonempty table, an invalid layout or a smaller
// table stride fails with ErrInvalidValue before any record is read.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes meta (SectionMeta) which locates the record table.
// Takes spec (StringRecordSpec) which describes the stride, padding and string offsets.
// Takes stringCount (uint32) which gives the number of entries in the string slab.
// Takes seen ([]uint64) which marks referenced strings in strict mode, or is nil.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which reports an invalid layout or stride, an out-of-bounds table or the
// first padding or string reference violation in record order.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows buffer claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
//rocq:ensures !meta.Present || meta.Count == 0 ==> result == nil claim=P-CODEGEN-DET
//rocq:ensures meta.Present && meta.Count != 0 && (spec.Stride == 0 || meta.Stride < spec.Stride) ==> result != nil claim=P-CODEGEN-STRING-RECORDS
func VerifyStringRecords4(
	buffer []byte,
	meta SectionMeta,
	spec StringRecordSpec,
	stringCount uint32,
	seen []uint64,
	diagnostic *VerifyDiagnostic,
) error {
	return verifyStringRecordsN(buffer, meta, &spec, verifyMaxStringGroupFields, stringCount, seen, diagnostic)
}

// HasNewerRecordStride reports whether any present record table uses a stride wider than
// the schema's known stride.
//
// Digesting uses this check to reject newer append-only revisions unless projection is
// allowed.
//
// Takes specs ([]SectionSpec) which describes the schema's slots and known strides.
// Takes sections ([]SectionMeta) which holds the verified directory metadata by slot.
//
// Returns bool which is true when any present record table has Stride > spec.Stride.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows specs claim=P-CODEGEN-DET
//rocq:borrows sections claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
func HasNewerRecordStride(specs []SectionSpec, sections []SectionMeta) bool {
	limit := min(len(specs), len(sections))
	for index := range limit {
		if specs[index].Kind == SectionKindRecordTable && sections[index].Present && sections[index].Stride > specs[index].Stride {
			return true
		}
	}
	return false
}

// checkOrphanStringsSlow checks multi-word string bitsets and formats orphan diagnostics.
//
// Takes seen ([]uint64) which holds the referenced string bitset.
// Takes stringMeta (SectionMeta) which locates the string slab.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which is ErrNonCanonical when any string slab entry is unreferenced.
//
//go:noinline
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
func checkOrphanStringsSlow(seen []uint64, stringMeta SectionMeta, diagnostic *VerifyDiagnostic) error {
	if err := checkOrphanStringsBitset(seen, stringMeta.Count); err != nil {
		return FailVerify(diagnostic, PhaseOrphanStrings, SectionIDStringSlab, uint64(stringMeta.Offset), 0, verifyOrphanStringMessage, err)
	}
	return nil
}

// verifyOwnedCursorsStrict checks every owned slot in strict canonical mode.
//
// Takes specs ([]SectionSpec) which describes each schema section slot.
// Takes owned ([]bool) which marks slots subject to owned cursor completeness.
// Takes sections ([]SectionMeta) which holds the verified directory metadata by slot.
// Takes ownedCursor ([]uint64) which holds the claimed entry count per slot.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which is ErrNonCanonical when any owned section has orphan entries.
//
//go:noinline
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows specs claim=P-CODEGEN-DET
//rocq:borrows owned claim=P-CODEGEN-DET
//rocq:borrows sections claim=P-CODEGEN-DET
//rocq:borrows ownedCursor claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
func verifyOwnedCursorsStrict(
	specs []SectionSpec,
	owned []bool,
	sections []SectionMeta,
	ownedCursor []uint64,
	diagnostic *VerifyDiagnostic,
) error {
	limit := min(len(specs), len(owned), len(sections), len(ownedCursor))
	for slot := range limit {
		if owned[slot] && ownedCursor[slot] != uint64(sections[slot].Count) {
			message := "orphan entries in owned section"
			if specs[slot].Kind == SectionKindRecordTable {
				message = "orphan records in owned table"
			}
			return FailVerify(diagnostic, PhaseRecords, specs[slot].ID, uint64(sections[slot].Offset), 0, message, ErrNonCanonical)
		}
	}
	return nil
}

// verifyWideStringVector checks string references in blocks.
//
// A false result requires a scan in wire order to locate the first fault, even when the
// block check was skipped.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes meta (SectionMeta) which locates the string vector section.
// Takes stringCount (uint32) which gives the number of entries in the string slab.
//
// Returns bool which is true only when every reference fits within stringCount.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows buffer claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
//rocq:ensures meta.ByteLength < RecordBlockSize ==> !result claim=P-CODEGEN-DET
func verifyWideStringVector(buffer []byte, meta SectionMeta, stringCount uint32) bool {
	if meta.ByteLength < RecordBlockSize {
		return false
	}
	vector, ok := sectionSliceBytes(buffer, meta)
	if !ok {
		return false
	}
	prefix := verifiedRecordBlockPrefix(vector, stringCount, verifyWideStringBlockMask, 0)
	if prefix == 0 {
		return false
	}
	vector = vector[prefix:]
	//rocq:decreases len(vector)
	for len(vector) >= verifyRefWidth {
		if binary.LittleEndian.Uint32(vector[:verifyRefWidth]) > stringCount {
			return false
		}
		vector = vector[verifyRefWidth:]
	}
	return true
}

// ownedEntryOutOfOrder reports whether an owned entry claim breaks ownership ordering.
//
// Strict verification requires an exact match with cursor. Compatible verification allows
// forward gaps for unknown fields whilst rejecting overlaps before cursor.
//
// Takes index (uint64) which gives the zero-based claimed entry index.
// Takes cursor (uint64) which gives the first unused entry in the target section.
// Takes strict (bool) which enforces gapless strict ordering when true.
//
// Returns bool which is true when the claim violates ownership order.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures strict ==> result == (index != cursor) claim=P-CODEGEN-DET
//rocq:ensures !strict ==> result == (index < cursor) claim=P-CODEGEN-DET
//rocq:proof rocq/proofs/wire/ownedEntryOutOfOrder.v#ownedEntryOutOfOrder_contract
func ownedEntryOutOfOrder(index, cursor uint64, strict bool) bool {
	return index != cursor && (strict || index < cursor)
}

// sectionSliceBytes borrows the verified byte span of meta from buffer.
//
// Takes buffer ([]byte) which holds the complete wire frame.
// Takes meta (SectionMeta) which locates the section within buffer.
//
// Returns []byte which borrows the section bytes when in bounds.
// Returns bool which is false when the section range exceeds buffer.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows result.0 from=buffer claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures !result.1 ==> len(result.0) == 0 claim=P-CODEGEN-DET
//rocq:ensures result.1 ==> uint64(len(result.0)) == uint64(meta.ByteLength) claim=P-CODEGEN-DET
//rocq:proof rocq/proofs/wire/sectionSliceBytes.v#sectionSliceBytes_contract
func sectionSliceBytes(buffer []byte, meta SectionMeta) ([]byte, bool) {
	start := uint64(meta.Offset)
	end := start + uint64(meta.ByteLength)
	if end > uint64(len(buffer)) {
		return nil, false
	}
	return buffer[start:end], true
}

// readEnumBits reads an unsigned little-endian enum payload of width 1, 2, 4 or 8 bytes.
//
// Takes data ([]byte) which begins with the enum bytes.
// Takes width (int) which gives the verified byte width.
//
// Returns uint64 which holds the zero-extended raw bits of the enum element.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows data claim=P-CODEGEN-DET
//rocq:requires len(data) >= width && (width == 1 || width == 2 || width == 4 || width == 8) claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures width == 1 ==> result == old(data[0]) claim=P-CODEGEN-DET
//rocq:ensures width == 2 ==> result == old(data[0]) + 256*old(data[1]) claim=P-CODEGEN-DET
//rocq:ensures width == 4 ==> result == old(data[0]) + 256*old(data[1]) + 65536*old(data[2]) + 16777216*old(data[3]) claim=P-CODEGEN-DET
//rocq:ensures width == 8 ==> result == old(data[0]+256*data[1]+65536*data[2]+16777216*data[3]) + 4294967296*old(data[4]+256*data[5]+65536*data[6]+16777216*data[7]) claim=P-CODEGEN-DET
//rocq:proof rocq/proofs/wire/readEnumBits.v#readEnumBits_contract
func readEnumBits(data []byte, width int) uint64 {
	switch width {
	case verifyEnumWidth1:
		return uint64(data[0])
	case verifyEnumWidth2:
		return uint64(binary.LittleEndian.Uint16(data[:verifyEnumWidth2]))
	case verifyEnumWidth4:
		return uint64(binary.LittleEndian.Uint32(data[:verifyEnumWidth4]))
	default:
		return binary.LittleEndian.Uint64(data[:verifyEnumWidth8])
	}
}

// verifyStringRecordsN checks padding and string references in record order.
//
// Missing and empty tables pass. For a nonempty table, an invalid layout or a smaller
// table stride fails with ErrInvalidValue before any record is read.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes meta (SectionMeta) which locates the record table.
// Takes spec (*StringRecordSpec) which describes the stride, padding and string offsets.
// Takes fieldCount (int) which counts the active string fields (1..4).
// Takes stringCount (uint32) which gives the number of entries in the string slab.
// Takes seen ([]uint64) which marks referenced strings in strict mode, or is nil.
// Takes diagnostic (*VerifyDiagnostic) which receives failure details, or is nil.
//
// Returns error which reports an invalid layout or stride, an out-of-bounds table or the
// first padding or string reference violation in record order.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows buffer claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
func verifyStringRecordsN(
	buffer []byte,
	meta SectionMeta,
	spec *StringRecordSpec,
	fieldCount int,
	stringCount uint32,
	seen []uint64,
	diagnostic *VerifyDiagnostic,
) error {
	if !meta.Present || meta.Count == 0 {
		return nil
	}
	if !validStringRecordSpec(spec, fieldCount) {
		return FailVerify(diagnostic, PhaseRecords, spec.SectionID, uint64(meta.Offset), 0, "string record layout is invalid", ErrInvalidValue)
	}
	if meta.Stride < spec.Stride {
		return FailVerify(diagnostic, PhaseRecords, spec.SectionID, uint64(meta.Offset), 0, "record stride narrower than string record layout", ErrInvalidValue)
	}
	table, ok := sectionSliceBytes(buffer, meta)
	if !ok {
		return FailVerify(diagnostic, PhaseRecords, spec.SectionID, uint64(meta.Offset), 0, verifyStringRefOOBMessage, ErrBoundsViolation)
	}
	stride := uint64(meta.Stride)
	recordOffset := uint64(meta.Offset)
	var recordIndex uint32
	if meta.Stride == spec.Stride {
		consumed := verifyStringRecordsFastPath(table, spec, fieldCount, stringCount, seen)
		if consumed > 0 {
			table = table[consumed:]
			skipped := uint64(consumed) / stride
			recordIndex = uint32(min(skipped, math.MaxUint32))
			recordOffset += uint64(consumed)
		}
	}
	return verifyStringRecordsTail(table, spec, fieldCount, stride, stringCount, seen, VerifySite{
		Diagnostic:  diagnostic,
		ByteOffset:  recordOffset,
		RecordIndex: recordIndex,
		SectionID:   spec.SectionID,
	})
}

// verifyStringRecordsFastPath runs the SIMD prefix and unrolled loops on matching
// strides.
//
// Takes table ([]byte) which holds the full record table bytes.
// Takes spec (*StringRecordSpec) which describes the record layout.
// Takes fieldCount (int) which counts the string fields (1..4).
// Takes stringCount (uint32) which gives the string slab entry count.
// Takes seen ([]uint64) which receives reference marks in strict mode, or is nil.
//
// Returns int which counts the verified leading bytes to skip before the scalar tail.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows table claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
func verifyStringRecordsFastPath(
	table []byte,
	spec *StringRecordSpec,
	fieldCount int,
	stringCount uint32,
	seen []uint64,
) int {
	if uint64(spec.Stride) > uint64(math.MaxInt)/verifyGroupRecords {
		return 0
	}
	stride := int(spec.Stride)
	useBlocks := spec.BoundedMask != 0 && len(table) >= minVectorBytes &&
		boundedMaskCoversStrings(spec, fieldCount) && paddingMaskCoversPadding(spec)
	if seen == nil {
		consumed := 0
		if useBlocks {
			consumed = verifiedRecordBlockPrefix(table, stringCount, spec.BoundedMask, spec.PaddingMask)
			table = table[consumed:]
		}
		consumed += scanCompatibleStringGroups(table, spec, fieldCount, stride, stringCount)
		return consumed
	}
	if !useBlocks {
		return 0
	}
	prefix := verifiedRecordBlockPrefix(table, stringCount, spec.BoundedMask, spec.PaddingMask)
	if prefix == 0 {
		return 0
	}
	markVerifiedStringPrefix(table[:prefix], spec.StrOffsets, fieldCount, stride, stringCount, seen)
	return prefix
}

// scanCompatibleStringGroups checks four records per step without marking a bitset.
//
// Takes table ([]byte) which holds the remaining unverified record bytes.
// Takes spec (*StringRecordSpec) which describes the padding and string offsets.
// Takes fieldCount (int) which counts the active string fields (1..4).
// Takes stride (int) which gives the exact record byte width.
// Takes stringCount (uint32) which gives the string slab entry count.
//
// Returns int which counts the bytes in complete passing groups.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows table claim=P-CODEGEN-DET
func scanCompatibleStringGroups(
	table []byte,
	spec *StringRecordSpec,
	fieldCount, stride int,
	stringCount uint32,
) int {
	if stride <= 0 || stride > math.MaxInt/verifyGroupRecords {
		return 0
	}
	groupWidth := verifyGroupRecords * stride
	consumed := 0
	for len(table) >= groupWidth {
		if !stringGroupPasses(table[:groupWidth], spec, fieldCount, stride, stringCount) {
			break
		}
		table = table[groupWidth:]
		consumed += groupWidth
	}
	return consumed
}

// stringGroupPasses reports whether four consecutive records pass padding and string
// checks.
//
// Takes group ([]byte) which holds four consecutive records.
// Takes spec (*StringRecordSpec) which describes the padding and string offsets.
// Takes fieldCount (int) which counts the active string fields (1..4).
// Takes stride (int) which gives one record's byte width.
// Takes stringCount (uint32) which gives the string slab entry count.
//
// Returns bool which is true when every pad is zero and every reference fits.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows group claim=P-CODEGEN-DET
func stringGroupPasses(
	group []byte,
	spec *StringRecordSpec,
	fieldCount, stride int,
	stringCount uint32,
) bool {
	padCount := int(min(spec.PadCount, verifyMaxStringGroupFields))
	for item := range verifyGroupRecords {
		base := item * stride
		for padIndex := range padCount {
			padStart := base + int(spec.PadOffsets[padIndex])
			padEnd := padStart + int(spec.PadLengths[padIndex])
			if !AllZero(group[padStart:padEnd]) {
				return false
			}
		}
		if !recordStringRefsFit(group, base, spec.StrOffsets, fieldCount, stringCount) {
			return false
		}
	}
	return true
}

// recordStringRefsFit checks 1..4 string references in one record.
//
// Takes group ([]byte) which holds the enclosing record group.
// Takes base (int) which locates the record inside group.
// Takes offsets ([4]uint32) which holds the string field byte offsets.
// Takes fieldCount (int) which counts the active string fields (1..4).
// Takes stringCount (uint32) which gives the string slab entry count.
//
// Returns bool which is true when every string reference is at most stringCount.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows group claim=P-CODEGEN-DET
func recordStringRefsFit(
	group []byte,
	base int,
	offsets [verifyMaxStringGroupFields]uint32,
	fieldCount int,
	stringCount uint32,
) bool {
	if binary.LittleEndian.Uint32(group[base+int(offsets[0]):]) > stringCount {
		return false
	}
	if fieldCount >= 2 && binary.LittleEndian.Uint32(group[base+int(offsets[1]):]) > stringCount {
		return false
	}
	if fieldCount >= verifyThirdItem && binary.LittleEndian.Uint32(group[base+int(offsets[2]):]) > stringCount {
		return false
	}
	if fieldCount >= verifyMaxStringGroupFields && binary.LittleEndian.Uint32(group[base+int(offsets[verifyThirdItem]):]) > stringCount {
		return false
	}
	return true
}

// verifyStringRecordsTail scans remaining records in wire and declaration order.
//
// Takes table ([]byte) which holds the remaining record bytes.
// Takes spec (*StringRecordSpec) which describes the padding and string offsets.
// Takes fieldCount (int) which counts the active string fields (1..4).
// Takes stride (uint64) which gives the actual record stride from the directory.
// Takes stringCount (uint32) which gives the string slab entry count.
// Takes seen ([]uint64) which receives reference marks in strict mode, or is nil.
// Takes site (VerifySite) which holds the starting record offset, index and section ID.
//
// Returns error which reports the first padding or string-reference violation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows table claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
func verifyStringRecordsTail(
	table []byte,
	spec *StringRecordSpec,
	fieldCount int,
	stride uint64,
	stringCount uint32,
	seen []uint64,
	site VerifySite,
) error {
	padCount := int(min(spec.PadCount, verifyMaxStringGroupFields))
	recordOffset := site.ByteOffset
	recordIndex := site.RecordIndex
	for ; uint64(len(table)) >= stride; recordIndex++ {
		if err := verifyStringRecordTailEntry(table, spec, padCount, fieldCount, stringCount, seen, VerifySite{
			Diagnostic:  site.Diagnostic,
			ByteOffset:  recordOffset,
			RecordIndex: recordIndex,
			SectionID:   site.SectionID,
		}); err != nil {
			return err
		}
		table = table[stride:]
		recordOffset += stride
	}
	return nil
}

// verifyStringRecordTailEntry checks padding and string fields for one record.
//
// Takes record ([]byte) which begins at the record bytes.
// Takes spec (*StringRecordSpec) which describes the padding and string offsets.
// Takes padCount (int) which counts active padding ranges.
// Takes fieldCount (int) which counts active string fields (1..4).
// Takes stringCount (uint32) which gives the string slab entry count.
// Takes seen ([]uint64) which receives reference marks in strict mode, or is nil.
// Takes site (VerifySite) which holds the record's frame offset, index and section ID.
//
// Returns error which reports the first padding or string-reference violation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows record claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
func verifyStringRecordTailEntry(
	record []byte,
	spec *StringRecordSpec,
	padCount, fieldCount int,
	stringCount uint32,
	seen []uint64,
	site VerifySite,
) error {
	for padIndex := range padCount {
		padOffset := spec.PadOffsets[padIndex]
		padLength := spec.PadLengths[padIndex]
		if !AllZero(record[padOffset : padOffset+padLength]) {
			return FailVerify(site.Diagnostic, PhaseRecords, site.SectionID, site.ByteOffset+uint64(padOffset), site.RecordIndex, verifyRecordPadMessage, ErrNonCanonical)
		}
	}
	for fieldIndex := range fieldCount {
		fieldOffset := spec.StrOffsets[fieldIndex]
		reference := binary.LittleEndian.Uint32(record[fieldOffset : fieldOffset+verifyRefWidth])
		if err := CheckStringRef(reference, stringCount, seen, VerifySite{
			Diagnostic:  site.Diagnostic,
			ByteOffset:  site.ByteOffset + uint64(fieldOffset),
			RecordIndex: site.RecordIndex,
			SectionID:   site.SectionID,
		}); err != nil {
			return err
		}
	}
	return nil
}

// verifyUint32Vector checks a fixed vector of 4-byte record or blob references.
//
// Takes buffer ([]byte) which holds the verified wire frame.
// Takes meta (SectionMeta) which locates the vector section.
// Takes targetCount (uint32) which gives the target table or slab entry count.
// Takes cursor (*uint64) which tracks shared or owned order, or is nil.
// Takes strict (bool) which enables strict canonical ordering checks.
// Takes isBlob (bool) which selects blob reference rules instead of record references.
// Takes site (VerifySite) which holds the section ID, start offset and diagnostic.
//
// Returns error which reports the first invalid, out-of-bounds or out-of-order entry.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows buffer claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
func verifyUint32Vector(
	buffer []byte,
	meta SectionMeta,
	targetCount uint32,
	cursor *uint64,
	strict, isBlob bool,
	site VerifySite,
) error {
	if !meta.Present || meta.Count == 0 {
		return nil
	}
	vector, ok := sectionSliceBytes(buffer, meta)
	if !ok {
		message := "reference vector entry out of bounds"
		if isBlob {
			message = "blob vector reference out of bounds"
		}
		return FailVerify(site.Diagnostic, PhaseRecords, site.SectionID, uint64(meta.Offset), 0, message, ErrBoundsViolation)
	}
	elementOffset := uint64(meta.Offset)
	//rocq:decreases len(vector)
	for index := uint32(0); len(vector) >= verifyRefWidth; index++ {
		reference := binary.LittleEndian.Uint32(vector[:verifyRefWidth])
		entrySite := VerifySite{
			Diagnostic:  site.Diagnostic,
			ByteOffset:  elementOffset,
			RecordIndex: index,
			SectionID:   site.SectionID,
		}
		var err error
		if isBlob {
			err = checkBlobVectorEntry(reference, targetCount, cursor, strict, entrySite)
		} else {
			err = checkRefVectorEntry(reference, targetCount, cursor, strict, entrySite)
		}
		if err != nil {
			return err
		}
		vector = vector[verifyRefWidth:]
		elementOffset += verifyRefWidth
	}
	return nil
}

// checkRefVectorEntry validates one element of a fixed reference vector.
//
// Takes reference (uint32) which holds the one-based target record reference.
// Takes targetCount (uint32) which gives the target record table's entry count.
// Takes sharedCursor (*uint64) which tracks canonical shared order, or is nil.
// Takes strict (bool) which enables canonical shared-order checks when true.
// Takes site (VerifySite) which locates the vector element for diagnostics.
//
// Returns error which reports a zero, out-of-bounds or out-of-order entry.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures reference == 0 ==> result != nil claim=P-CODEGEN-DET
//rocq:ensures reference > targetCount ==> result != nil claim=P-CODEGEN-DET
func checkRefVectorEntry(reference, targetCount uint32, sharedCursor *uint64, strict bool, site VerifySite) error {
	if reference == 0 {
		return FailVerify(site.Diagnostic, PhaseRecords, site.SectionID, site.ByteOffset, site.RecordIndex, "reference vector entry is zero", ErrInvalidValue)
	}
	if reference > targetCount {
		return FailVerify(site.Diagnostic, PhaseRecords, site.SectionID, site.ByteOffset, site.RecordIndex, "reference vector entry out of bounds", ErrBoundsViolation)
	}
	if sharedCursor != nil && strict {
		targetIndex := uint64(reference - 1)
		if targetIndex > *sharedCursor {
			return FailVerify(site.Diagnostic, PhaseRecords, site.SectionID, site.ByteOffset, site.RecordIndex, "shared reference vector out of order", ErrNonCanonical)
		}
		if targetIndex == *sharedCursor {
			*sharedCursor++
		}
	}
	return nil
}

// checkBlobVectorEntry validates one element of a fixed blob reference vector.
//
// Takes reference (uint32) which holds the one-based blob reference (zero for empty).
// Takes blobCount (uint32) which gives the blob slab entry count.
// Takes ownedCursor (*uint64) which tracks sequential blob ownership, or is nil.
// Takes strict (bool) which enforces gapless order when true.
// Takes site (VerifySite) which locates the vector element for diagnostics.
//
// Returns error which reports an out-of-bounds or non-sequential blob reference.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures reference == 0 ==> result == nil claim=P-CODEGEN-DET
//rocq:ensures reference > blobCount ==> result != nil claim=P-CODEGEN-DET
func checkBlobVectorEntry(reference, blobCount uint32, ownedCursor *uint64, strict bool, site VerifySite) error {
	if reference == 0 {
		return nil
	}
	if reference > blobCount {
		return FailVerify(site.Diagnostic, PhaseRecords, site.SectionID, site.ByteOffset, site.RecordIndex, "blob vector reference out of bounds", ErrBoundsViolation)
	}
	if ownedCursor != nil {
		if ownedEntryOutOfOrder(uint64(reference-1), *ownedCursor, strict) {
			return FailVerify(site.Diagnostic, PhaseRecords, site.SectionID, site.ByteOffset, site.RecordIndex, "non-sequential blob vector reference", ErrNonCanonical)
		}
		*ownedCursor = uint64(reference)
	}
	return nil
}

// checkOrphanStringsBitset checks that every bit 1..count is set in seen.
//
// Takes seen ([]uint64) which holds one reference bit per string index.
// Takes count (uint32) which gives the number of entries in the string slab.
//
// Returns error which is nil when every entry is referenced or ErrNonCanonical otherwise.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
//rocq:ensures count == 0 ==> result == nil claim=P-CODEGEN-DET
//rocq:ensures count > 0 && uint64(len(seen)) <= uint64(count) >> verifyBitsetShift ==> result != nil claim=P-CODEGEN-DET
func checkOrphanStringsBitset(seen []uint64, count uint32) error {
	if count == 0 {
		return nil
	}
	lastWord := uint64(count) >> verifyBitsetShift
	if uint64(len(seen)) <= lastWord {
		return ErrNonCanonical
	}
	seen[0] |= 1
	for _, word := range seen[:lastWord] {
		if word != ^uint64(0) {
			return ErrNonCanonical
		}
	}
	lastBit := uint64(count) & wordRoundingMask
	want := (uint64(1) << (lastBit + 1)) - 1
	if seen[lastWord]&want != want {
		return ErrNonCanonical
	}
	return nil
}

// verifyBoolVectorBytes checks that every byte in vector is zero or one using SWAR
// 32-byte and 8-byte loops followed by a scalar byte tail.
//
// Takes vector ([]byte) which supplies the wire Boolean vector bytes.
//
// Returns uint32 which holds the zero-based index of the first invalid byte, or zero.
// Returns bool which is true when every byte is zero or one.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows vector claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:terminates claim=P-CODEGEN-DET
//rocq:ensures len(vector) == 0 ==> result.1 claim=P-CODEGEN-DET
//rocq:ensures result.1 == (forall index in [0, len(vector)): old(vector[index]) <= 1) claim=P-CODEGEN-DET
func verifyBoolVectorBytes(vector []byte) (uint32, bool) {
	var index uint32
	//rocq:decreases len(vector)
	for len(vector) >= verifyBoolGroupBytes {
		word0 := binary.LittleEndian.Uint64(vector[:wordSize])
		word1 := binary.LittleEndian.Uint64(vector[wordSize : 2*wordSize])
		word2 := binary.LittleEndian.Uint64(vector[2*wordSize : verifyThirdItem*wordSize])
		word3 := binary.LittleEndian.Uint64(vector[verifyThirdItem*wordSize : verifyBoolGroupBytes])
		if (word0|word1|word2|word3)&verifyNonBoolBits != 0 {
			break
		}
		vector = vector[verifyBoolGroupBytes:]
		index += verifyBoolGroupBytes
	}
	//rocq:decreases len(vector)
	for len(vector) >= wordSize {
		if binary.LittleEndian.Uint64(vector[:wordSize])&verifyNonBoolBits != 0 {
			break
		}
		vector = vector[wordSize:]
		index += wordSize
	}
	//rocq:decreases len(vector)
	for ; len(vector) > 0; index++ {
		if vector[0] > 1 {
			return index, false
		}
		vector = vector[1:]
	}
	return 0, true
}

// validateOwnedSliceRange decodes and checks an 8-byte slice descriptor without
// diagnostic pointer side effects.
//
// Takes raw8 ([]byte) which supplies the eight little-endian bytes of the slice field.
// Takes targetCount (uint32) which gives the element count of the target section.
// Takes maxSliceLength (uint32) which caps the element count of one collection.
// Takes cursor (uint64) which holds the next unused target entry.
// Takes strict (bool) which requires exact cursor alignment when true. A zero cursor
// with compatible ordering allows every start and represents an omitted cursor.
//
// Returns start (uint32) which gives the zero-based first element index.
// Returns count (uint32) which gives the number of elements in the slice.
// Returns err (error) which reports the first bounds, limit or ownership violation.
//
//rocq:inline callers=CheckOwnedSliceRange claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows raw8 claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures len(raw8) < verifySliceFieldWidth ==> result.2 != nil claim=P-CODEGEN-DET
//rocq:ensures result.2 == nil && result.1 == 0 ==> result.0 == 0 claim=P-CODEGEN-DET
//rocq:ensures result.2 == nil && result.1 > 0 ==> uint64(result.0) + uint64(result.1) <= uint64(targetCount) && result.1 <= maxSliceLength claim=P-CODEGEN-DET
func validateOwnedSliceRange(
	raw8 []byte,
	targetCount, maxSliceLength uint32,
	cursor uint64,
	strict bool,
) (start, count uint32, err error) {
	if len(raw8) < verifySliceFieldWidth {
		return 0, 0, ErrBoundsViolation
	}
	start, count = binary.LittleEndian.Uint32(raw8), binary.LittleEndian.Uint32(raw8[verifyRefWidth:])
	if count == 0 {
		if start != 0 {
			return 0, 0, ErrNonCanonical
		}
	} else {
		if uint64(start)+uint64(count) > uint64(targetCount) {
			return 0, 0, ErrBoundsViolation
		}
		if count > maxSliceLength {
			return 0, 0, ErrLimitExceeded
		}
		if ownedEntryOutOfOrder(uint64(start), cursor, strict) {
			return 0, 0, ErrNonCanonical
		}
	}
	return start, count, nil
}

// ownedSliceErrorMessage selects the diagnostic message for a slice range error.
//
// Takes err (error) which is the sentinel error from validateOwnedSliceRange.
// Takes emptyRange (bool) which reports whether count was zero.
//
// Returns string which describes the violation.
func ownedSliceErrorMessage(err error, emptyRange bool) string {
	if errors.Is(err, ErrLimitExceeded) {
		return "collection length exceeds limit"
	}
	if errors.Is(err, ErrNonCanonical) {
		if emptyRange {
			return "empty slice has non-zero start"
		}
		return "aliased or out-of-order slice reference"
	}
	return verifySliceOOBMessage
}

// validateOwnedRef checks a one-based owned record reference against targetCount and
// cursor ordering.
//
// Takes reference (uint32) which holds the one-based target record reference.
// Takes targetCount (uint32) which gives the record count of the target section.
// Takes cursor (uint64) which holds the next unused target record.
// Takes hasCursor (bool) which enables cursor ordering checks when true.
// Takes optional (bool) which permits a zero reference when true.
// Takes strict (bool) which requires exact sequential order when true.
//
// Returns error which reports a missing required reference, an out-of-bounds reference or
// an out-of-order owned claim.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures reference == 0 && optional ==> result == nil claim=P-CODEGEN-DET
//rocq:ensures reference == 0 && !optional ==> result != nil claim=P-CODEGEN-DET
//rocq:ensures reference > targetCount ==> result != nil claim=P-CODEGEN-DET
//rocq:proof rocq/proofs/wire/validateOwnedRef.v#validateOwnedRef_contract
func validateOwnedRef(
	reference, targetCount uint32,
	cursor uint64,
	hasCursor, optional, strict bool,
) error {
	if reference == 0 {
		if !optional {
			return ErrInvalidValue
		}
		return nil
	}
	if reference > targetCount {
		return ErrBoundsViolation
	}
	if hasCursor && ownedEntryOutOfOrder(uint64(reference-1), cursor, strict) {
		return ErrNonCanonical
	}
	return nil
}

// ownedRefErrorMessage selects the diagnostic message for an owned reference error.
//
// Takes err (error) which is the sentinel error from validateOwnedRef.
//
// Returns string which describes the violation.
func ownedRefErrorMessage(err error) string {
	if errors.Is(err, ErrInvalidValue) {
		return verifyRequiredRefZeroMessage
	}
	if errors.Is(err, ErrBoundsViolation) {
		return verifyRecordRefOOBMessage
	}
	return "non-sequential owned reference"
}

// validateSharedRef checks a one-based shared record reference and reports whether the
// caller should advance its first-seen cursor.
//
// Takes reference (uint32) which holds the one-based target record reference.
// Takes targetCount (uint32) which gives the record count of the target section.
// Takes cursor (uint64) which holds the next first-seen shared index.
// Takes hasCursor (bool) which enables strict first-seen checks when true.
// Takes optional (bool) which permits a zero reference when true.
// Takes strict (bool) which enforces canonical encounter order when true.
//
// Returns bool which is true when cursor should be incremented by one.
// Returns error which reports a missing required, out-of-bounds or out-of-order
// reference.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures reference == 0 && optional ==> !result.0 && result.1 == nil claim=P-CODEGEN-DET
//rocq:ensures reference == 0 && !optional ==> !result.0 && result.1 != nil claim=P-CODEGEN-DET
//rocq:ensures reference > targetCount ==> !result.0 && result.1 != nil claim=P-CODEGEN-DET
//rocq:proof rocq/proofs/wire/validateSharedRef.v#validateSharedRef_contract
func validateSharedRef(
	reference, targetCount uint32,
	cursor uint64,
	hasCursor, optional, strict bool,
) (bool, error) {
	if reference == 0 {
		if !optional {
			return false, ErrInvalidValue
		}
		return false, nil
	}
	if reference > targetCount {
		return false, ErrBoundsViolation
	}
	if hasCursor && strict {
		index := uint64(reference - 1)
		if index > cursor {
			return false, ErrNonCanonical
		}
		return index == cursor, nil
	}
	return false, nil
}

// sharedRefErrorMessage selects the diagnostic message for a shared reference error.
//
// Takes err (error) which is the sentinel error from validateSharedRef.
//
// Returns string which describes the violation.
func sharedRefErrorMessage(err error) string {
	if errors.Is(err, ErrInvalidValue) {
		return verifyRequiredRefZeroMessage
	}
	if errors.Is(err, ErrBoundsViolation) {
		return verifyRecordRefOOBMessage
	}
	return "shared reference out of canonical order"
}

// validateStringRef checks a one-based string slab reference and marks it in seen.
//
// Takes reference (uint32) which holds the string slab reference (zero for empty).
// Takes stringCount (uint32) which gives the number of entries in the string slab.
// Takes seen ([]uint64) which records referenced string indices when non-nil.
//
// Returns error which is ErrBoundsViolation when reference exceeds stringCount.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:borrows seen claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures reference <= stringCount ==> result == nil claim=P-CODEGEN-DET
//rocq:ensures reference > stringCount ==> result != nil claim=P-CODEGEN-DET
//rocq:proof rocq/proofs/wire/validateStringRef.v#validateStringRef_contract
func validateStringRef(reference, stringCount uint32, seen []uint64) error {
	if reference > stringCount {
		return ErrBoundsViolation
	}
	if seen != nil {
		word := reference >> verifyBitsetShift
		if uint64(word) < uint64(len(seen)) {
			seen[word] |= uint64(1) << (reference & verifyBitsetMask)
		}
	}
	return nil
}

// validateBlobRef checks a one-based blob slab reference against blobCount and cursor.
//
// Takes reference (uint32) which holds the blob slab reference (zero for empty).
// Takes blobCount (uint32) which gives the number of entries in the blob slab.
// Takes cursor (uint64) which holds the next unused blob entry.
// Takes hasCursor (bool) which enables cursor ordering checks when true.
// Takes strict (bool) which requires exact sequential order when true.
//
// Returns error which reports an out-of-bounds or non-sequential blob reference.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:no-narrowing claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures reference == 0 ==> result == nil claim=P-CODEGEN-DET
//rocq:ensures reference > blobCount ==> result != nil claim=P-CODEGEN-DET
//rocq:proof rocq/proofs/wire/validateBlobRef.v#validateBlobRef_contract
func validateBlobRef(reference, blobCount uint32, cursor uint64, hasCursor, strict bool) error {
	if reference == 0 {
		return nil
	}
	if reference > blobCount {
		return ErrBoundsViolation
	}
	if hasCursor && ownedEntryOutOfOrder(uint64(reference-1), cursor, strict) {
		return ErrNonCanonical
	}
	return nil
}
