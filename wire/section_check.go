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

// CheckSectionDescriptor validates one directory entry without reading section bytes or
// padding.
//
// The check rejects unsupported flags first, then an invalid ID, misaligned placement or
// a section beyond the frame. Strict mode rejects empty sections before the kind-specific
// checks. Table and vector lengths use the full 64-bit product of count and stride.
//
// Takes descriptor (SectionDescriptor) which holds the decoded entry.
// Takes cursor (uint64) which marks the end of the previous section or the directory.
// Takes minimumID (uint32) which gives the lowest ID after earlier entries.
// Takes totalLength (uint64) which counts the bytes of the whole frame.
// Takes limits (*VerifyLimits) which must point to normalised verification limits.
// Takes totalRecords (*uint64) which must point to the running count of records and
// vector elements, updated on success.
//
// Returns error which is ErrUnsupportedFlags, ErrInvalidDirectory, ErrBoundsViolation,
// ErrLimitExceeded or ErrNonCanonical for the first violation.
//
//rocq:allocates 0 claim=P-WIRE-DIR
//rocq:no-narrowing claim=P-WIRE-DIR
//rocq:requires limits != nil && totalRecords != nil claim=P-WIRE-DIR
func CheckSectionDescriptor(descriptor SectionDescriptor, cursor uint64, minimumID uint32, totalLength uint64, limits *VerifyLimits, totalRecords *uint64) error {
	if limits == nil || totalRecords == nil {
		return ErrInvalidValue
	}
	if !validSectionFlags(descriptor.Kind, descriptor.Flags) {
		return ErrUnsupportedFlags
	}
	check := directoryCheck{
		limits: limits, diagnostic: nil, totalRecords: totalRecords,
		directoryEntry: descriptorEntry(descriptor),
	}
	if check.id == SectionIDReservedMax || uint32(check.id) < minimumID {
		return ErrInvalidDirectory
	}
	if _, inBounds := validateSectionBoundsCore(cursor, check.offset, check.byteLength, totalLength); !inBounds {
		if check.offset != Align8(cursor) || check.offset > totalLength {
			return ErrInvalidDirectory
		}
		return ErrBoundsViolation
	}
	if limits.Mode == VerifyStrictCanonical && check.recordCount == 0 {
		return ErrNonCanonical
	}
	if check.tableShapeFits() {
		return nil
	}
	return check.shape()
}

// descriptorEntry widens a decoded descriptor into the fields the directory checks use.
//
// Tables and vectors take their length from the full 64-bit product of count and stride,
// as when OpenDirectory reads the raw entry.
//
// Takes descriptor (SectionDescriptor) which holds the decoded entry.
//
// Returns directoryEntry which holds the widened fields.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-DIR
func descriptorEntry(descriptor SectionDescriptor) directoryEntry {
	entry := directoryEntry{
		offset: uint64(descriptor.ByteOffset), byteLength: uint64(descriptor.ByteLength),
		recordCount: descriptor.RecordCount, recordStride: descriptor.RecordStride,
		id: descriptor.ID, kind: descriptor.Kind, flags: descriptor.Flags,
	}
	if descriptor.Kind == SectionKindRecordTable || descriptor.Kind == SectionKindFixedVector {
		entry.byteLength = uint64(descriptor.RecordCount) * uint64(descriptor.RecordStride)
	}
	return entry
}
