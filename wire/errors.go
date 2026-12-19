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
	"errors"
	"fmt"
	"strconv"
)

// VerifyPhase identifies the verification stage that reported a diagnostic.
type VerifyPhase uint8

const (
	// PhaseHeader checks the header, global limits and directory bounds.
	PhaseHeader VerifyPhase = iota

	// PhaseChecksum validates the optional Castagnoli CRC32C checksum.
	PhaseChecksum

	// PhaseDirectory checks section descriptors, alignment and bounds.
	PhaseDirectory

	// PhaseSlabs validates the sorted UTF-8 StringSlab and sequential BlobSlab.
	PhaseSlabs

	// PhaseRecords validates records, ownership cursors, unions and recursive graphs.
	PhaseRecords

	// PhaseOrphanStrings verifies that every string in StringSlab is referenced.
	PhaseOrphanStrings
)

var (
	// ErrTruncated reports that the input buffer ends before required wire bytes.
	ErrTruncated = errors.New("wire: buffer truncated")

	// ErrLimitExceeded reports that input, output or work exceeds a limit.
	ErrLimitExceeded = errors.New("wire: verification limit exceeded")

	// ErrInvalidMagic reports that bytes 0..3 do not match the PWK1 wire magic.
	ErrInvalidMagic = errors.New("wire: invalid magic bytes")

	// ErrUnsupportedVersion reports an unsupported wire format version number.
	ErrUnsupportedVersion = errors.New("wire: unsupported format version")

	// ErrUnsupportedFlags reports reserved or unknown header or descriptor flag bits.
	ErrUnsupportedFlags = errors.New("wire: unsupported flags")

	// ErrSchemaMismatch reports a schema fingerprint or compatibility ID mismatch.
	ErrSchemaMismatch = errors.New("wire: schema mismatch")

	// ErrChecksumMismatch reports a CRC32C mismatch for the frame.
	ErrChecksumMismatch = errors.New("wire: checksum mismatch")

	// ErrInvalidDirectory reports a malformed, unsorted or inconsistent directory.
	ErrInvalidDirectory = errors.New("wire: invalid section directory")

	// ErrBoundsViolation reports an out-of-range offset, length, count or reference.
	ErrBoundsViolation = errors.New("wire: bounds violation")

	// ErrNonCanonical reports an encoding that violates the canonical wire format.
	ErrNonCanonical = errors.New("wire: non-canonical encoding")

	// ErrInvalidUTF8 reports invalid UTF-8 or a split rune in a string slab.
	ErrInvalidUTF8 = errors.New("wire: invalid UTF-8 string")

	// ErrUnsorted reports duplicate or out-of-order slab or table entries.
	ErrUnsorted = errors.New("wire: entries not strictly sorted")

	// ErrInvalidValue reports an invalid field value or verification mode.
	ErrInvalidValue = errors.New("wire: invalid field value")

	// ErrCycleOrDAGBomb reports a graph cycle or excessive DAG path expansion.
	ErrCycleOrDAGBomb = errors.New("wire: cycle or DAG expansion bomb")

	// ErrNilUpcaster reports a missing lineage upcaster.
	ErrNilUpcaster = errors.New("wire: upcaster is nil")

	// ErrUnhandledRevision reports a nil Match callback for the selected revision.
	ErrUnhandledRevision = errors.New("wire: unhandled schema revision")

	// ErrJSONDepthExceeded wraps ErrLimitExceeded for JSON deeper than MaxJSONDepth.
	ErrJSONDepthExceeded = fmt.Errorf("%w: JSON nesting deeper than MaxJSONDepth", ErrLimitExceeded)

	// errValueStringNotCollected wraps ErrInvalidValue for a dynamic string or map key that
	// CollectValue did not intern before ValueWriter wrote it.
	errValueStringNotCollected = fmt.Errorf("%w: dynamic value string was not collected", ErrInvalidValue)

	// errJSONSlabReference wraps ErrBoundsViolation for a string or blob reference past the
	// end of its slab.
	errJSONSlabReference = fmt.Errorf("%w: string or blob reference outside its slab", ErrBoundsViolation)

	// errJSONUnionTag wraps ErrInvalidValue for a union tag that the schema does not define.
	errJSONUnionTag = fmt.Errorf("%w: unknown union tag", ErrInvalidValue)
)

// String returns the human-readable name of the verification phase.
//
// Returns string which names the verification stage or says "unknown" for an unrecognised
// phase.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-PHASE0
//rocq:ensures len(result) > 0 claim=P-WIRE-PHASE0
func (p VerifyPhase) String() string {
	switch p {
	case PhaseHeader:
		return "header"
	case PhaseChecksum:
		return "checksum"
	case PhaseDirectory:
		return "directory"
	case PhaseSlabs:
		return "slabs"
	case PhaseRecords:
		return "records"
	case PhaseOrphanStrings:
		return "orphan_strings"
	default:
		return "unknown"
	}
}

// InvalidUTF8Error locates the first invalid UTF-8 string in encoder encounter order.
//
// The order follows the frame's record tables, starting with the root. Within a table,
// the encoder visits records in wire order and fields in declaration order. Union slice
// elements follow the table that holds their field. Owned tables in a cyclic DAG are
// filled in rounds.
//
// The error wraps ErrInvalidUTF8. Its message gives the position without quoting the
// rejected string.
type InvalidUTF8Error struct {
	// InternIndex gives the string's one-based position among distinct non-empty strings in
	// encounter order.
	InternIndex uint32

	// Offset is the byte offset of the first invalid byte within the string.
	Offset int

	// Length is the length of the string in bytes.
	Length int
}

// Error describes the rejected string by position without quoting it.
//
// Returns string which names the intern index, the byte offset and the length.
func (e *InvalidUTF8Error) Error() string {
	return ErrInvalidUTF8.Error() + ": interned string " + strconv.FormatUint(uint64(e.InternIndex), 10) +
		" has an invalid byte at offset " + strconv.Itoa(e.Offset) + " of " + strconv.Itoa(e.Length)
}

// Unwrap returns ErrInvalidUTF8 so errors.Is matches the sentinel.
//
// Returns error which is always ErrInvalidUTF8.
func (*InvalidUTF8Error) Unwrap() error {
	return ErrInvalidUTF8
}

// VerifyDiagnostic describes the first verification failure and any known location.
type VerifyDiagnostic struct {
	// Message describes the failed check.
	Message string

	// ByteOffset locates the failure in the frame or is zero when unavailable.
	ByteOffset uint64

	// RecordIndex gives the zero-based record index when the check concerns a record.
	RecordIndex uint32

	// SectionID identifies the affected section when known.
	SectionID uint16

	// Phase identifies the check that reported the failure.
	Phase VerifyPhase
}
