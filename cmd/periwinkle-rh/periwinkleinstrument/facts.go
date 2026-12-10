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

package periwinkleinstrument

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"strings"
	"unicode/utf8"

	"piko.sh/safedisk"
	"rocqhopper.sh/rocqhopper/kit/fact"
)

const (
	// WireLayoutFactKey is the fact key read by periwinkle.wire-layout.
	WireLayoutFactKey = "wire-layout"

	// SchemaCorpusFactKey is the fact key read by periwinkle.schema-corpus.
	SchemaCorpusFactKey = "schema-corpus"

	// LineageCorpusFactKey is the fact key read by periwinkle.lineage-oracle.
	LineageCorpusFactKey = "lineage-corpus"

	// GeneratedBudgetsFactKey is the fact key read by periwinkle.generated-code.
	GeneratedBudgetsFactKey = "generated-budgets"

	// wireLayoutFactSchema identifies the wire-layout JSON format.
	wireLayoutFactSchema = "periwinkle-rh.wire-layout/1"

	// schemaCorpusFactSchema identifies the schema-corpus JSON format.
	schemaCorpusFactSchema = "periwinkle-rh.schema-corpus/1"

	// lineageCorpusFactSchema names the JSON schema for lineage facts.
	lineageCorpusFactSchema = "periwinkle-rh.lineage-corpus/1"

	// generatedBudgetsFactSchema identifies the generated package fact format.
	generatedBudgetsFactSchema = "periwinkle-rh.generated-budgets/1"
)

var (
	// ErrInvalidRevision reports a missing, blank, oversized or malformed reviewed revision.
	ErrInvalidRevision = errors.New("invalid reviewed revision")
)

// WireLayoutFact records the reviewed Periwinkle v1 wire-format invariants and module
// boundaries checked by periwinkle.wire-layout.
type WireLayoutFact struct {
	// SectionKinds maps wire section kind names to their byte codes.
	SectionKinds map[string]uint8 `json:"section_kinds"`

	// SectionIDs maps reserved section names to their identifiers.
	SectionIDs map[string]uint16 `json:"section_ids"`

	// Reviewed identifies the revision used for the baseline.
	Reviewed string `json:"reviewed"`

	// Schema identifies the JSON format and version.
	Schema string `json:"schema"`

	// RecordedBy identifies the command that produced the fact.
	RecordedBy string `json:"recorded_by,omitempty"`

	// Magic stores the wire signature.
	Magic string `json:"magic"`

	// AllowedUnsafeFiles lists files permitted to import unsafe.
	AllowedUnsafeFiles []string `json:"allowed_unsafe_files"`

	// Packages lists the packages examined.
	Packages []string `json:"packages"`

	// StdlibOnlyPackages lists packages restricted to standard library imports.
	StdlibOnlyPackages []string `json:"stdlib_only_packages"`

	// AlignMask masks the bits below the required alignment.
	AlignMask uint64 `json:"align_mask"`

	// MaxWireBytesV1 sets the largest v1 wire buffer in bytes.
	MaxWireBytesV1 uint64 `json:"max_wire_bytes_v1"`

	// HeaderSize records the header length in bytes.
	HeaderSize int `json:"header_size"`

	// ShortHeaderSize records the short header length in bytes.
	ShortHeaderSize int `json:"short_header_size"`

	// SectionDescSize records the length of a section descriptor in bytes.
	SectionDescSize int `json:"section_desc_size"`

	// WordSize records the wire alignment in bytes.
	WordSize int `json:"word_size"`

	// FormatVersionV1 identifies the v1 format in the header.
	FormatVersionV1 uint16 `json:"format_version_v1"`

	// FlagHasChecksum identifies the header bit that enables checksum validation.
	FlagHasChecksum uint16 `json:"flag_has_checksum"`

	// FlagCompactRoot identifies the header bit for an implicit root table.
	FlagCompactRoot uint16 `json:"flag_compact_root"`

	// FlagShortHeader identifies the header bit for a short header.
	FlagShortHeader uint16 `json:"flag_short_header"`

	// SectionFlagOffsets16 identifies the section bit for 16-bit slab offsets.
	SectionFlagOffsets16 uint8 `json:"section_flag_offsets16"`
}

// CorpusEntry records the metadata and generated code digest for one schema.
type CorpusEntry struct {
	// File names the schema fixture.
	File string `json:"file"`

	// SchemaName records the declared schema name.
	SchemaName string `json:"schema_name"`

	// PackageName records the target Go package.
	PackageName string `json:"package_name"`

	// RootRecord names the root record type.
	RootRecord string `json:"root_record"`

	// Fingerprint stores the hexadecimal schema fingerprint.
	Fingerprint string `json:"fingerprint"`

	// GeneratedSHA256 records the digest of sorted output names and contents.
	GeneratedSHA256 string `json:"generated_sha256"`

	// CompatibilityID identifies compatible schema revisions.
	CompatibilityID uint64 `json:"compatibility_id"`

	// SectionCount counts resolved sections.
	SectionCount int `json:"section_count"`

	// GeneratedFiles counts generated files.
	GeneratedFiles int `json:"generated_files"`

	// RootSectionID identifies the root record section.
	RootSectionID uint16 `json:"root_section_id"`
}

// SchemaCorpusFact records the reviewed schema corpus baseline checked by
// periwinkle.schema-corpus.
type SchemaCorpusFact struct {
	// Schema identifies the JSON format and version.
	Schema string `json:"schema"`

	// Reviewed identifies the revision used for the baseline.
	Reviewed string `json:"reviewed"`

	// RecordedBy identifies the command that produced the fact.
	RecordedBy string `json:"recorded_by,omitempty"`

	// Entries lists the results for individual schema fixtures.
	Entries []CorpusEntry `json:"entries"`
}

// LineageRevisionRecord pins one revision's fingerprint and compatibility ID.
type LineageRevisionRecord struct {
	// Fingerprint stores the hexadecimal schema fingerprint.
	Fingerprint string `json:"fingerprint"`

	// CompatibilityID identifies compatible schema revisions.
	CompatibilityID uint64 `json:"compatibility_id"`

	// Version identifies a revision in the lineage.
	Version uint32 `json:"version"`
}

// LineageCorpusFact records the reviewed lineage oracle baseline checked by
// periwinkle.lineage-oracle.
type LineageCorpusFact struct {
	// Schema identifies the JSON format and version.
	Schema string `json:"schema"`

	// Reviewed identifies the revision used for the baseline.
	Reviewed string `json:"reviewed"`

	// RecordedBy identifies the command that produced the fact.
	RecordedBy string `json:"recorded_by,omitempty"`

	// GeneratedSHA256 records the digest of sorted output names and contents.
	GeneratedSHA256 string `json:"generated_sha256"`

	// Revisions lists fingerprints and compatibility IDs in revision order.
	Revisions []LineageRevisionRecord `json:"revisions"`

	// GeneratedFiles counts generated files.
	GeneratedFiles int `json:"generated_files"`

	// NegativeControls counts the breaking changes and revision gaps checked.
	NegativeControls int `json:"negative_controls"`
}

// GeneratedBudgetsFact records package counts and hashes of generated files.
type GeneratedBudgetsFact struct {
	// Schema identifies the JSON format and version.
	Schema string `json:"schema"`

	// Reviewed identifies the revision used for the baseline.
	Reviewed string `json:"reviewed"`

	// RecordedBy identifies the command that produced the fact.
	RecordedBy string `json:"recorded_by,omitempty"`

	// Packages lists the packages examined.
	Packages []StagedPackage `json:"packages"`

	// TotalFiles counts generated files across all staged packages.
	TotalFiles int `json:"total_files"`
}

// AllBaselines groups every reviewed Periwinkle baseline fact derived from a tree.
type AllBaselines struct {
	// WireLayout holds the wire constants and package restrictions.
	WireLayout *WireLayoutFact

	// SchemaCorpus holds the results for the schema fixtures.
	SchemaCorpus *SchemaCorpusFact

	// LineageCorpus holds the revision and compatibility results.
	LineageCorpus *LineageCorpusFact

	// GeneratedBudgets holds the staged package counts and digests.
	GeneratedBudgets *GeneratedBudgetsFact
}

// EncodeWireLayoutFact serialises baseline as indented JSON with a trailing newline.
//
// Takes baseline (*WireLayoutFact) which supplies the reviewed fact.
//
// Returns []byte which contains indented JSON followed by a newline.
// Returns error which reports a serialisation failure or excessive fact size.
func EncodeWireLayoutFact(baseline *WireLayoutFact) ([]byte, error) {
	return encodeFactJSON(WireLayoutFactKey, baseline)
}

// EncodeSchemaCorpusFact serialises baseline as indented JSON with a trailing newline.
//
// Takes baseline (*SchemaCorpusFact) which supplies the reviewed fact.
//
// Returns []byte which contains indented JSON followed by a newline.
// Returns error which reports a serialisation failure or excessive fact size.
func EncodeSchemaCorpusFact(baseline *SchemaCorpusFact) ([]byte, error) {
	return encodeFactJSON(SchemaCorpusFactKey, baseline)
}

// EncodeLineageCorpusFact serialises baseline as indented JSON with a trailing newline.
//
// Takes baseline (*LineageCorpusFact) which supplies the reviewed fact.
//
// Returns []byte which contains indented JSON followed by a newline.
// Returns error which reports a serialisation failure or excessive fact size.
func EncodeLineageCorpusFact(baseline *LineageCorpusFact) ([]byte, error) {
	return encodeFactJSON(LineageCorpusFactKey, baseline)
}

// EncodeGeneratedBudgetsFact serialises baseline as indented JSON with a trailing
// newline.
//
// Takes baseline (*GeneratedBudgetsFact) which supplies the reviewed fact.
//
// Returns []byte which contains indented JSON followed by a newline.
// Returns error which reports a serialisation failure or excessive fact size.
func EncodeGeneratedBudgetsFact(baseline *GeneratedBudgetsFact) ([]byte, error) {
	return encodeFactJSON(GeneratedBudgetsFactKey, baseline)
}

// ReadWireLayoutRevision reads the review label and original bytes of the wire fact.
//
// Takes root (safedisk.Sandbox) which confines access to the facts directory.
// Takes path (string) which names the wire layout fact within root.
//
// Returns string which identifies the recorded revision.
// Returns []byte which contains the exact bytes to compare with the regenerated fact.
// Returns error which reports a read failure, invalid fact or invalid revision.
func ReadWireLayoutRevision(root safedisk.Sandbox, path string) (string, []byte, error) {
	data, err := ReadRegular(root, path, MaxFactBytes)
	if err != nil {
		return "", nil, err
	}
	layout, err := decodeWireLayoutFact(data)
	if err != nil {
		return "", nil, err
	}
	if layout == nil || len(layout.Reviewed) > maxMetadataBytes || strings.TrimSpace(layout.Reviewed) == "" {
		return "", nil, ErrInvalidRevision
	}
	return layout.Reviewed, data, nil
}

// RecordBaselines derives the reviewed facts and stops on cancellation.
//
// Takes root (string) which identifies the Periwinkle source tree.
// Takes reviewed (string) which identifies the reviewed revision or selects Git HEAD when
// empty.
// Takes recordedBy (string) which identifies the command to record in the fact.
//
// Returns *AllBaselines which contains the four reviewed facts.
// Returns error which reports a failure to derive the baseline, and wraps
// ErrRevisionUnavailable when reviewed is empty and Git HEAD cannot be read.
func RecordBaselines(ctx context.Context, root, reviewed, recordedBy string) (*AllBaselines, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if len(reviewed) > maxMetadataBytes || !utf8.ValidString(reviewed) {
		return nil, fmt.Errorf("%w: %w: invalid fact metadata", ErrInvalidRevision, errBudget)
	}
	if len(recordedBy) > maxMetadataBytes || !utf8.ValidString(recordedBy) {
		return nil, fmt.Errorf("%w: invalid fact metadata", errBudget)
	}
	if reviewed != "" && strings.TrimSpace(reviewed) == "" {
		return nil, ErrInvalidRevision
	}
	layout, err := locate(root)
	if err != nil {
		return nil, err
	}
	reviewed, err = reviewedRevision(layout, reviewed)
	if err != nil {
		return nil, err
	}
	if recordedBy == "" {
		recordedBy = "periwinkle-rh record-facts"
	}
	wireFact, err := buildWireLayoutFact(ctx, layout, reviewed, recordedBy)
	if err != nil {
		return nil, err
	}
	corpusFact, err := buildSchemaCorpusFact(ctx, layout, reviewed, recordedBy)
	if err != nil {
		return nil, err
	}
	lineageFact, err := buildLineageCorpusFact(ctx, reviewed, recordedBy)
	if err != nil {
		return nil, err
	}
	budgetsFact, err := buildGeneratedBudgetsFact(ctx, layout, reviewed, recordedBy)
	if err != nil {
		return nil, err
	}
	return &AllBaselines{
		WireLayout:       wireFact,
		SchemaCorpus:     corpusFact,
		LineageCorpus:    lineageFact,
		GeneratedBudgets: budgetsFact,
	}, nil
}

// wireLayoutFactSpec declares the reviewed wire-layout fact for periwinkle.wire-layout.
//
// Returns fact.Spec which describes the key and format of the optional baseline.
func wireLayoutFactSpec() fact.Spec {
	return fact.Spec{
		Key:      WireLayoutFactKey,
		Summary:  "reviewed Periwinkle v1 wire constants, unsafe confinement, and package boundaries",
		Format:   fact.FormatOpaque,
		Default:  nil,
		Required: false,
		Multi:    false,
	}
}

// schemaCorpusFactSpec declares the reviewed corpus fact for periwinkle.schema-corpus.
//
// Returns fact.Spec which describes the key and format of the optional baseline.
func schemaCorpusFactSpec() fact.Spec {
	return fact.Spec{
		Key:      SchemaCorpusFactKey,
		Summary:  "reviewed schema metadata and hashes of generated Go files",
		Format:   fact.FormatOpaque,
		Default:  nil,
		Required: false,
		Multi:    false,
	}
}

// lineageCorpusFactSpec declares the reviewed lineage fact for periwinkle.lineage-oracle.
//
// Returns fact.Spec which describes the key and format of the optional baseline.
func lineageCorpusFactSpec() fact.Spec {
	return fact.Spec{
		Key:      LineageCorpusFactKey,
		Summary:  "reviewed lineage digests, compatibility IDs and hash of the generated code",
		Format:   fact.FormatOpaque,
		Default:  nil,
		Required: false,
		Multi:    false,
	}
}

// generatedBudgetsFactSpec declares the reviewed generated-budgets fact.
//
// Returns fact.Spec which describes the key and format of the optional baseline.
func generatedBudgetsFactSpec() fact.Spec {
	return fact.Spec{
		Key:      GeneratedBudgetsFactKey,
		Summary:  "reviewed package counts and hashes of generated files",
		Format:   fact.FormatOpaque,
		Default:  nil,
		Required: false,
		Multi:    false,
	}
}

// reviewedRevision gives the revision to record, reading Git HEAD when none was given.
//
// Takes layout (*treeLayout) which locates the source tree.
// Takes reviewed (string) which is the revision given by the caller, or empty.
//
// Returns string which is the revision to record.
// Returns error which wraps ErrRevisionUnavailable when reviewed is empty and Git HEAD
// cannot be read.
func reviewedRevision(layout *treeLayout, reviewed string) (string, error) {
	if reviewed != "" {
		return reviewed, nil
	}
	revision, err := gitRevision(layout.Root)
	if err != nil {
		return "", fmt.Errorf("%w; pass the reviewed revision explicitly", err)
	}
	return revision, nil
}

// encodeFactJSON marshals value as indented JSON with a trailing newline.
//
// Takes key (string) which identifies the fact within the instrument.
// Takes value (T) which holds the fact to serialise.
//
// Returns []byte which contains indented JSON followed by a newline.
// Returns error which reports a serialisation failure or excessive fact size.
func encodeFactJSON[T any](key string, value T) ([]byte, error) {
	encoded, err := json.MarshalIndent(value, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("encode %s fact: %w", key, err)
	}
	if len(encoded) >= MaxFactBytes {
		return nil, fmt.Errorf("%w: %s fact", errBudget, key)
	}
	return append(encoded, '\n'), nil
}

// decodeFactJSON parses an optional opaque JSON fact and checks its schema tag.
//
// Takes data ([]byte) which contains the encoded fact or is nil when absent.
// Takes key (string) which identifies the fact within the instrument.
// Takes wantSchema (string) which gives the required schema identifier.
// Takes getSchema (func(*T) string) which extracts the schema identifier from the decoded
// fact.
//
// Returns *T which contains the decoded fact or is nil for an absent fact.
// Returns error which reports invalid JSON, an excessive size or a schema mismatch.
func decodeFactJSON[T any](
	data []byte,
	key string,
	wantSchema string,
	getSchema func(*T) string,
) (*T, error) {
	if data == nil {
		return nil, nil
	}
	if len(data) > MaxFactBytes {
		return nil, fmt.Errorf("%w: %s fact", errBudget, key)
	}
	if !utf8.Valid(data) || !json.Valid(data) {
		return nil, fmt.Errorf("invalid %s fact JSON", key)
	}
	var parsed T
	decoder := json.NewDecoder(bytes.NewReader(data))
	decoder.DisallowUnknownFields()
	if err := decoder.Decode(&parsed); err != nil {
		return nil, fmt.Errorf("decode %s fact: %w", key, err)
	}
	if actual := getSchema(&parsed); actual != wantSchema {
		return nil, fmt.Errorf("%s fact has schema %q, want %q", key, actual, wantSchema)
	}
	return &parsed, nil
}

// decodeWireLayoutFact parses an optional opaque wire-layout fact from data.
//
// Takes data ([]byte) which contains the encoded fact or is nil when absent.
//
// Returns *WireLayoutFact which contains the decoded fact or is nil for an absent fact.
// Returns error which reports invalid JSON, an excessive size or a schema mismatch.
func decodeWireLayoutFact(data []byte) (*WireLayoutFact, error) {
	return decodeFactJSON(data, WireLayoutFactKey, wireLayoutFactSchema, func(decodedFact *WireLayoutFact) string {
		return decodedFact.Schema
	})
}

// decodeSchemaCorpusFact parses an optional opaque schema-corpus fact from data.
//
// Takes data ([]byte) which contains the encoded fact or is nil when absent.
//
// Returns *SchemaCorpusFact which contains the decoded fact or is nil for an absent fact.
// Returns error which reports invalid JSON, an excessive size or a schema mismatch.
func decodeSchemaCorpusFact(data []byte) (*SchemaCorpusFact, error) {
	return decodeFactJSON(data, SchemaCorpusFactKey, schemaCorpusFactSchema, func(decodedFact *SchemaCorpusFact) string {
		return decodedFact.Schema
	})
}

// decodeLineageCorpusFact parses an optional opaque lineage-corpus fact from data.
//
// Takes data ([]byte) which contains the encoded fact or is nil when absent.
//
// Returns *LineageCorpusFact which contains the decoded fact or is nil for an absent
// fact.
// Returns error which reports invalid JSON, an excessive size or a schema mismatch.
func decodeLineageCorpusFact(data []byte) (*LineageCorpusFact, error) {
	return decodeFactJSON(data, LineageCorpusFactKey, lineageCorpusFactSchema, func(decodedFact *LineageCorpusFact) string {
		return decodedFact.Schema
	})
}

// decodeGeneratedBudgetsFact parses an optional opaque generated-budgets fact from data.
//
// Takes data ([]byte) which contains the encoded fact or is nil when absent.
//
// Returns *GeneratedBudgetsFact which contains the decoded fact or is nil for an absent
// fact.
// Returns error which reports invalid JSON, an excessive size or a schema mismatch.
func decodeGeneratedBudgetsFact(data []byte) (*GeneratedBudgetsFact, error) {
	return decodeFactJSON(data, GeneratedBudgetsFactKey, generatedBudgetsFactSchema, func(decodedFact *GeneratedBudgetsFact) string {
		return decodedFact.Schema
	})
}

// opaqueFactBytes returns the bytes of an optional opaque fact, or nil when absent.
//
// Takes facts (map[string]fact.Resolved) which maps fact keys to their resolved contents.
// Takes key (string) which identifies the fact within the instrument.
//
// Returns []byte which contains the original bytes or is nil only when the fact is
// absent.
func opaqueFactBytes(facts map[string]fact.Resolved, key string) []byte {
	resolved, ok := facts[key]
	if !ok {
		return nil
	}
	if resolved.Bytes == nil {
		return []byte{}
	}
	return resolved.Bytes
}
