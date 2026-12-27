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

package periwinkle

import (
	"bytes"
	"errors"
	"fmt"
	"math"
	"sync"

	"piko.sh/periwinkle/internal/codegen"
	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

const (
	// jsonEnvelopeClose closes the top-level JSON inspection object.
	jsonEnvelopeClose = '}'

	// jsonDefaultRevision labels single-schema frames in JSON inspection envelopes.
	jsonDefaultRevision = "V1"

	// inspectStackSections bounds the stack-allocated SectionMeta array for runtime inspect.
	inspectStackSections = 32

	// MaxInspectSaltBytes limits the salt length for inspection and Schema.Identity.
	MaxInspectSaltBytes = 1024
)

var (
	// ErrInspectSaltTooLong reports a salt longer than MaxInspectSaltBytes.
	ErrInspectSaltTooLong = errors.New("periwinkle: inspect salt exceeds maximum length")
)

// SchemaIdentity holds the expected header fields for a schema and salt.
type SchemaIdentity struct {
	// CompatibilityID identifies compatible schema revisions.
	CompatibilityID uint64

	// Fingerprint identifies the exact schema in a full header.
	Fingerprint [FingerprintSize]byte
}

// InspectOption configures runtime JSON inspection.
type InspectOption func(*inspectConfig)

// inspectConfig stores the options for one JSON inspection.
type inspectConfig struct {
	// salt holds a copy of the encoder's fingerprint salt.
	salt []byte

	// saltTooLong reports whether the last salt exceeded MaxInspectSaltBytes.
	saltTooLong bool
}

// WithInspectSalt sets the fingerprint salt for InspectJSON and AppendInspectJSON.
//
// Inspection uses the last salt supplied. An empty salt selects the unsalted identity. A
// salt longer than MaxInspectSaltBytes makes inspection fail with ErrInspectSaltTooLong.
//
// Takes salt ([]byte) which must match the bytes passed to wire.WithFingerprintSalt.
//
// Returns InspectOption which stores a copy of the salt if it fits.
//
//rocq:inline claim=P-PERF-INLINE
func WithInspectSalt(salt []byte) InspectOption {
	if len(salt) > MaxInspectSaltBytes {
		return func(configuration *inspectConfig) {
			configuration.salt = nil
			configuration.saltTooLong = true
		}
	}
	copied := bytes.Clone(salt)
	return func(configuration *inspectConfig) {
		configuration.salt = copied
		configuration.saltTooLong = false
	}
}

// inspectRootEntry maps one @root record's SectionID to its directory slot and JSON
// index.
type inspectRootEntry struct {
	// sectionID is the wire section identifier of this root record.
	sectionID uint16

	// slot is the directory slot index in sectionSpecs.
	slot uint16

	// jsonIndex is the index in jsonSchema.Records.
	jsonIndex uint16

	// recursive reports whether this root participates in a cyclic component.
	recursive bool
}

// schemaInspectState lazily caches immutable runtime inspection descriptors for one
// Schema.
type schemaInspectState struct {
	// err holds any schema resolution error captured during cache initialisation.
	err error

	// sectionSpecs holds prebuilt wire.SectionSpec descriptors in ascending SectionID order.
	sectionSpecs []wire.SectionSpec

	// roots holds the declared @root lookup entries without allocating per call.
	roots []inspectRootEntry

	// vectors lists each slice target section whose elements need value checks.
	vectors []inspectVectorTarget

	// jsonSchema holds the immutable runtime wire.JSONSchema for AppendInspectJSON.
	jsonSchema wire.JSONSchema

	// once guards one-time initialisation of the cached fields.
	once sync.Once

	// stringSlot holds the directory slot of StringSlab, or -1 if unused.
	stringSlot int

	// blobSlot holds the directory slot of BlobSlab, or -1 if unused.
	blobSlot int
}

// ensureBuilt builds the immutable runtime inspection tables for definition once.
//
// Takes definition (*schema.Schema) which supplies the resolved schema layout.
//
//rocq:requires self != nil && definition != nil claim=P-INSPECT-JSON
func (c *schemaInspectState) ensureBuilt(definition *schema.Schema) {
	c.once.Do(func() {
		jsonSchema, recordIndices, err := codegen.BuildJSONSchema(definition, "")
		if err != nil {
			c.err = fmt.Errorf("build JSON schema: %w", err)
			return
		}
		c.jsonSchema = jsonSchema
		c.sectionSpecs = codegen.BuildSectionSpecs(definition)
		rootRecords := definition.RootRecords()
		c.roots = make([]inspectRootEntry, 0, len(rootRecords))
		for _, root := range rootRecords {
			if jsonIndex, ok := recordIndices[root.Name]; ok {
				c.roots = append(c.roots, inspectRootEntry{
					sectionID: root.SectionID,
					slot:      root.Slot,
					jsonIndex: jsonIndex,
					recursive: root.InCyclicSCC,
				})
			}
		}
		c.vectors = buildInspectVectorTargets(&c.jsonSchema)
		c.stringSlot = -1
		if section, ok := definition.SectionByID(wire.SectionIDStringSlab); ok {
			c.stringSlot = int(section.Slot)
		}
		c.blobSlot = -1
		if section, ok := definition.SectionByID(wire.SectionIDBlobSlab); ok {
			c.blobSlot = int(section.Slot)
		}
	})
}

// findRoot looks up the cached @root entry matching rootSectionID.
//
// Takes rootSectionID (uint16) which identifies the root section from the frame header.
//
// Returns inspectRootEntry which holds the root's slot and JSON record index.
// Returns bool which reports whether a declared root matched.
//
//rocq:requires self != nil claim=P-INSPECT-JSON
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:inline callers=openInspectFrame claim=P-PERF-INLINE
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
func (c *schemaInspectState) findRoot(rootSectionID uint16) (inspectRootEntry, bool) {
	for _, entry := range c.roots {
		if entry.sectionID == rootSectionID {
			return entry, true
		}
	}
	return inspectRootEntry{}, false
}

// inspectSlab holds verified slab slices and metadata for runtime JSON rendering.
type inspectSlab struct {
	// offsets holds the slab offset table bytes.
	offsets []byte

	// data holds the slab payload bytes.
	data []byte

	// count holds the number of entries in the slab.
	count uint32

	// offsets16 reports whether the slab uses 16-bit offsets.
	offsets16 bool
}

// Identity computes the compatibility ID and fingerprint for a schema and salt.
//
// The result matches the generated New<Root>Identity function for the same salt.
//
// Takes salt ([]byte) which selects the unsalted identity when empty.
//
// Returns SchemaIdentity which holds the expected header fields.
// Returns error which is ErrNilSchema for a nil or uninitialised schema or wraps
// ErrInspectSaltTooLong for a salt longer than MaxInspectSaltBytes.
//
//rocq:ensures len(salt) > MaxInspectSaltBytes ==> result.1 != nil claim=P-INSPECT-JSON
func (s *Schema) Identity(salt []byte) (SchemaIdentity, error) {
	if s == nil || s.definition == nil {
		return SchemaIdentity{CompatibilityID: 0, Fingerprint: [FingerprintSize]byte{}}, ErrNilSchema
	}
	if len(salt) > MaxInspectSaltBytes {
		return SchemaIdentity{CompatibilityID: 0, Fingerprint: [FingerprintSize]byte{}},
			fmt.Errorf("%w: limit %d bytes", ErrInspectSaltTooLong, MaxInspectSaltBytes)
	}
	fingerprint, compatibilityID := schemaIdentity(s.definition, salt)
	return SchemaIdentity{CompatibilityID: compatibilityID, Fingerprint: fingerprint}, nil
}

// JSONSchema builds the runtime wire.JSONSchema descriptor for s.
//
// Callers can pass the result to wire.AppendJSONFromSchema or
// wire.AppendJSONRecordFromSchema to render verified frames without generating or
// compiling Go code.
//
// Returns wire.JSONSchema which describes every record, struct, union and enum in s.
// Returns error which is ErrNilSchema for a nil schema or reports an unresolved layout.
//
//rocq:ensures self == nil ==> result.1 != nil claim=P-INSPECT-JSON
func (s *Schema) JSONSchema() (wire.JSONSchema, error) {
	if s == nil || s.definition == nil {
		return wire.JSONSchema{}, ErrNilSchema
	}
	jsonSchema, _, err := codegen.BuildJSONSchema(s.definition, "")
	if err != nil {
		return wire.JSONSchema{}, fmt.Errorf("build JSON schema: %w", err)
	}
	return jsonSchema, nil
}

// InspectJSON checks a frame against parsedSchema and renders its root as JSON.
//
// Inspection checks the header, directory and slabs before validating record rows and
// vector elements. It checks booleans, enums, references, union tags, ranges, presence
// bits and padding. Strict mode rejects unknown values of open enums.
//
// For dynamic values, inspection also checks ownership, map key order, canonical floats
// and time offsets. Use a generated verifier for strict ordering of owned and shared
// references, frame-wide blob order and canonical float bits in records.
//
// A mismatched schema identity or salt causes wire.ErrSchemaMismatch. Inspection rejects
// an oversized salt with ErrInspectSaltTooLong before reading the frame.
//
// Takes parsedSchema (*Schema) which supplies the resolved schema layout and identity.
// Takes frame ([]byte) which holds the PWK1 frame bytes.
// Takes limits (*wire.VerifyLimits) which selects the verification policy, or nil for the
// standard defaults.
// Takes maxJSONBytes (int) which caps the output or selects wire.DefaultMaxJSONBytes when
// non-positive.
// Takes options (...InspectOption) which configure inspection, including WithInspectSalt.
//
// Returns []byte which holds the JSON envelope, or nil on error.
// Returns error which reports a schema, salt, frame or JSON rendering failure.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-INSPECT-JSON
func InspectJSON(parsedSchema *Schema, frame []byte, limits *wire.VerifyLimits, maxJSONBytes int, options ...InspectOption) ([]byte, error) {
	return AppendInspectJSON(nil, parsedSchema, frame, limits, maxJSONBytes, options...)
}

// AppendInspectJSON appends the JSON envelope produced by InspectJSON to destination.
//
// Only the appended bytes count towards maxJSONBytes. The result may reuse the backing
// array of destination. Keep that storage separate from the frame bytes.
//
// Takes destination ([]byte) which supplies the output prefix.
// Takes parsedSchema (*Schema) which supplies the resolved schema layout and identity.
// Takes frame ([]byte) which holds the PWK1 frame bytes.
// Takes limits (*wire.VerifyLimits) which selects the verification policy, or nil for the
// standard defaults.
// Takes maxJSONBytes (int) which caps appended bytes or selects wire.DefaultMaxJSONBytes
// when non-positive.
// Takes options (...InspectOption) which configure inspection, including WithInspectSalt.
//
// Returns []byte which holds the prefix and JSON envelope, or nil on error.
// Returns error which reports the same schema, salt, frame and limit failures as
// InspectJSON.
//
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-INSPECT-JSON
//rocq:ensures result.1 == nil ==> len(result.0) >= len(destination) claim=P-INSPECT-JSON
//rocq:ensures result.1 == nil && maxJSONBytes > 0 ==> len(result.0) - len(destination) <= maxJSONBytes claim=P-INSPECT-JSON
func AppendInspectJSON(
	destination []byte,
	parsedSchema *Schema,
	frame []byte,
	limits *wire.VerifyLimits,
	maxJSONBytes int,
	options ...InspectOption,
) ([]byte, error) {
	if parsedSchema == nil || parsedSchema.definition == nil {
		return nil, ErrNilSchema
	}
	var salt []byte
	if len(options) > 0 {
		var err error
		salt, err = resolveInspectSalt(options)
		if err != nil {
			return nil, err
		}
	}
	if maxJSONBytes <= 0 {
		maxJSONBytes = wire.DefaultMaxJSONBytes
	}
	state := parsedSchema.inspect
	if state == nil {
		state = newSchemaInspectState()
	}
	state.ensureBuilt(parsedSchema.definition)
	if state.err != nil {
		return nil, state.err
	}
	var fallbackLimits wire.VerifyLimits
	activeLimits := wire.ResolveVerifyLimits(limits, &fallbackLimits)
	var sectionStack [inspectStackSections]wire.SectionMeta
	var sections []wire.SectionMeta
	if len(state.sectionSpecs) <= len(sectionStack) {
		sections = sectionStack[:len(state.sectionSpecs)]
	} else {
		sections = make([]wire.SectionMeta, len(state.sectionSpecs))
	}
	header, root, err := openInspectFrame(parsedSchema.definition, state, frame, activeLimits, salt, sections)
	if err != nil {
		return nil, err
	}
	jsonFrame := wire.JSONFrame{
		Buffer:          frame,
		Sections:        sections,
		StringOffsets:   nil,
		StringData:      nil,
		BlobOffsets:     nil,
		BlobData:        nil,
		StringCount:     0,
		BlobCount:       0,
		StringOffsets16: false,
		BlobOffsets16:   false,
	}
	if err := populateInspectJSONSlabs(state, frame, sections, activeLimits, &jsonFrame); err != nil {
		return nil, err
	}
	if err := verifyInspectValues(parsedSchema.definition, &state.jsonSchema, frame, &jsonFrame, state.vectors, activeLimits); err != nil {
		return nil, err
	}
	return appendInspectEnvelope(destination, state, &jsonFrame, &header, root.jsonIndex, maxJSONBytes, activeLimits.MaxDepth)
}

// resolveInspectSalt applies inspection options and returns the validated salt.
//
// Takes options ([]InspectOption) which configure inspection.
//
// Returns []byte which holds the configured salt, or nil when none was supplied.
// Returns error which wraps ErrInspectSaltTooLong when the salt exceeds MaxInspectSaltBytes.
//
//go:noinline
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-INSPECT-JSON
//rocq:ensures len(result.0) <= MaxInspectSaltBytes claim=P-INSPECT-JSON
func resolveInspectSalt(options []InspectOption) ([]byte, error) {
	var configuration *inspectConfig
	for _, option := range options {
		if option != nil {
			if configuration == nil {
				configuration = &inspectConfig{}
			}
			option(configuration)
		}
	}
	if configuration == nil {
		return nil, nil
	}
	if configuration.saltTooLong {
		return nil, fmt.Errorf("%w: limit %d bytes", ErrInspectSaltTooLong, MaxInspectSaltBytes)
	}
	return configuration.salt, nil
}

// appendInspectEnvelope appends the JSON envelope prefix, the root payload and the
// closing brace while keeping the appended bytes within maxJSONBytes.
//
// Takes destination ([]byte) which receives the appended JSON bytes.
// Takes state (*schemaInspectState) which supplies the runtime JSON schema.
// Takes jsonFrame (*wire.JSONFrame) which supplies the checked frame slices.
// Takes header (*wire.Header) which supplies the envelope identity fields.
// Takes rootIndex (uint16) which indexes the root record in the JSON schema.
// Takes maxJSONBytes (int) which caps the appended bytes and must be positive.
// Takes maxDepth (uint32) which limits traversal depth.
//
// Returns []byte which contains destination followed by the envelope on success.
// Returns error which reports JSON budget, depth or bounds failures.
//
//rocq:requires state != nil && jsonFrame != nil && header != nil claim=P-INSPECT-JSON
//rocq:requires maxJSONBytes > 0 claim=P-INSPECT-JSON
func appendInspectEnvelope(
	destination []byte,
	state *schemaInspectState,
	jsonFrame *wire.JSONFrame,
	header *wire.Header,
	rootIndex uint16,
	maxJSONBytes int,
	maxDepth uint32,
) ([]byte, error) {
	startLength := len(destination)
	maxTotal := math.MaxInt
	if maxJSONBytes <= maxTotal-startLength {
		maxTotal = startLength + maxJSONBytes
	}
	destination = wire.AppendJSONEnvelopePrefix(destination, jsonDefaultRevision, header)
	if len(destination) >= maxTotal {
		return nil, wire.ErrLimitExceeded
	}
	destination, err := wire.AppendJSONFromSchema(&state.jsonSchema, jsonFrame, rootIndex, destination, maxTotal-1, maxDepth)
	if err != nil {
		return nil, err
	}
	if len(destination) >= maxTotal {
		return nil, wire.ErrLimitExceeded
	}
	return append(destination, jsonEnvelopeClose), nil
}

// newSchemaInspectState allocates an empty lazy inspection cache for a Schema.
//
// Returns *schemaInspectState which initialises on first runtime JSON inspection.
//
//rocq:inline callers=AppendInspectJSON claim=P-PERF-INLINE
//rocq:ensures result != nil claim=P-INSPECT-JSON
func newSchemaInspectState() *schemaInspectState {
	return &schemaInspectState{
		err:          nil,
		sectionSpecs: nil,
		roots:        nil,
		vectors:      nil,
		jsonSchema:   wire.JSONSchema{Records: nil, Structs: nil, Unions: nil, Enums: nil, Types: nil},
		once:         sync.Once{},
		stringSlot:   -1,
		blobSlot:     -1,
	}
}

// openInspectFrame checks the header, checksum, schema identity, root section and
// directory in that order.
//
// Takes definition (*schema.Schema) which supplies the expected schema identity.
// Takes state (*schemaInspectState) which supplies cached section specs and root table.
// Takes frame ([]byte) which holds the PWK1 frame bytes.
// Takes activeLimits (*wire.VerifyLimits) which holds normalised verification limits.
// Takes salt ([]byte) which selects the salted identity when non-empty.
// Takes sections ([]wire.SectionMeta) which receives verified section placements by slot.
//
// Returns wire.Header which holds the verified header.
// Returns inspectRootEntry which identifies the matched root record.
// Returns error which reports header, identity, root or directory failures.
//
//rocq:requires definition != nil && state != nil && activeLimits != nil claim=P-INSPECT-JSON
func openInspectFrame(
	definition *schema.Schema,
	state *schemaInspectState,
	frame []byte,
	activeLimits *wire.VerifyLimits,
	salt []byte,
	sections []wire.SectionMeta,
) (wire.Header, inspectRootEntry, error) {
	var header wire.Header
	if err := wire.OpenHeaderNormalisedAndVerifyChecksumInto(frame, activeLimits, &header); err != nil {
		return wire.Header{}, inspectRootEntry{}, err
	}
	if err := checkInspectSchemaIdentity(definition, &header, activeLimits, salt); err != nil {
		return wire.Header{}, inspectRootEntry{}, err
	}
	root, ok := state.findRoot(header.RootSectionID)
	if !ok {
		return wire.Header{}, inspectRootEntry{}, wire.ErrInvalidDirectory
	}
	if err := wire.VerifyDirectory(frame, header.SectionCount, activeLimits, state.sectionSpecs, sections, nil); err != nil {
		return wire.Header{}, inspectRootEntry{}, err
	}
	if int(root.slot) >= len(sections) || !sections[root.slot].Present || sections[root.slot].Count == 0 {
		return wire.Header{}, inspectRootEntry{}, wire.ErrInvalidDirectory
	}
	if !root.recursive && sections[root.slot].Count != 1 {
		return wire.Header{}, inspectRootEntry{}, wire.ErrNonCanonical
	}
	return header, root, nil
}

// checkInspectSchemaIdentity checks the compatibility ID and any required fingerprint.
//
// Strict mode and RequireFingerprint each require a fingerprint match for full headers.
// Short headers carry only the compatibility ID.
//
// Takes definition (*schema.Schema) which supplies the schema identity.
// Takes header (*wire.Header) which supplies the frame's declared identity.
// Takes activeLimits (*wire.VerifyLimits) which selects the fingerprint policy.
// Takes salt ([]byte) which selects the salted identity when non-empty.
//
// Returns error which is wire.ErrSchemaMismatch when a required field differs.
//
//rocq:requires definition != nil && header != nil && activeLimits != nil claim=P-INSPECT-JSON
func checkInspectSchemaIdentity(definition *schema.Schema, header *wire.Header, activeLimits *wire.VerifyLimits, salt []byte) error {
	expectedFingerprint, expectedCompatibility := schemaIdentity(definition, salt)
	if header.SchemaCompatibilityID != expectedCompatibility {
		return wire.ErrSchemaMismatch
	}
	requireFingerprint := activeLimits.Mode == wire.VerifyStrictCanonical || activeLimits.RequireFingerprint
	if requireFingerprint && header.Flags&wire.FlagShortHeader == 0 && header.SchemaFingerprint != expectedFingerprint {
		return wire.ErrSchemaMismatch
	}
	return nil
}

// schemaIdentity computes the expected header fields for a schema and salt.
//
// Takes definition (*schema.Schema) which supplies the schema and lineage.
// Takes salt ([]byte) which selects the salted identity when non-empty.
//
// Returns [FingerprintSize]byte which holds the expected fingerprint.
// Returns uint64 which holds the expected compatibility ID.
//
//rocq:requires definition != nil claim=P-INSPECT-JSON
func schemaIdentity(definition *schema.Schema, salt []byte) ([FingerprintSize]byte, uint64) {
	if len(salt) == 0 {
		return definition.Fingerprint, definition.CompatibilityID
	}
	return wire.SaltedHeaderIDs(definition.CanonicalASTBytes, definition.LineageASTBytes, salt)
}

// populateInspectJSONSlabs verifies string and blob slabs and records their slices on
// destination without letting sections escape.
//
// Takes state (*schemaInspectState) which holds cached string and blob slab slot indices.
// Takes frame ([]byte) which holds the PWK1 frame bytes.
// Takes sections ([]wire.SectionMeta) which holds verified section placements by slot.
// Takes activeLimits (*wire.VerifyLimits) which supplies UTF-8 and entry byte limits.
// Takes destination (*wire.JSONFrame) which receives the verified slab slices.
//
// Returns error which reports string or blob slab verification failures.
//
//rocq:requires state != nil && activeLimits != nil && destination != nil claim=P-INSPECT-JSON
func populateInspectJSONSlabs(
	state *schemaInspectState,
	frame []byte,
	sections []wire.SectionMeta,
	activeLimits *wire.VerifyLimits,
	destination *wire.JSONFrame,
) error {
	stringSlab, err := verifyInspectSlab(state.stringSlot, frame, sections, activeLimits, true)
	if err != nil {
		return err
	}
	blobSlab, err := verifyInspectSlab(state.blobSlot, frame, sections, activeLimits, false)
	if err != nil {
		return err
	}
	destination.StringOffsets = stringSlab.offsets
	destination.StringData = stringSlab.data
	destination.StringCount = stringSlab.count
	destination.StringOffsets16 = stringSlab.offsets16
	destination.BlobOffsets = blobSlab.offsets
	destination.BlobData = blobSlab.data
	destination.BlobCount = blobSlab.count
	destination.BlobOffsets16 = blobSlab.offsets16
	return nil
}

// verifyInspectSlab verifies one slab section and splits its offsets and payload slices.
//
// Takes slot (int) which selects the cached directory slot, or is negative when unused.
// Takes frame ([]byte) which holds the PWK1 frame bytes.
// Takes sections ([]wire.SectionMeta) which holds verified section placements.
// Takes activeLimits (*wire.VerifyLimits) which supplies slab validation limits.
// Takes isString (bool) which verifies a StringSlab when true and a BlobSlab otherwise.
//
// Returns inspectSlab which holds the verified slab slices and entry metadata.
// Returns error which reports slab verification failure.
//
//rocq:requires activeLimits != nil claim=P-INSPECT-JSON
//rocq:ensures slot < 0 || slot >= len(sections) ==> result.1 == nil claim=P-INSPECT-JSON
func verifyInspectSlab(
	slot int,
	frame []byte,
	sections []wire.SectionMeta,
	activeLimits *wire.VerifyLimits,
	isString bool,
) (inspectSlab, error) {
	if slot < 0 || slot >= len(sections) {
		return inspectSlab{offsets: nil, data: nil, count: 0, offsets16: false}, nil
	}
	meta := sections[slot]
	if !meta.Present {
		return inspectSlab{offsets: nil, data: nil, count: 0, offsets16: false}, nil
	}
	end := uint64(meta.Offset) + uint64(meta.ByteLength)
	if end > uint64(len(frame)) {
		return inspectSlab{}, wire.ErrBoundsViolation
	}
	raw := frame[meta.Offset:end]
	var err error
	if isString {
		err = wire.VerifyStringSlab(raw, meta.Count, meta.Flags, activeLimits)
	} else {
		err = wire.VerifyBlobSlab(raw, meta.Count, meta.Flags, activeLimits)
	}
	if err != nil {
		return inspectSlab{offsets: nil, data: nil, count: 0, offsets16: false}, err
	}
	offsets16 := meta.Flags&wire.SectionFlagOffsets16 != 0
	offsetsEnd := slabOffsetsByteLength(meta.Count, offsets16)
	return inspectSlab{
		offsets:   raw[:offsetsEnd],
		data:      raw[offsetsEnd:],
		count:     meta.Count,
		offsets16: offsets16,
	}, nil
}

// slabOffsetsByteLength computes the byte width of a slab's offset table.
//
// Takes count (uint32) which gives the entry count.
// Takes offsets16 (bool) which selects 2-byte offsets instead of 4-byte offsets.
//
// Returns uint64 which gives the byte length of the (count + 1) offsets.
//
//rocq:inline callers=verifyInspectSlab claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-INSPECT-JSON
//rocq:ensures offsets16 ==> result == (uint64(count) + 1) * 2 claim=P-INSPECT-JSON
//rocq:ensures !offsets16 ==> result == (uint64(count) + 1) * 4 claim=P-INSPECT-JSON
func slabOffsetsByteLength(count uint32, offsets16 bool) uint64 {
	const (
		width16 uint64 = 2
		width32 uint64 = 4
	)
	if offsets16 {
		return (uint64(count) + 1) * width16
	}
	return (uint64(count) + 1) * width32
}
