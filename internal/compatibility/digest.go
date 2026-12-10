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

package compatibility

import (
	"context"
	"fmt"
	"math"

	"piko.sh/periwinkle/internal/schema"
)

// digestFieldUse records the field that held a logical digest ID in a lineage revision.
type digestFieldUse struct {
	// name stores the field name.
	name string

	// shape names the digest node of the field's type.
	shape string

	// revision identifies the last revision to use the ID.
	revision uint32
}

// lineageDigestState tracks logical digest IDs and field names across revisions.
type lineageDigestState struct {
	// used maps a record name and an ID to the field that last held the ID.
	used map[string]map[uint64]digestFieldUse

	// named maps a record name and a field name to the field's last ID.
	named map[string]map[string]uint64

	// diagnostics collects the findings after any earlier lineage findings.
	diagnostics []schema.Diagnostic

	// limit sets the number of findings to retain before detecting an overflow.
	limit int
}

// full reports whether the findings already exceed the retained limit.
//
// Returns bool which is true once later findings would be discarded.
func (s *lineageDigestState) full() bool {
	return len(s.diagnostics) > s.limit
}

// checkRecord checks a record against earlier revisions and updates its field history.
//
// Takes revision (schema.LineageRevision) which holds the record.
// Takes record (*schema.RecordDeclaration) which declares the fields.
func (s *lineageDigestState) checkRecord(revision schema.LineageRevision, record *schema.RecordDeclaration) {
	uses := s.used[record.Name]
	if uses == nil {
		uses = make(map[uint64]digestFieldUse)
		s.used[record.Name] = uses
	}
	names := s.named[record.Name]
	if names == nil {
		names = make(map[string]uint64)
		s.named[record.Name] = names
	}
	identifiers := schema.FieldDigestIDs(record)
	for index := range record.Fields {
		if s.full() {
			return
		}
		field := &record.Fields[index]
		identifier := identifiers[index]
		current := digestFieldUse{
			name:     field.Name,
			shape:    schema.DigestNodeShape(revision.Schema, &field.Type, field.RawIEEE754),
			revision: revision.Version,
		}
		if previous, seen := uses[identifier]; seen {
			if message := digestReuseProblem(record.Name, identifier, previous, current, field.RenamedFrom); message != "" {
				s.report(field, schema.SeverityError, message)
			}
		}
		if previous, seen := names[field.Name]; seen && previous != identifier {
			s.report(field, schema.SeverityWarning, fmt.Sprintf(
				"field %s.%s in revision %d moved from logical digest ID %d to %d, which changes the digest of every value that sets it; "+
					"pin @field_id(%d) to keep it",
				record.Name, field.Name, revision.Version, previous, identifier, previous,
			))
		}
		uses[identifier] = current
		names[field.Name] = identifier
		if field.RenamedFrom != "" {
			names[field.RenamedFrom] = identifier
		}
	}
}

// report adds a P095 diagnostic.
//
// Takes field (*schema.FieldDeclaration) which locates the finding.
// Takes severity (schema.Severity) which separates errors from warnings.
// Takes message (string) which describes the finding.
func (s *lineageDigestState) report(field *schema.FieldDeclaration, severity schema.Severity, message string) {
	s.diagnostics = append(s.diagnostics, schema.Diagnostic{
		Code:     schema.CodeDigestIdentity,
		Message:  message,
		Position: field.Position,
		Severity: severity,
	})
}

// VetDigest reports P096 for deprecated fields with nonzero defaults.
//
// Writers leave deprecated fields as zero bytes. An older reader can then hash a zero
// where the newer reader omits the field, giving different digests for the same frame.
//
// Takes definition (*schema.Schema) which supplies the records.
//
// Returns []schema.Diagnostic which lists findings in declaration order or is nil for a
// nil schema.
func VetDigest(definition *schema.Schema) []schema.Diagnostic {
	return appendDeprecatedDefaults(nil, definition, math.MaxInt)
}

// checkRecordDigestIDs reports P095 when two fields in one record share a logical digest
// ID.
//
// Takes state (*vetState) which holds the schema indices and collects diagnostics.
// Takes record (*schema.RecordDeclaration) which declares the fields.
func checkRecordDigestIDs(state *vetState, record *schema.RecordDeclaration) {
	identifiers := schema.FieldDigestIDs(record)
	owners := make(map[uint64]string, len(identifiers))
	for index, identifier := range identifiers {
		field := &record.Fields[index]
		if owner, taken := owners[identifier]; taken {
			state.add(
				schema.CodeDigestIdentity,
				field.Position,
				fmt.Sprintf("fields %s.%s and %s.%s share logical digest ID %d; give each field its own @field_id", record.Name, owner, record.Name, field.Name, identifier),
			)
			continue
		}
		owners[identifier] = field.Name
	}
}

// appendDeprecatedDefaults appends P096 findings until diagnostics holds more than limit
// entries.
//
// Takes diagnostics ([]schema.Diagnostic) which holds earlier findings.
// Takes definition (*schema.Schema) which supplies the records, or is nil.
// Takes limit (int) which stops the scan once exceeded.
//
// Returns []schema.Diagnostic which holds diagnostics and the new findings.
func appendDeprecatedDefaults(diagnostics []schema.Diagnostic, definition *schema.Schema, limit int) []schema.Diagnostic {
	if definition == nil {
		return diagnostics
	}
	for index := range definition.Records {
		record := &definition.Records[index]
		for fieldIndex := range record.Fields {
			if len(diagnostics) > limit {
				return diagnostics
			}
			field := &record.Fields[fieldIndex]
			if !field.Deprecated || isZeroDefault(definition, field) {
				continue
			}
			diagnostics = append(diagnostics, schema.Diagnostic{
				Code: schema.CodeDigestDeprecatedDefault,
				Message: fmt.Sprintf(
					"deprecated field %s.%s has a nonzero default; readers of older revisions would see zero and compute a different digest",
					record.Name, field.Name,
				),
				Position: field.Position,
				Severity: schema.SeverityError,
			})
		}
	}
	return diagnostics
}

// isZeroDefault checks whether a field has no default or a zero default.
//
// Floating-point defaults must have all bits clear, so negative zero fails the check. An
// enum default must name a member whose numeric value is zero.
//
// Takes definition (*schema.Schema) which declares enum members.
// Takes field (*schema.FieldDeclaration) which declares the default.
//
// Returns bool which reports whether the default passes the check.
func isZeroDefault(definition *schema.Schema, field *schema.FieldDeclaration) bool {
	literal := field.Default
	switch literal.Kind {
	case schema.DefaultNone:
		return true
	case schema.DefaultBool:
		return !literal.BoolValue
	case schema.DefaultInt:
		return literal.IntValue == 0
	case schema.DefaultUint:
		return literal.UintValue == 0
	case schema.DefaultFloat:
		return math.Float64bits(literal.FloatValue) == 0
	case schema.DefaultString:
		return literal.StringValue == ""
	case schema.DefaultEnum:
		for index := range definition.Enums {
			declaration := &definition.Enums[index]
			if declaration.Name != field.Type.Name {
				continue
			}
			for _, member := range declaration.Values {
				if member.Name == literal.EnumValue {
					return member.Value == 0
				}
			}
		}
		return false
	}
	return false
}

// checkLineageDigests checks digest identity and deprecated defaults across revisions.
//
// Both checks stop after the first finding beyond the limit. Cancellation is checked
// before each revision.
//
// Takes revisions ([]schema.LineageRevision) which lists the revisions oldest first.
// Takes diagnostics ([]schema.Diagnostic) which holds earlier lineage findings.
// Takes limit (int) which caps the retained findings.
//
// Returns []schema.Diagnostic which holds diagnostics and the new findings.
// Returns error which reports cancellation and its cause.
func checkLineageDigests(ctx context.Context, revisions []schema.LineageRevision, diagnostics []schema.Diagnostic, limit int) ([]schema.Diagnostic, error) {
	diagnostics, err := checkLineageDigestIdentity(ctx, revisions, diagnostics, limit)
	if err != nil {
		return nil, err
	}
	for _, revision := range revisions {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		diagnostics = appendDeprecatedDefaults(diagnostics, revision.Schema, limit)
	}
	return diagnostics, nil
}

// checkLineageDigestIdentity checks logical digest IDs across revisions of each user
// record.
//
// P095 rejects a change in node shape or a rename without @renamed_from naming the
// previous field. These checks still apply when an ID skips a revision. A field that
// keeps its name but changes ID triggers a warning because the change affects digests
// that include the field.
//
// Takes revisions ([]schema.LineageRevision) which lists the revisions oldest first.
// Takes diagnostics ([]schema.Diagnostic) which holds earlier lineage findings.
// Takes limit (int) which stops the checks once diagnostics holds more entries.
//
// Returns []schema.Diagnostic which holds diagnostics and the new findings.
// Returns error which reports cancellation and its cause.
func checkLineageDigestIdentity(ctx context.Context, revisions []schema.LineageRevision, diagnostics []schema.Diagnostic, limit int) ([]schema.Diagnostic, error) {
	state := lineageDigestState{
		used:        make(map[string]map[uint64]digestFieldUse),
		named:       make(map[string]map[string]uint64),
		diagnostics: diagnostics,
		limit:       limit,
	}
	for _, revision := range revisions {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		if revision.Schema == nil {
			continue
		}
		for index := range revision.Schema.Records {
			if state.full() {
				return state.diagnostics, nil
			}
			if record := &revision.Schema.Records[index]; !record.Synthetic {
				state.checkRecord(revision, record)
			}
		}
	}
	return state.diagnostics, nil
}

// digestReuseProblem describes an invalid reuse of a logical digest ID.
//
// Takes record (string) which names the record.
// Takes identifier (uint64) which is the field ID.
// Takes previous (digestFieldUse) which describes the earlier use of the ID.
// Takes current (digestFieldUse) which describes the field in the later revision.
// Takes renamedFrom (string) which is the field's @renamed_from argument.
//
// Returns string which is empty when the use is valid.
func digestReuseProblem(record string, identifier uint64, previous, current digestFieldUse, renamedFrom string) string {
	if previous.shape != current.shape {
		return fmt.Sprintf(
			"field %s.%s in revision %d reuses logical digest ID %d of %s.%s from revision %d with a different value kind (%s, was %s); give it a new @field_id",
			record, current.name, current.revision, identifier, record, previous.name, previous.revision, current.shape, previous.shape,
		)
	}
	if previous.name != current.name && renamedFrom != previous.name {
		return fmt.Sprintf(
			"field %s.%s in revision %d reuses logical digest ID %d of %s.%s from revision %d; "+
				"add @renamed_from(%s) if it is the same field, or give it a new @field_id",
			record, current.name, current.revision, identifier, record, previous.name, previous.revision, previous.name,
		)
	}
	return ""
}
