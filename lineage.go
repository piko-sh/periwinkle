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
	"cmp"
	"context"
	"errors"
	"fmt"
	"slices"

	"piko.sh/periwinkle/internal/codegen"
	"piko.sh/periwinkle/internal/compatibility"
	"piko.sh/periwinkle/internal/schema"
)

const (
	// DefaultMaxLineageRevisions limits a lineage to 64 revisions by default.
	DefaultMaxLineageRevisions = schema.DefaultMaxLineageRevisions
)

var (
	// ErrNilLineage reports a nil lineage.
	ErrNilLineage = errors.New("periwinkle: lineage is nil")

	// ErrEmptyLineage reports a lineage with no revisions.
	ErrEmptyLineage = codegen.ErrEmptyLineage

	// ErrTooManyRevisions reports a lineage over the configured revision limit.
	ErrTooManyRevisions = codegen.ErrTooManyRevisions

	// ErrInvalidRevisionVersion reports a revision numbered zero.
	ErrInvalidRevisionVersion = errors.New("periwinkle: lineage revision version must be positive")

	// ErrDuplicateRevisionVersion reports a repeated revision number.
	ErrDuplicateRevisionVersion = errors.New("periwinkle: duplicate lineage revision version")

	// ErrNonContiguousRevision reports a gap between successive revision numbers.
	ErrNonContiguousRevision = errors.New("periwinkle: lineage revisions must be contiguous")
)

// LineageRevision pairs a positive major revision number with its parsed Schema.
type LineageRevision struct {
	// Schema points to the parsed schema for this revision.
	Schema *Schema

	// Version identifies the revision by a positive number.
	Version uint32
}

// Lineage holds immutable schema revisions that callers can read concurrently.
type Lineage struct {
	// name stores the schema name from the latest revision.
	name string

	// packageName stores the package name from the latest revision.
	packageName string

	// inspect shares one lazy JSON inspection cache per revision schema across the handles
	// returned by Latest and Revisions.
	inspect map[*schema.Schema]*schemaInspectState

	// revisions holds the immutable schemas in ascending version order.
	revisions []schema.LineageRevision

	// maxRevisions caps the number of revisions in one lineage.
	maxRevisions int
}

// NewLineage snapshots the supplied schemas in ascending version order.
//
// Versions may start above one but must be consecutive. NewLineage checks the revision
// count first, then checks each schema and version in input order. It checks for
// duplicates and gaps in version order without changing the input. Use VetLineage to
// check schema identities and declarations.
//
// Takes revisions ([]LineageRevision) which lists the schemas and their positive version
// numbers.
// Takes options (...LineageOption) which configure the revision limit.
//
// Returns *Lineage which holds the ordered snapshot on success.
// Returns error which identifies an empty or oversized lineage, a missing schema, or
// invalid revision numbers.
func NewLineage(revisions []LineageRevision, options ...LineageOption) (*Lineage, error) {
	maxRevisions := applyLineageOptions(options)
	if len(revisions) == 0 {
		return nil, ErrEmptyLineage
	}
	if len(revisions) > maxRevisions {
		return nil, fmt.Errorf("%w: got %d, max %d", ErrTooManyRevisions, len(revisions), maxRevisions)
	}

	ordered := make([]schema.LineageRevision, len(revisions))
	inspect := make(map[*schema.Schema]*schemaInspectState, len(revisions))
	for index, revision := range revisions {
		if revision.Schema == nil || revision.Schema.definition == nil {
			return nil, fmt.Errorf("%w: revision index %d", ErrNilSchema, index)
		}
		if revision.Version == 0 {
			return nil, fmt.Errorf("%w: revision index %d has version 0", ErrInvalidRevisionVersion, index)
		}
		ordered[index] = schema.LineageRevision{Version: revision.Version, Schema: revision.Schema.definition}
		state := revision.Schema.inspect
		if state == nil {
			state = newSchemaInspectState()
		}
		inspect[revision.Schema.definition] = state
	}

	slices.SortFunc(ordered, func(left, right schema.LineageRevision) int {
		return cmp.Compare(left.Version, right.Version)
	})
	for index := 1; index < len(ordered); index++ {
		previous := ordered[index-1].Version
		current := ordered[index].Version
		if current == previous {
			return nil, fmt.Errorf("%w: V%d", ErrDuplicateRevisionVersion, current)
		}
		if current != previous+1 {
			return nil, fmt.Errorf(
				"%w: missing V%d between V%d and V%d",
				ErrNonContiguousRevision,
				previous+1,
				previous,
				current,
			)
		}
	}

	latest := ordered[len(ordered)-1].Schema
	return &Lineage{
		inspect:      inspect,
		revisions:    ordered,
		name:         latest.Name,
		packageName:  latest.Package,
		maxRevisions: maxRevisions,
	}, nil
}

// Name returns the schema name of the latest revision.
//
// Returns string which contains the schema name or is empty for a nil receiver.
func (l *Lineage) Name() string {
	if l == nil {
		return ""
	}
	return l.name
}

// Package returns the target package of the latest revision.
//
// Returns string which contains the target package or is empty for a nil receiver.
func (l *Lineage) Package() string {
	if l == nil {
		return ""
	}
	return l.packageName
}

// Latest selects the newest revision without exposing the stored schema handle.
//
// Returns LineageRevision which holds a fresh schema handle or is zero for an empty
// lineage.
// Returns bool which reports whether a revision was found.
func (l *Lineage) Latest() (LineageRevision, bool) {
	if l == nil || len(l.revisions) == 0 {
		return LineageRevision{}, false
	}
	revision := l.revisions[len(l.revisions)-1]
	return LineageRevision{Schema: l.schemaHandle(revision.Schema), Version: revision.Version}, true
}

// Revisions copies the revisions and their schema handles in ascending version order.
//
// Returns []LineageRevision which contains independent handles or is nil for an empty
// lineage.
func (l *Lineage) Revisions() []LineageRevision {
	if l == nil || len(l.revisions) == 0 {
		return nil
	}
	result := make([]LineageRevision, len(l.revisions))
	for index, revision := range l.revisions {
		result[index] = LineageRevision{Schema: l.schemaHandle(revision.Schema), Version: revision.Version}
	}
	return result
}

// schemaHandle wraps a stored revision schema in a new handle that shares the revision's
// immutable JSON inspection cache.
//
// Takes definition (*schema.Schema) which is one of the stored revision schemas.
//
// Returns *Schema which is a new handle for definition.
func (l *Lineage) schemaHandle(definition *schema.Schema) *Schema {
	state := l.inspect[definition]
	if state == nil {
		state = newSchemaInspectState()
	}
	return &Schema{definition: definition, inspect: state}
}

// LineageOption configures resource limits enforced by NewLineage.
type LineageOption func(*lineageConfig)

// lineageConfig holds evaluated options for NewLineage.
type lineageConfig struct {
	// maxRevisions caps the number of revisions in one lineage.
	maxRevisions int
}

// WithMaxRevisions sets the maximum number of revisions permitted in one Lineage.
//
// Takes limit (int) which restores the default when non-positive.
//
// Returns LineageOption which applies the setting.
func WithMaxRevisions(limit int) LineageOption {
	return func(configuration *lineageConfig) {
		configuration.maxRevisions = limit
	}
}

// VetLineage checks each revision and the relationships between revisions.
//
// A nil or empty lineage yields one error diagnostic with code P060. A check that cannot
// finish yields one error diagnostic with code P000.
//
// Takes lineage (*Lineage) which supplies the ordered revisions.
// Takes options (...GenerateOption) which select the checks described by
// VetLineageContext.
//
// Returns []Diagnostic which lists the findings or is nil when none were reported.
func VetLineage(lineage *Lineage, options ...GenerateOption) []Diagnostic {
	diagnostics, err := VetLineageContext(context.Background(), lineage, options...)
	if err != nil {
		return []Diagnostic{failureDiagnostic(err, schema.CodeLineageInvalid)}
	}
	return diagnostics
}

// VetLineageContext checks all revisions for schema and lineage errors.
//
// WithPackageOverride lets revisions declare different package names. WithEmitJSONInspect
// includes JSON helper names in collision checks. WithEmitDigest adds the logical digest
// checks P095 and P096. Other generation options have no effect on vetting.
//
// Takes lineage (*Lineage) which supplies the ordered revisions.
// Takes options (...GenerateOption) which select the package, JSON and digest checks.
//
// Returns []Diagnostic which lists the findings or is nil when none were reported.
// Returns error which is ErrNilLineage for a nil lineage, ErrEmptyLineage for an empty
// lineage, or reports cancellation and its cause.
func VetLineageContext(ctx context.Context, lineage *Lineage, options ...GenerateOption) ([]Diagnostic, error) {
	if err := checkLineage(lineage); err != nil {
		return nil, err
	}
	generationOptions := applyGenerateOptions(options)
	return vetLineageWithOptions(ctx, lineage, generationOptions.PackageOverride, generationOptions.EmitJSONInspect, generationOptions.EmitDigest)
}

// GenerateLineage validates a lineage and generates one Go package for its revisions.
//
// Takes lineage (*Lineage) which supplies the ordered revisions.
// Takes options (...GenerateOption) which configure generation and output limits.
//
// Returns []GeneratedFile which owns its source buffers or is nil on failure.
// Returns error which is ErrNilLineage for a nil lineage, a *VetError for semantic errors
// or the cause of a generation failure.
func GenerateLineage(lineage *Lineage, options ...GenerateOption) ([]GeneratedFile, error) {
	return GenerateLineageContext(context.Background(), lineage, options...)
}

// GenerateLineageContext validates a lineage and generates one Go package for its
// revisions.
//
// Takes lineage (*Lineage) which supplies the ordered revisions.
// Takes options (...GenerateOption) which configure generation and output limits.
//
// Returns []GeneratedFile which owns its source buffers or is nil on failure.
// Returns error which is ErrNilLineage for a nil lineage, ErrEmptyLineage for an empty
// lineage or a *VetError when a revision fails validation, or reports generation failure
// or cancellation.
func GenerateLineageContext(ctx context.Context, lineage *Lineage, options ...GenerateOption) ([]GeneratedFile, error) {
	result, err := GenerateLineageWithDiagnosticsContext(ctx, lineage, options...)
	if err != nil {
		return nil, err
	}
	return result.Files, nil
}

// GenerateLineageWithDiagnostics validates a lineage once and returns generated Go files
// alongside any non-error diagnostics such as warnings.
//
// Takes lineage (*Lineage) which supplies the ordered revisions.
// Takes options (...GenerateOption) which configure generation and output limits.
//
// Returns GenerateResult which holds the generated files and any warnings on success.
// Returns error which is ErrNilLineage for a nil lineage, ErrEmptyLineage for an empty
// lineage, a *VetError when validation fails or reports generation failure.
func GenerateLineageWithDiagnostics(lineage *Lineage, options ...GenerateOption) (GenerateResult, error) {
	return GenerateLineageWithDiagnosticsContext(context.Background(), lineage, options...)
}

// GenerateLineageWithDiagnosticsContext validates a lineage once and returns generated Go
// files alongside any non-error diagnostics such as warnings.
//
// Takes lineage (*Lineage) which supplies the ordered revisions.
// Takes options (...GenerateOption) which configure generation and output limits.
//
// Returns GenerateResult which holds the generated files and any warnings on success.
// Returns error which is ErrNilLineage for a nil lineage, ErrEmptyLineage for an empty
// lineage, a *VetError when validation fails or reports generation failure or
// cancellation.
func GenerateLineageWithDiagnosticsContext(ctx context.Context, lineage *Lineage, options ...GenerateOption) (GenerateResult, error) {
	if err := checkLineage(lineage); err != nil {
		return GenerateResult{Files: nil, Diagnostics: nil}, err
	}
	generationOptions := applyGenerateOptions(options)
	if err := checkGeneratorVersion(generationOptions.GeneratorVersion); err != nil {
		return GenerateResult{Files: nil, Diagnostics: nil}, err
	}
	generationOptions.MaxRevisions = lineage.maxRevisions
	diagnostics, err := vetLineageWithOptions(ctx, lineage, generationOptions.PackageOverride, generationOptions.EmitJSONInspect, generationOptions.EmitDigest)
	if err != nil {
		return GenerateResult{Files: nil, Diagnostics: nil}, err
	}
	if hasErrorDiagnostic(diagnostics) {
		return GenerateResult{Files: nil, Diagnostics: nil}, &VetError{Diagnostics: diagnostics}
	}
	internalFiles, err := codegen.GenerateLineageContext(ctx, lineage.revisions, generationOptions)
	if err != nil {
		return GenerateResult{Files: nil, Diagnostics: nil}, generationError(err)
	}
	return GenerateResult{
		Files:       generatedFiles(internalFiles),
		Diagnostics: diagnostics,
	}, nil
}

// checkLineage rejects nil and empty lineages.
//
// Takes lineage (*Lineage) which supplies the ordered revisions.
//
// Returns error which is ErrNilLineage for nil, ErrEmptyLineage for no revisions or nil
// otherwise.
func checkLineage(lineage *Lineage) error {
	if lineage == nil {
		return ErrNilLineage
	}
	if len(lineage.revisions) == 0 {
		return ErrEmptyLineage
	}
	return nil
}

// vetLineageWithOptions checks a lineage against the requested package and helper names.
//
// Takes lineage (*Lineage) which supplies the ordered revisions.
// Takes packageOverride (string) which replaces the declared package name when non-empty.
// Takes emitJSONInspect (bool) which includes JSON helper names in collision checks when
// true.
// Takes emitDigest (bool) which enables the logical digest checks P095 and P096.
//
// Returns []Diagnostic which lists errors and warnings from all revisions.
// Returns error which reports cancellation and its cause.
func vetLineageWithOptions(
	ctx context.Context, lineage *Lineage,
	packageOverride string,
	emitJSONInspect bool,
	emitDigest bool,
) ([]Diagnostic, error) {
	vetOptions := []compatibility.LineageVetOption{
		compatibility.WithMaxLineageRevisions(lineage.maxRevisions),
		compatibility.WithLineagePackageOverride(packageOverride),
		compatibility.WithLineageEmitJSONInspect(emitJSONInspect),
		compatibility.WithLineageEmitDigest(emitDigest),
	}
	diagnostics, err := compatibility.VetLineageContext(ctx, lineage.revisions, vetOptions...)
	if err != nil {
		return nil, fmt.Errorf("vet lineage: %w", err)
	}
	return convertDiagnostics(diagnostics), nil
}

// applyLineageOptions resolves the configured revision limit.
//
// Takes options ([]LineageOption) which lists the settings in application order.
//
// Returns int which gives the maximum permitted revision count.
func applyLineageOptions(options []LineageOption) int {
	configuration := lineageConfig{
		maxRevisions: DefaultMaxLineageRevisions,
	}
	for _, option := range options {
		if option != nil {
			option(&configuration)
		}
	}
	if configuration.maxRevisions <= 0 {
		return DefaultMaxLineageRevisions
	}
	return configuration.maxRevisions
}
