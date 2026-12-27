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
	"bytes"
	"cmp"
	"context"
	"fmt"
	"slices"
	"strings"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// lineageMinimumUpcastRevisions sets the minimum lineage size for upcasting.
	lineageMinimumUpcastRevisions = 2

	// lineageFingerprintBytes sets the byte width of a revision fingerprint.
	lineageFingerprintBytes = 16

	// symbolPrefixExpected starts the generated identity constant names.
	symbolPrefixExpected = "Expected"

	// symbolPrefixEncode starts the generated encode entry point names.
	symbolPrefixEncode = "Encode"

	// symbolPrefixVerify starts the generated verify entry point names.
	symbolPrefixVerify = "Verify"

	// symbolPrefixOpen starts the generated open entry point names.
	symbolPrefixOpen = "Open"

	// symbolLatest names latest-revision generated functions and constants.
	symbolLatest = "Latest"

	// symbolPrefixFind starts the generated exact-key search method names.
	symbolPrefixFind = "Find"

	// symbolPrefixLowerBound starts the generated prefix search method names.
	symbolPrefixLowerBound = "LowerBound"

	// generatedPrivatePrefix starts every unexported package-level name in generated code.
	generatedPrivatePrefix = "pwk"

	// originRootIdentity describes a root identity symbol in collision messages.
	originRootIdentity = " root identity"

	// originEntryPoint describes an entry point symbol in collision messages.
	originEntryPoint = " entry point"
)

// LineageVetOption configures lineage validation limits and codegen overrides.
type LineageVetOption func(*lineageVetConfiguration)

// lineageVetConfiguration stores options evaluated during VetLineage.
type lineageVetConfiguration struct {
	// packageOverride replaces the package name for lineage validation when set.
	packageOverride string

	// maximumRevisions caps the number of lineage revisions.
	maximumRevisions int

	// emitJSONInspect includes JSON inspection helpers in symbol checks.
	emitJSONInspect bool

	// emitDigest enables checks for logical digest IDs and deprecated defaults.
	emitDigest bool
}

// symbolTable tracks Go identifiers in one scope.
type symbolTable struct {
	// code identifies the diagnostic category.
	code string

	// owners maps each generated Go name to its first declaration.
	owners map[string]string

	// diagnostics collects the findings in discovery order.
	diagnostics []schema.Diagnostic

	// limit caps the retained findings before the omission notice is added.
	limit int
}

// declare records identifier as owned by origin and reports collisions.
//
// Takes identifier (string) which identifies the generated Go symbol.
// Takes origin (string) which describes the declaration producing the symbol.
// Takes position (schema.Position) which locates the declaration in the source.
func (t *symbolTable) declare(identifier, origin string, position schema.Position) {
	if len(t.diagnostics) > t.limit {
		return
	}
	if strings.HasPrefix(identifier, generatedPrivatePrefix) {
		t.diagnostics = append(t.diagnostics, schema.Diagnostic{
			Code:     schema.CodeReservedPrefix,
			Message:  fmt.Sprintf("Go identifier %q emitted by %s uses the %q prefix reserved for generated code", identifier, origin, generatedPrivatePrefix),
			Position: position,
			Severity: schema.SeverityError,
		})
		return
	}
	if existing, collision := t.owners[identifier]; collision {
		t.diagnostics = append(t.diagnostics, schema.Diagnostic{
			Code: t.code,
			Message: fmt.Sprintf(
				"Go identifier %q emitted by %s collides with %s",
				identifier,
				origin,
				existing,
			),
			Position: position,
			Severity: schema.SeverityError,
		})
		return
	}
	t.owners[identifier] = origin
}

// WithMaxLineageRevisions configures the maximum allowed revision count in a lineage.
//
// Takes limit (int) which caps revisions or uses the default when non-positive.
//
// Returns LineageVetOption which applies the setting to lineage checks.
func WithMaxLineageRevisions(limit int) LineageVetOption {
	return func(configuration *lineageVetConfiguration) {
		configuration.maximumRevisions = limit
	}
}

// WithLineagePackageOverride overrides the Go package identity check during VetLineage.
//
// Takes packageName (string) which supplies the package override.
//
// Returns LineageVetOption which applies the setting to lineage checks.
func WithLineagePackageOverride(packageName string) LineageVetOption {
	return func(configuration *lineageVetConfiguration) {
		configuration.packageOverride = packageName
	}
}

// WithLineageEmitJSONInspect includes opt-in JSON helper identifiers in P065 checks.
//
// Takes enabled (bool) which controls validation of JSON inspection symbols.
//
// Returns LineageVetOption which applies the setting to lineage checks.
func WithLineageEmitJSONInspect(enabled bool) LineageVetOption {
	return func(configuration *lineageVetConfiguration) {
		configuration.emitJSONInspect = enabled
	}
}

// WithLineageEmitDigest controls lineage checks for logical digest IDs (P095) and nonzero
// defaults on deprecated fields (P096).
//
// Takes enabled (bool) which controls the digest checks.
//
// Returns LineageVetOption which applies the setting to lineage checks.
func WithLineageEmitDigest(enabled bool) LineageVetOption {
	return func(configuration *lineageVetConfiguration) {
		configuration.emitDigest = enabled
	}
}

// VetLineage checks each schema and the relationships between revisions. Unresolved
// schemas require exclusive access during layout resolution.
//
// Takes revisions ([]schema.LineageRevision) which lists the revisions to validate.
// Takes options (...LineageVetOption) which configure lineage checks.
//
// Returns []schema.Diagnostic which lists errors and warnings in reporting order.
func VetLineage(revisions []schema.LineageRevision, options ...LineageVetOption) []schema.Diagnostic {
	return vetLineageInBackground(revisions, options)
}

// VetLineageContext checks each schema and the relationships between revisions.
//
// Unresolved schemas require exclusive access. Discard a schema if cancellation
// interrupts its resolution.
//
// Takes revisions ([]schema.LineageRevision) which lists the revisions to validate.
// Takes options (...LineageVetOption) which configure lineage checks.
//
// Returns []schema.Diagnostic which lists errors and warnings in reporting order.
// Returns error which reports cancellation and its cause.
func VetLineageContext(ctx context.Context, revisions []schema.LineageRevision, options ...LineageVetOption) ([]schema.Diagnostic, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	configuration := lineageOptions(options)
	if len(revisions) == 0 {
		return []schema.Diagnostic{
			{
				Code:     schema.CodeLineageInvalid,
				Message:  "lineage must contain at least one revision",
				Position: schema.Position{},
				Severity: schema.SeverityError,
			},
		}, nil
	}
	if len(revisions) > configuration.maximumRevisions {
		return []schema.Diagnostic{
			{
				Code: schema.CodeLineageInvalid,
				Message: fmt.Sprintf(
					"lineage contains %d revisions, exceeding maximum %d",
					len(revisions),
					configuration.maximumRevisions,
				),
				Position: schema.Position{},
				Severity: schema.SeverityError,
			},
		}, nil
	}

	diagnostics, sorted, err := collectLineageRevisions(ctx, revisions)
	if err != nil {
		return nil, err
	}
	limit := schema.DefaultMaxDiagnostics
	if len(sorted) > 0 && sorted[len(sorted)-1].Schema.MaxDiagnostics > 0 {
		limit = sorted[len(sorted)-1].Schema.MaxDiagnostics
	}
	if len(sorted) == 0 {
		return schema.LimitDiagnostics(diagnostics, limit), nil
	}

	diagnostics = checkLineageIdentity(sorted, configuration.packageOverride, diagnostics)
	diagnostics = checkLineageCompatibilityIDs(sorted, diagnostics)
	diagnostics, err = checkLineageRedundantRevisions(ctx, sorted, diagnostics)
	if err != nil {
		return nil, err
	}
	diagnostics = checkLineageSymbolCollisions(sorted, configuration.emitJSONInspect, diagnostics, limit)
	if configuration.emitDigest {
		diagnostics, err = checkLineageDigests(ctx, sorted, diagnostics, limit)
		if err != nil {
			return nil, err
		}
	}
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	return schema.LimitDiagnostics(diagnostics, limit), nil
}

// vetLineageInBackground runs VetLineageContext without cancellation. It is kept out of
// VetLineage so that VetLineage stays inlinable.
//
// Takes revisions ([]schema.LineageRevision) which lists the revisions to validate.
// Takes options ([]LineageVetOption) which configure lineage checks.
//
// Returns []schema.Diagnostic which lists the findings, or one P000 error if the run
// failed.
func vetLineageInBackground(revisions []schema.LineageRevision, options []LineageVetOption) []schema.Diagnostic {
	diagnostics, err := VetLineageContext(context.Background(), revisions, options...)
	if err != nil {
		return stoppedDiagnostics(err)
	}
	return diagnostics
}

// lineageOptions applies overrides and restores the default revision count.
//
// Takes options ([]LineageVetOption) which configures lineage checks.
//
// Returns lineageVetConfiguration which holds revision limits and naming options.
func lineageOptions(options []LineageVetOption) lineageVetConfiguration {
	configuration := lineageVetConfiguration{
		packageOverride:  "",
		maximumRevisions: schema.DefaultMaxLineageRevisions,
		emitJSONInspect:  false,
		emitDigest:       false,
	}
	for _, option := range options {
		if option != nil {
			option(&configuration)
		}
	}
	if configuration.maximumRevisions <= 0 {
		configuration.maximumRevisions = schema.DefaultMaxLineageRevisions
	}

	return configuration
}

// collectLineageRevisions checks each schema and orders the accepted revisions.
//
// Takes revisions ([]schema.LineageRevision) which lists the revisions to validate.
//
// Returns []schema.Diagnostic which lists revision and ordering problems.
// Returns []schema.LineageRevision which lists accepted revisions in version order.
// Returns error which reports cancellation and its cause.
func collectLineageRevisions(
	ctx context.Context, revisions []schema.LineageRevision,
) ([]schema.Diagnostic, []schema.LineageRevision, error) {
	var diagnostics []schema.Diagnostic
	seenVersions := make(map[uint32]int, len(revisions))
	valid := make([]schema.LineageRevision, 0, len(revisions))
	var previousVersion uint32
	reportedUnsorted := false

	for index := range revisions {
		if err := context.Cause(ctx); err != nil {
			return nil, nil, err
		}
		revision := revisions[index]
		position := schemaPosition(revision.Schema)
		var ok bool
		diagnostics, ok = validateRevisionBasics(revision, index, position, diagnostics)
		if revision.Schema != nil {
			issues, err := VetContext(ctx, revision.Schema)
			if err != nil {
				return nil, nil, err
			}
			diagnostics = append(diagnostics, issues...)
		}
		if !ok {
			continue
		}
		if firstIndex, duplicate := seenVersions[revision.Version]; duplicate {
			diagnostics = appendLineageError(
				diagnostics,
				schema.CodeLineageRevisionOrder,
				fmt.Sprintf("duplicate lineage revision version V%d (first seen at index %d)", revision.Version, firstIndex),
				position,
			)
			continue
		}
		seenVersions[revision.Version] = index
		if previousVersion > 0 && revision.Version < previousVersion && !reportedUnsorted {
			reportedUnsorted = true
			diagnostics = appendLineageError(
				diagnostics,
				schema.CodeLineageRevisionOrder,
				fmt.Sprintf("lineage revisions must be ordered by ascending version (V%d followed by V%d)", previousVersion, revision.Version),
				position,
			)
		}
		previousVersion = revision.Version
		valid = append(valid, revision)
	}

	slices.SortFunc(valid, func(left, right schema.LineageRevision) int {
		return cmp.Compare(left.Version, right.Version)
	})
	diagnostics = checkLineageContiguity(valid, diagnostics)
	return diagnostics, valid, nil
}

// validateRevisionBasics checks that a revision has a positive version and a schema.
//
// Takes revision (schema.LineageRevision) which supplies the version and its schema.
// Takes index (int) which locates the revision in the supplied sequence.
// Takes position (schema.Position) which locates the source of the finding.
// Takes diagnostics ([]schema.Diagnostic) which collects earlier findings.
//
// Returns []schema.Diagnostic which includes any revision errors.
// Returns bool which reports whether the schema exists and its version is positive.
func validateRevisionBasics(
	revision schema.LineageRevision,
	index int,
	position schema.Position,
	diagnostics []schema.Diagnostic,
) ([]schema.Diagnostic, bool) {
	if revision.Version == 0 {
		diagnostics = appendLineageError(
			diagnostics,
			schema.CodeLineageInvalid,
			fmt.Sprintf("lineage revision at index %d has version 0 (must be >= 1)", index),
			position,
		)
	}
	if revision.Schema == nil {
		diagnostics = appendLineageError(
			diagnostics,
			schema.CodeNilSchema,
			fmt.Sprintf("lineage revision V%d has nil schema", revision.Version),
			position,
		)
		return diagnostics, false
	}

	return diagnostics, revision.Version > 0
}

// appendLineageError appends a SeverityError diagnostic to diagnostics.
//
// Takes diagnostics ([]schema.Diagnostic) which collects earlier findings.
// Takes code (string) which identifies the diagnostic.
// Takes message (string) which describes the problem.
// Takes position (schema.Position) which locates the source of the finding.
//
// Returns []schema.Diagnostic which lists errors and warnings in reporting order.
func appendLineageError(
	diagnostics []schema.Diagnostic,
	code, message string,
	position schema.Position,
) []schema.Diagnostic {
	return append(diagnostics, schema.Diagnostic{
		Code:     code,
		Message:  message,
		Position: position,
		Severity: schema.SeverityError,
	})
}

// lineageVersionsValid reports whether versions is non-empty, positive, strictly
// ascending, and contiguous without gaps or 32-bit wraparound.
//
// Takes versions ([]uint32) which lists sorted lineage revision numbers.
//
// Returns bool which is true iff every revision is positive and advances by one.
//
//rocq:allocates 0 claim=P-LINEAGE-DISPATCH
//rocq:no-narrowing claim=P-LINEAGE-DISPATCH
//rocq:nopanic claim=P-LINEAGE-DISPATCH
//rocq:terminates claim=P-LINEAGE-DISPATCH
//rocq:ensures len(versions) == 0 ==> !result claim=P-LINEAGE-DISPATCH
//rocq:ensures result ==> len(versions) > 0 && old(versions)[0] > 0 claim=P-LINEAGE-DISPATCH
//rocq:ensures result ==> (forall index in [1, len(versions)): old(versions)[index] > old(versions)[index-1] && old(versions)[index] - old(versions)[index-1] == 1) claim=P-LINEAGE-DISPATCH
//rocq:proof rocq/proofs/compatibility/lineageVersionsValid.v#lineageVersionsValid_contract
func lineageVersionsValid(versions []uint32) bool {
	if len(versions) == 0 || versions[0] == 0 {
		return false
	}
	//rocq:invariant 1 <= index && index <= len(versions)
	//rocq:decreases len(versions) - index
	for index := 1; index < len(versions); index++ {
		previous := versions[index-1]
		current := versions[index]
		if current <= previous || current-previous != 1 {
			return false
		}
	}
	return true
}

// checkLineageContiguity enforces P061 contiguous version ranges without internal gaps.
//
// Takes sorted ([]schema.LineageRevision) which lists validated revisions in ascending
// version order.
// Takes diagnostics ([]schema.Diagnostic) which collects earlier findings.
//
// Returns []schema.Diagnostic which lists errors and warnings in reporting order.
func checkLineageContiguity(
	sorted []schema.LineageRevision,
	diagnostics []schema.Diagnostic,
) []schema.Diagnostic {
	if len(sorted) == 0 {
		return diagnostics
	}
	var stackVersions [schema.DefaultMaxLineageRevisions]uint32
	var versions []uint32
	if len(sorted) <= len(stackVersions) {
		versions = stackVersions[:len(sorted)]
	} else {
		versions = make([]uint32, len(sorted))
	}
	for index := range sorted {
		versions[index] = sorted[index].Version
	}
	if lineageVersionsValid(versions) {
		return diagnostics
	}
	for index := 1; index < len(sorted); index++ {
		previous := sorted[index-1]
		current := sorted[index]
		if current.Version != previous.Version+1 {
			diagnostics = append(diagnostics, schema.Diagnostic{
				Code: schema.CodeLineageRevisionOrder,
				Message: fmt.Sprintf(
					"non-contiguous lineage revisions: missing V%d between V%d and V%d",
					previous.Version+1,
					previous.Version,
					current.Version,
				),
				Position: schemaPosition(current.Schema),
				Severity: schema.SeverityError,
			})
		}
	}
	return diagnostics
}

// checkLineageIdentity enforces P062 identical schema, package, and root names.
//
// Takes sorted ([]schema.LineageRevision) which lists validated revisions in ascending
// version order.
// Takes packageOverride (string) which replaces the declared package when non-empty.
// Takes diagnostics ([]schema.Diagnostic) which collects earlier findings.
//
// Returns []schema.Diagnostic which lists errors and warnings in reporting order.
func checkLineageIdentity(
	sorted []schema.LineageRevision,
	packageOverride string,
	diagnostics []schema.Diagnostic,
) []schema.Diagnostic {
	multiRoot := isMultiRootLineage(sorted)
	base := sorted[0]
	baseRoot, baseHasRoot := base.Schema.RootRecord()

	for index := 1; index < len(sorted); index++ {
		current := sorted[index]
		position := schemaPosition(current.Schema)

		if current.Schema.Name != base.Schema.Name {
			diagnostics = append(diagnostics, schema.Diagnostic{
				Code: schema.CodeLineageIdentityMismatch,
				Message: fmt.Sprintf(
					"revision V%d schema name %q does not match V%d schema name %q",
					current.Version,
					current.Schema.Name,
					base.Version,
					base.Schema.Name,
				),
				Position: position,
				Severity: schema.SeverityError,
			})
		}
		if packageOverride == "" && current.Schema.Package != base.Schema.Package {
			diagnostics = append(diagnostics, schema.Diagnostic{
				Code: schema.CodeLineageIdentityMismatch,
				Message: fmt.Sprintf(
					"revision V%d package %q does not match V%d package %q",
					current.Version,
					current.Schema.Package,
					base.Version,
					base.Schema.Package,
				),
				Position: position,
				Severity: schema.SeverityError,
			})
		}
		if multiRoot {
			diagnostics = checkMultiRootRevisionPair(sorted[index-1], current, diagnostics)
			continue
		}
		currentRoot, currentHasRoot := current.Schema.RootRecord()
		if baseHasRoot && currentHasRoot && currentRoot.Name != baseRoot.Name {
			diagnostics = append(diagnostics, schema.Diagnostic{
				Code: schema.CodeLineageIdentityMismatch,
				Message: fmt.Sprintf(
					"revision V%d root record %q does not match V%d root record %q",
					current.Version,
					currentRoot.Name,
					base.Version,
					baseRoot.Name,
				),
				Position: currentRoot.Position,
				Severity: schema.SeverityError,
			})
		}
	}
	return diagnostics
}

// checkMultiRootRevisionPair reports P062 for each root of previous that current drops or
// renames, and warns with P067 when current adds roots to a single-root revision.
//
// Takes previous (schema.LineageRevision) which supplies the earlier revision.
// Takes current (schema.LineageRevision) which supplies the next revision.
// Takes diagnostics ([]schema.Diagnostic) which collects earlier findings.
//
// Returns []schema.Diagnostic which lists errors and warnings in reporting order.
func checkMultiRootRevisionPair(
	previous schema.LineageRevision,
	current schema.LineageRevision,
	diagnostics []schema.Diagnostic,
) []schema.Diagnostic {
	previousRoots := previous.Schema.RootRecords()
	currentRoots := current.Schema.RootRecords()
	for _, root := range previousRoots {
		if revisionHasRoot(current, root.Name) {
			continue
		}
		diagnostics = append(diagnostics, schema.Diagnostic{
			Code: schema.CodeLineageIdentityMismatch,
			Message: fmt.Sprintf(
				"revision V%d drops or renames root record %q declared by V%d",
				current.Version,
				root.Name,
				previous.Version,
			),
			Position: schemaPosition(current.Schema),
			Severity: schema.SeverityError,
		})
	}
	if len(previousRoots) == 1 && len(currentRoots) > 1 {
		diagnostics = append(diagnostics, schema.Diagnostic{
			Code: schema.CodeLineageRootsAdded,
			Message: fmt.Sprintf(
				"revision V%d adds roots to single-root revision V%d, which renames the generated lineage API from %q to %q",
				current.Version,
				previous.Version,
				previousRoots[0].Name+"Revision",
				schema.ExportGoName(current.Schema.Name)+"Revision",
			),
			Position: currentRoots[1].Position,
			Severity: schema.SeverityWarning,
		})
	}
	return diagnostics
}

// isMultiRootLineage reports whether any revision declares more than one root record.
//
// Takes sorted ([]schema.LineageRevision) which lists validated revisions in ascending
// version order.
//
// Returns bool which is true when at least one revision has multiple roots.
func isMultiRootLineage(sorted []schema.LineageRevision) bool {
	for index := range sorted {
		if len(sorted[index].Schema.RootRecords()) > 1 {
			return true
		}
	}
	return false
}

// checkLineageCompatibilityIDs enforces P063 pairwise-distinct fingerprints and IDs.
//
// Takes sorted ([]schema.LineageRevision) which lists validated revisions in ascending
// version order.
// Takes diagnostics ([]schema.Diagnostic) which collects earlier findings.
//
// Returns []schema.Diagnostic which lists errors and warnings in reporting order.
func checkLineageCompatibilityIDs(
	sorted []schema.LineageRevision,
	diagnostics []schema.Diagnostic,
) []schema.Diagnostic {
	seenFingerprints := make(map[[lineageFingerprintBytes]byte]schema.LineageRevision, len(sorted))
	seenCompatibilityIDs := make(map[uint64]schema.LineageRevision, len(sorted))

	for index := range sorted {
		current := sorted[index]
		if len(current.Schema.CanonicalASTBytes) == 0 {
			continue
		}
		position := schemaPosition(current.Schema)

		fingerprintHit := false
		if previous, exists := seenFingerprints[current.Schema.Fingerprint]; exists {
			fingerprintHit = true
			diagnostics = append(diagnostics, schema.Diagnostic{
				Code: schema.CodeLineageCompatibilityIDCollision,
				Message: fmt.Sprintf(
					"revision V%d shares identical SchemaFingerprint with V%d (%s)",
					current.Version,
					previous.Version,
					lineageASTCollisionHint(previous.Schema, current.Schema),
				),
				Position: position,
				Severity: schema.SeverityError,
			})
		} else {
			seenFingerprints[current.Schema.Fingerprint] = current
		}

		if previous, exists := seenCompatibilityIDs[current.Schema.CompatibilityID]; exists {
			if !fingerprintHit || previous.Version != seenFingerprints[current.Schema.Fingerprint].Version {
				diagnostics = append(diagnostics, schema.Diagnostic{
					Code: schema.CodeLineageCompatibilityIDCollision,
					Message: fmt.Sprintf(
						"revision V%d shares identical SchemaCompatibilityID 0x%016x with V%d (%s)",
						current.Version,
						current.Schema.CompatibilityID,
						previous.Version,
						lineageASTCollisionHint(previous.Schema, current.Schema),
					),
					Position: position,
					Severity: schema.SeverityError,
				})
			}
		} else {
			seenCompatibilityIDs[current.Schema.CompatibilityID] = current
		}
	}
	return diagnostics
}

// lineageASTCollisionHint distinguishes equal encodings from a hash collision.
//
// Takes previous (*schema.Schema) which supplies the earlier schema.
// Takes current (*schema.Schema) which supplies the proposed schema.
//
// Returns string which distinguishes matching encodings from a hash collision.
func lineageASTCollisionHint(previous, current *schema.Schema) string {
	if bytes.Equal(previous.LineageASTBytes, current.LineageASTBytes) {
		return "epoch-0 LineageASTBytes are identical; evolve in place with @since(N) or change epoch-0 layout"
	}
	return "distinct LineageASTBytes collided on 64-bit SchemaCompatibilityID; adjust epoch-0 field names or types"
}

// checkLineageRedundantRevisions emits P064 warnings for strictly additive revisions.
//
// Takes sorted ([]schema.LineageRevision) which lists validated revisions in ascending
// version order.
// Takes diagnostics ([]schema.Diagnostic) which collects earlier findings.
//
// Returns []schema.Diagnostic which lists errors and warnings in reporting order.
// Returns error which reports cancellation and its cause.
func checkLineageRedundantRevisions(
	ctx context.Context,
	sorted []schema.LineageRevision,
	diagnostics []schema.Diagnostic,
) ([]schema.Diagnostic, error) {
	for index := 1; index < len(sorted); index++ {
		previous := sorted[index-1]
		current := sorted[index]
		if len(previous.Schema.CanonicalASTBytes) == 0 || len(current.Schema.CanonicalASTBytes) == 0 {
			continue
		}
		relation, err := redundantRevisionRelation(ctx, previous.Schema, current.Schema)
		if err != nil {
			return nil, err
		}
		if relation == "" {
			continue
		}
		diagnostics = append(diagnostics, schema.Diagnostic{
			Code: schema.CodeLineageRedundantRevision,
			Message: fmt.Sprintf(
				"revision V%d is %s V%d and could evolve V%d in place using @since(N) or @open enums",
				current.Version,
				relation,
				previous.Version,
				previous.Version,
			),
			Position: schemaPosition(current.Schema),
			Severity: schema.SeverityWarning,
		})
	}
	return diagnostics, nil
}

// redundantRevisionRelation describes how current could have evolved previous in place.
//
// Takes previous (*schema.Schema) which supplies the earlier revision.
// Takes current (*schema.Schema) which supplies the next revision.
//
// Returns string which completes the P064 message, or is empty when the revision is
// needed.
// Returns error which reports cancellation and its cause.
func redundantRevisionRelation(ctx context.Context, previous, current *schema.Schema) (string, error) {
	issues, err := CheckContext(ctx, previous, current)
	if err != nil {
		return "", err
	}
	if len(issues) == 0 {
		return "wire-compatible with", nil
	}
	if isEpoch0FlattenedAdditive(previous, current) {
		return "strictly additive over", nil
	}
	return "", nil
}

// isEpoch0FlattenedAdditive reports whether current only adds to previous.
//
// Takes previous (*schema.Schema) which supplies the earlier schema.
// Takes current (*schema.Schema) which supplies the proposed schema.
//
// Returns bool which reports whether the revisions differ only by permitted additions.
func isEpoch0FlattenedAdditive(previous, current *schema.Schema) bool {
	if previous.Name != current.Name {
		return false
	}
	previousRoot, previousHasRoot := previous.RootRecord()
	currentRoot, currentHasRoot := current.RootRecord()
	if !previousHasRoot || !currentHasRoot || previousRoot.Name != currentRoot.Name {
		return false
	}
	for _, publishedRoot := range previous.RootRecords() {
		currentRecord, ok := current.RecordByName(publishedRoot.Name)
		if !ok || !currentRecord.IsRoot {
			return false
		}
	}
	for _, proposedRoot := range current.RootRecords() {
		if previousRecord, existed := previous.RecordByName(proposedRoot.Name); existed && !previousRecord.IsRoot {
			return false
		}
	}
	if !structsAdditive(previous, current) {
		return false
	}
	if !enumsAdditive(previous, current) {
		return false
	}
	if !unionsAdditive(previous, current) {
		return false
	}
	return recordsAdditive(previous, current)
}

// structsAdditive reports whether every struct in previous is unchanged in current.
//
// Takes previous (*schema.Schema) which supplies the earlier schema.
// Takes current (*schema.Schema) which supplies the proposed schema.
//
// Returns bool which reports whether all previously declared structs are unchanged.
func structsAdditive(previous, current *schema.Schema) bool {
	for index := range previous.Structs {
		previousStruct := &previous.Structs[index]
		currentStruct, ok := current.StructByName(previousStruct.Name)
		if !ok {
			return false
		}
		if previousStruct.Size != currentStruct.Size ||
			previousStruct.Alignment != currentStruct.Alignment ||
			previousStruct.SortedBy != currentStruct.SortedBy ||
			len(previousStruct.Fields) != len(currentStruct.Fields) {
			return false
		}
		for fieldIndex := range previousStruct.Fields {
			previousField := &previousStruct.Fields[fieldIndex]
			currentField := &currentStruct.Fields[fieldIndex]
			if previousField.Name != currentField.Name ||
				previousField.Offset != currentField.Offset ||
				previousField.Size != currentField.Size ||
				previousField.RawIEEE754 != currentField.RawIEEE754 ||
				!typeExpressionEqual(&previousField.Type, &currentField.Type, 0) {
				return false
			}
		}
	}
	return true
}

// enumsAdditive reports whether every enum in previous evolves additively in current.
//
// Takes previous (*schema.Schema) which supplies the earlier schema.
// Takes current (*schema.Schema) which supplies the proposed schema.
//
// Returns bool which reports whether every enum preserves its published members.
func enumsAdditive(previous, current *schema.Schema) bool {
	for index := range previous.Enums {
		previousEnum := &previous.Enums[index]
		currentEnum, ok := current.EnumByName(previousEnum.Name)
		if !ok || !enumDeclarationAdditive(previousEnum, currentEnum) {
			return false
		}
	}
	return true
}

// enumDeclarationAdditive checks that an enum preserves its published members.
//
// Takes previousEnum (*schema.EnumDeclaration) which supplies the published enum.
// Takes currentEnum (*schema.EnumDeclaration) which supplies the proposed enum.
//
// Returns bool which reports whether member changes respect the enum openness policy.
func enumDeclarationAdditive(previousEnum, currentEnum *schema.EnumDeclaration) bool {
	if previousEnum.Underlying != currentEnum.Underlying || previousEnum.Open != currentEnum.Open {
		return false
	}
	if !previousEnum.Open && len(previousEnum.Values) != len(currentEnum.Values) {
		return false
	}
	currentValues := make(map[string]int64, len(currentEnum.Values))
	for valueIndex := range currentEnum.Values {
		currentValues[currentEnum.Values[valueIndex].Name] = currentEnum.Values[valueIndex].Value
	}
	for valueIndex := range previousEnum.Values {
		previousValue := &previousEnum.Values[valueIndex]
		currentValue, exists := currentValues[previousValue.Name]
		if !exists || currentValue != previousValue.Value {
			return false
		}
	}
	return true
}

// unionsAdditive reports whether every union in previous is unchanged in current.
//
// Takes previous (*schema.Schema) which supplies the earlier schema.
// Takes current (*schema.Schema) which supplies the proposed schema.
//
// Returns bool which reports whether all published unions are unchanged.
func unionsAdditive(previous, current *schema.Schema) bool {
	for index := range previous.Unions {
		previousUnion := &previous.Unions[index]
		currentUnion, ok := current.UnionByName(previousUnion.Name)
		if !ok || len(previousUnion.Variants) != len(currentUnion.Variants) {
			return false
		}
		currentVariants := make(map[string]*schema.UnionVariant, len(currentUnion.Variants))
		for variantIndex := range currentUnion.Variants {
			currentVariants[currentUnion.Variants[variantIndex].Name] = &currentUnion.Variants[variantIndex]
		}
		for variantIndex := range previousUnion.Variants {
			previousVariant := &previousUnion.Variants[variantIndex]
			currentVariant, exists := currentVariants[previousVariant.Name]
			if !exists ||
				previousVariant.Tag != currentVariant.Tag ||
				previousVariant.PayloadKind != currentVariant.PayloadKind ||
				!typeExpressionEqual(previousVariant.Payload, currentVariant.Payload, 0) {
				return false
			}
		}
	}
	return true
}

// recordsAdditive checks whether existing records evolved additively.
//
// Takes previous (*schema.Schema) which supplies the earlier schema.
// Takes current (*schema.Schema) which supplies the proposed schema.
//
// Returns bool which reports whether existing records retain their fields and policies.
func recordsAdditive(previous, current *schema.Schema) bool {
	for index := range previous.Records {
		previousRecord := &previous.Records[index]
		if previousRecord.Synthetic {
			continue
		}
		currentRecord, ok := current.RecordByName(previousRecord.Name)
		if !ok || currentRecord.Synthetic {
			return false
		}
		if previousRecord.Graph != currentRecord.Graph || previousRecord.SortedBy != currentRecord.SortedBy {
			return false
		}
		if previousRecord.HasExplicitID && (!currentRecord.HasExplicitID || currentRecord.ExplicitID != previousRecord.ExplicitID) {
			return false
		}
		if !recordFieldsAdditive(previousRecord, currentRecord) {
			return false
		}
	}
	return true
}

// recordFieldsAdditive checks that each published field remains compatible.
//
// Takes previousRecord (*schema.RecordDeclaration) which supplies the published record.
// Takes currentRecord (*schema.RecordDeclaration) which supplies the proposed record.
//
// Returns bool which reports whether every published field survives without a breaking
// change.
func recordFieldsAdditive(previousRecord, currentRecord *schema.RecordDeclaration) bool {
	currentByName := make(map[string]*schema.FieldDeclaration, len(currentRecord.Fields))
	for index := range currentRecord.Fields {
		currentByName[currentRecord.Fields[index].Name] = &currentRecord.Fields[index]
	}
	for index := range previousRecord.Fields {
		previousField := &previousRecord.Fields[index]
		currentField, exists := currentByName[previousField.Name]
		if !exists {
			return false
		}
		if previousField.Deprecated && !currentField.Deprecated {
			return false
		}
		if !typeExpressionEqual(&previousField.Type, &currentField.Type, 0) ||
			previousField.Nullable != currentField.Nullable ||
			previousField.RawIEEE754 != currentField.RawIEEE754 ||
			!defaultLiteralEqual(previousField.Default, currentField.Default) {
			return false
		}
	}
	return true
}

// checkLineageSymbolCollisions enforces P065 across all generated package-level symbols.
//
// Takes sorted ([]schema.LineageRevision) which lists validated revisions in ascending
// version order.
// Takes emitJSONInspect (bool) which includes JSON inspection helpers when true.
// Takes diagnostics ([]schema.Diagnostic) which collects earlier findings.
// Takes limit (int) which bounds the number of reported diagnostics.
//
// Returns []schema.Diagnostic which lists errors and warnings in reporting order.
func checkLineageSymbolCollisions(
	sorted []schema.LineageRevision,
	emitJSONInspect bool,
	diagnostics []schema.Diagnostic,
	limit int,
) []schema.Diagnostic {
	latest := sorted[len(sorted)-1]
	latestRoot, ok := latest.Schema.RootRecord()
	if !ok {
		return diagnostics
	}

	table := symbolTable{
		code:        schema.CodeLineageSymbolCollision,
		limit:       limit,
		owners:      make(map[string]string),
		diagnostics: diagnostics,
	}

	for index := range sorted {
		declareRevisionSymbols(&table, sorted[index].Schema, schema.RevisionSuffix(sorted[index].Version))
	}
	if isMultiRootLineage(sorted) {
		declareMultiRootLineageSymbols(&table, sorted, latest, emitJSONInspect)
		return table.diagnostics
	}
	declareLineageDispatchSymbols(&table, sorted, latestRoot.Name, emitJSONInspect)
	declareLatestAliasSymbols(&table, latest, latestRoot.Name)
	return table.diagnostics
}

// declareMultiRootLineageSymbols registers schema-level revision symbols and per-root
// dispatch and latest alias symbols for a multi-root lineage.
//
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes sorted ([]schema.LineageRevision) which lists validated revisions in ascending
// version order.
// Takes latest (schema.LineageRevision) which supplies the newest revision.
// Takes emitJSONInspect (bool) which includes JSON inspection helpers when true.
func declareMultiRootLineageSymbols(
	table *symbolTable,
	sorted []schema.LineageRevision,
	latest schema.LineageRevision,
	emitJSONInspect bool,
) {
	definition := latest.Schema
	latestPosition := schemaPosition(definition)
	schemaSymbol := schema.ExportGoName(definition.Name)
	const (
		origin         = "lineage API"
		revisionSuffix = "Revision"
	)

	table.declare(schemaSymbol+revisionSuffix, origin, latestPosition)
	table.declare(schemaSymbol+revisionSuffix+"Unknown", origin, latestPosition)
	for index := range sorted {
		suffix := schema.RevisionSuffix(sorted[index].Version)
		table.declare(schemaSymbol+revisionSuffix+suffix, origin, latestPosition)
	}
	table.declare(schemaSymbol+symbolLatest+revisionSuffix, origin, latestPosition)
	table.declare("Detect"+schemaSymbol+revisionSuffix, origin, latestPosition)

	originPrefix := "latest alias (" + schema.RevisionSuffix(latest.Version) + ")"
	for _, root := range definition.RootRecords() {
		declareRootDispatchSymbols(table, root.Name, root.Position, countRevisionsWithRoot(sorted, root.Name), emitJSONInspect)
		declareLatestRootAliasSymbols(table, root.Name, originPrefix, root.Position)
	}
	declareRevisionDeclarationSymbols(table, definition, "", originPrefix)
}

// declareRootDispatchSymbols registers per-root lineage dispatch, upcaster and JSON
// inspection symbols.
//
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes rootName (string) which names the root record.
// Takes position (schema.Position) which locates the declaration.
// Takes revisionCount (int) which counts revisions declaring rootName.
// Takes emitJSONInspect (bool) which includes JSON inspection helpers when true.
func declareRootDispatchSymbols(
	table *symbolTable,
	rootName string,
	position schema.Position,
	revisionCount int,
	emitJSONInspect bool,
) {
	const (
		origin         = "lineage API"
		jsonOrigin     = "lineage JSON API"
		revisionSuffix = "Revision"
	)

	table.declare(symbolPrefixExpected+rootName+"SchemaCompatibilityID", origin, position)
	table.declare("Root"+rootName+"SectionID", origin, position)
	table.declare(symbolPrefixExpected+rootName+"SchemaFingerprint", origin, position)
	table.declare(rootName+"Matcher", origin, position)
	table.declare(symbolPrefixEncode+rootName+"WithOptions", origin, position)
	table.declare(symbolPrefixEncode+rootName, origin, position)
	table.declare(symbolPrefixOpen+rootName+symbolLatest, origin, position)
	table.declare(symbolPrefixOpen+rootName+symbolLatest+"Clone", origin, position)
	table.declare(symbolPrefixVerify+rootName+symbolLatest, origin, position)
	table.declare("Detect"+rootName+revisionSuffix, origin, position)
	table.declare(symbolPrefixVerify+rootName, origin, position)
	table.declare(symbolPrefixVerify+rootName+"Detailed", origin, position)
	table.declare("Match"+rootName, origin, position)

	if revisionCount >= lineageMinimumUpcastRevisions {
		table.declare(rootName+"Upcaster", origin, position)
		table.declare("Decode"+rootName+"WithUpcaster", origin, position)
		table.declare(symbolPrefixOpen+rootName+"WithUpcaster", origin, position)
	}
	if emitJSONInspect {
		table.declare("AppendInspect"+rootName+"JSON", jsonOrigin, position)
		table.declare("Inspect"+rootName+"JSON", jsonOrigin, position)
		table.declare("Inspect"+rootName+"JSONWithLimit", jsonOrigin, position)
	}
}

// declareLatestRootAliasSymbols registers unsuffixed latest root type aliases for one
// root record.
//
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes rootName (string) which names the root record.
// Takes originPrefix (string) which describes the latest alias origin.
// Takes position (schema.Position) which locates the declaration.
func declareLatestRootAliasSymbols(table *symbolTable, rootName, originPrefix string, position schema.Position) {
	table.declare(rootName+"Encoder", originPrefix+" root encoder", position)
	table.declare(rootName+"Builder", originPrefix+" root builder", position)
	table.declare(rootName+"Decoder", originPrefix+" root decoder", position)
	table.declare(rootName+"Identity", originPrefix+originRootIdentity, position)
	table.declare(rootName+"SectionView", originPrefix+" root section view", position)
	table.declare(rootName+"Directory", originPrefix+" root section directory", position)
}

// countRevisionsWithRoot counts how many revisions in sorted declare a @root record named
// rootName.
//
// Takes sorted ([]schema.LineageRevision) which lists validated revisions.
// Takes rootName (string) which names the root record.
//
// Returns int which gives the number of revisions containing rootName as a root.
func countRevisionsWithRoot(sorted []schema.LineageRevision, rootName string) int {
	count := 0
	for index := range sorted {
		if revisionHasRoot(sorted[index], rootName) {
			count++
		}
	}
	return count
}

// revisionHasRoot reports whether revision declares a @root record named rootName.
//
// Takes revision (schema.LineageRevision) which supplies the schema to inspect.
// Takes rootName (string) which names the root record.
//
// Returns bool which is true when the root is present.
func revisionHasRoot(revision schema.LineageRevision, rootName string) bool {
	return slices.ContainsFunc(revision.Schema.RootRecords(), func(root *schema.RecordDeclaration) bool {
		return root.Name == rootName
	})
}

// declareRevisionSymbols registers all Go identifiers emitted for one revision file.
//
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes definition (*schema.Schema) which supplies the schema.
// Takes suffix (string) which distinguishes the generated revision.
func declareRevisionSymbols(table *symbolTable, definition *schema.Schema, suffix string) {
	for _, root := range definition.RootRecords() {
		declareRootSymbols(table, root, suffix)
	}
	declareRevisionDeclarationSymbols(table, definition, suffix, suffix)
}

// declareRootSymbols registers the Go identifiers emitted for one root record.
//
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes root (*schema.RecordDeclaration) which supplies the root record.
// Takes suffix (string) which distinguishes the generated revision.
func declareRootSymbols(table *symbolTable, root *schema.RecordDeclaration, suffix string) {
	originPrefix := suffix
	rootScoped := root.Name + suffix
	position := root.Position

	table.declare(symbolPrefixExpected+rootScoped+"SchemaCompatibilityID", originPrefix+originRootIdentity, position)
	table.declare("Root"+rootScoped+"SectionID", originPrefix+originRootIdentity, position)
	table.declare(symbolPrefixExpected+rootScoped+"SchemaFingerprint", originPrefix+originRootIdentity, position)
	table.declare(rootScoped+"Encoder", originPrefix+" root encoder", position)
	table.declare(rootScoped+"Builder", originPrefix+" root builder", position)
	table.declare(rootScoped+"Decoder", originPrefix+" root decoder", position)
	table.declare(rootScoped+"TrustedView", originPrefix+" trusted root view", position)
	table.declare(rootScoped+"SectionView", originPrefix+" root section view", position)
	table.declare(rootScoped+"Directory", originPrefix+" root section directory", position)
	table.declare(rootScoped+"Identity", originPrefix+originRootIdentity, position)
	table.declare("New"+rootScoped+"Identity", originPrefix+originRootIdentity, position)
	table.declare(symbolPrefixVerify+rootScoped, originPrefix+originEntryPoint, position)
	table.declare(symbolPrefixVerify+rootScoped+"Detailed", originPrefix+originEntryPoint, position)
	table.declare(symbolPrefixVerify+rootScoped+"WithIdentity", originPrefix+originEntryPoint, position)
	table.declare(symbolPrefixOpen+rootScoped, originPrefix+originEntryPoint, position)
	table.declare(symbolPrefixOpen+rootScoped+"WithIdentity", originPrefix+originEntryPoint, position)
	table.declare(symbolPrefixOpen+rootScoped+"Clone", originPrefix+originEntryPoint, position)
	table.declare(symbolPrefixOpen+rootScoped+"Header", originPrefix+originEntryPoint, position)
	table.declare(symbolPrefixOpen+rootScoped+"Trusted", originPrefix+originEntryPoint, position)
	table.declare(symbolPrefixOpen+rootScoped+"Section", originPrefix+originEntryPoint, position)
	table.declare(symbolPrefixOpen+rootScoped+"Directory", originPrefix+originEntryPoint, position)
	table.declare(symbolPrefixEncode+rootScoped+"WithOptions", originPrefix+originEntryPoint, position)
	table.declare(symbolPrefixEncode+rootScoped, originPrefix+originEntryPoint, position)
}

// declareRevisionDeclarationSymbols registers type names with the revision suffix.
//
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes definition (*schema.Schema) which supplies the schema.
// Takes suffix (string) which distinguishes the generated revision.
// Takes originPrefix (string) which identifies the revision or alias in diagnostics.
func declareRevisionDeclarationSymbols(
	table *symbolTable,
	definition *schema.Schema,
	suffix, originPrefix string,
) {
	for index := range definition.Enums {
		declaration := &definition.Enums[index]
		scoped := declaration.Name + suffix
		table.declare(scoped, originPrefix+" enum "+declaration.Name, declaration.Position)
		for valueIndex := range declaration.Values {
			value := &declaration.Values[valueIndex]
			table.declare(scoped+value.Name, originPrefix+" enum member "+declaration.Name+"."+value.Name, value.Position)
		}
	}
	for index := range definition.Structs {
		declaration := &definition.Structs[index]
		scoped := declaration.Name + suffix
		table.declare(scoped, originPrefix+" struct "+declaration.Name, declaration.Position)
		table.declare(scoped+"View", originPrefix+" struct view "+declaration.Name, declaration.Position)
	}
	for index := range definition.Unions {
		declaration := &definition.Unions[index]
		scoped := declaration.Name + suffix
		table.declare(scoped, originPrefix+" union "+declaration.Name, declaration.Position)
		table.declare(scoped+"View", originPrefix+" union view "+declaration.Name, declaration.Position)
		table.declare(scoped+"Tag", originPrefix+" union tag "+declaration.Name, declaration.Position)
		table.declare(scoped+"TagNone", originPrefix+" union tag "+declaration.Name+".None", declaration.Position)
		for variantIndex := range declaration.Variants {
			variant := &declaration.Variants[variantIndex]
			table.declare(scoped+"Tag"+variant.Name, originPrefix+" union tag "+declaration.Name+"."+variant.Name, variant.Position)
			table.declare(scoped+variant.Name, originPrefix+" union variant "+declaration.Name+"."+variant.Name, variant.Position)
		}
	}
	for index := range definition.Records {
		declaration := &definition.Records[index]
		if declaration.Synthetic {
			continue
		}
		scoped := declaration.Name + suffix
		table.declare(scoped, originPrefix+" record "+declaration.Name, declaration.Position)
		table.declare(scoped+"View", originPrefix+" record view "+declaration.Name, declaration.Position)
		table.declare(scoped+"PartialView", originPrefix+" record partial view "+declaration.Name, declaration.Position)
		declareMapValueViews(table, declaration, scoped, originPrefix)
	}
}

// declareMapValueViews registers the exported view types of map values that need their
// own accessors, such as slices and optional values.
//
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes declaration (*schema.RecordDeclaration) which declares the map fields.
// Takes scoped (string) which names the record with the revision suffix.
// Takes originPrefix (string) which identifies the revision or alias in diagnostics.
func declareMapValueViews(table *symbolTable, declaration *schema.RecordDeclaration, scoped, originPrefix string) {
	for index := range declaration.Fields {
		field := &declaration.Fields[index]
		value := field.Type.Value
		if field.Type.Kind != schema.TypeMap || value == nil {
			continue
		}
		if value.Kind == schema.TypeSlice || value.Optional && value.Kind != schema.TypeBytes && value.Kind != schema.TypeString {
			table.declare(scoped+schema.ExportGoName(field.Name)+"Value", originPrefix+" map value view "+declaration.Name+"."+field.Name, field.Position)
		}
	}
}

// declareLineageDispatchSymbols registers lineage API, upcaster, and JSON symbols.
//
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes sorted ([]schema.LineageRevision) which lists validated revisions in ascending
// version order.
// Takes rootName (string) which names the latest root record.
// Takes emitJSONInspect (bool) which includes JSON inspection helpers when true.
func declareLineageDispatchSymbols(
	table *symbolTable,
	sorted []schema.LineageRevision,
	rootName string,
	emitJSONInspect bool,
) {
	latestPosition := schemaPosition(sorted[len(sorted)-1].Schema)
	const (
		origin         = "lineage API"
		revisionSuffix = "Revision"
	)

	table.declare(rootName+revisionSuffix, origin, latestPosition)
	table.declare(rootName+revisionSuffix+"Unknown", origin, latestPosition)
	for index := range sorted {
		suffix := schema.RevisionSuffix(sorted[index].Version)
		table.declare(rootName+revisionSuffix+suffix, origin, latestPosition)
	}
	table.declare(rootName+symbolLatest+revisionSuffix, origin, latestPosition)
	declareRootDispatchSymbols(table, rootName, latestPosition, len(sorted), emitJSONInspect)
}

// declareLatestAliasSymbols registers unsuffixed latest aliases for the newest revision.
//
// Takes table (*symbolTable) which tracks generated Go identifiers.
// Takes latest (schema.LineageRevision) which supplies the newest revision.
// Takes rootName (string) which names the latest root record.
func declareLatestAliasSymbols(
	table *symbolTable,
	latest schema.LineageRevision,
	rootName string,
) {
	definition := latest.Schema
	originPrefix := "latest alias (" + schema.RevisionSuffix(latest.Version) + ")"
	declareLatestRootAliasSymbols(table, rootName, originPrefix, schemaPosition(definition))
	declareRevisionDeclarationSymbols(table, definition, "", originPrefix)
}

// schemaPosition returns the best available source position for definition.
//
// Takes definition (*schema.Schema) which supplies the schema.
//
// Returns schema.Position which locates the root or another available declaration.
func schemaPosition(definition *schema.Schema) schema.Position {
	if definition == nil {
		return schema.Position{}
	}
	if root, ok := definition.RootRecord(); ok {
		return root.Position
	}
	if len(definition.Records) > 0 {
		return definition.Records[0].Position
	}
	if len(definition.Structs) > 0 {
		return definition.Structs[0].Position
	}
	if len(definition.Enums) > 0 {
		return definition.Enums[0].Position
	}
	if len(definition.Unions) > 0 {
		return definition.Unions[0].Position
	}
	return schema.Position{}
}
