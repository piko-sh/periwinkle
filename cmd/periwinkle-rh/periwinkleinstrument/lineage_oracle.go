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
	"context"
	"encoding/hex"
	"errors"
	"fmt"
	"go/parser"
	"go/token"
	"io"
	"path/filepath"
	"slices"
	"strings"

	"piko.sh/periwinkle"
	"piko.sh/safedisk"
	"rocqhopper.sh/rocqhopper/kit/fact"
	"rocqhopper.sh/rocqhopper/kit/instrument"
)

const (
	// LineageOracleID identifies LineageOracle in RocqHopper.
	LineageOracleID = "periwinkle.lineage-oracle"

	// lineageOracleVersion identifies the instrument version.
	lineageOracleVersion = "1"

	// lineageOracleSchema identifies the result payload format.
	lineageOracleSchema = LineageOracleID + "/1"

	// codeCompatibilityIDDrift flags a changed compatibility ID after an append.
	codeCompatibilityIDDrift = "compat-id-drift"

	// codeFingerprintCollision identifies distinct revisions with equal fingerprints.
	codeFingerprintCollision = "fingerprint-collision"

	// codeBreakingAccepted flags an incompatible revision that passed validation.
	codeBreakingAccepted = "breaking-accepted"

	// codeLineageNondeterminism identifies different outputs from the same lineage.
	codeLineageNondeterminism = "lineage-codegen-nondeterministic"

	// codeDispatchTierViolation identifies an incorrect revision search order.
	codeDispatchTierViolation = "dispatch-tier-violation"

	// codeLineageFactDrift identifies a difference from the reviewed lineage.
	codeLineageFactDrift = "lineage-fact-drift"

	// lineageFileLabel identifies the embedded lineage in findings.
	lineageFileLabel = "lineage.go"

	// oracleNegativeControlCount counts incompatible changes and revision gaps.
	oracleNegativeControlCount = 4

	// oracleRevisionCount sets the number of revisions in the reference lineage.
	oracleRevisionCount = 3

	// lineageV1Source defines the original schema.
	lineageV1Source = `package lineage_fixture

schema envelope

@root
type Envelope record {
	ID    uint64
	Title string
}
`

	// lineageV1Epoch1Source adds a field without breaking the original schema.
	lineageV1Epoch1Source = `package lineage_fixture

schema envelope

@root
type Envelope record {
	ID    uint64
	Title string
	Note  ?string @nullable @since(1)
}
`

	// lineageV2Source changes the field type for the second revision.
	lineageV2Source = `package lineage_fixture

schema envelope

@root
type Envelope record {
	ID    int64
	Title string
	Tags  []string
}
`

	// lineageV3Source defines the latest revision.
	lineageV3Source = `package lineage_fixture

schema envelope

@root
type Envelope record {
	ID       int64
	Title    string
	Payload  []byte
	Checksum uint64
}
`

	// lineageBrokenRemoveField removes a required field to test incompatibility.
	lineageBrokenRemoveField = `package lineage_fixture

schema envelope

@root
type Envelope record {
	ID uint64
}
`

	// lineageBrokenSectionID changes the section identifier to test incompatibility.
	lineageBrokenSectionID = `package lineage_fixture

schema envelope

@root
@id(9)
type Envelope record {
	ID    uint64
	Title string
}
`
)

// LineageOracle checks revision compatibility and generated dispatch order.
type LineageOracle struct{}

// Info describes periwinkle.lineage-oracle to RocqHopper.
//
// Returns instrument.Info which describes the instrument's scope, cost and finding codes.
func (LineageOracle) Info() instrument.Info {
	return instrument.Info{
		ID:            LineageOracleID,
		Version:       lineageOracleVersion,
		Summary:       "verify lineage compatibility ID stability, fingerprint distinctness, negative controls, deterministic codegen, and two-tier dispatch AST",
		PayloadSchema: lineageOracleSchema,
		Scope:         instrument.ScopeRun,
		Cost:          instrument.CostCheap,
		InCheck:       instrument.InCheckOptIn,
		Facts:         []fact.Spec{lineageCorpusFactSpec()},
		Codes: []instrument.Code{
			{ID: codeCompatibilityIDDrift, Summary: "append-only evolution changed SchemaCompatibilityID or failed compatibility check"},
			{ID: codeFingerprintCollision, Summary: "distinct schema revisions produced identical SchemaFingerprint digests"},
			{ID: codeBreakingAccepted, Summary: "a breaking schema mutation or invalid lineage was accepted without error"},
			{ID: codeLineageNondeterminism, Summary: "repeated GenerateLineage runs produced different output bytes"},
			{ID: codeDispatchTierViolation, Summary: "emitted MatchRevision violates Tier-1-before-Tier-2 descending revision order"},
			{ID: codeLineageFactDrift, Summary: "lineage fixture digests drifted from the reviewed lineage-corpus fact"},
		},
		Executes: false,
	}
}

// Supports reports whether tree points to a Periwinkle source checkout.
//
// Takes tree (instrument.Tree) which identifies the source tree to inspect.
//
// Returns instrument.Support which reports whether the tree is supported and explains any
// refusal.
func (LineageOracle) Supports(ctx context.Context, tree instrument.Tree) instrument.Support {
	if err := context.Cause(ctx); err != nil {
		return instrument.Support{Reason: err.Error()}
	}
	if _, err := locate(tree.Root); err != nil {
		return instrument.Support{
			Shape:  "",
			Reason: "not a Periwinkle tree: " + err.Error(),
			OK:     false,
		}
	}
	return instrument.Support{
		Shape:  "periwinkle-lineage",
		Reason: "",
		OK:     true,
	}
}

// Run checks compatibility, revision dispatch and output stability.
//
// Takes instrumentInputs (*instrument.Inputs) which supplies the source tree,
// configuration and available facts.
//
// Returns *instrument.Result which contains the measurement status, evidence and
// findings.
// Returns error which reports cancellation or a failure to evaluate the instrument.
func (LineageOracle) Run(ctx context.Context, instrumentInputs *instrument.Inputs) (*instrument.Result, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if instrumentInputs == nil {
		return nil, fmt.Errorf("%w: missing instrument inputs", errInvalidPath)
	}
	layout, err := locate(instrumentInputs.Tree.Root)
	if err != nil {
		return &instrument.Result{
			Status: instrument.StatusNotMeasured,
			Reason: err.Error(),
		}, nil
	}
	reviewedFact, err := decodeLineageCorpusFact(opaqueFactBytes(instrumentInputs.Facts, LineageCorpusFactKey))
	if err != nil {
		return nil, err
	}
	observed, findings, err := evaluateLineageOracle(ctx)
	if err != nil {
		return nil, err
	}
	fixtureFindings, fixtureInputs, fixtureCount, err := evaluateFixtureLineages(ctx, layout)
	if err != nil {
		return nil, err
	}
	findings = append(findings, fixtureFindings...)
	inputs, err := collectLineageOracleInputs(layout)
	if err != nil {
		return nil, err
	}
	inputs = deduplicateInputs(append(inputs, fixtureInputs...))
	observed.fixtureLineages = fixtureCount
	return buildLineageOracleResult(observed, inputs, findings, reviewedFact), nil
}

// RenderText writes a measurement summary and any findings.
//
// Takes writer (io.Writer) which receives the report.
// Takes result (*instrument.Result) which holds the measurement and findings to display.
// Takes options (instrument.RenderOptions) which controls the level of detail.
//
// Returns error which reports a failure to write the report.
func (LineageOracle) RenderText(
	writer io.Writer,
	result *instrument.Result,
	options instrument.RenderOptions,
) error {
	payload, ok := result.Payload.(*PayloadLineageOracle)
	if !ok {
		_, err := fmt.Fprintf(writer, "%s: status=%s findings=%d\n", LineageOracleID, result.Status, len(result.Findings))
		return err
	}
	if _, err := fmt.Fprintf(
		writer,
		"%s: status=%s revisions=%d negative_controls=%d findings=%d",
		LineageOracleID,
		result.Status,
		len(payload.Revisions),
		payload.NegativeControls,
		len(result.Findings),
	); err != nil {
		return err
	}
	if payload.Reviewed != "" {
		if _, err := fmt.Fprintf(writer, " reviewed=%s", payload.Reviewed); err != nil {
			return err
		}
	}
	if _, err := io.WriteString(writer, "\n"); err != nil {
		return err
	}
	if options.Verbose || len(result.Findings) > 0 {
		for index := range result.Findings {
			finding := &result.Findings[index]
			if _, err := fmt.Fprintf(
				writer,
				"  [%s] %s:%d %s\n",
				finding.Code,
				finding.File,
				finding.Line,
				finding.Message,
			); err != nil {
				return err
			}
		}
	}
	return nil
}

// PayloadLineageOracle is the JSON payload emitted by periwinkle.lineage-oracle.
type PayloadLineageOracle struct {
	// Findings counts violations by finding code.
	Findings map[string]int `json:"findings"`

	// Schema identifies the JSON format and version.
	Schema string `json:"schema"`

	// Reviewed identifies the revision used for the baseline.
	Reviewed string `json:"reviewed,omitempty"`

	// GeneratedSHA256 records the digest of sorted output names and contents.
	GeneratedSHA256 string `json:"generated_sha256"`

	// Revisions lists fingerprints and compatibility IDs in revision order.
	Revisions []LineageRevisionRecord `json:"revisions"`

	// NegativeControls counts the breaking changes and revision gaps checked.
	NegativeControls int `json:"negative_controls"`

	// GeneratedFiles counts generated files.
	GeneratedFiles int `json:"generated_files"`

	// FixtureLineages counts real repository lineage fixtures verified.
	FixtureLineages int `json:"fixture_lineages,omitempty"`
}

// lineageOracleObservation captures deterministic oracle outputs for reporting and facts.
type lineageOracleObservation struct {
	// generatedSHA256 records the digest of sorted output names and contents.
	generatedSHA256 string

	// revisions lists fingerprints and compatibility IDs in revision order.
	revisions []LineageRevisionRecord

	// generatedFiles counts generated files.
	generatedFiles int

	// negativeControls counts the breaking changes and revision gaps checked.
	negativeControls int

	// fixtureLineages counts real repository lineage fixtures verified.
	fixtureLineages int
}

// oracleFixtureSet holds parsed schemas used by the lineage oracle checks.
type oracleFixtureSet struct {
	// revisionOne holds the original schema.
	revisionOne *periwinkle.Schema

	// revisionOneEpochOne holds the append-only evolution of the first revision.
	revisionOneEpochOne *periwinkle.Schema

	// revisionTwo holds the second revision.
	revisionTwo *periwinkle.Schema

	// revisionThree holds the third revision.
	revisionThree *periwinkle.Schema

	// removedField holds a schema with a field removed.
	removedField *periwinkle.Schema

	// changedSectionID holds a schema with a changed section identifier.
	changedSectionID *periwinkle.Schema
}

// namedOracleSchema pairs a parsed schema with its diagnostic label.
type namedOracleSchema struct {
	// schema holds the parsed revision.
	schema *periwinkle.Schema

	// label names the revision in diagnostic messages.
	label string
}

// buildLineageCorpusFact computes the reviewed lineage-corpus baseline fact.
//
// Takes reviewed (string) which identifies the reviewed revision or selects Git HEAD when
// empty.
// Takes recordedBy (string) which identifies the command to record in the fact.
//
// Returns *LineageCorpusFact which records the revision identifiers and output digest.
// Returns error which reports a failure to derive the baseline.
func buildLineageCorpusFact(ctx context.Context,
	reviewed string,
	recordedBy string,
) (*LineageCorpusFact, error) {
	observed, findings, err := evaluateLineageOracle(ctx)
	if err != nil {
		return nil, err
	}
	if len(findings) > 0 {
		return nil, fmt.Errorf("lineage oracle reported %d finding(s): %s", len(findings), findings[0].Message)
	}
	return &LineageCorpusFact{
		Schema:           lineageCorpusFactSchema,
		Reviewed:         reviewed,
		RecordedBy:       recordedBy,
		GeneratedSHA256:  observed.generatedSHA256,
		Revisions:        observed.revisions,
		GeneratedFiles:   observed.generatedFiles,
		NegativeControls: observed.negativeControls,
	}, nil
}

// buildLineageOracleResult assembles the deterministic Result for LineageOracle.
//
// Takes observed (lineageOracleObservation) which contains the measurements from the
// current tree.
// Takes inputs ([]instrument.InputFile) which identifies the files used by the
// measurement.
// Takes findings ([]instrument.Finding) which lists the violations found during the
// audit.
// Takes reviewedFact (*LineageCorpusFact) which supplies an optional baseline for
// comparison.
//
// Returns *instrument.Result which contains the measurement status, evidence and
// findings.
func buildLineageOracleResult(
	observed lineageOracleObservation,
	inputs []instrument.InputFile,
	findings []instrument.Finding,
	reviewedFact *LineageCorpusFact,
) *instrument.Result {
	var drift []instrument.Drift
	if reviewedFact != nil {
		driftFindings, driftRecords := compareLineageFact(observed, reviewedFact)
		findings = append(findings, driftFindings...)
		drift = append(drift, driftRecords...)
	}

	sortFindings(findings)
	sortDrifts(drift)

	reviewed := ""
	premiseFacts := []string{}
	if reviewedFact != nil {
		reviewed = reviewedFact.Reviewed
		premiseFacts = []string{LineageCorpusFactKey}
	}

	payload := &PayloadLineageOracle{
		Findings:         countFindings(findings),
		Schema:           lineageOracleSchema,
		Reviewed:         reviewed,
		GeneratedSHA256:  observed.generatedSHA256,
		Revisions:        observed.revisions,
		NegativeControls: observed.negativeControls,
		GeneratedFiles:   observed.generatedFiles,
		FixtureLineages:  observed.fixtureLineages,
	}

	status := instrument.StatusMeasured
	reason := ""
	if len(findings) > 0 {
		status = instrument.StatusRefuted
		reason = fmt.Sprintf("%d lineage oracle invariant violation(s)", len(findings))
	}

	units := len(observed.revisions) + observed.negativeControls + observed.fixtureLineages + 2
	return &instrument.Result{
		Payload:  payload,
		Status:   status,
		Reason:   reason,
		Inputs:   inputs,
		Findings: findings,
		Premises: []instrument.PremiseProposal{
			{
				Name:   LineageOracleID + "(oracle)",
				Scope:  instrument.PremiseReport,
				Config: "",
				Note:   "append-only compatibility ID is stable, fingerprints are distinct, breaking mutations are rejected, and MatchRevision checks Tier 1 before Tier 2 descending",
				Facts:  premiseFacts,
			},
		},
		Drift:   drift,
		Units:   units,
		Covered: units,
	}
}

// evaluateLineageOracle checks revision compatibility, deterministic output and dispatch
// order.
//
// Returns lineageOracleObservation which records the generated digest and revision
// identifiers.
// Returns []instrument.Finding which lists the violations found by the check.
// Returns error which reports a failure to resolve or generate the lineage.
func evaluateLineageOracle(ctx context.Context) (lineageOracleObservation, []instrument.Finding, error) {
	fixtures, err := parseOracleFixtures(ctx)
	if err != nil {
		return lineageOracleObservation{}, nil, err
	}

	findings, err := checkOracleCompatibilityAndFingerprints(ctx, fixtures)
	if err != nil {
		return lineageOracleObservation{}, nil, err
	}
	negatives, err := checkOracleNegativeControls(ctx, fixtures)
	if err != nil {
		return lineageOracleObservation{}, nil, err
	}
	findings = append(findings, negatives...)

	observed, determinismFindings, err := checkOracleLineageDeterminism(ctx)
	if err != nil {
		return lineageOracleObservation{}, nil, err
	}
	findings = append(findings, determinismFindings...)
	return observed, findings, nil
}

// parseOracleFixtures parses the embedded valid and breaking schema revisions.
//
// Returns oracleFixtureSet which contains the resolved reference schemas.
// Returns error which reports the first invalid revision.
func parseOracleFixtures(ctx context.Context) (oracleFixtureSet, error) {
	revisionOne, err := periwinkle.ParseNamedContext(ctx, "v1.pwk", []byte(lineageV1Source))
	if err != nil {
		return oracleFixtureSet{}, fmt.Errorf("parse v1 fixture: %w", err)
	}
	revisionOneEpochOne, err := periwinkle.ParseNamedContext(ctx, "v1_e1.pwk", []byte(lineageV1Epoch1Source))
	if err != nil {
		return oracleFixtureSet{}, fmt.Errorf("parse v1e1 fixture: %w", err)
	}
	revisionTwo, err := periwinkle.ParseNamedContext(ctx, "v2.pwk", []byte(lineageV2Source))
	if err != nil {
		return oracleFixtureSet{}, fmt.Errorf("parse v2 fixture: %w", err)
	}
	revisionThree, err := periwinkle.ParseNamedContext(ctx, "v3.pwk", []byte(lineageV3Source))
	if err != nil {
		return oracleFixtureSet{}, fmt.Errorf("parse v3 fixture: %w", err)
	}
	removedField, err := periwinkle.ParseNamedContext(ctx, "broken_remove.pwk", []byte(lineageBrokenRemoveField))
	if err != nil {
		return oracleFixtureSet{}, fmt.Errorf("parse broken remove fixture: %w", err)
	}
	changedSectionID, err := periwinkle.ParseNamedContext(ctx, "broken_id.pwk", []byte(lineageBrokenSectionID))
	if err != nil {
		return oracleFixtureSet{}, fmt.Errorf("parse broken id fixture: %w", err)
	}
	return oracleFixtureSet{
		revisionOne:         revisionOne,
		revisionOneEpochOne: revisionOneEpochOne,
		revisionTwo:         revisionTwo,
		revisionThree:       revisionThree,
		removedField:        removedField,
		changedSectionID:    changedSectionID,
	}, nil
}

// checkOracleCompatibilityAndFingerprints checks that appending fields preserves
// compatibility and that distinct revisions have distinct fingerprints.
//
// Takes fixtures (oracleFixtureSet) which contains the valid and incompatible reference
// revisions.
//
// Returns []instrument.Finding which lists the violations found by the check.
// Returns error which reports a failure to compare revisions.
func checkOracleCompatibilityAndFingerprints(ctx context.Context, fixtures oracleFixtureSet) ([]instrument.Finding, error) {
	var findings []instrument.Finding
	if fixtures.revisionOne.CompatibilityID() != fixtures.revisionOneEpochOne.CompatibilityID() {
		findings = append(findings, lineageFinding(
			codeCompatibilityIDDrift,
			"v1->v1e1",
			fmt.Sprintf(
				"append-only evolution changed CompatibilityID: v1=%#x v1e1=%#x",
				fixtures.revisionOne.CompatibilityID(),
				fixtures.revisionOneEpochOne.CompatibilityID(),
			),
			"preserve epoch-0 SchemaCompatibilityID invariance across append-only @since additions",
			lineageFileLabel,
		))
	}
	compatibilityErrors, err := periwinkle.CheckCompatibilityContext(ctx, fixtures.revisionOne, fixtures.revisionOneEpochOne)
	if err != nil {
		return nil, err
	}
	if len(compatibilityErrors) > 0 {
		findings = append(findings, lineageFinding(
			codeCompatibilityIDDrift,
			"v1->v1e1",
			fmt.Sprintf("append-only evolution failed CheckCompatibility: %s", compatibilityErrors[0].String()),
			"valid append-only @since additions must pass CheckCompatibility",
			lineageFileLabel,
		))
	}

	namedSchemas := []namedOracleSchema{
		{schema: fixtures.revisionOne, label: "v1"},
		{schema: fixtures.revisionOneEpochOne, label: "v1e1"},
		{schema: fixtures.revisionTwo, label: "v2"},
		{schema: fixtures.revisionThree, label: "v3"},
	}
	seenFingerprints := make(map[string]string, len(namedSchemas))
	for _, item := range namedSchemas {
		fingerprint := item.schema.Fingerprint()
		fingerprintHex := hex.EncodeToString(fingerprint[:])
		if prior, exists := seenFingerprints[fingerprintHex]; exists {
			findings = append(findings, lineageFinding(
				codeFingerprintCollision,
				item.label,
				fmt.Sprintf("fingerprint collision between %s and %s (%s)", prior, item.label, fingerprintHex),
				"ensure distinct schema definitions produce distinct SchemaFingerprint digests",
				lineageFileLabel,
			))
		}
		seenFingerprints[fingerprintHex] = item.label
	}
	return findings, nil
}

// checkOracleNegativeControls verifies breaking mutations and gap lineages are rejected.
//
// Takes fixtures (oracleFixtureSet) which contains the valid and incompatible reference
// revisions.
//
// Returns []instrument.Finding which lists the violations found by the check.
// Returns error which reports a failure to compare incompatible schemas.
func checkOracleNegativeControls(ctx context.Context, fixtures oracleFixtureSet) ([]instrument.Finding, error) {
	var findings []instrument.Finding
	for _, mutation := range []namedOracleSchema{
		{schema: fixtures.revisionTwo, label: "v1->v2"},
		{schema: fixtures.removedField, label: "v1->remove"},
		{schema: fixtures.changedSectionID, label: "v1->id"},
	} {
		incompatibilities, err := periwinkle.CheckCompatibilityContext(ctx, fixtures.revisionOne, mutation.schema)
		if err != nil {
			return nil, err
		}
		if len(incompatibilities) == 0 {
			findings = append(findings, lineageFinding(
				codeBreakingAccepted, mutation.label,
				"breaking revision passed CheckCompatibility", "reject incompatible changes to field types, fields and section IDs", lineageFileLabel))
		}
	}
	if _, gapErr := periwinkle.NewLineage([]periwinkle.LineageRevision{
		{Version: 1, Schema: fixtures.revisionOne},
		{Version: oracleRevisionCount, Schema: fixtures.revisionThree},
	}); gapErr == nil {
		findings = append(findings, lineageFinding(
			codeBreakingAccepted,
			"gap[V1,V3]",
			"non-contiguous lineage [V1, V3] was accepted by NewLineage",
			"NewLineage must reject revision gaps",
			lineageFileLabel,
		))
	}
	return findings, nil
}

// checkOracleLineageDeterminism checks repeatable generation and the revision search
// order.
//
// Returns lineageOracleObservation which records the generated digest and revision
// identifiers.
// Returns []instrument.Finding which lists the violations found by the check.
// Returns error which reports a failure to vet or generate the reference lineage.
func checkOracleLineageDeterminism(ctx context.Context) (lineageOracleObservation, []instrument.Finding, error) {
	lineage, err := buildCanonicalOracleLineage(ctx)
	if err != nil {
		return lineageOracleObservation{}, nil, err
	}
	var findings []instrument.Finding
	diagnostics, err := periwinkle.VetLineageContext(ctx, lineage)
	if err != nil {
		return lineageOracleObservation{}, nil, err
	}
	if len(diagnostics) > 0 {
		findings = append(findings, lineageFinding(
			codeBreakingAccepted,
			"lineage-vet",
			fmt.Sprintf("valid 3-revision lineage produced vet diagnostic: %s", diagnostics[0].String()),
			"valid contiguous lineages must vet cleanly",
			lineageFileLabel,
		))
	}
	options := []periwinkle.GenerateOption{periwinkle.WithEmitJSONInspect(true), periwinkle.WithEmitRocqDirectives(true)}
	firstFiles, err := periwinkle.GenerateLineageContext(ctx, lineage, options...)
	if err != nil {
		return lineageOracleObservation{}, nil, fmt.Errorf("GenerateLineage run 1: %w", err)
	}
	secondFiles, err := periwinkle.GenerateLineageContext(ctx, lineage, options...)
	if err != nil {
		return lineageOracleObservation{}, nil, fmt.Errorf("GenerateLineage run 2: %w", err)
	}
	firstDigest := hashGeneratedFiles(firstFiles)
	secondDigest := hashGeneratedFiles(secondFiles)
	if firstDigest != secondDigest {
		findings = append(findings, lineageFinding(
			codeLineageNondeterminism,
			"GenerateLineage",
			fmt.Sprintf("GenerateLineage was non-deterministic (%s != %s)", firstDigest, secondDigest),
			"ensure deterministic ordering across all emitted lineage files",
			"internal/codegen/emit_lineage.go",
		))
	}

	findings = append(findings, verifyMatchRevisionAST(firstFiles, []uint32{oracleRevisionCount, 2, 1})...)

	revisions := make([]LineageRevisionRecord, 0, oracleRevisionCount)
	for _, revision := range lineage.Revisions() {
		fingerprint := revision.Schema.Fingerprint()
		revisions = append(revisions, LineageRevisionRecord{
			Version:         revision.Version,
			Fingerprint:     hex.EncodeToString(fingerprint[:]),
			CompatibilityID: revision.Schema.CompatibilityID(),
		})
	}
	return lineageOracleObservation{
		generatedSHA256:  firstDigest,
		revisions:        revisions,
		generatedFiles:   len(firstFiles),
		negativeControls: oracleNegativeControlCount,
		fixtureLineages:  0,
	}, findings, nil
}

// buildCanonicalOracleLineage constructs the reference lineage with three revisions.
//
// Returns *periwinkle.Lineage which contains the three revisions in version order.
// Returns error which reports invalid schemas or an invalid revision sequence.
func buildCanonicalOracleLineage(ctx context.Context) (*periwinkle.Lineage, error) {
	revisionOne, err := periwinkle.ParseNamedContext(ctx, "v1.pwk", []byte(lineageV1Epoch1Source))
	if err != nil {
		return nil, fmt.Errorf("parse lineage v1: %w", err)
	}
	revisionTwo, err := periwinkle.ParseNamedContext(ctx, "v2.pwk", []byte(lineageV2Source))
	if err != nil {
		return nil, fmt.Errorf("parse lineage v2: %w", err)
	}
	revisionThree, err := periwinkle.ParseNamedContext(ctx, "v3.pwk", []byte(lineageV3Source))
	if err != nil {
		return nil, fmt.Errorf("parse lineage v3: %w", err)
	}
	return periwinkle.NewLineage([]periwinkle.LineageRevision{
		{Version: 1, Schema: revisionOne},
		{Version: 2, Schema: revisionTwo},
		{Version: oracleRevisionCount, Schema: revisionThree},
	})
}

// verifyMatchRevisionAST checks that fingerprint matching precedes compatibility
// matching.
//
// Takes files ([]periwinkle.GeneratedFile) which lists the generated Go files.
// Takes wantDescending ([]uint32) which lists the expected revisions from newest to
// oldest.
//
// Returns []instrument.Finding which lists the violations found by the check.
func verifyMatchRevisionAST(files []periwinkle.GeneratedFile, wantDescending []uint32) []instrument.Finding {
	for index := range files {
		file := &files[index]
		if !strings.HasSuffix(file.Name, "_lineage_pwk.go") {
			continue
		}
		fileSet := token.NewFileSet()
		parsed, err := parser.ParseFile(fileSet, file.Name, file.Content, 0)
		if err != nil {
			return []instrument.Finding{lineageFinding(
				codeDispatchTierViolation,
				file.Name,
				fmt.Sprintf("parse emitted lineage file failed: %v", err),
				"ensure GenerateLineage emits syntactically valid Go",
				file.Name,
			)}
		}
		matchFunction := findFunctionBySuffix(parsed, "_MatchRevision")
		if matchFunction == nil || matchFunction.Body == nil {
			return []instrument.Finding{lineageFinding(
				codeDispatchTierViolation,
				file.Name,
				"emitted lineage coordinator is missing pwk<Root>_MatchRevision",
				"emit pwk<Root>_MatchRevision with two-tier anti-downgrade dispatch",
				file.Name,
			)}
		}
		return checkMatchRevisionDelegation(file.Name, parsed, matchFunction, wantDescending)
	}
	return []instrument.Finding{lineageFinding(
		codeDispatchTierViolation,
		"lineage_coordinator",
		"GenerateLineage did not emit a *_lineage_pwk.go coordinator file",
		"emit the lineage coordinator file containing MatchRevision",
		"internal/codegen/emit_lineage.go",
	)}
}

// compareLineageFact compares observed lineage oracle output against a reviewed fact.
//
// Takes observed (lineageOracleObservation) which contains the measurements from the
// current tree.
// Takes reviewed (*LineageCorpusFact) which contains the reviewed baseline for
// comparison.
//
// Returns []instrument.Finding which lists the violations found by the check.
// Returns []instrument.Drift which lists the differences from the reviewed fact.
func compareLineageFact(
	observed lineageOracleObservation,
	reviewed *LineageCorpusFact,
) ([]instrument.Finding, []instrument.Drift) {
	var (
		findings []instrument.Finding
		drifts   []instrument.Drift
	)
	const factRelativePath = "hack/rocqhopper/facts/periwinkle.lineage-oracle/lineage-corpus.json"
	if observed.generatedSHA256 != reviewed.GeneratedSHA256 {
		findings = append(findings, lineageFinding(
			codeLineageFactDrift,
			"generated_sha256",
			fmt.Sprintf("lineage generated digest is %s, reviewed fact expects %s", observed.generatedSHA256, reviewed.GeneratedSHA256),
			"inspect the lineage codegen diff and re-record lineage-corpus.json if intended",
			factRelativePath,
		))
		drifts = append(drifts, instrument.Drift{
			Subject: LineageCorpusFactKey,
			Detail:  "lineage generated SHA-256 drifted from reviewed baseline",
		})
	}
	if !slices.Equal(observed.revisions, reviewed.Revisions) {
		findings = append(findings, lineageFinding(
			codeLineageFactDrift,
			"revisions",
			"lineage revision fingerprints or compatibility IDs drifted from reviewed fact",
			"review schema digest changes and re-record lineage-corpus.json if authorised",
			factRelativePath,
		))
		drifts = append(drifts, instrument.Drift{
			Subject: LineageCorpusFactKey,
			Detail:  "lineage revision digest list drifted from reviewed baseline",
		})
	}
	return findings, drifts
}

// lineageFinding constructs a Must finding for a lineage oracle violation.
//
// Takes code (string) which classifies the violation.
// Takes subject (string) which identifies the schema or operation under test.
// Takes message (string) which describes the violation.
// Takes suggestion (string) which describes how to resolve the finding.
// Takes file (string) which names the source in the finding.
//
// Returns instrument.Finding which identifies the violation, source and suggested
// correction.
func lineageFinding(code, subject, message, suggestion, file string) instrument.Finding {
	return instrument.Finding{
		Code:       code,
		Subject:    subject,
		Message:    message,
		Suggestion: suggestion,
		File:       file,
		Line:       1,
		Must:       true,
	}
}

// collectLineageOracleInputs lists existing lineage-related source files under
// layout.Root.
//
// Takes layout (*treeLayout) which locates the Periwinkle source files and fixtures.
//
// Returns []instrument.InputFile which identifies the source files used as evidence.
// Returns error which reports a failure to open or close the source tree.
func collectLineageOracleInputs(layout *treeLayout) (inputs []instrument.InputFile, err error) {
	candidates := []string{
		"go.mod",
		"lineage.go",
		"internal/codegen/emit_lineage.go",
		"internal/codegen/emit_lineage_match.go",
		"internal/compatibility/compatibility.go",
		"internal/compatibility/lineage.go",
		"internal/compatibility/vet.go",
		"internal/schema/fingerprint.go",
		"internal/schema/lineage.go",
		"wire/lineage_match.go",
	}
	root, err := OpenDirectory(layout.Root, safedisk.ModeReadOnly)
	if err != nil {
		return nil, err
	}
	defer func() { err = errors.Join(err, root.Close()) }()
	inputs = make([]instrument.InputFile, 0, len(candidates))
	for _, relativePath := range candidates {
		if isRegularFile(root, filepath.FromSlash(relativePath)) {
			fullPath := filepath.Join(layout.Root, filepath.FromSlash(relativePath))
			inputs = append(inputs, instrument.InputFile{Path: fullPath, Role: relativePath})
		}
	}
	return inputs, nil
}
