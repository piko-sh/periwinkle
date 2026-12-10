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
	"cmp"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"path/filepath"
	"slices"
	"strings"

	"piko.sh/safedisk"

	"piko.sh/periwinkle"
	"rocqhopper.sh/rocqhopper/kit/fact"
	"rocqhopper.sh/rocqhopper/kit/instrument"
)

const (
	// SchemaCorpusID identifies SchemaCorpus in RocqHopper.
	SchemaCorpusID = "periwinkle.schema-corpus"

	// schemaCorpusVersion identifies the instrument version.
	schemaCorpusVersion = "1"

	// schemaCorpusSchema identifies the result payload format.
	schemaCorpusSchema = SchemaCorpusID + "/1"

	// codeSchemaParseFailed identifies an invalid schema fixture.
	codeSchemaParseFailed = "schema-parse-failed"

	// codeFormatNotIdempotent identifies a formatting error or unstable output.
	codeFormatNotIdempotent = "format-not-idempotent"

	// codeVetDiagnostic identifies a diagnostic for a corpus schema.
	codeVetDiagnostic = "vet-diagnostic"

	// codeCompatibilityNotReflexive identifies a schema incompatible with itself.
	codeCompatibilityNotReflexive = "compatibility-not-reflexive"

	// codeGenerationFailed identifies a failed generation attempt.
	codeGenerationFailed = "codegen-failed"

	// codeGenerationNondeterminism flags inconsistent output for the same schema.
	codeGenerationNondeterminism = "codegen-nondeterministic"

	// codeCorpusFactDrift identifies a changed, missing or extra schema fixture.
	codeCorpusFactDrift = "corpus-fact-drift"

	// shortDigestLength sets the number of hexadecimal digits shown in text reports.
	shortDigestLength = 12
)

// SchemaCorpus checks parsing, compatibility and generation for schema fixtures.
type SchemaCorpus struct{}

// Info describes periwinkle.schema-corpus to RocqHopper.
//
// Returns instrument.Info which describes the instrument's scope, cost and finding codes.
func (SchemaCorpus) Info() instrument.Info {
	return instrument.Info{
		ID:            SchemaCorpusID,
		Version:       schemaCorpusVersion,
		Summary:       "audit .pwk corpus fixtures for parse, format idempotency, vet, compatibility, and deterministic codegen",
		PayloadSchema: schemaCorpusSchema,
		Scope:         instrument.ScopeRun,
		Cost:          instrument.CostCheap,
		InCheck:       instrument.InCheckOptIn,
		Facts:         []fact.Spec{schemaCorpusFactSpec()},
		Codes: []instrument.Code{
			{ID: codeSchemaParseFailed, Summary: "a .pwk corpus fixture failed periwinkle.ParseNamed"},
			{ID: codeFormatNotIdempotent, Summary: "periwinkle.Format failed or was not idempotent on a .pwk fixture"},
			{ID: codeVetDiagnostic, Summary: "periwinkle.Vet reported one or more diagnostics on a .pwk fixture"},
			{ID: codeCompatibilityNotReflexive, Summary: "periwinkle.CheckCompatibility was not reflexive on a .pwk fixture"},
			{ID: codeGenerationFailed, Summary: "periwinkle.Generate failed on a .pwk fixture"},
			{ID: codeGenerationNondeterminism, Summary: "two periwinkle.Generate runs produced different output digests"},
			{ID: codeCorpusFactDrift, Summary: "corpus fixtures or their generated digests drifted from the reviewed fact"},
		},
		Executes: false,
	}
}

// Supports reports whether tree points to a Periwinkle checkout with a schema corpus.
//
// Takes tree (instrument.Tree) which identifies the source tree to inspect.
//
// Returns instrument.Support which reports whether the tree is supported and explains any
// refusal.
func (SchemaCorpus) Supports(ctx context.Context, tree instrument.Tree) instrument.Support {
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
		Shape:  "periwinkle-corpus",
		Reason: "",
		OK:     true,
	}
}

// Run checks schema fixtures and compares the results with any reviewed baseline.
//
// Takes instrumentInputs (*instrument.Inputs) which supplies the source tree,
// configuration and available facts.
//
// Returns *instrument.Result which contains the measurement status, evidence and
// findings.
// Returns error which reports cancellation or a failure to evaluate the instrument.
func (SchemaCorpus) Run(ctx context.Context, instrumentInputs *instrument.Inputs) (*instrument.Result, error) {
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
	reviewedFact, err := decodeSchemaCorpusFact(opaqueFactBytes(instrumentInputs.Facts, SchemaCorpusFactKey))
	if err != nil {
		return nil, err
	}
	fixtures, err := collectCorpusFixtures(ctx, layout)
	if err != nil {
		return nil, err
	}
	entries, inputs, findings, err := auditCorpusFixtures(ctx, layout.Root, fixtures)
	if err != nil {
		return nil, err
	}
	return buildSchemaCorpusResult(layout, fixtures, entries, inputs, findings, reviewedFact), nil
}

// RenderText writes a measurement summary and any findings.
//
// Takes writer (io.Writer) which receives the report.
// Takes result (*instrument.Result) which holds the measurement and findings to display.
// Takes options (instrument.RenderOptions) which controls the level of detail.
//
// Returns error which reports a failure to write the report.
func (SchemaCorpus) RenderText(
	writer io.Writer,
	result *instrument.Result,
	options instrument.RenderOptions,
) error {
	payload, ok := result.Payload.(*PayloadSchemaCorpus)
	if !ok {
		_, err := fmt.Fprintf(writer, "%s: status=%s findings=%d\n", SchemaCorpusID, result.Status, len(result.Findings))
		return err
	}
	if _, err := fmt.Fprintf(
		writer,
		"%s: status=%s fixtures=%d verified=%d findings=%d",
		SchemaCorpusID,
		result.Status,
		payload.FixtureCount,
		payload.Verified,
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
	return renderCorpusDetails(writer, payload.Entries, result.Findings, options.Verbose)
}

// PayloadSchemaCorpus is the JSON payload emitted by periwinkle.schema-corpus.
type PayloadSchemaCorpus struct {
	// Findings counts violations by finding code.
	Findings map[string]int `json:"findings"`

	// Schema identifies the JSON format and version.
	Schema string `json:"schema"`

	// Reviewed identifies the revision used for the baseline.
	Reviewed string `json:"reviewed,omitempty"`

	// Entries lists the results for individual schema fixtures.
	Entries []CorpusEntry `json:"entries"`

	// FixtureCount counts the schema files in the corpus.
	FixtureCount int `json:"fixture_count"`

	// Verified counts the entries with a generated digest.
	Verified int `json:"verified"`
}

// corpusFixture identifies one .pwk schema file in the repository corpus.
type corpusFixture struct {
	// label names the fixture in reports and facts (e.g. manifest.pwk or
	// multiroot/telemetry_multiroot.pwk).
	label string

	// relative locates the fixture relative to the repository root.
	relative string

	// fullPath gives the absolute path on disk.
	fullPath string
}

// buildSchemaCorpusResult assembles the deterministic instrument.Result for SchemaCorpus.
//
// Takes layout (*treeLayout) which locates the Periwinkle source tree and fixture dirs.
// Takes fixtures ([]corpusFixture) which lists the audited schema fixtures.
// Takes entries ([]CorpusEntry) which contains the fixture results.
// Takes inputs ([]instrument.InputFile) which identifies the files used by the
// measurement.
// Takes findings ([]instrument.Finding) which lists the violations found during the
// audit.
// Takes reviewedFact (*SchemaCorpusFact) which supplies an optional baseline for
// comparison.
//
// Returns *instrument.Result which contains the measurement status, evidence and
// findings.
func buildSchemaCorpusResult(
	layout *treeLayout,
	fixtures []corpusFixture,
	entries []CorpusEntry,
	inputs []instrument.InputFile,
	findings []instrument.Finding,
	reviewedFact *SchemaCorpusFact,
) *instrument.Result {
	var drift []instrument.Drift
	if reviewedFact != nil {
		driftFindings, driftRecords := compareCorpusFact(layout.SchemaCorpusDir, fixtures, entries, reviewedFact)
		findings = append(findings, driftFindings...)
		drift = append(drift, driftRecords...)
	}

	sortFindings(findings)
	sortDrifts(drift)

	reviewed := ""
	premiseFacts := []string{}
	if reviewedFact != nil {
		reviewed = reviewedFact.Reviewed
		premiseFacts = []string{SchemaCorpusFactKey}
	}

	payload := &PayloadSchemaCorpus{
		Findings:     countFindings(findings),
		Schema:       schemaCorpusSchema,
		Reviewed:     reviewed,
		Entries:      entries,
		FixtureCount: len(fixtures),
		Verified:     len(entries),
	}

	status := instrument.StatusMeasured
	reason := ""
	if len(findings) > 0 {
		status = instrument.StatusRefuted
		reason = fmt.Sprintf("%d schema corpus invariant violation(s)", len(findings))
	}

	return &instrument.Result{
		Payload:  payload,
		Status:   status,
		Reason:   reason,
		Inputs:   inputs,
		Findings: findings,
		Premises: []instrument.PremiseProposal{
			{
				Name:   SchemaCorpusID + "(corpus)",
				Scope:  instrument.PremiseReport,
				Config: "",
				Note:   "all .pwk fixtures parse, format idempotently and semantically equivalently, pass vet and reflexive compatibility, and generate deterministic Go",
				Facts:  premiseFacts,
			},
		},
		Drift:   drift,
		Units:   len(fixtures),
		Covered: len(fixtures),
	}
}

// renderCorpusDetails prints optional per-fixture details and findings.
//
// Takes writer (io.Writer) which receives the report.
// Takes entries ([]CorpusEntry) which contains the fixture results.
// Takes findings ([]instrument.Finding) which lists the violations found during the
// audit.
// Takes verbose (bool) which enables the per-item details.
//
// Returns error which reports an output failure.
func renderCorpusDetails(
	writer io.Writer,
	entries []CorpusEntry,
	findings []instrument.Finding,
	verbose bool,
) error {
	if verbose {
		for index := range entries {
			entry := &entries[index]
			digest := entry.GeneratedSHA256
			if len(digest) > shortDigestLength {
				digest = digest[:shortDigestLength]
			}
			if _, err := fmt.Fprintf(
				writer,
				"  %s schema=%s root=%s sections=%d sha256=%s\n",
				entry.File,
				entry.SchemaName,
				entry.RootRecord,
				entry.SectionCount,
				digest,
			); err != nil {
				return err
			}
		}
	}
	for index := range findings {
		finding := &findings[index]
		if _, err := fmt.Fprintf(writer, "  [%s] %s: %s\n", finding.Code, finding.Subject, finding.Message); err != nil {
			return err
		}
	}
	return nil
}

// buildSchemaCorpusFact records a reviewed baseline for all .pwk fixtures in layout.
//
// Takes layout (*treeLayout) which locates the Periwinkle source files and fixtures.
// Takes reviewed (string) which identifies the reviewed revision or selects Git HEAD when
// empty.
// Takes recordedBy (string) which identifies the command to record in the fact.
//
// Returns *SchemaCorpusFact which records the verified fixture results.
// Returns error which reports a failure to derive the baseline.
func buildSchemaCorpusFact(ctx context.Context,
	layout *treeLayout,
	reviewed string,
	recordedBy string,
) (*SchemaCorpusFact, error) {
	fixtures, err := collectCorpusFixtures(ctx, layout)
	if err != nil {
		return nil, err
	}
	entries, _, findings, err := auditCorpusFixtures(ctx, layout.Root, fixtures)
	if err != nil {
		return nil, err
	}
	if len(findings) > 0 {
		return nil, fmt.Errorf(
			"cannot record schema-corpus fact with %d failing fixture(s); first: %s: %s",
			len(findings),
			findings[0].Subject,
			findings[0].Message,
		)
	}
	return &SchemaCorpusFact{
		Schema:     schemaCorpusFactSchema,
		Reviewed:   reviewed,
		RecordedBy: recordedBy,
		Entries:    entries,
	}, nil
}

// collectCorpusFixtures gathers .pwk fixtures from schemas and optional multiroot, digest
// and cyclicroot directories.
//
// Takes layout (*treeLayout) which locates the Periwinkle source tree and fixture dirs.
//
// Returns []corpusFixture which lists discovered fixtures in deterministic label order.
// Returns error which reports cancellation, excessive fixtures or a listing error.
func collectCorpusFixtures(ctx context.Context, layout *treeLayout) ([]corpusFixture, error) {
	sources := []struct {
		directory string
		prefix    string
	}{
		{directory: layout.SchemaCorpusDir, prefix: ""},
		{directory: layout.MultiRootDir, prefix: "multiroot/"},
		{directory: layout.DigestDir, prefix: "digest/"},
		{directory: layout.CyclicRootDir, prefix: "cyclicroot/"},
	}
	var fixtures []corpusFixture
	for _, source := range sources {
		if source.directory == "" {
			continue
		}
		names, err := listCorpusFiles(ctx, source.directory)
		if err != nil {
			return nil, err
		}
		for _, name := range names {
			if len(fixtures) >= maxCorpusFiles {
				return nil, fmt.Errorf("%w: more than %d schema files", errBudget, maxCorpusFiles)
			}
			fullPath := filepath.Join(source.directory, name)
			relative, relErr := filepath.Rel(layout.Root, fullPath)
			if relErr != nil {
				return nil, fmt.Errorf("locate corpus fixture %s: %w", fullPath, relErr)
			}
			fixtures = append(fixtures, corpusFixture{
				label:    source.prefix + name,
				relative: relative,
				fullPath: fullPath,
			})
		}
	}
	slices.SortFunc(fixtures, func(left, right corpusFixture) int {
		return cmp.Compare(left.label, right.label)
	})
	return fixtures, nil
}

// listCorpusFiles returns the sorted names of all .pwk files in corpusDirectory.
//
// Takes corpusDirectory (string) which locates the schema fixture directory.
//
// Returns []string which lists the schema filenames in lexical order.
// Returns error which reports a read failure or an excessive fixture count.
func listCorpusFiles(ctx context.Context, corpusDirectory string) ([]string, error) {
	directoryEntries, err := readEntries(ctx, corpusDirectory, ".", maxSourceFiles)
	if err != nil {
		return nil, fmt.Errorf("read corpus dir %s: %w", corpusDirectory, err)
	}
	files := make([]string, 0, len(directoryEntries))
	for _, entry := range directoryEntries {
		if entry.IsDir() || filepath.Ext(entry.Name()) != ".pwk" {
			continue
		}
		if len(files) >= maxCorpusFiles {
			return nil, fmt.Errorf("%w: more than %d schema files", errBudget, maxCorpusFiles)
		}
		files = append(files, entry.Name())
	}
	slices.Sort(files)
	return files, nil
}

// auditCorpusFixtures audits each .pwk fixture through one read-only sandbox and collects
// verified entries, input files and findings.
//
// Takes root (string) which locates the repository root confining all fixture reads.
// Takes fixtures ([]corpusFixture) which lists the schema fixtures to check.
//
// Returns []CorpusEntry which lists the fixtures that produced generated files.
// Returns []instrument.InputFile which identifies the source files used as evidence.
// Returns []instrument.Finding which lists the violations found by the check.
// Returns error which reports cancellation or an unreadable fixture.
func auditCorpusFixtures(ctx context.Context,
	root string,
	fixtures []corpusFixture,
) (entries []CorpusEntry, inputs []instrument.InputFile, findings []instrument.Finding, err error) {
	sandbox, err := OpenDirectory(root, safedisk.ModeReadOnly)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("open corpus root %s: %w", root, err)
	}
	defer func() { err = errors.Join(err, sandbox.Close()) }()

	entries = make([]CorpusEntry, 0, len(fixtures))
	inputs = make([]instrument.InputFile, 0, len(fixtures))
	remaining := int64(maxTotalBytes)
	for _, fixture := range fixtures {
		if err := context.Cause(ctx); err != nil {
			return nil, nil, nil, err
		}
		inputs = append(inputs, instrument.InputFile{Path: fixture.fullPath, Role: "schema fixture"})
		source, readErr := ReadRegular(sandbox, fixture.relative, min(remaining, maxSourceBytes))
		remaining -= int64(len(source))
		if readErr != nil {
			return nil, nil, nil, fmt.Errorf("read %s: %w", fixture.fullPath, readErr)
		}
		entry, fileFindings, fixtureErr := auditSingleFixture(ctx, fixture.label, fixture.fullPath, source)
		if fixtureErr != nil {
			return nil, nil, nil, fixtureErr
		}
		if err := context.Cause(ctx); err != nil {
			return nil, nil, nil, err
		}
		findings = append(findings, fileFindings...)
		if entry != nil {
			entries = append(entries, *entry)
		}
	}
	return entries, inputs, findings, nil
}

// auditSingleFixture checks parsing, formatting, semantic equivalence, vetting,
// compatibility and repeatable generation.
//
// Takes fileName (string) which identifies the schema fixture in diagnostics.
// Takes fullPath (string) which locates the source file on disk.
// Takes source ([]byte) which holds the complete schema text.
//
// Returns *CorpusEntry which contains the fixture result or is nil when generation fails.
// Returns []instrument.Finding which lists the violations found by the check.
// Returns error which reports a failed vet or compatibility operation.
func auditSingleFixture(ctx context.Context,
	fileName string,
	fullPath string,
	source []byte,
) (*CorpusEntry, []instrument.Finding, error) {
	parsed, err := periwinkle.ParseNamedContext(ctx, fileName, source)
	if err != nil {
		return nil, []instrument.Finding{
			corpusFinding(codeSchemaParseFailed, fileName, err.Error(), "fix the .pwk syntax or resolver error in the fixture", fullPath, 1),
		}, nil
	}

	var findings []instrument.Finding
	diagnostics, err := periwinkle.VetContext(ctx, parsed)
	if err != nil {
		return nil, nil, fmt.Errorf("vet %s: %w", fileName, err)
	}
	if len(diagnostics) > 0 {
		message := fmt.Sprintf("Vet reported %d diagnostic(s); first: %s", len(diagnostics), diagnostics[0].String())
		findings = append(findings, corpusFinding(codeVetDiagnostic, fileName, message, "resolve all semantic vet diagnostics in the corpus fixture", fullPath, diagnostics[0].Line))
	}
	formatFindings, err := checkFormatIdempotentAndEquivalent(ctx, fileName, fullPath, source, parsed, len(diagnostics) == 0)
	if err != nil {
		return nil, nil, err
	}
	findings = append(findings, formatFindings...)
	compatibilityErrors, err := periwinkle.CheckCompatibilityContext(ctx, parsed, parsed)
	if err != nil {
		return nil, nil, fmt.Errorf("check %s: %w", fileName, err)
	}
	if len(compatibilityErrors) > 0 {
		message := fmt.Sprintf("CheckCompatibility(s, s) reported %d error(s); first: %s", len(compatibilityErrors), compatibilityErrors[0].String())
		findings = append(findings, corpusFinding(codeCompatibilityNotReflexive, fileName, message, "ensure CheckCompatibility is reflexive for every valid schema", fullPath, 1))
	}

	entry, generationFindings := checkDeterministicGeneration(ctx, fileName, fullPath, parsed)
	findings = append(findings, generationFindings...)
	return entry, findings, nil
}

// checkFormatIdempotentAndEquivalent verifies Format idempotency and semantic equivalence
// of Parse(Format(source)) against parsed.
//
// Takes fileName (string) which identifies the schema fixture in diagnostics.
// Takes fullPath (string) which locates the source file on disk.
// Takes source ([]byte) which holds the complete schema text.
// Takes parsed (*periwinkle.Schema) which holds the parsed original schema.
// Takes originalCleanVet (bool) which reports whether parsed vetted without diagnostics.
//
// Returns []instrument.Finding which lists formatting or semantic-drift violations.
// Returns error which reports cancellation or a failed vet or compatibility call.
func checkFormatIdempotentAndEquivalent(
	ctx context.Context,
	fileName string,
	fullPath string,
	source []byte,
	parsed *periwinkle.Schema,
	originalCleanVet bool,
) ([]instrument.Finding, error) {
	formattedFirst, err := periwinkle.FormatContext(ctx, source)
	if err != nil {
		return []instrument.Finding{corpusFinding(
			codeFormatNotIdempotent,
			fileName,
			fmt.Sprintf("first Format call failed: %v", err),
			"fix periwinkle.Format handling for this schema",
			fullPath,
			1,
		)}, nil
	}
	formattedSecond, secondErr := periwinkle.FormatContext(ctx, formattedFirst)
	if secondErr != nil || !bytes.Equal(formattedFirst, formattedSecond) {
		detail := "Format(Format(src)) differed from Format(src)"
		if secondErr != nil {
			detail = fmt.Sprintf("second Format call failed: %v", secondErr)
		}
		return []instrument.Finding{corpusFinding(
			codeFormatNotIdempotent,
			fileName,
			detail,
			"ensure periwinkle.Format is strictly idempotent",
			fullPath,
			1,
		)}, nil
	}
	return checkFormattedSemanticEquivalence(ctx, fileName, fullPath, formattedFirst, parsed, originalCleanVet)
}

// checkFormattedSemanticEquivalence verifies that Parse(Format(src)) preserves
// fingerprint, compatibility ID, clean vet and bidirectional compatibility.
//
// Takes fileName (string) which identifies the schema fixture in diagnostics.
// Takes fullPath (string) which locates the source file on disk.
// Takes formatted ([]byte) which holds the formatted schema text.
// Takes original (*periwinkle.Schema) which holds the parsed original schema.
// Takes originalCleanVet (bool) which reports whether original vetted cleanly.
//
// Returns []instrument.Finding which lists semantic differences introduced by Format.
// Returns error which reports cancellation or a failed vet or compatibility call.
func checkFormattedSemanticEquivalence(
	ctx context.Context,
	fileName string,
	fullPath string,
	formatted []byte,
	original *periwinkle.Schema,
	originalCleanVet bool,
) ([]instrument.Finding, error) {
	reformatted, err := periwinkle.ParseNamedContext(ctx, fileName, formatted)
	if err != nil {
		return []instrument.Finding{corpusFinding(
			codeFormatNotIdempotent, fileName,
			fmt.Sprintf("Parse(Format(src)) failed: %v", err),
			"ensure periwinkle.Format always emits valid parseable schemas", fullPath, 1,
		)}, nil
	}
	findings := compareFormattedIdentities(fileName, fullPath, original, reformatted)
	if originalCleanVet {
		reformattedDiagnostics, vetErr := periwinkle.VetContext(ctx, reformatted)
		if vetErr != nil {
			return nil, fmt.Errorf("vet formatted %s: %w", fileName, vetErr)
		}
		if len(reformattedDiagnostics) > 0 {
			findings = append(findings, corpusFinding(
				codeFormatNotIdempotent, fileName,
				fmt.Sprintf("Vet(Parse(Format(src))) reported %d diagnostic(s): %s", len(reformattedDiagnostics), reformattedDiagnostics[0].String()),
				"ensure periwinkle.Format preserves clean vet results", fullPath, 1,
			))
		}
	}
	compatibilityFindings, err := checkBidirectionalFormatCompatibility(ctx, fileName, fullPath, original, reformatted)
	if err != nil {
		return nil, err
	}
	return append(findings, compatibilityFindings...), nil
}

// compareFormattedIdentities checks fingerprint and compatibility ID equivalence after
// formatting.
//
// Takes fileName (string) which identifies the schema fixture in diagnostics.
// Takes fullPath (string) which locates the source file on disk.
// Takes original (*periwinkle.Schema) which holds the parsed original schema.
// Takes reformatted (*periwinkle.Schema) which holds Parse(Format(src)).
//
// Returns []instrument.Finding which reports any identity change.
func compareFormattedIdentities(
	fileName string,
	fullPath string,
	original *periwinkle.Schema,
	reformatted *periwinkle.Schema,
) []instrument.Finding {
	var findings []instrument.Finding
	if reformatted.Fingerprint() != original.Fingerprint() {
		findings = append(findings, corpusFinding(
			codeFormatNotIdempotent, fileName,
			"Parse(Format(src)) changed SchemaFingerprint",
			"ensure periwinkle.Format preserves schema semantics and fingerprint", fullPath, 1,
		))
	}
	if reformatted.CompatibilityID() != original.CompatibilityID() {
		findings = append(findings, corpusFinding(
			codeFormatNotIdempotent, fileName,
			"Parse(Format(src)) changed SchemaCompatibilityID",
			"ensure periwinkle.Format preserves schema compatibility identity", fullPath, 1,
		))
	}
	return findings
}

// checkBidirectionalFormatCompatibility checks original<->reformatted compatibility.
//
// Takes fileName (string) which identifies the schema fixture in diagnostics.
// Takes fullPath (string) which locates the source file on disk.
// Takes original (*periwinkle.Schema) which holds the parsed original schema.
// Takes reformatted (*periwinkle.Schema) which holds Parse(Format(src)).
//
// Returns []instrument.Finding which reports broken bidirectional compatibility.
// Returns error which reports cancellation or a compatibility check failure.
func checkBidirectionalFormatCompatibility(
	ctx context.Context,
	fileName string,
	fullPath string,
	original *periwinkle.Schema,
	reformatted *periwinkle.Schema,
) ([]instrument.Finding, error) {
	forwardErrors, err := periwinkle.CheckCompatibilityContext(ctx, original, reformatted)
	if err != nil {
		return nil, fmt.Errorf("check compatibility original->formatted %s: %w", fileName, err)
	}
	backwardErrors, err := periwinkle.CheckCompatibilityContext(ctx, reformatted, original)
	if err != nil {
		return nil, fmt.Errorf("check compatibility formatted->original %s: %w", fileName, err)
	}
	if len(forwardErrors) == 0 && len(backwardErrors) == 0 {
		return nil, nil
	}
	return []instrument.Finding{corpusFinding(
		codeFormatNotIdempotent, fileName,
		fmt.Sprintf("Parse(Format(src)) broke bidirectional compatibility (forward=%d backward=%d)", len(forwardErrors), len(backwardErrors)),
		"ensure periwinkle.Format produces a schema bidirectionally compatible with the original", fullPath, 1,
	)}, nil
}

// checkDeterministicGeneration compares SHA-256 digests from two generation runs.
//
// Takes fileName (string) which identifies the schema fixture in diagnostics.
// Takes fullPath (string) which locates the source file on disk.
// Takes parsed (*periwinkle.Schema) which contains the resolved schema.
//
// Returns *CorpusEntry which contains the fixture result or is nil when generation fails.
// Returns []instrument.Finding which lists the violations found by the check.
func checkDeterministicGeneration(ctx context.Context,
	fileName string,
	fullPath string,
	parsed *periwinkle.Schema,
) (*CorpusEntry, []instrument.Finding) {
	firstGeneration, err := periwinkle.GenerateContext(ctx, parsed)
	if err != nil {
		return nil, []instrument.Finding{
			corpusFinding(codeGenerationFailed, fileName, err.Error(), "fix code generation for this corpus fixture", fullPath, 1),
		}
	}
	secondGeneration, err := periwinkle.GenerateContext(ctx, parsed)
	if err != nil {
		message := fmt.Sprintf("second Generate call failed: %v", err)
		return nil, []instrument.Finding{
			corpusFinding(codeGenerationFailed, fileName, message, "fix code generation repeatability for this corpus fixture", fullPath, 1),
		}
	}

	var findings []instrument.Finding
	firstDigest := hashGeneratedFiles(firstGeneration)
	secondDigest := hashGeneratedFiles(secondGeneration)
	if firstDigest != secondDigest {
		message := fmt.Sprintf("Generate SHA-256 differed across runs (%s vs %s)", firstDigest, secondDigest)
		findings = append(findings, corpusFinding(codeGenerationNondeterminism, fileName, message, "eliminate non-deterministic ordering in internal/codegen", fullPath, 1))
	}

	fingerprint := parsed.Fingerprint()
	entry := &CorpusEntry{
		File:            fileName,
		SchemaName:      parsed.Name(),
		PackageName:     parsed.Package(),
		RootRecord:      parsed.RootRecord(),
		Fingerprint:     hex.EncodeToString(fingerprint[:]),
		GeneratedSHA256: firstDigest,
		CompatibilityID: parsed.CompatibilityID(),
		SectionCount:    len(parsed.Sections()),
		GeneratedFiles:  len(firstGeneration),
		RootSectionID:   parsed.RootSectionID(),
	}
	return entry, findings
}

// corpusFinding constructs a Must finding for a schema corpus invariant violation.
//
// Takes code (string) which classifies the violation.
// Takes subject (string) which identifies the schema or operation under test.
// Takes message (string) which describes the violation.
// Takes suggestion (string) which describes how to resolve the finding.
// Takes file (string) which names the source in the finding.
// Takes line (int) which identifies the source line.
//
// Returns instrument.Finding which identifies the violation, source and suggested
// correction.
func corpusFinding(code, subject, message, suggestion, file string, line int) instrument.Finding {
	return instrument.Finding{
		Code:       code,
		Subject:    subject,
		Message:    message,
		Suggestion: suggestion,
		File:       file,
		Line:       line,
		Must:       true,
	}
}

// hashGeneratedFiles computes a deterministic SHA-256 over generated files sorted by
// name.
//
// Takes files ([]periwinkle.GeneratedFile) which contains the generated files in any
// order.
//
// Returns string which contains the hexadecimal SHA-256 digest.
func hashGeneratedFiles(files []periwinkle.GeneratedFile) string {
	sorted := slices.Clone(files)
	slices.SortFunc(sorted, func(left, right periwinkle.GeneratedFile) int {
		return cmp.Compare(left.Name, right.Name)
	})
	hasher := sha256.New()
	for index := range sorted {
		_, _ = hasher.Write([]byte(sorted[index].Name))
		_, _ = hasher.Write([]byte{0})
		_, _ = hasher.Write(sorted[index].Content)
		_, _ = hasher.Write([]byte{0})
	}
	return hex.EncodeToString(hasher.Sum(nil))
}

// compareCorpusFact compares observed corpus entries against the reviewed baseline fact.
//
// Takes corpusDirectory (string) which locates the primary schema fixture directory.
// Takes fixtures ([]corpusFixture) which maps fixture labels to their paths on disk.
// Takes observed ([]CorpusEntry) which contains the measurements from the current tree.
// Takes reviewed (*SchemaCorpusFact) which contains the reviewed baseline for comparison.
//
// Returns []instrument.Finding which lists the violations found by the check.
// Returns []instrument.Drift which lists the differences from the reviewed fact.
func compareCorpusFact(
	corpusDirectory string,
	fixtures []corpusFixture,
	observed []CorpusEntry,
	reviewed *SchemaCorpusFact,
) ([]instrument.Finding, []instrument.Drift) {
	observedByFile := indexCorpusEntries(observed)
	reviewedByFile := indexCorpusEntries(reviewed.Entries)
	fixturePathByLabel := make(map[string]string, len(fixtures))
	for _, fixture := range fixtures {
		fixturePathByLabel[fixture.label] = fixture.fullPath
	}

	var (
		findings []instrument.Finding
		drifts   []instrument.Drift
	)

	for index := range observed {
		entry := &observed[index]
		expected, ok := reviewedByFile[entry.File]
		filePath := fixturePathByLabel[entry.File]
		if filePath == "" {
			filePath = filepath.Join(corpusDirectory, entry.File)
		}
		if !ok {
			detail := fmt.Sprintf("fixture %s is not in the reviewed schema-corpus fact", entry.File)
			findings = append(findings, corpusFinding(codeCorpusFactDrift, entry.File, detail, "run periwinkle-rh record-facts and review the new corpus fixture", filePath, 1))
			drifts = append(drifts, instrument.Drift{Subject: entry.File, Detail: detail})
			continue
		}
		if differences := diffCorpusEntry(entry, expected); len(differences) > 0 {
			detail := strings.Join(differences, "; ")
			findings = append(findings, corpusFinding(codeCorpusFactDrift, entry.File, detail, "review the schema or codegen change and refresh the fact with periwinkle-rh record-facts", filePath, 1))
			drifts = append(drifts, instrument.Drift{Subject: entry.File, Detail: detail})
		}
	}

	for index := range reviewed.Entries {
		expected := &reviewed.Entries[index]
		if _, ok := observedByFile[expected.File]; !ok {
			detail := fmt.Sprintf("reviewed fixture %s is missing from the tree", expected.File)
			findings = append(findings, corpusFinding(codeCorpusFactDrift, expected.File, detail, "restore the fixture or update the reviewed schema-corpus fact", corpusDirectory, 0))
			drifts = append(drifts, instrument.Drift{Subject: expected.File, Detail: detail})
		}
	}
	return findings, drifts
}

// indexCorpusEntries indexes entries by filename using pointers to avoid value copies.
//
// Takes entries ([]CorpusEntry) which backs the pointers in the returned index.
//
// Returns map[string]*CorpusEntry which indexes pointers into entries by fixture
// filename.
func indexCorpusEntries(entries []CorpusEntry) map[string]*CorpusEntry {
	indexed := make(map[string]*CorpusEntry, len(entries))
	for index := range entries {
		indexed[entries[index].File] = &entries[index]
	}
	return indexed
}

// diffCorpusEntry returns human-readable differences between two CorpusEntry records.
//
// Takes actual (*CorpusEntry) which contains the observed entry.
// Takes want (*CorpusEntry) which contains the reviewed entry.
//
// Returns []string which lists the properties that differ from the reviewed entry.
func diffCorpusEntry(actual, want *CorpusEntry) []string {
	var differences []string
	if actual.SchemaName != want.SchemaName {
		differences = append(differences, fmt.Sprintf("schema_name=%q want %q", actual.SchemaName, want.SchemaName))
	}
	if actual.PackageName != want.PackageName {
		differences = append(differences, fmt.Sprintf("package_name=%q want %q", actual.PackageName, want.PackageName))
	}
	if actual.RootRecord != want.RootRecord {
		differences = append(differences, fmt.Sprintf("root_record=%q want %q", actual.RootRecord, want.RootRecord))
	}
	if actual.RootSectionID != want.RootSectionID {
		differences = append(differences, fmt.Sprintf("root_section_id=%d want %d", actual.RootSectionID, want.RootSectionID))
	}
	if actual.CompatibilityID != want.CompatibilityID {
		differences = append(differences, fmt.Sprintf("compatibility_id=%d want %d", actual.CompatibilityID, want.CompatibilityID))
	}
	if actual.Fingerprint != want.Fingerprint {
		differences = append(differences, fmt.Sprintf("fingerprint=%s want %s", actual.Fingerprint, want.Fingerprint))
	}
	if actual.SectionCount != want.SectionCount {
		differences = append(differences, fmt.Sprintf("section_count=%d want %d", actual.SectionCount, want.SectionCount))
	}
	if actual.GeneratedFiles != want.GeneratedFiles {
		differences = append(differences, fmt.Sprintf("generated_files=%d want %d", actual.GeneratedFiles, want.GeneratedFiles))
	}
	if actual.GeneratedSHA256 != want.GeneratedSHA256 {
		differences = append(differences, fmt.Sprintf("generated_sha256=%s want %s", actual.GeneratedSHA256, want.GeneratedSHA256))
	}
	return differences
}
