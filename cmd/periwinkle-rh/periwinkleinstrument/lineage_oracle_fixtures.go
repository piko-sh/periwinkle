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
	"cmp"
	"context"
	"encoding/hex"
	"errors"
	"fmt"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"piko.sh/periwinkle"
	"piko.sh/safedisk"
	"rocqhopper.sh/rocqhopper/kit/instrument"
)

// fixtureLineageTarget describes one repository lineage fixture directory to audit.
type fixtureLineageTarget struct {
	// directory locates the lineage fixture directory on disk.
	directory string

	// label identifies the lineage fixture in findings and input roles.
	label string

	// emitDigest enables logical digest vetting and generation for this fixture.
	emitDigest bool
}

// evaluateFixtureLineages discovers and verifies repository lineage fixtures under
// internal/codegen/testdata/lineages/* and internal/codegen/testdata/digest/lineage.
//
// Takes layout (*treeLayout) which locates the Periwinkle source tree and fixture
// directories.
//
// Returns []instrument.Finding which lists invariant violations across fixture lineages.
// Returns []instrument.InputFile which identifies the audited fixture files.
// Returns int which counts the fixture lineages checked.
// Returns error which reports cancellation or a filesystem error.
func evaluateFixtureLineages(
	ctx context.Context,
	layout *treeLayout,
) ([]instrument.Finding, []instrument.InputFile, int, error) {
	targets, err := discoverFixtureLineageTargets(ctx, layout)
	if err != nil {
		return nil, nil, 0, err
	}
	var (
		findings []instrument.Finding
		inputs   []instrument.InputFile
	)
	for _, target := range targets {
		if err := context.Cause(ctx); err != nil {
			return nil, nil, 0, err
		}
		targetFindings, targetInputs, auditErr := auditFixtureLineageTarget(ctx, target)
		if auditErr != nil {
			return nil, nil, 0, auditErr
		}
		findings = append(findings, targetFindings...)
		inputs = append(inputs, targetInputs...)
	}
	return findings, inputs, len(targets), nil
}

// discoverFixtureLineageTargets lists real lineage fixture directories in lexical order.
//
// Takes layout (*treeLayout) which locates optional lineage directories.
//
// Returns []fixtureLineageTarget which lists every discovered lineage directory.
// Returns error which reports cancellation or a directory listing failure.
func discoverFixtureLineageTargets(ctx context.Context, layout *treeLayout) ([]fixtureLineageTarget, error) {
	var targets []fixtureLineageTarget
	if layout.LineagesDir != "" {
		entries, err := readEntries(ctx, layout.LineagesDir, ".", maxCorpusFiles)
		if err != nil {
			return nil, fmt.Errorf("list lineage fixtures %s: %w", layout.LineagesDir, err)
		}
		for _, entry := range entries {
			if !entry.IsDir() {
				continue
			}
			targets = append(targets, fixtureLineageTarget{
				directory:  filepath.Join(layout.LineagesDir, entry.Name()),
				label:      "internal/codegen/testdata/lineages/" + entry.Name(),
				emitDigest: false,
			})
		}
	}
	if layout.DigestLineageDir != "" {
		targets = append(targets, fixtureLineageTarget{
			directory:  layout.DigestLineageDir,
			label:      "internal/codegen/testdata/digest/lineage",
			emitDigest: true,
		})
	}
	return targets, nil
}

// auditFixtureLineageTarget parses, vets, generates and inspects MatchRevision on one
// real lineage fixture directory.
//
// Takes target (fixtureLineageTarget) which locates the fixture directory and options.
//
// Returns []instrument.Finding which lists violations found in this fixture lineage.
// Returns []instrument.InputFile which identifies the parsed revision files.
// Returns error which reports cancellation or a read error.
func auditFixtureLineageTarget(
	ctx context.Context,
	target fixtureLineageTarget,
) (findings []instrument.Finding, inputs []instrument.InputFile, err error) {
	revisions, inputs, loadFindings, err := loadFixtureLineageRevisions(ctx, target)
	if err != nil {
		return nil, nil, err
	}
	findings = append(findings, loadFindings...)
	if len(loadFindings) > 0 || len(revisions) == 0 {
		return findings, inputs, nil
	}
	findings = append(findings, checkFixtureFingerprintDistinctness(target.label, revisions)...)

	lineage, err := periwinkle.NewLineage(revisions)
	if err != nil {
		findings = append(findings, lineageFinding(
			codeBreakingAccepted,
			target.label,
			fmt.Sprintf("fixture lineage %s failed NewLineage: %v", target.label, err),
			"keep repository lineage fixtures contiguous with valid revision numbers",
			target.label,
		))
		return findings, inputs, nil
	}
	options := []periwinkle.GenerateOption{
		periwinkle.WithEmitJSONInspect(true),
		periwinkle.WithEmitRocqDirectives(true),
	}
	if target.emitDigest {
		options = append(options, periwinkle.WithEmitDigest(true))
	}
	diagnostics, err := periwinkle.VetLineageContext(ctx, lineage, options...)
	if err != nil {
		return nil, nil, err
	}
	if len(diagnostics) > 0 {
		findings = append(findings, lineageFinding(
			codeBreakingAccepted,
			target.label,
			fmt.Sprintf("fixture lineage %s produced vet diagnostic: %s", target.label, diagnostics[0].String()),
			"resolve vet diagnostics in repository lineage fixtures",
			target.label,
		))
	}
	generationFindings, err := checkFixtureLineageGeneration(ctx, target.label, lineage, options)
	if err != nil {
		return nil, nil, err
	}
	findings = append(findings, generationFindings...)
	return findings, inputs, nil
}

// loadFixtureLineageRevisions reads and parses all v<N>*.pwk files in target.
//
// Takes target (fixtureLineageTarget) which locates the fixture directory.
//
// Returns []periwinkle.LineageRevision which lists parsed revisions in version order.
// Returns []instrument.InputFile which identifies the fixture files read.
// Returns []instrument.Finding which lists parse or version-naming failures.
// Returns error which reports cancellation or a filesystem error.
func loadFixtureLineageRevisions(
	ctx context.Context,
	target fixtureLineageTarget,
) (revisions []periwinkle.LineageRevision, inputs []instrument.InputFile, findings []instrument.Finding, err error) {
	sandbox, err := OpenDirectory(target.directory, safedisk.ModeReadOnly)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("open lineage fixture %s: %w", target.directory, err)
	}
	defer func() { err = errors.Join(err, sandbox.Close()) }()

	entries, err := listDirectory(ctx, sandbox, ".", maxCorpusFiles)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("list lineage fixture %s: %w", target.directory, err)
	}
	remaining := int64(maxTotalBytes)
	for _, entry := range entries {
		if entry.IsDir() || filepath.Ext(entry.Name()) != ".pwk" {
			continue
		}
		if err := context.Cause(ctx); err != nil {
			return nil, nil, nil, err
		}
		fullPath := filepath.Join(target.directory, entry.Name())
		role := target.label + "/" + entry.Name()
		inputs = append(inputs, instrument.InputFile{Path: fullPath, Role: role})

		version, ok := parseLineageFilenameVersion(entry.Name())
		if !ok {
			findings = append(findings, lineageFinding(
				codeBreakingAccepted, role, "fixture filename does not begin with v<N>",
				"name lineage revision fixtures v<N>.pwk or v<N>_<label>.pwk", role,
			))
			continue
		}
		source, readErr := ReadRegular(sandbox, entry.Name(), min(remaining, maxSourceBytes))
		if readErr != nil {
			return nil, nil, nil, fmt.Errorf("read %s: %w", fullPath, readErr)
		}
		remaining -= int64(len(source))
		parsed, parseErr := periwinkle.ParseNamedContext(ctx, entry.Name(), source)
		if parseErr != nil {
			findings = append(findings, lineageFinding(
				codeBreakingAccepted, role, fmt.Sprintf("parse fixture %s failed: %v", role, parseErr),
				"fix syntax or schema errors in the repository lineage fixture", role,
			))
			continue
		}
		revisions = append(revisions, periwinkle.LineageRevision{Version: version, Schema: parsed})
	}
	slices.SortFunc(revisions, func(left, right periwinkle.LineageRevision) int {
		return cmp.Compare(left.Version, right.Version)
	})
	return revisions, inputs, findings, nil
}

// checkFixtureFingerprintDistinctness verifies that all revisions in a lineage fixture
// produce distinct SchemaFingerprint digests.
//
// Takes label (string) which identifies the lineage fixture.
// Takes revisions ([]periwinkle.LineageRevision) which supplies the parsed revisions.
//
// Returns []instrument.Finding which reports any fingerprint collision.
func checkFixtureFingerprintDistinctness(label string, revisions []periwinkle.LineageRevision) []instrument.Finding {
	var findings []instrument.Finding
	seen := make(map[string]uint32, len(revisions))
	for _, revision := range revisions {
		fingerprint := revision.Schema.Fingerprint()
		encoded := hex.EncodeToString(fingerprint[:])
		if prior, exists := seen[encoded]; exists {
			findings = append(findings, lineageFinding(
				codeFingerprintCollision,
				label,
				fmt.Sprintf("fixture lineage %s has identical fingerprint for V%d and V%d (%s)", label, prior, revision.Version, encoded),
				"ensure distinct lineage revisions produce distinct SchemaFingerprint digests",
				label,
			))
		}
		seen[encoded] = revision.Version
	}
	return findings
}

// checkFixtureLineageGeneration verifies deterministic output and MatchRevision AST for
// one repository lineage fixture.
//
// Takes label (string) which identifies the lineage fixture.
// Takes lineage (*periwinkle.Lineage) which supplies the validated lineage.
// Takes options ([]periwinkle.GenerateOption) which configures code generation.
//
// Returns []instrument.Finding which reports non-determinism or dispatch AST violations.
// Returns error which reports generation failure or cancellation.
func checkFixtureLineageGeneration(
	ctx context.Context,
	label string,
	lineage *periwinkle.Lineage,
	options []periwinkle.GenerateOption,
) ([]instrument.Finding, error) {
	firstFiles, err := periwinkle.GenerateLineageContext(ctx, lineage, options...)
	if err != nil {
		return nil, fmt.Errorf("GenerateLineage %s run 1: %w", label, err)
	}
	secondFiles, err := periwinkle.GenerateLineageContext(ctx, lineage, options...)
	if err != nil {
		return nil, fmt.Errorf("GenerateLineage %s run 2: %w", label, err)
	}
	var findings []instrument.Finding
	firstDigest := hashGeneratedFiles(firstFiles)
	secondDigest := hashGeneratedFiles(secondFiles)
	if firstDigest != secondDigest {
		findings = append(findings, lineageFinding(
			codeLineageNondeterminism,
			label,
			fmt.Sprintf("GenerateLineage on %s was non-deterministic (%s != %s)", label, firstDigest, secondDigest),
			"ensure deterministic ordering across all emitted lineage files",
			label,
		))
	}
	ordered := lineage.Revisions()
	descending := make([]uint32, len(ordered))
	for index := range ordered {
		descending[index] = ordered[len(ordered)-1-index].Version
	}
	findings = append(findings, verifyMatchRevisionAST(firstFiles, descending)...)
	return findings, nil
}

// parseLineageFilenameVersion extracts a positive version from v<N>.pwk or v<N>_*.pwk.
//
// Takes filename (string) which names a lineage schema file.
//
// Returns uint32 which holds the parsed positive revision number.
// Returns bool which is true when filename starts with a valid v<N> prefix.
func parseLineageFilenameVersion(filename string) (uint32, bool) {
	stem := strings.TrimSuffix(filename, ".pwk")
	if len(stem) < 2 || (stem[0] != 'v' && stem[0] != 'V') {
		return 0, false
	}
	cursor := 1
	for cursor < len(stem) && stem[cursor] >= '0' && stem[cursor] <= '9' {
		cursor++
	}
	if cursor == 1 || (cursor < len(stem) && stem[cursor] != '_') {
		return 0, false
	}
	parsed, err := strconv.ParseUint(stem[1:cursor], 10, 32)
	if err != nil || parsed == 0 {
		return 0, false
	}
	return uint32(parsed), true
}
