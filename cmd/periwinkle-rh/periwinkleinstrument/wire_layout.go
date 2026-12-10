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
	"errors"
	"fmt"
	"go/constant"
	"go/parser"
	"go/token"
	"io"
	"maps"
	"math"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"piko.sh/periwinkle/internal/archtest"
	"piko.sh/safedisk"

	"rocqhopper.sh/rocqhopper/kit/fact"
	"rocqhopper.sh/rocqhopper/kit/instrument"
)

const (
	// WireLayoutID identifies WireLayout in RocqHopper.
	WireLayoutID = "periwinkle.wire-layout"

	// wireLayoutVersion identifies the instrument version.
	wireLayoutVersion = "1"

	// wireLayoutSchema identifies the result payload format.
	wireLayoutSchema = WireLayoutID + "/1"

	// codeForbiddenUnsafe identifies an unsafe import outside the permitted files.
	codeForbiddenUnsafe = "forbidden-unsafe-import"

	// codeLeafNonStandardLibrary flags a package that must use only the standard library but
	// imports another package.
	codeLeafNonStandardLibrary = "leaf-non-stdlib-import"

	// codeWireConstantDrift flags a wire constant that differs from the baseline.
	codeWireConstantDrift = "wire-constant-drift"

	// codeMissingGoleak identifies a package missing its goroutine leak test.
	codeMissingGoleak = "missing-goleak-test"

	// codeLayoutFactDrift identifies a change to the reviewed package list.
	codeLayoutFactDrift = "layout-fact-drift"

	// defaultAllowedUnsafeFile names the source file permitted to import unsafe.
	defaultAllowedUnsafeFile = "wire/string_unsafe.go"

	// magicByteCount sets the length of the wire signature in bytes.
	magicByteCount = 4

	// defaultWireHeaderSize sets the expected v1 header size in bytes.
	defaultWireHeaderSize = 48

	// defaultWireShortHeaderSize sets the expected v1 short header size in bytes.
	defaultWireShortHeaderSize = 24

	// defaultWireSectionDescriptorSize gives the v1 descriptor size in bytes.
	defaultWireSectionDescriptorSize = 16

	// defaultWireWordSize sets the expected alignment in bytes.
	defaultWireWordSize = 8

	// defaultWireAlignMask identifies the low bits below a word boundary.
	defaultWireAlignMask uint64 = 7

	// defaultWireMaxBytesV1 sets the largest expected v1 wire buffer in bytes.
	defaultWireMaxBytesV1 uint64 = 0x7FFFFFF8

	// defaultWireVersionV1 identifies the expected wire version.
	defaultWireVersionV1 uint16 = 1

	// wireFlagHexFormat displays a header flag as a four-digit hexadecimal value.
	wireFlagHexFormat = "0x%04x"

	// wireSectionFlagHexFormat prints a section flag as two hexadecimal digits.
	wireSectionFlagHexFormat = "0x%02x"

	// defaultWireChecksumFlag identifies the checksum bit in a v1 header.
	defaultWireChecksumFlag uint16 = 0x0001

	// defaultWireCompactRootFlag identifies the compact root bit in a v1 header.
	defaultWireCompactRootFlag uint16 = 0x0002

	// defaultWireShortHeaderFlag identifies the short header bit in a v1 header.
	defaultWireShortHeaderFlag uint16 = 0x0004

	// defaultWireSectionFlagOffsets16 marks slabs with 16-bit offsets.
	defaultWireSectionFlagOffsets16 uint8 = 0x01

	// defaultKindRecordTable identifies a record table section.
	defaultKindRecordTable uint8 = 1

	// defaultKindStringSlab identifies a string slab section.
	defaultKindStringSlab uint8 = 2

	// defaultKindBlobSlab identifies a blob slab section.
	defaultKindBlobSlab uint8 = 3

	// defaultKindFixedVector identifies a fixed-width vector section.
	defaultKindFixedVector uint8 = 4

	// defaultIDStringSlab reserves a section identifier for the string slab.
	defaultIDStringSlab uint16 = 0

	// defaultIDBlobSlab reserves a section identifier for the blob slab.
	defaultIDBlobSlab uint16 = 1

	// defaultIDFirstSchema sets the first section identifier available to schemas.
	defaultIDFirstSchema uint16 = 2

	// defaultIDReservedMax marks the upper reserved section identifier.
	defaultIDReservedMax uint16 = 0xFFFF
)

// WireLayout checks wire constants, import restrictions and leak test presence.
type WireLayout struct{}

// Info describes periwinkle.wire-layout to RocqHopper.
//
// Returns instrument.Info which describes the instrument's scope, cost and finding codes.
func (WireLayout) Info() instrument.Info {
	return instrument.Info{
		ID:            WireLayoutID,
		Version:       wireLayoutVersion,
		Summary:       "audit wire layout constants, unsafe confinement, stdlib-only leaves, and goleak tests",
		PayloadSchema: wireLayoutSchema,
		Scope:         instrument.ScopeRun,
		Cost:          instrument.CostCheap,
		InCheck:       instrument.InCheckOptIn,
		Facts:         []fact.Spec{wireLayoutFactSpec()},
		Codes: []instrument.Code{
			{ID: codeForbiddenUnsafe, Summary: "a Go file outside the reviewed allowlist imports unsafe"},
			{ID: codeLeafNonStandardLibrary, Summary: "a leaf package imports a dependency outside the standard library"},
			{ID: codeWireConstantDrift, Summary: "a wire header, descriptor, or alignment constant disagrees with the reviewed layout"},
			{ID: codeMissingGoleak, Summary: "a Go package in the module is missing goleak_test.go"},
			{ID: codeLayoutFactDrift, Summary: "the module package list drifted from the reviewed wire-layout fact"},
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
func (WireLayout) Supports(ctx context.Context, tree instrument.Tree) instrument.Support {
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
		Shape:  "periwinkle-source",
		Reason: "",
		OK:     true,
	}
}

// Run checks wire constants, imports and leak test presence.
//
// Takes instrumentInputs (*instrument.Inputs) which supplies the source tree,
// configuration and available facts.
//
// Returns *instrument.Result which contains the measurement status, evidence and
// findings.
// Returns error which reports cancellation or a failure to evaluate the instrument.
func (WireLayout) Run(ctx context.Context, instrumentInputs *instrument.Inputs) (*instrument.Result, error) {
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
	reviewedFact, err := decodeWireLayoutFact(opaqueFactBytes(instrumentInputs.Facts, WireLayoutFactKey))
	if err != nil {
		return nil, err
	}
	expected := defaultWireLayoutFact()
	if reviewedFact != nil {
		expected = reviewedFact
	}
	scan, err := walkModuleGoFiles(ctx, layout.Root)
	if err != nil {
		return nil, err
	}
	audit, err := auditModuleFiles(ctx, layout.Root, scan, expected)
	if err != nil {
		return nil, err
	}
	observed, err := extractWireConstants(layout)
	if err != nil {
		return nil, err
	}
	return buildWireLayoutResult(layout, scan, audit, observed, expected, reviewedFact), nil
}

// RenderText writes a measurement summary and any findings.
//
// Takes writer (io.Writer) which receives the report.
// Takes result (*instrument.Result) which holds the measurement and findings to display.
// Takes options (instrument.RenderOptions) which controls the level of detail.
//
// Returns error which reports a failure to write the report.
func (WireLayout) RenderText(
	writer io.Writer,
	result *instrument.Result,
	options instrument.RenderOptions,
) error {
	payload, ok := result.Payload.(*PayloadWireLayout)
	if !ok {
		_, err := fmt.Fprintf(writer, "%s: status=%s findings=%d\n", WireLayoutID, result.Status, len(result.Findings))
		return err
	}
	if _, err := fmt.Fprintf(
		writer,
		"%s: status=%s packages=%d go_files=%d unsafe_files=%d findings=%d",
		WireLayoutID,
		result.Status,
		payload.PackageCount,
		payload.GoFiles,
		len(payload.UnsafeFiles),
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
	return renderWireLayoutDetails(writer, payload.Packages, result.Findings, options.Verbose)
}

// PayloadWireLayout is the JSON payload emitted by periwinkle.wire-layout.
type PayloadWireLayout struct {
	// Findings counts violations by finding code.
	Findings map[string]int `json:"findings"`

	// Schema identifies the JSON format and version.
	Schema string `json:"schema"`

	// Reviewed identifies the revision used for the baseline.
	Reviewed string `json:"reviewed,omitempty"`

	// UnsafeFiles lists source files that import unsafe.
	UnsafeFiles []string `json:"unsafe_files"`

	// LeafViolations lists imports that violate standard library restrictions.
	LeafViolations []string `json:"leaf_violations"`

	// MissingGoleak lists packages missing their goroutine leak tests.
	MissingGoleak []string `json:"missing_goleak"`

	// Packages lists the packages examined.
	Packages []string `json:"packages"`

	// GoFiles counts Go files in the root module.
	GoFiles int `json:"go_files"`

	// PackageCount counts the packages examined.
	PackageCount int `json:"package_count"`
}

// wireConstants holds the wire-format constants extracted from wire/header.go and
// wire/limits.go.
type wireConstants struct {
	// sectionKinds maps wire section kind names to their byte codes.
	sectionKinds map[string]uint8

	// sectionIDs maps reserved section names to their identifiers.
	sectionIDs map[string]uint16

	// magic stores the wire signature.
	magic string

	// alignMask masks the bits below the required alignment.
	alignMask uint64

	// maxWireBytesV1 sets the largest v1 wire buffer in bytes.
	maxWireBytesV1 uint64

	// headerSize records the header length in bytes.
	headerSize int

	// shortHeaderSize records the short header length in bytes.
	shortHeaderSize int

	// sectionDescriptorSize records the length of a section descriptor in bytes.
	sectionDescriptorSize int

	// wordSize records the wire alignment in bytes.
	wordSize int

	// formatVersionV1 identifies the v1 format in the header.
	formatVersionV1 uint16

	// flagHasChecksum identifies the header bit that enables checksum validation.
	flagHasChecksum uint16

	// flagCompactRoot identifies the header bit for an implicit root table.
	flagCompactRoot uint16

	// flagShortHeader identifies the header bit for a short header.
	flagShortHeader uint16

	// sectionFlagOffsets16 identifies the section bit for 16-bit slab offsets.
	sectionFlagOffsets16 uint8
}

// moduleAudit holds findings and summary lists gathered from scanning Go files.
type moduleAudit struct {
	// findings lists violations found during the scan.
	findings []instrument.Finding

	// unsafeFiles lists source files that import unsafe.
	unsafeFiles []string

	// leafViolations lists imports that violate standard library restrictions.
	leafViolations []string

	// missingGoleak lists packages missing their goroutine leak tests.
	missingGoleak []string
}

// fileImportContext holds per-file metadata used while auditing Go imports.
type fileImportContext struct {
	// allowedUnsafe records which source files may import unsafe.
	allowedUnsafe map[string]struct{}

	// filePath identifies the Go file being checked.
	filePath string

	// slashPath names the module-relative file using slash separators.
	slashPath string

	// isTest marks Go test sources.
	isTest bool

	// requiresStandardLibrary restricts this file to standard library imports.
	requiresStandardLibrary bool
}

// moduleFileAuditor carries shared state for auditing Go files in one module scan.
type moduleFileAuditor struct {
	// fileSet maps source positions to filenames and lines.
	fileSet *token.FileSet

	// sandbox confines all source reads to root.
	sandbox safedisk.Sandbox

	// allowedUnsafe identifies files permitted to import unsafe.
	allowedUnsafe map[string]struct{}

	// standardLibraryOnly identifies packages restricted to the standard library.
	standardLibraryOnly map[string]struct{}

	// goleakPresent records packages containing a verified goleak_test.go.
	goleakPresent map[string]bool

	// audit accumulates findings and summary lists.
	audit *moduleAudit

	// root identifies the Periwinkle source tree.
	root string
}

// auditFile inspects one Go source file's imports and verifies goleak_test.go.
//
// Takes filePath (string) which locates the Go source file.
//
// Returns error which reports a path or import parsing failure.
func (a *moduleFileAuditor) auditFile(filePath string) error {
	relativePath, err := filepath.Rel(a.root, filePath)
	if err != nil {
		return err
	}
	slashPath := filepath.ToSlash(relativePath)
	packageDirectory := filepath.ToSlash(filepath.Dir(relativePath))
	isGoleakFile := filepath.Base(filePath) == "goleak_test.go"
	parseMode := parser.ImportsOnly
	if isGoleakFile {
		parseMode = 0
	}

	parsed, err := parseSourceFromSandbox(a.fileSet, a.sandbox, a.root, relativePath, parseMode)
	if err != nil {
		return fmt.Errorf("parse imports %s: %w", slashPath, err)
	}
	if isGoleakFile && fileCallsGoleakVerifyTestMain(parsed) {
		a.goleakPresent[packageDirectory] = true
	}
	isTest := strings.HasSuffix(slashPath, "_test.go")
	_, requiresStandardLibrary := a.standardLibraryOnly[packageDirectory]
	importContext := fileImportContext{
		allowedUnsafe:           a.allowedUnsafe,
		filePath:                filePath,
		slashPath:               slashPath,
		isTest:                  isTest,
		requiresStandardLibrary: requiresStandardLibrary,
	}

	for _, importSpecification := range parsed.Imports {
		importPath, unquoteErr := strconv.Unquote(importSpecification.Path.Value)
		if unquoteErr != nil {
			return fmt.Errorf("unquote import in %s: %w", slashPath, unquoteErr)
		}
		line := a.fileSet.Position(importSpecification.Pos()).Line
		checkImportSpecification(importContext, importPath, line, a.audit)
	}
	return nil
}

// buildWireLayoutResult assembles the deterministic instrument.Result for WireLayout.
//
// Takes layout (*treeLayout) which locates the Periwinkle source files and fixtures.
// Takes scan (moduleScan) which lists the Go source files and packages to inspect.
// Takes audit (moduleAudit) which contains the completed source checks.
// Takes observed (*wireConstants) which contains the measurements from the current tree.
// Takes expected (*WireLayoutFact) which supplies the expected wire constants and package
// restrictions.
// Takes reviewedFact (*WireLayoutFact) which supplies an optional baseline for
// comparison.
//
// Returns *instrument.Result which contains the measurement status, evidence and
// findings.
func buildWireLayoutResult(
	layout *treeLayout,
	scan moduleScan,
	audit moduleAudit,
	observed *wireConstants,
	expected *WireLayoutFact,
	reviewedFact *WireLayoutFact,
) *instrument.Result {
	constantFindings, drift := compareWireConstants(layout, observed, expected)
	audit.findings = append(audit.findings, constantFindings...)

	if reviewedFact != nil && !slices.Equal(scan.packages, reviewedFact.Packages) {
		detail := fmt.Sprintf("live packages %v differ from reviewed %v", scan.packages, reviewedFact.Packages)
		audit.findings = append(audit.findings, instrument.Finding{
			Code:       codeLayoutFactDrift,
			Subject:    "packages",
			Message:    detail,
			Suggestion: "run periwinkle-rh record-facts and review the updated baseline",
			File:       layout.GoModFile,
			Line:       1,
			Must:       true,
		})
		drift = append(drift, instrument.Drift{Subject: "packages", Detail: detail})
	}

	sortFindings(audit.findings)
	sortDrifts(drift)

	status := instrument.StatusMeasured
	reason := ""
	if len(audit.findings) > 0 {
		status = instrument.StatusRefuted
		reason = fmt.Sprintf("%d wire layout invariant violation(s)", len(audit.findings))
	}
	premiseFacts := []string{}
	if reviewedFact != nil {
		premiseFacts = []string{WireLayoutFactKey}
	}

	return &instrument.Result{
		Payload: &PayloadWireLayout{
			Findings:       countFindings(audit.findings),
			Schema:         wireLayoutSchema,
			Reviewed:       reviewedCommit(reviewedFact),
			UnsafeFiles:    audit.unsafeFiles,
			LeafViolations: audit.leafViolations,
			MissingGoleak:  audit.missingGoleak,
			Packages:       scan.packages,
			GoFiles:        len(scan.goFiles),
			PackageCount:   len(scan.packages),
		},
		Status:   status,
		Reason:   reason,
		Inputs:   wireLayoutInputs(layout.GoModFile, scan.goFiles),
		Findings: audit.findings,
		Premises: []instrument.PremiseProposal{
			{
				Name:   WireLayoutID + "(tree)",
				Scope:  instrument.PremiseReport,
				Config: "",
				Note:   "wire constants, unsafe confinement, stdlib-only leaf packages, and goleak coverage audited",
				Facts:  premiseFacts,
			},
		},
		Drift:   drift,
		Units:   len(scan.goFiles) + len(scan.packages),
		Covered: len(scan.goFiles) + len(scan.packages),
	}
}

// wireLayoutInputs builds the sorted input file list digested by RocqHopper.
//
// Takes moduleFile (string) which locates the root module manifest.
// Takes goFiles ([]string) which lists the Go source files checked.
//
// Returns []instrument.InputFile which identifies the source files used as evidence.
func wireLayoutInputs(moduleFile string, goFiles []string) []instrument.InputFile {
	inputs := make([]instrument.InputFile, 0, len(goFiles)+1)
	inputs = append(inputs, instrument.InputFile{Path: moduleFile, Role: "module definition"})
	for _, filePath := range goFiles {
		inputs = append(inputs, instrument.InputFile{Path: filePath, Role: "go source"})
	}
	return inputs
}

// renderWireLayoutDetails prints optional package lists and any findings.
//
// Takes writer (io.Writer) which receives the report.
// Takes packages ([]string) which lists the packages in the report.
// Takes findings ([]instrument.Finding) which lists the violations found during the
// audit.
// Takes verbose (bool) which enables the per-item details.
//
// Returns error which reports an output failure.
func renderWireLayoutDetails(
	writer io.Writer,
	packages []string,
	findings []instrument.Finding,
	verbose bool,
) error {
	if verbose {
		for _, packagePath := range packages {
			if _, err := fmt.Fprintf(writer, "  package %s\n", packagePath); err != nil {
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

// buildWireLayoutFact constructs a WireLayoutFact from the live tree at layout.
//
// Takes layout (*treeLayout) which locates the Periwinkle source files and fixtures.
// Takes reviewed (string) which identifies the reviewed revision or selects Git HEAD when
// empty.
// Takes recordedBy (string) which identifies the command to record in the fact.
//
// Returns *WireLayoutFact which records wire constants and package restrictions.
// Returns error which reports a failure to derive the baseline.
func buildWireLayoutFact(ctx context.Context,
	layout *treeLayout,
	reviewed string,
	recordedBy string,
) (*WireLayoutFact, error) {
	scan, err := walkModuleGoFiles(ctx, layout.Root)
	if err != nil {
		return nil, err
	}
	observed, err := extractWireConstants(layout)
	if err != nil {
		return nil, err
	}
	return &WireLayoutFact{
		SectionKinds:         observed.sectionKinds,
		SectionIDs:           observed.sectionIDs,
		Reviewed:             reviewed,
		Schema:               wireLayoutFactSchema,
		RecordedBy:           recordedBy,
		Magic:                observed.magic,
		AllowedUnsafeFiles:   []string{defaultAllowedUnsafeFile},
		Packages:             scan.packages,
		StdlibOnlyPackages:   archtest.StandardLibraryDirectories(),
		AlignMask:            observed.alignMask,
		MaxWireBytesV1:       observed.maxWireBytesV1,
		HeaderSize:           observed.headerSize,
		ShortHeaderSize:      observed.shortHeaderSize,
		SectionDescSize:      observed.sectionDescriptorSize,
		WordSize:             observed.wordSize,
		FormatVersionV1:      observed.formatVersionV1,
		FlagHasChecksum:      observed.flagHasChecksum,
		FlagCompactRoot:      observed.flagCompactRoot,
		FlagShortHeader:      observed.flagShortHeader,
		SectionFlagOffsets16: observed.sectionFlagOffsets16,
	}, nil
}

// defaultWireLayoutFact returns the canonical Periwinkle v1 wire-layout expectations.
//
// Returns *WireLayoutFact which records wire constants and package restrictions.
func defaultWireLayoutFact() *WireLayoutFact {
	return &WireLayoutFact{
		SectionKinds: map[string]uint8{
			"SectionKindRecordTable": defaultKindRecordTable,
			"SectionKindStringSlab":  defaultKindStringSlab,
			"SectionKindBlobSlab":    defaultKindBlobSlab,
			"SectionKindFixedVector": defaultKindFixedVector,
		},
		SectionIDs: map[string]uint16{
			"SectionIDStringSlab":  defaultIDStringSlab,
			"SectionIDBlobSlab":    defaultIDBlobSlab,
			"SectionIDFirstSchema": defaultIDFirstSchema,
			"SectionIDReservedMax": defaultIDReservedMax,
		},
		Reviewed:             "",
		Schema:               wireLayoutFactSchema,
		RecordedBy:           "",
		Magic:                "PWK1",
		AllowedUnsafeFiles:   []string{defaultAllowedUnsafeFile},
		Packages:             nil,
		StdlibOnlyPackages:   archtest.StandardLibraryDirectories(),
		AlignMask:            defaultWireAlignMask,
		MaxWireBytesV1:       defaultWireMaxBytesV1,
		HeaderSize:           defaultWireHeaderSize,
		ShortHeaderSize:      defaultWireShortHeaderSize,
		SectionDescSize:      defaultWireSectionDescriptorSize,
		WordSize:             defaultWireWordSize,
		FormatVersionV1:      defaultWireVersionV1,
		FlagHasChecksum:      defaultWireChecksumFlag,
		FlagCompactRoot:      defaultWireCompactRootFlag,
		FlagShortHeader:      defaultWireShortHeaderFlag,
		SectionFlagOffsets16: defaultWireSectionFlagOffsets16,
	}
}

// auditModuleFiles inspects imports and goleak_test.go presence across the module.
//
// Takes root (string) which identifies the Periwinkle source tree.
// Takes scan (moduleScan) which lists the Go source files and packages to inspect.
// Takes expected (*WireLayoutFact) which supplies the expected wire constants and package
// restrictions.
//
// Returns moduleAudit which records unsafe imports, dependency violations and missing
// leak tests.
// Returns error which reports cancellation or an unreadable Go file.
func auditModuleFiles(ctx context.Context,
	root string,
	scan moduleScan,
	expected *WireLayoutFact,
) (audit moduleAudit, err error) {
	sandbox, err := OpenDirectory(root, safedisk.ModeReadOnly)
	if err != nil {
		return moduleAudit{}, err
	}
	defer func() { err = errors.Join(err, sandbox.Close()) }()

	auditor := moduleFileAuditor{
		fileSet:             token.NewFileSet(),
		sandbox:             sandbox,
		allowedUnsafe:       toSlashSet(expected.AllowedUnsafeFiles),
		standardLibraryOnly: toSlashSet(expected.StdlibOnlyPackages),
		goleakPresent:       make(map[string]bool, len(scan.packages)),
		audit:               &audit,
		root:                root,
	}

	for _, filePath := range scan.goFiles {
		if err := context.Cause(ctx); err != nil {
			return moduleAudit{}, err
		}
		if err := auditor.auditFile(filePath); err != nil {
			return moduleAudit{}, err
		}
	}

	collectMissingGoleak(root, scan.packages, auditor.goleakPresent, &audit)
	slices.Sort(audit.unsafeFiles)
	slices.Sort(audit.leafViolations)
	slices.Sort(audit.missingGoleak)
	return audit, nil
}

// checkImportSpecification checks the restrictions on unsafe and external imports.
//
// Takes importContext (fileImportContext) which describes the file and its import
// restrictions.
// Takes importPath (string) which names the dependency to classify.
// Takes line (int) which identifies the source line.
// Takes audit (*moduleAudit) which collects import and leak test violations.
func checkImportSpecification(
	importContext fileImportContext,
	importPath string,
	line int,
	audit *moduleAudit,
) {
	if importPath == "unsafe" {
		audit.unsafeFiles = append(audit.unsafeFiles, importContext.slashPath)
		if _, allowed := importContext.allowedUnsafe[importContext.slashPath]; !allowed {
			audit.findings = append(audit.findings, instrument.Finding{
				Code:       codeForbiddenUnsafe,
				Subject:    importContext.slashPath,
				Message:    fmt.Sprintf("file %s imports unsafe outside the allowlist", importContext.slashPath),
				Suggestion: "isolate unsafe usage to wire/string_unsafe.go with a safe fallback",
				File:       importContext.filePath,
				Line:       line,
				Must:       true,
			})
		}
	}
	if !importContext.isTest && importContext.requiresStandardLibrary && !archtest.IsStandardImport(importPath) {
		audit.leafViolations = append(audit.leafViolations, importContext.slashPath+":"+importPath)
		audit.findings = append(audit.findings, instrument.Finding{
			Code:       codeLeafNonStandardLibrary,
			Subject:    importContext.slashPath,
			Message:    fmt.Sprintf("leaf package file %s imports non-stdlib package %q", importContext.slashPath, importPath),
			Suggestion: "use only the standard library in leaf packages",
			File:       importContext.filePath,
			Line:       line,
			Must:       true,
		})
	}
}

// collectMissingGoleak records a finding for every package lacking goleak_test.go.
//
// Takes root (string) which identifies the Periwinkle source tree.
// Takes packages ([]string) which lists the packages in the report.
// Takes goleakPresent (map[string]bool) which records which packages contain a goroutine
// leak test.
// Takes audit (*moduleAudit) which collects import and leak test violations.
func collectMissingGoleak(
	root string,
	packages []string,
	goleakPresent map[string]bool,
	audit *moduleAudit,
) {
	for _, packagePath := range packages {
		if goleakPresent[packagePath] {
			continue
		}
		audit.missingGoleak = append(audit.missingGoleak, packagePath)
		packageFile := filepath.Join(root, filepath.FromSlash(packagePath))
		if packagePath == "." {
			packageFile = filepath.Join(root, "go.mod")
		}
		audit.findings = append(audit.findings, instrument.Finding{
			Code:       codeMissingGoleak,
			Subject:    packagePath,
			Message:    fmt.Sprintf("package %q is missing goleak_test.go", packagePath),
			Suggestion: "add goleak_test.go calling goleak.VerifyTestMain(m)",
			File:       packageFile,
			Line:       0,
			Must:       true,
		})
	}
}

// toSlashSet converts a slice of paths into a slash-normalised lookup set.
//
// Takes paths ([]string) which lists the paths to normalise.
//
// Returns map[string]struct{} which contains the distinct slash-separated paths.
func toSlashSet(paths []string) map[string]struct{} {
	set := make(map[string]struct{}, len(paths))
	for _, entry := range paths {
		set[filepath.ToSlash(entry)] = struct{}{}
	}
	return set
}

// extractWireConstants parses wire/header.go and wire/limits.go to read the declared
// Periwinkle v1 wire-format constants.
//
// Takes layout (*treeLayout) which locates the Periwinkle source files and fixtures.
//
// Returns *wireConstants which contains the validated wire declarations.
// Returns error which reports missing or invalid wire declarations.
func extractWireConstants(layout *treeLayout) (constants *wireConstants, err error) {
	sandbox, err := OpenDirectory(layout.Root, safedisk.ModeReadOnly)
	if err != nil {
		return nil, err
	}
	defer func() { err = errors.Join(err, sandbox.Close()) }()

	fileSet := token.NewFileSet()
	integerConstants := make(map[string]uint64)
	evaluatedConstants := make(map[string]constant.Value)
	magic := ""

	for _, filePath := range []string{layout.WireHeaderFile, layout.WireLimitsFile} {
		parsed, parseErr := parseSourceFromSandbox(fileSet, sandbox, layout.Root, filePath, 0)
		if parseErr != nil {
			return nil, fmt.Errorf("parse %s: %w", filePath, parseErr)
		}
		collectWireDeclarations(parsed, evaluatedConstants, integerConstants, &magic)
	}

	sectionKinds, err := extractUint8Map(integerConstants, []string{
		"SectionKindRecordTable",
		"SectionKindStringSlab",
		"SectionKindBlobSlab",
		"SectionKindFixedVector",
	})
	if err != nil {
		return nil, err
	}

	sectionIDs, err := extractUint16Map(integerConstants, []string{
		"SectionIDStringSlab",
		"SectionIDBlobSlab",
		"SectionIDFirstSchema",
		"SectionIDReservedMax",
	})
	if err != nil {
		return nil, err
	}

	return assembleWireConstants(magic, sectionKinds, sectionIDs, integerConstants)
}

// assembleWireConstants performs checked narrowing of parsed uint64 wire constants.
//
// Takes magic (string) which contains the wire signature.
// Takes sectionKinds (map[string]uint8) which maps section kinds to their byte codes.
// Takes sectionIDs (map[string]uint16) which maps section names to their reserved
// identifiers.
// Takes integerConstants (map[string]uint64) which holds the integer constants declared
// in the wire package.
//
// Returns *wireConstants which contains the validated wire declarations.
// Returns error which reports absent or out-of-range constants.
func assembleWireConstants(
	magic string,
	sectionKinds map[string]uint8,
	sectionIDs map[string]uint16,
	integerConstants map[string]uint64,
) (*wireConstants, error) {
	if magic == "" {
		return nil, fmt.Errorf("%w: missing wire constant magic", errInvalidPath)
	}
	constants := &wireConstants{
		sectionKinds:          sectionKinds,
		sectionIDs:            sectionIDs,
		magic:                 magic,
		alignMask:             0,
		maxWireBytesV1:        0,
		headerSize:            0,
		shortHeaderSize:       0,
		sectionDescriptorSize: 0,
		wordSize:              0,
		formatVersionV1:       0,
		flagHasChecksum:       0,
		flagCompactRoot:       0,
		flagShortHeader:       0,
		sectionFlagOffsets16:  0,
	}
	if err := populateWireSizeConstants(constants, integerConstants); err != nil {
		return nil, err
	}
	if err := populateWireFlagConstants(constants, integerConstants); err != nil {
		return nil, err
	}
	return constants, nil
}

// populateWireSizeConstants validates and fills size and alignment constants.
//
// Takes constants (*wireConstants) which receives the narrowed values.
// Takes integerConstants (map[string]uint64) which holds the evaluated wire constants.
//
// Returns error which reports a missing or out-of-range constant.
func populateWireSizeConstants(constants *wireConstants, integerConstants map[string]uint64) error {
	var err error
	if constants.headerSize, err = requireIntConstant(integerConstants, "HeaderSize"); err != nil {
		return err
	}
	if constants.shortHeaderSize, err = requireIntConstant(integerConstants, "ShortHeaderSize"); err != nil {
		return err
	}
	if constants.sectionDescriptorSize, err = requireIntConstant(integerConstants, "SectionDescriptorSize"); err != nil {
		return err
	}
	if constants.wordSize, err = requireIntConstant(integerConstants, "wordSize"); err != nil {
		return err
	}
	if constants.alignMask, err = requireUint64Constant(integerConstants, "alignMask"); err != nil {
		return err
	}
	if constants.maxWireBytesV1, err = requireUint64Constant(integerConstants, "MaxWireBytesV1"); err != nil {
		return err
	}
	return nil
}

// populateWireFlagConstants validates and fills format version and flag constants.
//
// Takes constants (*wireConstants) which receives the narrowed values.
// Takes integerConstants (map[string]uint64) which holds the evaluated wire constants.
//
// Returns error which reports a missing or out-of-range constant.
func populateWireFlagConstants(constants *wireConstants, integerConstants map[string]uint64) error {
	var err error
	if constants.formatVersionV1, err = requireUint16Constant(integerConstants, "FormatVersionV1"); err != nil {
		return err
	}
	if constants.flagHasChecksum, err = requireUint16Constant(integerConstants, "FlagHasChecksum"); err != nil {
		return err
	}
	if constants.flagCompactRoot, err = requireUint16Constant(integerConstants, "FlagCompactRoot"); err != nil {
		return err
	}
	if constants.flagShortHeader, err = requireUint16Constant(integerConstants, "FlagShortHeader"); err != nil {
		return err
	}
	if constants.sectionFlagOffsets16, err = requireUint8Constant(integerConstants, "SectionFlagOffsets16"); err != nil {
		return err
	}
	return nil
}

// compareWireConstants checks observed constants against expected values and emits
// findings and drift entries on any mismatch.
//
// Takes layout (*treeLayout) which locates the Periwinkle source files and fixtures.
// Takes observed (*wireConstants) which contains the measurements from the current tree.
// Takes expected (*WireLayoutFact) which supplies the expected wire constants and package
// restrictions.
//
// Returns []instrument.Finding which lists the violations found by the check.
// Returns []instrument.Drift which lists the differences from the reviewed fact.
func compareWireConstants(
	layout *treeLayout,
	observed *wireConstants,
	expected *WireLayoutFact,
) ([]instrument.Finding, []instrument.Drift) {
	var (
		findings []instrument.Finding
		drifts   []instrument.Drift
	)
	record := func(name, file string, actual, want string) {
		if actual == want {
			return
		}
		detail := fmt.Sprintf("constant %s is %s, want %s", name, actual, want)
		findings = append(findings, instrument.Finding{
			Code:       codeWireConstantDrift,
			Subject:    "wire." + name,
			Message:    detail,
			Suggestion: "restore the canonical v1 constant or update and review the wire-layout fact",
			File:       file,
			Line:       0,
			Must:       true,
		})
		drifts = append(drifts, instrument.Drift{Subject: "wire." + name, Detail: detail})
	}

	record("magic", layout.WireHeaderFile, observed.magic, expected.Magic)
	record("FormatVersionV1", layout.WireHeaderFile, strconv.FormatUint(uint64(observed.formatVersionV1), 10), strconv.FormatUint(uint64(expected.FormatVersionV1), 10))
	record("HeaderSize", layout.WireHeaderFile, strconv.Itoa(observed.headerSize), strconv.Itoa(expected.HeaderSize))
	record("ShortHeaderSize", layout.WireHeaderFile, strconv.Itoa(observed.shortHeaderSize), strconv.Itoa(expected.ShortHeaderSize))
	record("SectionDescriptorSize", layout.WireHeaderFile, strconv.Itoa(observed.sectionDescriptorSize), strconv.Itoa(expected.SectionDescSize))
	record("FlagHasChecksum", layout.WireHeaderFile, fmt.Sprintf(wireFlagHexFormat, observed.flagHasChecksum), fmt.Sprintf(wireFlagHexFormat, expected.FlagHasChecksum))
	record("FlagCompactRoot", layout.WireHeaderFile, fmt.Sprintf(wireFlagHexFormat, observed.flagCompactRoot), fmt.Sprintf(wireFlagHexFormat, expected.FlagCompactRoot))
	record("FlagShortHeader", layout.WireHeaderFile, fmt.Sprintf(wireFlagHexFormat, observed.flagShortHeader), fmt.Sprintf(wireFlagHexFormat, expected.FlagShortHeader))
	record("SectionFlagOffsets16", layout.WireHeaderFile, fmt.Sprintf(wireSectionFlagHexFormat, observed.sectionFlagOffsets16), fmt.Sprintf(wireSectionFlagHexFormat, expected.SectionFlagOffsets16))
	record("alignMask", layout.WireHeaderFile, strconv.FormatUint(observed.alignMask, 10), strconv.FormatUint(expected.AlignMask, 10))
	record("wordSize", layout.WireHeaderFile, strconv.Itoa(observed.wordSize), strconv.Itoa(expected.WordSize))
	record("MaxWireBytesV1", layout.WireLimitsFile, fmt.Sprintf("0x%X", observed.maxWireBytesV1), fmt.Sprintf("0x%X", expected.MaxWireBytesV1))

	for _, name := range slices.Sorted(maps.Keys(expected.SectionKinds)) {
		actualValue, ok := observed.sectionKinds[name]
		actualText := "<missing>"
		if ok {
			actualText = strconv.FormatUint(uint64(actualValue), 10)
		}
		record(name, layout.WireHeaderFile, actualText, strconv.FormatUint(uint64(expected.SectionKinds[name]), 10))
	}
	for _, name := range slices.Sorted(maps.Keys(expected.SectionIDs)) {
		actualValue, ok := observed.sectionIDs[name]
		actualText := "<missing>"
		if ok {
			actualText = fmt.Sprintf("0x%04X", actualValue)
		}
		record(name, layout.WireHeaderFile, actualText, fmt.Sprintf("0x%04X", expected.SectionIDs[name]))
	}
	return findings, drifts
}

// extractUint8Map narrows named uint64 constants to uint8 with overflow checks.
//
// Takes integerConstants (map[string]uint64) which holds the integer constants declared
// in the wire package.
// Takes names ([]string) which lists the constants to extract.
//
// Returns map[string]uint8 which maps the requested constants to their checked kind
// codes.
// Returns error which reports a missing or out-of-range constant.
func extractUint8Map(integerConstants map[string]uint64, names []string) (map[string]uint8, error) {
	result := make(map[string]uint8, len(names))
	for _, name := range names {
		narrowed, err := requireUint8Constant(integerConstants, name)
		if err != nil {
			return nil, err
		}
		result[name] = narrowed
	}
	return result, nil
}

// extractUint16Map narrows named uint64 constants to uint16 with overflow checks.
//
// Takes integerConstants (map[string]uint64) which holds the integer constants declared
// in the wire package.
// Takes names ([]string) which lists the constants to extract.
//
// Returns map[string]uint16 which maps the requested constants to their checked
// identifiers.
// Returns error which reports a missing or out-of-range constant.
func extractUint16Map(integerConstants map[string]uint64, names []string) (map[string]uint16, error) {
	result := make(map[string]uint16, len(names))
	for _, name := range names {
		narrowed, err := requireUint16Constant(integerConstants, name)
		if err != nil {
			return nil, err
		}
		result[name] = narrowed
	}
	return result, nil
}

// requireUint64Constant retrieves a required uint64 constant or returns a missing error.
//
// Takes integerConstants (map[string]uint64) which maps constant names to values.
// Takes name (string) which names the required constant.
//
// Returns uint64 which contains the constant value.
// Returns error which reports a missing constant.
func requireUint64Constant(integerConstants map[string]uint64, name string) (uint64, error) {
	value, ok := integerConstants[name]
	if !ok {
		return 0, fmt.Errorf("%w: missing wire constant %s", errInvalidPath, name)
	}
	return value, nil
}

// requireIntConstant retrieves and narrows a required int constant.
//
// Takes integerConstants (map[string]uint64) which maps constant names to values.
// Takes name (string) which names the required constant.
//
// Returns int which contains the checked constant value.
// Returns error which reports a missing or out-of-range constant.
func requireIntConstant(integerConstants map[string]uint64, name string) (int, error) {
	value, err := requireUint64Constant(integerConstants, name)
	if err != nil {
		return 0, err
	}
	narrowed, err := uint64ToInt(value)
	if err != nil {
		return 0, fmt.Errorf("%s: %w", name, err)
	}
	return narrowed, nil
}

// requireUint16Constant retrieves and narrows a required uint16 constant.
//
// Takes integerConstants (map[string]uint64) which maps constant names to values.
// Takes name (string) which names the required constant.
//
// Returns uint16 which contains the checked constant value.
// Returns error which reports a missing or out-of-range constant.
func requireUint16Constant(integerConstants map[string]uint64, name string) (uint16, error) {
	value, err := requireUint64Constant(integerConstants, name)
	if err != nil {
		return 0, err
	}
	narrowed, err := uint64ToUint16(value)
	if err != nil {
		return 0, fmt.Errorf("%s: %w", name, err)
	}
	return narrowed, nil
}

// requireUint8Constant retrieves and narrows a required uint8 constant.
//
// Takes integerConstants (map[string]uint64) which maps constant names to values.
// Takes name (string) which names the required constant.
//
// Returns uint8 which contains the checked constant value.
// Returns error which reports a missing or out-of-range constant.
func requireUint8Constant(integerConstants map[string]uint64, name string) (uint8, error) {
	value, err := requireUint64Constant(integerConstants, name)
	if err != nil {
		return 0, err
	}
	narrowed, err := uint64ToUint8(value)
	if err != nil {
		return 0, fmt.Errorf("%s: %w", name, err)
	}
	return narrowed, nil
}

// uint64ToUint8 converts value to uint8 or returns a range error.
//
// Takes value (uint64) which supplies the unsigned integer to convert.
//
// Returns uint8 which contains the checked integer or zero on overflow.
// Returns error which reports a number outside the destination range.
func uint64ToUint8(value uint64) (uint8, error) {
	if value > math.MaxUint8 {
		return 0, fmt.Errorf("value %d exceeds uint8 range", value)
	}
	return uint8(value), nil
}

// uint64ToUint16 converts value to uint16 or returns a range error.
//
// Takes value (uint64) which supplies the unsigned integer to convert.
//
// Returns uint16 which contains the checked integer or zero on overflow.
// Returns error which reports a number outside the destination range.
func uint64ToUint16(value uint64) (uint16, error) {
	if value > math.MaxUint16 {
		return 0, fmt.Errorf("value %d exceeds uint16 range", value)
	}
	return uint16(value), nil
}

// uint64ToInt converts value to int or returns a range error.
//
// Takes value (uint64) which supplies the unsigned integer to convert.
//
// Returns int which contains the checked integer or zero on overflow.
// Returns error which reports a number outside the destination range.
func uint64ToInt(value uint64) (int, error) {
	if value > math.MaxInt {
		return 0, fmt.Errorf("value %d exceeds int range", value)
	}
	return int(value), nil
}

// reviewedCommit returns the reviewed commit recorded in baseline, or empty when nil.
//
// Takes baseline (*WireLayoutFact) which supplies the reviewed fact.
//
// Returns string which identifies the reviewed revision or is empty for a nil baseline.
func reviewedCommit(baseline *WireLayoutFact) string {
	if baseline == nil {
		return ""
	}
	return baseline.Reviewed
}

// countFindings aggregates findings by their declared finding code.
//
// Takes findings ([]instrument.Finding) which lists the violations found during the
// audit.
//
// Returns map[string]int which counts findings by code.
func countFindings(findings []instrument.Finding) map[string]int {
	counts := make(map[string]int)
	for index := range findings {
		counts[findings[index].Code]++
	}
	return counts
}

// sortFindings orders findings deterministically by code, subject, and message.
//
// Takes findings ([]instrument.Finding) which contains the findings to sort in place.
func sortFindings(findings []instrument.Finding) {
	slices.SortFunc(findings, func(left, right instrument.Finding) int {
		return cmp.Or(
			cmp.Compare(left.Code, right.Code),
			cmp.Compare(left.Subject, right.Subject),
			cmp.Compare(left.Message, right.Message),
		)
	})
}

// sortDrifts orders drift records deterministically by subject and detail.
//
// Takes drifts ([]instrument.Drift) which lists the baseline differences to sort in
// place.
func sortDrifts(drifts []instrument.Drift) {
	slices.SortFunc(drifts, func(left, right instrument.Drift) int {
		return cmp.Or(
			cmp.Compare(left.Subject, right.Subject),
			cmp.Compare(left.Detail, right.Detail),
		)
	})
}
