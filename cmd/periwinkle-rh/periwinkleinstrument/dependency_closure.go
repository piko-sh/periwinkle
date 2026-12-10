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
	"errors"
	"fmt"
	"go/ast"
	"go/build/constraint"
	"go/parser"
	"go/token"
	"io"
	"maps"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"go.yaml.in/yaml/v3"

	"piko.sh/periwinkle/internal/archtest"
	"piko.sh/safedisk"

	"rocqhopper.sh/rocqhopper/kit/instrument"
)

const (
	// DependencyClosureID identifies DependencyClosure in RocqHopper.
	DependencyClosureID = "periwinkle.dependency-closure"

	// dependencyClosureVersion identifies the instrument version.
	dependencyClosureVersion = "1"

	// dependencyClosureSchema identifies the result payload format.
	dependencyClosureSchema = DependencyClosureID + "/1"

	// codeExternalDependencyRoot flags a runtime dependency outside the root module.
	codeExternalDependencyRoot = "external-dependency-root"

	// codeExternalDependencyCLI identifies an unapproved command dependency.
	codeExternalDependencyCLI = "external-dependency-cli"

	// codeDAGViolation identifies an invalid internal dependency or cycle.
	codeDAGViolation = "dag-violation"

	// codeUnsafeBuildTagDrift flags a misplaced unsafe import or build constraint.
	codeUnsafeBuildTagDrift = "unsafe-build-tag-drift"

	// codeFacadeDrift identifies a change to the exported API.
	codeFacadeDrift = "facade-drift"

	// expectedUnsafeBuildTag selects builds that allow the unsafe string helper.
	expectedUnsafeBuildTag = "//go:build !safe"

	// safeBuildUnsafeFile names the pure-Go build flag file that requires only !safe.
	safeBuildUnsafeFile = "wire/safe_build_unsafe.go"

	// facadeGoldenFilename names the reviewed public API snapshot.
	facadeGoldenFilename = "facade_test.golden.yaml"

	// testFileSuffix identifies Go test filenames.
	testFileSuffix = "_test.go"

	// moduleFilename names the Go module manifest.
	moduleFilename = "go.mod"
)

var (
	// buildConstraintProbeTags enumerates representative target tag sets used to verify that
	// safe and purego builds disable assembly and unsafe files on every architecture.
	buildConstraintProbeTags = [][]string{
		{"amd64", "linux"},
		{"arm64", "linux"},
		{"386", "linux"},
		{"amd64", "darwin"},
		{"arm64", "darwin"},
		{"amd64", "windows"},
		{},
	}
)

// DependencyClosure checks package dependencies and the public API snapshot.
type DependencyClosure struct{}

// Info describes periwinkle.dependency-closure to RocqHopper.
//
// Returns instrument.Info which describes the instrument's scope, cost and finding codes.
func (DependencyClosure) Info() instrument.Info {
	return instrument.Info{
		ID:            DependencyClosureID,
		Version:       dependencyClosureVersion,
		Summary:       "check package dependencies, the unsafe build constraint and the public API",
		PayloadSchema: dependencyClosureSchema,
		Scope:         instrument.ScopeRun,
		Cost:          instrument.CostCheap,
		InCheck:       instrument.InCheckOptIn,
		Facts:         nil,
		Codes: []instrument.Code{
			{ID: codeExternalDependencyRoot, Summary: "a non-test file in the root Periwinkle module imports a third-party package"},
			{ID: codeExternalDependencyCLI, Summary: "a non-test file in cmd/periwinkle imports a forbidden third-party package"},
			{ID: codeDAGViolation, Summary: "a package or import violates the library dependency rules"},
			{ID: codeUnsafeBuildTagDrift, Summary: "unsafe import confinement or wire/string_unsafe.go build tag drifted"},
			{ID: codeFacadeDrift, Summary: "exported API of root, wire, or wire/digest drifted from facade_test.golden.yaml or leaked internal types"},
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
func (DependencyClosure) Supports(ctx context.Context, tree instrument.Tree) instrument.Support {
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

// Run checks the package graph, dependencies and exported API.
//
// Takes instrumentInputs (*instrument.Inputs) which supplies the source tree,
// configuration and available facts.
//
// Returns *instrument.Result which contains the measurement status, evidence and
// findings.
// Returns error which reports cancellation or a failure to evaluate the instrument.
func (DependencyClosure) Run(ctx context.Context, instrumentInputs *instrument.Inputs) (*instrument.Result, error) {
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
	var audit dependencyAudit
	if err := audit.checkSources(ctx, layout); err != nil {
		return nil, err
	}
	return audit.result(instrumentInputs), nil
}

// RenderText writes a measurement summary and any findings.
//
// Takes writer (io.Writer) which receives the report.
// Takes result (*instrument.Result) which holds the measurement and findings to display.
// Takes options (instrument.RenderOptions) which controls the level of detail.
//
// Returns error which reports a failure to write the report.
func (DependencyClosure) RenderText(
	writer io.Writer,
	result *instrument.Result,
	options instrument.RenderOptions,
) error {
	payload, ok := result.Payload.(*PayloadDependencyClosure)
	if !ok {
		_, err := fmt.Fprintf(writer, "%s: status=%s findings=%d\n", DependencyClosureID, result.Status, len(result.Findings))
		return err
	}
	if _, err := fmt.Fprintf(
		writer,
		"%s: status=%s packages=%d cli_checked=%t facade_checked=%t findings=%d\n",
		DependencyClosureID,
		result.Status,
		payload.PackageCount,
		payload.CLIChecked,
		payload.FacadeChecked,
		len(result.Findings),
	); err != nil {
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

// PayloadDependencyClosure is the JSON payload emitted by periwinkle.dependency-closure.
type PayloadDependencyClosure struct {
	// Findings counts violations by finding code.
	Findings map[string]int `json:"findings"`

	// Schema identifies the JSON format and version.
	Schema string `json:"schema"`

	// Config names the active build configuration.
	Config string `json:"config,omitempty"`

	// Packages lists the packages examined.
	Packages []string `json:"packages"`

	// PackageCount counts the packages examined.
	PackageCount int `json:"package_count"`

	// CLIChecked reports whether the CLI module was present and checked.
	CLIChecked bool `json:"cli_checked"`

	// FacadeChecked reports whether the public API snapshot was checked.
	FacadeChecked bool `json:"facade_checked"`
}

// dependencyAudit collects evidence from a single source scan per module.
type dependencyAudit struct {
	// packages records library packages with non-test source files.
	packages map[string]struct{}

	// facade holds the public declarations from all build variants.
	facade archtest.Facade

	// inputs identifies the files used by the audit.
	inputs []instrument.InputFile

	// findings lists the violations found in the source tree.
	findings []instrument.Finding

	// cliChecked reports whether the command module was available.
	cliChecked bool

	// facadeChecked reports whether the API snapshot was available.
	facadeChecked bool

	// sawWrapper records whether the unsafe string helper was present.
	sawWrapper bool
}

// result reports the measured packages and any violations in a stable order.
//
// Takes instrumentInputs (*instrument.Inputs) which identifies the build configuration.
//
// Returns *instrument.Result which contains the findings and their source files.
func (a *dependencyAudit) result(instrumentInputs *instrument.Inputs) *instrument.Result {
	sortFindings(a.findings)
	packages := slices.Sorted(maps.Keys(a.packages))
	covered := len(packages)
	if a.cliChecked {
		covered++
	}
	if a.facadeChecked {
		covered++
	}

	configurationName := ""
	if instrumentInputs.Config != nil {
		configurationName = instrumentInputs.Config.Name
	}

	payload := &PayloadDependencyClosure{
		Findings:      countFindings(a.findings),
		Schema:        dependencyClosureSchema,
		Config:        configurationName,
		Packages:      packages,
		PackageCount:  len(packages),
		CLIChecked:    a.cliChecked,
		FacadeChecked: a.facadeChecked,
	}

	status := instrument.StatusMeasured
	reason := ""
	if len(a.findings) > 0 {
		status = instrument.StatusRefuted
		reason = fmt.Sprintf("%d dependency-closure or facade violation(s)", len(a.findings))
	}

	return &instrument.Result{
		Payload:  payload,
		Status:   status,
		Reason:   reason,
		Inputs:   deduplicateInputs(a.inputs),
		Findings: a.findings,
		Premises: []instrument.PremiseProposal{
			{
				Name:   DependencyClosureID + "(dag)",
				Scope:  instrument.PremiseReport,
				Config: configurationName,
				Note:   "checked imports, the unsafe constraint and the available public API snapshot",
				Facts:  []string{},
			},
		},
		Drift:   nil,
		Units:   len(packages) + 2,
		Covered: covered,
	}
}

// checkSources checks the library, its public API, build constraints and optional
// modules.
//
// Takes layout (*treeLayout) which locates the source tree.
//
// Returns error which reports cancellation or an unreadable or invalid source file.
func (a *dependencyAudit) checkSources(ctx context.Context, layout *treeLayout) (err error) {
	rootSandbox, err := OpenDirectory(layout.Root, safedisk.ModeReadOnly)
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, rootSandbox.Close()) }()

	goldenPath := filepath.Join(layout.Root, facadeGoldenFilename)
	cliRelative := filepath.Join("cmd", "periwinkle", moduleFilename)
	cliDirectory := filepath.Join(layout.Root, "cmd", "periwinkle")
	cliModule := filepath.Join(cliDirectory, moduleFilename)
	zstdRelative := filepath.Join("zstd", moduleFilename)

	a.facadeChecked, err = optionalRegularFile(rootSandbox, facadeGoldenFilename)
	if err != nil {
		return err
	}
	a.cliChecked, err = optionalRegularFile(rootSandbox, cliRelative)
	if err != nil {
		return err
	}
	zstdPresent, err := optionalRegularFile(rootSandbox, zstdRelative)
	if err != nil {
		return err
	}

	a.packages = make(map[string]struct{})
	a.inputs = append(a.inputs, instrument.InputFile{Path: layout.GoModFile, Role: moduleFilename})
	if err := a.checkModule(ctx, rootSandbox, layout.Root, layout.Root); err != nil {
		return err
	}
	if !a.sawWrapper {
		a.report(codeUnsafeBuildTagDrift, defaultAllowedUnsafeFile, 1,
			"the unsafe string helper is missing", "restore "+defaultAllowedUnsafeFile)
	}
	if a.facadeChecked {
		a.inputs = append(a.inputs, instrument.InputFile{Path: goldenPath, Role: facadeGoldenFilename})
		if err := a.checkSnapshot(rootSandbox); err != nil {
			return err
		}
	}
	if zstdPresent {
		if err := a.checkZstdBuildTags(ctx, rootSandbox, layout.Root); err != nil {
			return err
		}
	}
	if a.cliChecked {
		a.inputs = append(a.inputs, instrument.InputFile{Path: cliModule, Role: "cmd/periwinkle/go.mod"})
		return a.checkModule(ctx, rootSandbox, layout.Root, cliDirectory)
	}
	return context.Cause(ctx)
}

// checkModule checks all non-test files, including inactive build variants and assembly.
//
// Takes rootSandbox (safedisk.Sandbox) which confines reads to root.
// Takes root (string) which names the checkout used for evidence paths.
// Takes directory (string) which names the Go module to scan.
//
// Returns error which reports cancellation or a failure to inspect a source file.
func (a *dependencyAudit) checkModule(ctx context.Context, rootSandbox safedisk.Sandbox, root, directory string) error {
	var (
		scan moduleScan
		err  error
	)
	if directory == root {
		scan, err = walkModuleGoFilesWithSandbox(ctx, rootSandbox)
	} else {
		scan, err = walkModuleGoFiles(ctx, directory)
	}
	if err != nil {
		return err
	}
	permitted := archtest.PackageNames()
	if directory != root {
		permitted = []string{archtest.CLIPath}
	}
	for _, filename := range scan.goFiles {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		if strings.HasSuffix(filename, testFileSuffix) {
			continue
		}
		if err := a.inspectModuleGoFile(ctx, rootSandbox, root, directory, filename, permitted); err != nil {
			return err
		}
	}
	return a.checkAssemblyBuildTags(ctx, rootSandbox, root, scan.asmFiles)
}

// inspectModuleGoFile checks one non-test Go source file inside a module.
//
// Takes rootSandbox (safedisk.Sandbox) which confines reads to root.
// Takes root (string) which names the checkout used for evidence paths.
// Takes directory (string) which names the module being scanned.
// Takes filename (string) which locates the Go source file.
// Takes permitted ([]string) which lists allowed package import paths.
//
// Returns error which reports a path resolution or source inspection failure.
func (a *dependencyAudit) inspectModuleGoFile(
	ctx context.Context,
	rootSandbox safedisk.Sandbox,
	root string,
	directory string,
	filename string,
	permitted []string,
) error {
	relative, err := filepath.Rel(root, filename)
	if err != nil {
		return fmt.Errorf("locate %s: %w", filename, err)
	}
	label := filepath.ToSlash(relative)
	importer := filepath.ToSlash(filepath.Join(modulePath, filepath.Dir(relative)))
	if !slices.Contains(permitted, importer) {
		a.report(codeDAGViolation, label, 1, "unknown package "+importer,
			"declare the package and its permitted imports")
	}
	if directory == root {
		a.packages[importer] = struct{}{}
	}
	a.inputs = append(a.inputs, instrument.InputFile{Path: filename, Role: label})
	if err := a.checkFile(ctx, rootSandbox, root, filename, label, importer); err != nil {
		return fmt.Errorf("inspect %s: %w", label, err)
	}
	return nil
}

// checkZstdBuildTags audits assembly and unsafe-guarded Go files in the optional zstd
// module.
//
// Takes rootSandbox (safedisk.Sandbox) which confines reads to root.
// Takes root (string) which names the checkout root.
//
// Returns error which reports cancellation or a file inspection failure.
func (a *dependencyAudit) checkZstdBuildTags(ctx context.Context, rootSandbox safedisk.Sandbox, root string) error {
	zstdDirectory := filepath.Join(root, "zstd")
	scan, err := walkModuleGoFiles(ctx, zstdDirectory)
	if err != nil {
		return err
	}
	if err := a.checkAssemblyBuildTags(ctx, rootSandbox, root, scan.asmFiles); err != nil {
		return err
	}
	fileSet := token.NewFileSet()
	for _, filename := range scan.goFiles {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		if strings.HasSuffix(filename, testFileSuffix) {
			continue
		}
		relative, relErr := filepath.Rel(root, filename)
		if relErr != nil {
			return fmt.Errorf("locate %s: %w", filename, relErr)
		}
		label := filepath.ToSlash(relative)
		if !isUnsafeBuildTaggedFilename(label) && !isArchGuardedGoFile(label) {
			continue
		}
		a.inputs = append(a.inputs, instrument.InputFile{Path: filename, Role: label})
		parsed, parseErr := parseSourceFromSandbox(fileSet, rootSandbox, root, filename, parser.ParseComments)
		if parseErr != nil {
			return fmt.Errorf("inspect %s: %w", label, parseErr)
		}
		a.checkGoBuildConstraint(parsed, label, true)
	}
	return nil
}

// checkAssemblyBuildTags verifies that every assembly file excludes safe and purego
// builds.
//
// Takes rootSandbox (safedisk.Sandbox) which confines reads to root.
// Takes root (string) which names the checkout root.
// Takes asmFiles ([]string) which lists assembly file paths to inspect.
//
// Returns error which reports cancellation or a file read failure.
func (a *dependencyAudit) checkAssemblyBuildTags(
	ctx context.Context,
	rootSandbox safedisk.Sandbox,
	root string,
	asmFiles []string,
) error {
	for _, filename := range asmFiles {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		relative, err := filepath.Rel(root, filename)
		if err != nil {
			return fmt.Errorf("locate %s: %w", filename, err)
		}
		label := filepath.ToSlash(relative)
		a.inputs = append(a.inputs, instrument.InputFile{Path: filename, Role: label})
		data, err := ReadRegular(rootSandbox, relative, maxSourceBytes)
		if err != nil {
			return fmt.Errorf("read %s: %w", label, err)
		}
		expression, ok := parseAssemblyGoBuildConstraint(data)
		if !ok || !constraintExcludesTag(expression, "safe") || !constraintExcludesTag(expression, "purego") {
			a.report(codeUnsafeBuildTagDrift, label, 1,
				"assembly file build constraint must exclude safe and purego builds",
				"guard assembly files with //go:build !safe && !purego && ...")
		}
	}
	return nil
}

// checkFile reuses the parsed imports for the build and public API checks.
//
// Takes rootSandbox (safedisk.Sandbox) which confines reads to root.
// Takes root (string) which names the checkout that confines the read.
// Takes filename (string) which locates the source file.
// Takes label (string) which names the file relative to the checkout.
// Takes importer (string) which names the package declaring the imports.
//
// Returns error which reports invalid source or a failure to inspect a declaration.
func (a *dependencyAudit) checkFile(ctx context.Context, rootSandbox safedisk.Sandbox, root, filename, label, importer string) error {
	mode := parser.ImportsOnly
	var surface *archtest.Surface
	switch importer {
	case modulePath:
		surface = &a.facade.Periwinkle
	case archtest.WirePath:
		surface = &a.facade.Wire
	case archtest.DigestPath:
		surface = &a.facade.WireDigest
	}
	if surface != nil {
		mode = 0
	}
	needsConstraintCheck := label == defaultAllowedUnsafeFile || isUnsafeBuildTaggedFilename(label)
	if needsConstraintCheck {
		mode |= parser.ParseComments
	}
	fileSet := token.NewFileSet()
	file, err := parseSourceFromSandbox(fileSet, rootSandbox, root, filename, mode)
	if err != nil {
		return err
	}
	if label == defaultAllowedUnsafeFile {
		a.sawWrapper = true
		if !hasUnsafeConstraint(file) {
			a.report(codeUnsafeBuildTagDrift, label, 1, "missing or conflicting build constraint",
				"use a single "+expectedUnsafeBuildTag+" directive")
		}
	} else if needsConstraintCheck {
		requirePureGo := label != safeBuildUnsafeFile
		a.checkGoBuildConstraint(file, label, requirePureGo)
	}
	for _, specification := range file.Imports {
		dependency, err := strconv.Unquote(specification.Path.Value)
		if err != nil {
			return fmt.Errorf("decode import: %w", err)
		}
		a.checkImport(importer, dependency, label, fileSet.Position(specification.Pos()).Line)
	}
	if surface == nil {
		return nil
	}
	leaks, err := surface.AddFile(ctx, fileSet, file)
	if err != nil {
		return err
	}
	for _, leak := range leaks {
		a.report(codeFacadeDrift, label, leak.Line, "public API exposes "+leak.Name,
			"use a public type in the exported declaration")
	}
	return nil
}

// checkGoBuildConstraint verifies that file carries one valid //go:build directive that
// disables the file under safe builds and, when requirePureGo is set, purego builds.
//
// Takes file (*ast.File) which supplies the parsed Go file and its comments.
// Takes label (string) which names the file relative to the checkout.
// Takes requirePureGo (bool) which requires the build constraint to reject purego.
func (a *dependencyAudit) checkGoBuildConstraint(file *ast.File, label string, requirePureGo bool) {
	expression, ok := parseSingleGoBuildConstraint(file)
	if !ok {
		a.report(codeUnsafeBuildTagDrift, label, 1, "missing or invalid //go:build constraint",
			"add a single valid //go:build directive excluding safe builds")
		return
	}
	if !constraintExcludesTag(expression, "safe") {
		a.report(codeUnsafeBuildTagDrift, label, 1, "build constraint does not exclude safe builds",
			"require !safe in the //go:build directive")
	}
	if requirePureGo && !constraintExcludesTag(expression, "purego") {
		a.report(codeUnsafeBuildTagDrift, label, 1, "build constraint does not exclude purego builds",
			"require !purego in the //go:build directive")
	}
}

// checkImport reports misplaced unsafe imports separately from dependency violations.
//
// Takes importer (string) which names the package containing the import.
// Takes dependency (string) which names the imported package.
// Takes label (string) which identifies the source file.
// Takes line (int) which locates the import.
func (a *dependencyAudit) checkImport(importer, dependency, label string, line int) {
	if dependency == "unsafe" {
		if !archtest.AllowsUnsafe(label) {
			a.report(codeUnsafeBuildTagDrift, label, line, "unsafe import outside "+defaultAllowedUnsafeFile,
				"keep unsafe operations in the guarded string helper")
		}
		return
	}
	if archtest.AllowsImport(importer, dependency) {
		return
	}
	code := codeExternalDependencyRoot
	switch {
	case importer == archtest.CLIPath:
		code = codeExternalDependencyCLI
	case dependency == modulePath || strings.HasPrefix(dependency, modulePath+"/"):
		code = codeDAGViolation
	}
	a.report(code, label, line, fmt.Sprintf("%s cannot import %q", importer, dependency),
		"remove the dependency or use a permitted package")
}

// report records a required correction at its source location.
//
// Takes code (string) which identifies the violated constraint.
// Takes label (string) which names the source file relative to the checkout.
// Takes line (int) which locates the violation.
// Takes message (string) which describes the violation.
// Takes suggestion (string) which describes how to correct the problem.
func (a *dependencyAudit) report(code, label string, line int, message, suggestion string) {
	a.findings = append(a.findings, instrument.Finding{
		Code:       code,
		Subject:    label,
		File:       label,
		Line:       line,
		Message:    message,
		Suggestion: suggestion,
		Must:       true,
	})
}

// checkSnapshot compares the public API across build variants with the reviewed file.
//
// Takes directory (safedisk.Sandbox) which confines reads to the Periwinkle checkout.
//
// Returns error which reports a failure to read or encode the API snapshot.
func (a *dependencyAudit) checkSnapshot(directory safedisk.Sandbox) error {
	committed, err := ReadRegular(directory, facadeGoldenFilename, maxSourceBytes)
	if err != nil {
		return fmt.Errorf("read %s: %w", facadeGoldenFilename, err)
	}
	a.facade.Normalise()
	rendered, err := yaml.Marshal(a.facade)
	if err != nil {
		return fmt.Errorf("encode public API: %w", err)
	}
	if !bytes.Equal(committed, rendered) {
		a.report(codeFacadeDrift, facadeGoldenFilename, 1,
			"exported declarations differ from "+facadeGoldenFilename, "review the public API changes")
	}
	return nil
}

// hasUnsafeConstraint checks for exactly one active build directive before the package.
//
// Takes file (*ast.File) which includes the comments of the unsafe string helper.
//
// Returns bool which reports whether the file has the required build constraint.
func hasUnsafeConstraint(file *ast.File) bool {
	found := false
	for _, group := range file.Comments {
		if group.Pos() >= file.Package {
			break
		}
		for _, comment := range group.List {
			if !constraint.IsGoBuild(comment.Text) {
				continue
			}
			if found || strings.TrimSpace(comment.Text) != expectedUnsafeBuildTag {
				return false
			}
			found = true
		}
	}
	return found
}

// parseSingleGoBuildConstraint parses the sole //go:build directive preceding package.
//
// Takes file (*ast.File) which supplies the parsed file and its comments.
//
// Returns constraint.Expr which holds the parsed build expression.
// Returns bool which is true when exactly one valid //go:build directive was found.
func parseSingleGoBuildConstraint(file *ast.File) (constraint.Expr, bool) {
	var parsed constraint.Expr
	for _, group := range file.Comments {
		if group.Pos() >= file.Package {
			break
		}
		for _, comment := range group.List {
			if !constraint.IsGoBuild(comment.Text) {
				continue
			}
			if parsed != nil {
				return nil, false
			}
			expression, err := constraint.Parse(comment.Text)
			if err != nil {
				return nil, false
			}
			parsed = expression
		}
	}
	return parsed, parsed != nil
}

// parseAssemblyGoBuildConstraint parses the sole //go:build directive in an assembly
// file's leading comment header.
//
// Takes source ([]byte) which holds the raw assembly source.
//
// Returns constraint.Expr which holds the parsed build expression.
// Returns bool which is true when exactly one valid //go:build directive was found.
func parseAssemblyGoBuildConstraint(source []byte) (constraint.Expr, bool) {
	var parsed constraint.Expr
	for lineBytes := range bytes.SplitSeq(source, []byte{'\n'}) {
		line := strings.TrimSpace(string(lineBytes))
		if line == "" {
			continue
		}
		if !strings.HasPrefix(line, "//") {
			break
		}
		if !constraint.IsGoBuild(line) {
			continue
		}
		if parsed != nil {
			return nil, false
		}
		expression, err := constraint.Parse(line)
		if err != nil {
			return nil, false
		}
		parsed = expression
	}
	return parsed, parsed != nil
}

// constraintExcludesTag reports whether expression evaluates to false whenever excluded
// is enabled across target architectures and operating systems.
//
// Takes expression (constraint.Expr) which holds the parsed //go:build expression.
// Takes excluded (string) which names the tag (such as safe or purego) that must disable
// the file.
//
// Returns bool which is true when no probe configuration enables the file with excluded.
func constraintExcludesTag(expression constraint.Expr, excluded string) bool {
	if expression == nil {
		return false
	}
	for _, probe := range buildConstraintProbeTags {
		enabled := expression.Eval(func(tag string) bool {
			return tag == excluded || slices.Contains(probe, tag)
		})
		if enabled {
			return false
		}
	}
	return true
}

// isUnsafeBuildTaggedFilename reports whether label names a non-test *_unsafe*.go file.
//
// Takes label (string) which holds a slash-separated relative path.
//
// Returns bool which is true when the basename marks an unsafe implementation file.
func isUnsafeBuildTaggedFilename(label string) bool {
	base := filepath.Base(label)
	if strings.HasSuffix(base, testFileSuffix) || !strings.HasSuffix(base, ".go") {
		return false
	}
	stem := strings.TrimSuffix(base, ".go")
	return strings.HasSuffix(stem, "_unsafe") || strings.Contains(stem, "_unsafe_")
}

// isArchGuardedGoFile reports whether label names an architecture-specific assembly
// bridge file under zstd.
//
// Takes label (string) which holds a slash-separated relative path.
//
// Returns bool which is true for non-test *_amd64.go or *_arm64.go files.
func isArchGuardedGoFile(label string) bool {
	base := filepath.Base(label)
	if strings.HasSuffix(base, testFileSuffix) {
		return false
	}
	return strings.HasSuffix(base, "_amd64.go") || strings.HasSuffix(base, "_arm64.go")
}

// deduplicateInputs sorts and deduplicates input file descriptors by path.
//
// Takes inputs ([]instrument.InputFile) which contains the input records to sort and
// compact in place.
//
// Returns []instrument.InputFile which identifies the source files used as evidence.
func deduplicateInputs(inputs []instrument.InputFile) []instrument.InputFile {
	slices.SortFunc(inputs, func(left, right instrument.InputFile) int {
		if left.Path != right.Path {
			return strings.Compare(left.Path, right.Path)
		}
		return strings.Compare(left.Role, right.Role)
	})
	return slices.CompactFunc(inputs, func(left, right instrument.InputFile) bool {
		return left.Path == right.Path
	})
}
