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
	"errors"
	"fmt"
	"go/parser"
	"go/token"
	"io"
	"os"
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
	// GeneratedCodeID identifies GeneratedCode in RocqHopper.
	GeneratedCodeID = "periwinkle.generated-code"

	// generatedCodeVersion identifies the instrument version.
	generatedCodeVersion = "1"

	// generatedCodeSchema identifies the result payload format.
	generatedCodeSchema = GeneratedCodeID + "/1"

	// codeCompileFailed identifies a failed build or missing compiler diagnostics.
	codeCompileFailed = "compile-failed"

	// codeForbiddenImport identifies a forbidden dependency in generated Go.
	codeForbiddenImport = "forbidden-import"

	// codeNolintDirective identifies lint suppression in generated Go.
	codeNolintDirective = "nolint-directive"

	// codeInlineRegressed identifies a missing or non-inlineable record accessor.
	codeInlineRegressed = "inline-regressed"

	// codeAllocationRegressed flags a verifier allocation that escapes to the heap.
	codeAllocationRegressed = "alloc-regressed"

	// codeBCERegressed identifies a bounds check in a fixed-stride verifier.
	codeBCERegressed = "bce-regressed"

	// codeSafeParityFailed identifies a failed safe build.
	codeSafeParityFailed = "safe-parity-failed"

	// codeBudgetDrift identifies changes to staged package counts or digests.
	codeBudgetDrift = "budget-drift"

	// GeneratedModulePath names the temporary module used for generated checks.
	GeneratedModulePath = modulePath + "/generatedcorpus"

	// stageLineagePackage names the generated multi-revision package.
	stageLineagePackage = "lineage_fixture"

	// stageDirectoryMode sets the permissions of staged package directories.
	stageDirectoryMode = 0o755

	// stageFileMode limits staged files to owner access.
	stageFileMode = 0o600

	// stableStageChild names the persistent staged module directory under the cache root.
	stableStageChild = "module"

	// stableStageLock names the lock file that serialises runs sharing a stable stage.
	stableStageLock = "module.lock"
)

var (
	// ErrStageBusy reports a stable stage that another run is using.
	ErrStageBusy = errors.New("another run is using the stable staging directory")
)

// StagedPackage describes one generated Go package staged for verification.
type StagedPackage struct {
	// Name names the staged Go package.
	Name string `json:"name"`

	// RelPattern selects the package relative to the staged module.
	RelPattern string `json:"rel_pattern"`

	// SourceFixture identifies the schema or embedded lineage used for generation.
	SourceFixture string `json:"source_fixture"`

	// GeneratedSHA256 records the digest of sorted output names and contents.
	GeneratedSHA256 string `json:"generated_sha256"`

	// FileCount counts the generated Go files.
	FileCount int `json:"file_count"`
}

// StagedCorpus owns a temporary generated module until Close.
type StagedCorpus struct {
	// parent confines clean-up to the staging directory.
	parent safedisk.Sandbox

	// identity identifies the original temporary directory for safe removal, or is nil for a
	// stable stage, which Close keeps.
	identity os.FileInfo

	// lock holds the exclusive lock on a stable stage until Close, or is nil.
	lock safedisk.FileHandle

	// child records the private directory name used during clean-up.
	child string

	// Dir locates the temporary module until Close.
	Dir string

	// Packages lists the staged packages in name order.
	Packages []StagedPackage
}

// Close removes only the original temporary directory. For a stable stage, it keeps the
// module and releases the lock.
//
// Repeated calls are harmless. Call Close after all readers have finished.
//
// Returns error which reports a replaced directory or a clean-up failure.
func (c *StagedCorpus) Close() error {
	parent := c.parent
	if parent == nil {
		return nil
	}
	c.parent = nil
	var err error
	if c.identity != nil {
		err = removeStagedChild(parent, c.child, c.identity)
	}
	if c.lock != nil {
		err = errors.Join(err, c.lock.Close())
		c.lock = nil
	}
	return errors.Join(err, parent.Close())
}

// populate writes the module and records the inputs that determine its contents.
//
// Takes layout (*treeLayout) which locates the Periwinkle source files and fixtures.
// Takes emitRocqDirectives (bool) which enables verification directives in generated Go.
// Takes reuse (bool) which preserves unchanged files in a persistent cache directory.
//
// Returns []instrument.InputFile which identifies the source files used as evidence.
// Returns error which reports cancellation or a failure to generate or write the module.
func (c *StagedCorpus) populate(ctx context.Context, layout *treeLayout, emitRocqDirectives, reuse bool) (inputs []instrument.InputFile, err error) {
	directory, err := c.parent.OpenRoot(c.child, safedisk.ModeReadWrite)
	if err != nil {
		return nil, fmt.Errorf("open staging directory: %w", err)
	}
	defer func() { err = errors.Join(err, directory.Close()) }()
	moduleDefinition := fmt.Sprintf(
		"module %s\n\ngo 1.27.0\n\nrequire %s v0.0.0\n\nreplace %[2]s v0.0.0 => %[3]q\n",
		GeneratedModulePath, modulePath, layout.Root,
	)
	if err = writeStageFile(directory, "go.mod", []byte(moduleDefinition), reuse); err != nil {
		return nil, fmt.Errorf("write staged go.mod: %w", err)
	}
	destination := &stageWriter{root: directory, sourceLeft: maxTotalBytes, outputLeft: maxTotalBytes, filesLeft: maxSourceFiles, reuse: reuse}
	inputs, err = c.populateAllFixtures(ctx, layout, destination, emitRocqDirectives)
	if err != nil {
		return nil, err
	}
	slices.SortFunc(c.Packages, func(left, right StagedPackage) int { return strings.Compare(left.Name, right.Name) })
	if reuse {
		if err := pruneStalePackages(directory, c.Packages); err != nil {
			return nil, err
		}
	}
	return deduplicateInputs(inputs), context.Cause(ctx)
}

// populateAllFixtures stages corpus, multiroot, digest and lineage packages.
//
// Takes layout (*treeLayout) which locates the Periwinkle source files and fixtures.
// Takes destination (*stageWriter) which receives generated files and tracks budgets.
// Takes emitRocqDirectives (bool) which enables verification directives in generated Go.
//
// Returns []instrument.InputFile which identifies the source files used as evidence.
// Returns error which reports cancellation or a staging failure.
func (c *StagedCorpus) populateAllFixtures(
	ctx context.Context,
	layout *treeLayout,
	destination *stageWriter,
	emitRocqDirectives bool,
) (inputs []instrument.InputFile, err error) {
	inputs = append(inputs, instrument.InputFile{Path: layout.GoModFile, Role: "go.mod"})
	sourceInputs, err := collectGeneratedCodeSourceInputs(ctx, layout)
	if err != nil {
		return nil, err
	}
	inputs = append(inputs, sourceInputs...)
	corpusInputs, err := c.populateFixtureDirectory(ctx, layout.SchemaCorpusDir, "internal/parser/testdata/schemas/", destination, emitRocqDirectives, false)
	if err != nil {
		return nil, err
	}
	inputs = append(inputs, corpusInputs...)
	multiRootInputs, err := c.populateFixtureDirectory(ctx, layout.MultiRootDir, "internal/codegen/testdata/multiroot/", destination, emitRocqDirectives, false)
	if err != nil {
		return nil, err
	}
	inputs = append(inputs, multiRootInputs...)
	digestInputs, err := c.populateFixtureDirectory(ctx, layout.DigestDir, "internal/codegen/testdata/digest/", destination, emitRocqDirectives, true)
	if err != nil {
		return nil, err
	}
	inputs = append(inputs, digestInputs...)
	cyclicInputs, err := c.populateFixtureDirectory(ctx, layout.CyclicRootDir, "internal/codegen/testdata/cyclicroot/", destination, emitRocqDirectives, false)
	if err != nil {
		return nil, err
	}
	inputs = append(inputs, cyclicInputs...)
	lineage, err := stageLineageFixture(ctx, destination, emitRocqDirectives)
	if err != nil {
		return nil, err
	}
	c.Packages = append(c.Packages, lineage)
	return inputs, nil
}

// populateFixtureDirectory stages the fixtures in a directory and skips an empty
// directory path.
//
// Takes directory (string) which locates the fixture directory or is empty when absent.
// Takes fixtureDirectory (string) which gives the slash-terminated relative directory
// recorded as the package source.
// Takes destination (*stageWriter) which receives generated files and tracks the
// remaining budget.
// Takes emitRocqDirectives (bool) which enables verification directives in generated Go.
// Takes emitDigest (bool) which enables logical digest generation.
//
// Returns []instrument.InputFile which identifies the fixtures used as evidence.
// Returns error which reports cancellation or a failure to generate or write a package.
func (c *StagedCorpus) populateFixtureDirectory(
	ctx context.Context,
	directory, fixtureDirectory string,
	destination *stageWriter,
	emitRocqDirectives, emitDigest bool,
) (inputs []instrument.InputFile, err error) {
	if directory == "" {
		return nil, nil
	}
	files, err := listCorpusFiles(ctx, directory)
	if err != nil {
		return nil, err
	}
	fixtureRoot, err := OpenDirectory(directory, safedisk.ModeReadOnly)
	if err != nil {
		return nil, err
	}
	defer func() { err = errors.Join(err, fixtureRoot.Close()) }()
	for _, filename := range files {
		stagedPackage, stageErr := stageFixture(ctx, fixtureRoot, destination, filename, fixtureDirectory, emitRocqDirectives, emitDigest)
		if stageErr != nil {
			return nil, stageErr
		}
		c.Packages = append(c.Packages, stagedPackage)
		inputs = append(inputs, instrument.InputFile{Path: filepath.Join(directory, filename), Role: stagedPackage.SourceFixture})
	}
	return inputs, context.Cause(ctx)
}

// GeneratedCode checks generated imports, directives and compiler budgets.
type GeneratedCode struct{}

// Info describes periwinkle.generated-code to RocqHopper.
//
// Returns instrument.Info which describes the instrument's scope, cost and finding codes.
func (GeneratedCode) Info() instrument.Info {
	return instrument.Info{
		ID:            GeneratedCodeID,
		Version:       generatedCodeVersion,
		Summary:       "check imports, directives and compiler decisions for generated Go packages",
		PayloadSchema: generatedCodeSchema,
		Scope:         instrument.ScopeRun,
		Cost:          instrument.CostExpensive,
		InCheck:       instrument.InCheckOptIn,
		Facts:         []fact.Spec{generatedBudgetsFactSpec()},
		Codes: []instrument.Code{
			{ID: codeCompileFailed, Summary: "a staged generated Go package failed to compile"},
			{ID: codeForbiddenImport, Summary: "a generated Go file imports a forbidden package (encoding/json, reflect, unsafe, or non-stdlib)"},
			{ID: codeNolintDirective, Summary: "a generated Go file contains a //nolint directive"},
			{ID: codeInlineRegressed, Summary: "an expected-inline generated hot-path helper failed to inline under -m=2"},
			{ID: codeAllocationRegressed, Summary: "a zero-alloc stack verifier or fixed-stride verifier escaped to the heap under -m=2"},
			{ID: codeBCERegressed, Summary: "a fixed-stride struct verifier kept an unexpected bounds check under check_bce"},
			{ID: codeSafeParityFailed, Summary: "a staged generated Go package failed to compile with -tags safe"},
			{ID: codeBudgetDrift, Summary: "staged generated package budgets or digests drifted from the reviewed fact"},
		},
		Executes: true,
	}
}

// Supports reports whether tree points to a Periwinkle checkout with full wire sources.
//
// Takes tree (instrument.Tree) which identifies the source tree to inspect.
//
// Returns instrument.Support which reports whether the tree is supported and explains any
// refusal.
func (GeneratedCode) Supports(ctx context.Context, tree instrument.Tree) instrument.Support {
	if err := context.Cause(ctx); err != nil {
		return instrument.Support{Reason: err.Error()}
	}
	layout, err := locate(tree.Root)
	if err != nil {
		return instrument.Support{
			Shape:  "",
			Reason: "not a Periwinkle tree: " + err.Error(),
			OK:     false,
		}
	}
	if present, err := treeHasRegularFile(layout.Root, filepath.Join("wire", "slab.go")); err != nil || !present {
		return instrument.Support{
			Shape:  "",
			Reason: "incomplete Periwinkle wire package (wire/slab.go missing)",
			OK:     false,
		}
	}
	return instrument.Support{
		Shape:  "periwinkle-generated",
		Reason: "",
		OK:     true,
	}
}

// Run checks generated source and compiler budgets in default and safe builds.
//
// Takes instrumentInputs (*instrument.Inputs) which supplies the source tree,
// configuration and available facts.
//
// Returns *instrument.Result which contains the measurement status, evidence and
// findings.
// Returns error which reports cancellation or a failure to evaluate the instrument.
func (GeneratedCode) Run(ctx context.Context, instrumentInputs *instrument.Inputs) (result *instrument.Result, err error) {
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
	if instrumentInputs.Command == nil {
		return &instrument.Result{
			Status: instrument.StatusNotMeasured,
			Reason: "command execution disabled (--no-exec)",
		}, nil
	}
	reviewedFact, err := decodeGeneratedBudgetsFact(opaqueFactBytes(instrumentInputs.Facts, GeneratedBudgetsFactKey))
	if err != nil {
		return nil, err
	}

	staged, inputs, err := stageCorpusWithInputs(ctx, layout, os.TempDir(), false)
	if err != nil {
		return nil, err
	}
	defer func() { err = errors.Join(err, staged.Close()) }()

	var findings []instrument.Finding
	perPackage := make([]compilerChecks, len(staged.Packages))
	for index := range staged.Packages {
		stagedPackage := &staged.Packages[index]
		checks := make(compilerChecks)
		astFindings, astErr := auditStagedPackageAST(ctx, staged.Dir, stagedPackage.Name, checks)
		if astErr != nil {
			return nil, astErr
		}
		findings = append(findings, astFindings...)
		perPackage[index] = checks
	}
	compilerFindings, compilerErr := auditAllStagedPackagesCompiler(ctx, instrumentInputs, staged.Dir, staged.Packages, perPackage)
	if compilerErr != nil {
		return nil, compilerErr
	}
	findings = append(findings, compilerFindings...)

	tvModules, specInputs, tvErr := buildGeneratedTVModules(ctx, layout, staged)
	if tvErr != nil {
		return nil, tvErr
	}
	inputs = deduplicateInputs(append(inputs, specInputs...))

	return buildGeneratedCodeResult(instrumentInputs, staged, inputs, findings, reviewedFact, tvModules), nil
}

// RenderText writes a measurement summary and any findings.
//
// Takes writer (io.Writer) which receives the report.
// Takes result (*instrument.Result) which holds the measurement and findings to display.
// Takes options (instrument.RenderOptions) which controls the level of detail.
//
// Returns error which reports a failure to write the report.
func (GeneratedCode) RenderText(
	writer io.Writer,
	result *instrument.Result,
	options instrument.RenderOptions,
) error {
	payload, ok := result.Payload.(*PayloadGeneratedCode)
	if !ok {
		_, err := fmt.Fprintf(writer, "%s: status=%s findings=%d\n", GeneratedCodeID, result.Status, len(result.Findings))
		return err
	}
	if _, err := fmt.Fprintf(
		writer,
		"%s: status=%s packages=%d files=%d findings=%d",
		GeneratedCodeID,
		result.Status,
		payload.PackageCount,
		payload.TotalFiles,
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

// PayloadGeneratedCode is the JSON payload emitted by periwinkle.generated-code.
type PayloadGeneratedCode struct {
	// Findings counts violations by finding code.
	Findings map[string]int `json:"findings"`

	// Schema identifies the JSON format and version.
	Schema string `json:"schema"`

	// Config names the active build configuration.
	Config string `json:"config,omitempty"`

	// Reviewed identifies the revision used for the baseline.
	Reviewed string `json:"reviewed,omitempty"`

	// Packages lists the packages examined.
	Packages []StagedPackage `json:"packages"`

	// PackageCount counts the packages examined.
	PackageCount int `json:"package_count"`

	// TotalFiles counts generated files across all staged packages.
	TotalFiles int `json:"total_files"`
}

// StageGeneratedCorpus creates a temporary module under stageDirectory.
//
// Cancellation or generation failure removes the temporary child.
//
// Takes root (string) which identifies the Periwinkle source tree.
// Takes stageDirectory (string) which names the parent of a new temporary module.
// Takes emitRocqDirectives (bool) which enables verification directives in generated Go.
//
// Returns *StagedCorpus which owns the temporary module and must be closed after use.
// Returns error which reports cancellation or a failure to prepare the generated files.
func StageGeneratedCorpus(ctx context.Context, root, stageDirectory string, emitRocqDirectives bool) (*StagedCorpus, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	layout, err := locate(root)
	if err != nil {
		return nil, err
	}
	staged, _, err := stageCorpusWithInputs(ctx, layout, stageDirectory, emitRocqDirectives)
	return staged, err
}

// StageGeneratedCorpusStable updates a cached module under stageDirectory.
//
// On platforms with locking, the corpus holds an exclusive lock until Close. Elsewhere,
// callers must serialise runs that share the stage. Close keeps the cached files.
//
// Takes root (string) which identifies the Periwinkle source tree.
// Takes stageDirectory (string) which names the cache parent directory.
// Takes emitRocqDirectives (bool) which enables verification directives in generated Go.
//
// Returns *StagedCorpus which describes the cached module and its packages and must be
// closed after use.
// Returns error which wraps ErrStageBusy when another run holds the lock, or reports
// cancellation or a failure to prepare the generated files.
func StageGeneratedCorpusStable(ctx context.Context, root, stageDirectory string, emitRocqDirectives bool) (*StagedCorpus, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	layout, err := locate(root)
	if err != nil {
		return nil, err
	}
	parent, err := OpenDirectory(stageDirectory, safedisk.ModeReadWrite)
	if err != nil {
		return nil, err
	}
	lock, err := lockStage(parent, stableStageLock)
	if err != nil {
		return nil, errors.Join(err, parent.Close())
	}
	staged := &StagedCorpus{
		parent:   parent,
		identity: nil,
		lock:     lock,
		child:    stableStageChild,
		Dir:      filepath.Join(parent.Root(), stableStageChild),
		Packages: nil,
	}
	if err := parent.MkdirAll(stableStageChild, stageDirectoryMode); err != nil {
		return nil, errors.Join(fmt.Errorf("create stable staging directory: %w", err), staged.Close())
	}
	if _, err := staged.populate(ctx, layout, emitRocqDirectives, true); err != nil {
		return nil, errors.Join(err, staged.Close())
	}
	return staged, nil
}

// removeStagedChild removes the temporary module if it is still the directory that was
// created.
//
// Takes parent (safedisk.Sandbox) which confines the removal.
// Takes child (string) which names the temporary module.
// Takes identity (os.FileInfo) which identifies the created directory.
//
// Returns error which reports a replaced directory or a removal failure.
func removeStagedChild(parent safedisk.Sandbox, child string, identity os.FileInfo) error {
	current, err := parent.Lstat(child)
	if err != nil {
		return err
	}
	if !current.IsDir() || !os.SameFile(current, identity) {
		return fmt.Errorf("%w: staging directory replaced", errInvalidPath)
	}
	return parent.RemoveAll(child)
}

// collectGeneratedCodeSourceInputs records generator and runtime sources that affect
// staged output so cached premise receipts invalidate whenever any of them change.
//
// Takes layout (*treeLayout) which locates the Periwinkle source tree.
//
// Returns []instrument.InputFile which identifies the non-test Go source files.
// Returns error which reports cancellation or a directory scan failure.
func collectGeneratedCodeSourceInputs(ctx context.Context, layout *treeLayout) (inputs []instrument.InputFile, err error) {
	sandbox, err := OpenDirectory(layout.Root, safedisk.ModeReadOnly)
	if err != nil {
		return nil, err
	}
	defer func() { err = errors.Join(err, sandbox.Close()) }()
	directories := []string{
		"internal/codegen",
		"internal/compatibility",
		"internal/schema",
		"wire",
		"wire/digest",
	}
	for _, relative := range directories {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		absolute := filepath.Join(layout.Root, filepath.FromSlash(relative))
		entries, err := listDirectory(ctx, sandbox, filepath.FromSlash(relative), maxSourceFiles)
		if err != nil {
			if errors.Is(err, os.ErrNotExist) {
				continue
			}
			return nil, err
		}
		for _, entry := range entries {
			name := entry.Name()
			if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, testFileSuffix) {
				continue
			}
			inputs = append(inputs, instrument.InputFile{
				Path: filepath.Join(absolute, name),
				Role: relative + "/" + name,
			})
		}
	}
	return inputs, nil
}

// pruneStalePackages deletes directories inside a reused staging module that are no
// longer part of the corpus.
//
// Takes directory (safedisk.Sandbox) which confines cleanup to the staged module.
// Takes packages ([]StagedPackage) which lists the active staged packages.
//
// Returns error which reports a directory read or removal failure.
func pruneStalePackages(directory safedisk.Sandbox, packages []StagedPackage) error {
	keep := make(map[string]bool, len(packages)+1)
	keep["go.mod"] = true
	for index := range packages {
		keep[packages[index].Name] = true
	}
	entries, err := directory.ReadDir(".")
	if err != nil {
		return fmt.Errorf("read staged module: %w", err)
	}
	for _, entry := range entries {
		if keep[entry.Name()] {
			continue
		}
		if err := directory.RemoveAll(entry.Name()); err != nil {
			return fmt.Errorf("remove stale staged entry %s: %w", entry.Name(), err)
		}
	}
	return nil
}

// lockStage opens the stage lock file and requests an exclusive lock where supported.
//
// Takes parent (safedisk.Sandbox) which confines the lock file.
// Takes name (string) which names the lock file.
//
// Returns safedisk.FileHandle which the caller must close to release any lock.
// Returns error which wraps ErrStageBusy when another process holds the lock, or reports
// a failure to open or lock the file.
func lockStage(parent safedisk.Sandbox, name string) (safedisk.FileHandle, error) {
	handle, err := parent.OpenFile(name, os.O_CREATE|os.O_RDWR, stageFileMode)
	if err != nil {
		return nil, fmt.Errorf("open stage lock: %w", err)
	}
	if err := lockFile(handle); err != nil {
		return nil, errors.Join(fmt.Errorf("lock %s: %w", filepath.Join(parent.Root(), name), err), handle.Close())
	}
	return handle, nil
}

// stageCorpusWithInputs owns the temporary directory until generation succeeds.
//
// Takes layout (*treeLayout) which locates the Periwinkle source files and fixtures.
// Takes stageDirectory (string) which names the parent of a new temporary module.
// Takes emitRocqDirectives (bool) which enables verification directives in generated Go.
//
// Returns *StagedCorpus which owns the temporary module and must be closed after use.
// Returns []instrument.InputFile which identifies the source files used as evidence.
// Returns error which reports cancellation or a failure to prepare the generated files.
func stageCorpusWithInputs(ctx context.Context, layout *treeLayout, stageDirectory string, emitRocqDirectives bool) (*StagedCorpus, []instrument.InputFile, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, nil, err
	}
	parent, err := OpenDirectory(stageDirectory, safedisk.ModeReadWrite)
	if err != nil {
		return nil, nil, err
	}
	child, err := parent.MkdirTemp(".", "periwinkle-rh-*")
	if err != nil {
		return nil, nil, errors.Join(fmt.Errorf("create staging directory: %w", err), parent.Close())
	}
	identity, err := parent.Lstat(child)
	if err != nil {
		return nil, nil, errors.Join(fmt.Errorf("stat staging directory: %w", err), parent.Close())
	}
	staged := &StagedCorpus{Packages: nil, parent: parent, child: child, identity: identity, lock: nil, Dir: filepath.Join(parent.Root(), child)}
	inputs, err := staged.populate(ctx, layout, emitRocqDirectives, false)
	if err != nil {
		return nil, nil, errors.Join(err, staged.Close())
	}
	return staged, inputs, nil
}

// auditStagedPackageAST checks generated imports and lint directives and records function
// ranges.
//
// Takes stageDirectory (string) which locates the staged module.
// Takes packageName (string) which names the staged package and its directory.
// Takes checks (compilerChecks) which records declaration ranges and compiler decisions.
//
// Returns []instrument.Finding which lists the violations found by the check.
// Returns error which reports an unreadable file or invalid Go syntax.
func auditStagedPackageAST(ctx context.Context, stageDirectory, packageName string, checks compilerChecks) (findings []instrument.Finding, err error) {
	sandbox, err := OpenDirectory(stageDirectory, safedisk.ModeReadOnly)
	if err != nil {
		return nil, fmt.Errorf("open staged module %s: %w", stageDirectory, err)
	}
	defer func() { err = errors.Join(err, sandbox.Close()) }()
	entries, err := listDirectory(ctx, sandbox, packageName, maxSourceFiles)
	if err != nil {
		return nil, fmt.Errorf("read staged package %s: %w", packageName, err)
	}
	fileSet := token.NewFileSet()

	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".go") {
			continue
		}
		fileFindings, parseErr := auditStagedFileAST(fileSet, sandbox, stageDirectory, packageName, packageName+"/"+name, checks)
		if parseErr != nil {
			return nil, parseErr
		}
		findings = append(findings, fileFindings...)
	}
	return findings, nil
}

// auditStagedFileAST checks generated imports and directives and indexes the
// declarations.
//
// Takes fileSet (*token.FileSet) which maps source positions to filenames and lines.
// Takes sandbox (safedisk.Sandbox) which confines reads to stageDirectory.
// Takes stageDirectory (string) which locates the staged module.
// Takes packageName (string) which names the staged package.
// Takes relativeLabel (string) which names the file relative to the staged module.
// Takes checks (compilerChecks) which records declaration ranges and compiler decisions.
//
// Returns []instrument.Finding which lists the violations found by the check.
// Returns error which reports an unreadable file or invalid Go syntax.
func auditStagedFileAST(
	fileSet *token.FileSet,
	sandbox safedisk.Sandbox,
	stageDirectory string,
	packageName string,
	relativeLabel string, checks compilerChecks,
) ([]instrument.Finding, error) {
	parsed, err := parseSourceFromSandbox(fileSet, sandbox, stageDirectory, filepath.FromSlash(relativeLabel), parser.ParseComments)
	if err != nil {
		return nil, fmt.Errorf("parse staged %s: %w", relativeLabel, err)
	}
	checks.add(fileSet, parsed, relativeLabel)
	var findings []instrument.Finding
	for _, importSpecification := range parsed.Imports {
		importPath, unquoteErr := strconv.Unquote(importSpecification.Path.Value)
		if unquoteErr != nil {
			return nil, fmt.Errorf("decode import in %s: %w", relativeLabel, unquoteErr)
		}
		if archtest.AllowsGeneratedImport(importPath) {
			continue
		}
		findings = append(findings, instrument.Finding{
			Code:       codeForbiddenImport,
			Subject:    packageName,
			File:       relativeLabel,
			Line:       fileSet.Position(importSpecification.Pos()).Line,
			Message:    fmt.Sprintf("generated package %s imports forbidden package %q", packageName, importPath),
			Suggestion: "generated code must import only allowed Go stdlib packages, piko.sh/periwinkle/wire, and piko.sh/periwinkle/wire/digest",
			Must:       true,
		})
	}
	for _, group := range parsed.Comments {
		for _, comment := range group.List {
			if !strings.HasPrefix(comment.Text, "//nolint") && !strings.HasPrefix(comment.Text, "/*nolint") {
				continue
			}
			findings = append(findings, instrument.Finding{
				Code:       codeNolintDirective,
				Subject:    packageName,
				File:       relativeLabel,
				Line:       fileSet.Position(comment.Pos()).Line,
				Message:    fmt.Sprintf("generated file %s contains forbidden //nolint directive", relativeLabel),
				Suggestion: "emit clean Go requiring zero //nolint directives",
				Must:       true,
			})
		}
	}
	return findings, nil
}

// buildGeneratedBudgetsFact computes the reviewed generated-budgets baseline fact.
//
// Takes layout (*treeLayout) which locates the Periwinkle source files and fixtures.
// Takes reviewed (string) which identifies the reviewed revision or selects Git HEAD when
// empty.
// Takes recordedBy (string) which identifies the command to record in the fact.
//
// Returns *GeneratedBudgetsFact which records the package digests and file counts.
// Returns error which reports a failure to derive the baseline.
func buildGeneratedBudgetsFact(ctx context.Context,
	layout *treeLayout,
	reviewed string,
	recordedBy string,
) (baseline *GeneratedBudgetsFact, err error) {
	staged, _, err := stageCorpusWithInputs(ctx, layout, os.TempDir(), false)
	if err != nil {
		return nil, err
	}
	defer func() { err = errors.Join(err, staged.Close()) }()
	totalFiles := 0
	for index := range staged.Packages {
		totalFiles += staged.Packages[index].FileCount
	}
	return &GeneratedBudgetsFact{
		Schema:     generatedBudgetsFactSchema,
		Reviewed:   reviewed,
		RecordedBy: recordedBy,
		Packages:   staged.Packages,
		TotalFiles: totalFiles,
	}, nil
}

// buildGeneratedCodeResult assembles the deterministic Result for GeneratedCode.
//
// Takes instrumentInputs (*instrument.Inputs) which supplies the source tree,
// configuration and available facts.
// Takes staged (*StagedCorpus) which describes the temporary module and its packages.
// Takes inputs ([]instrument.InputFile) which identifies the files used by the
// measurement.
// Takes findings ([]instrument.Finding) which lists the violations found during the
// audit.
// Takes reviewedFact (*GeneratedBudgetsFact) which supplies an optional baseline for
// comparison.
// Takes tvModules ([]instrument.RocqModule) which holds per-schema translation validation
// certificates.
//
// Returns *instrument.Result which contains the measurement status, evidence and
// findings.
func buildGeneratedCodeResult(
	instrumentInputs *instrument.Inputs,
	staged *StagedCorpus,
	inputs []instrument.InputFile,
	findings []instrument.Finding,
	reviewedFact *GeneratedBudgetsFact,
	tvModules []instrument.RocqModule,
) *instrument.Result {
	var drift []instrument.Drift
	if reviewedFact != nil {
		driftFindings, driftRecords := compareGeneratedBudgetsFact(staged.Packages, reviewedFact)
		findings = append(findings, driftFindings...)
		drift = append(drift, driftRecords...)
	}
	sortFindings(findings)
	sortDrifts(drift)

	configurationName := ""
	if instrumentInputs != nil && instrumentInputs.Config != nil {
		configurationName = instrumentInputs.Config.Name
	}
	reviewed, premiseFacts := "", []string{}
	if reviewedFact != nil {
		reviewed, premiseFacts = reviewedFact.Reviewed, []string{GeneratedBudgetsFactKey}
	}
	payload := &PayloadGeneratedCode{
		Findings:     countFindings(findings),
		Schema:       generatedCodeSchema,
		Config:       configurationName,
		Reviewed:     reviewed,
		Packages:     staged.Packages,
		PackageCount: len(staged.Packages),
		TotalFiles:   sumStagedFiles(staged.Packages),
	}
	status, reason := instrument.StatusMeasured, ""
	if len(findings) > 0 {
		status = instrument.StatusRefuted
		reason = fmt.Sprintf("%d generated code budget violation(s)", len(findings))
	}
	premises := []instrument.PremiseProposal{{
		Name:   GeneratedCodeID + "(budgets)",
		Scope:  instrument.PremiseReport,
		Config: configurationName,
		Note:   "all staged corpus and lineage packages compile in default and -tags safe builds with zero forbidden imports, zero nolint, and intact inline/escape/BCE budgets",
		Facts:  premiseFacts,
	}}
	if len(tvModules) > 0 {
		premises = append(premises, instrument.PremiseProposal{
			Name:   GeneratedCodeID + "(tv)",
			Scope:  instrument.PremiseTheory,
			Config: configurationName,
			Note:   "all staged corpus schemas pass kernel-certified translation validation of descriptor tables and cross-surface field offsets",
			Facts:  nil,
		})
	}
	return &instrument.Result{
		Payload:  payload,
		Status:   status,
		Reason:   reason,
		Inputs:   inputs,
		Findings: findings,
		Premises: premises,
		Drift:    drift,
		Rocq:     tvModules,
		Units:    len(staged.Packages),
		Covered:  len(staged.Packages),
	}
}

// sumStagedFiles sums FileCount across all staged packages.
//
// Takes packages ([]StagedPackage) which lists the packages in the report.
//
// Returns int which counts all files in the staged packages.
func sumStagedFiles(packages []StagedPackage) int {
	total := 0
	for index := range packages {
		total += packages[index].FileCount
	}
	return total
}

// compareGeneratedBudgetsFact compares staged package digests against the reviewed
// baseline.
//
// Takes observed ([]StagedPackage) which contains the measurements from the current tree.
// Takes reviewed (*GeneratedBudgetsFact) which contains the reviewed baseline for
// comparison.
//
// Returns []instrument.Finding which lists the violations found by the check.
// Returns []instrument.Drift which lists the differences from the reviewed fact.
func compareGeneratedBudgetsFact(
	observed []StagedPackage,
	reviewed *GeneratedBudgetsFact,
) ([]instrument.Finding, []instrument.Drift) {
	var (
		findings []instrument.Finding
		drifts   []instrument.Drift
	)
	if !slices.Equal(observed, reviewed.Packages) || sumStagedFiles(observed) != reviewed.TotalFiles {
		findings = append(findings, instrument.Finding{
			Code:       codeBudgetDrift,
			Subject:    GeneratedBudgetsFactKey,
			File:       "hack/rocqhopper/facts/" + GeneratedCodeID + "/" + GeneratedBudgetsFactKey + ".json",
			Line:       1,
			Message:    "staged generated corpus package budgets or digests drifted from reviewed fact",
			Suggestion: "review the generated code before updating generated-budgets.json",
			Must:       true,
		})
		drifts = append(drifts, instrument.Drift{
			Subject: GeneratedBudgetsFactKey,
			Detail:  "generated package budget entries drifted from reviewed baseline",
		})
	}
	return findings, drifts
}

// firstLine returns the first non-empty line of text, trimmed, for concise error
// messages.
//
// Takes text (string) which supplies the text to inspect.
//
// Returns string which contains the first non-empty trimmed line or is empty.
func firstLine(text string) string {
	for line := range strings.SplitSeq(text, "\n") {
		trimmed := strings.TrimSpace(line)
		if trimmed != "" {
			return trimmed
		}
	}
	return ""
}
