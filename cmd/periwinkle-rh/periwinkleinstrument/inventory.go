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
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io"
	"maps"
	"path/filepath"
	"slices"
	"strings"

	"piko.sh/safedisk"

	"rocqhopper.sh/rocqhopper/kit/fact"
	"rocqhopper.sh/rocqhopper/kit/instrument"
)

const (
	// InventoryReportSchema identifies the JSON format of periwinkle-rh inventory.
	InventoryReportSchema = "periwinkle-rh.inventory/1"

	// rocqDirectivePrefix marks the start of a RocqHopper directive.
	rocqDirectivePrefix = "//rocq:"
)

// PackageInventory summarises one Go package in the Periwinkle module.
type PackageInventory struct {
	// DirectivesByVerb counts RocqHopper directives by verb.
	DirectivesByVerb map[string]int `json:"directives_by_verb"`

	// Path names the package relative to the module root.
	Path string `json:"path"`

	// ExportedFunctions lists exported functions and methods.
	ExportedFunctions []string `json:"exported_functions"`

	// SourceFiles counts non-test Go files.
	SourceFiles int `json:"source_files"`

	// TestFiles counts Go test files.
	TestFiles int `json:"test_files"`

	// DirectiveCount counts RocqHopper directives in the package.
	DirectiveCount int `json:"directive_count"`

	// HasGoleakTest reports whether the package contains goleak_test.go.
	HasGoleakTest bool `json:"has_goleak_test"`
}

// InstrumentSummary records the live status of one Periwinkle injected instrument.
type InstrumentSummary struct {
	// ID identifies the RocqHopper instrument.
	ID string `json:"id"`

	// Status records the instrument's measurement status.
	Status string `json:"status"`

	// Reason explains why a measurement failed or was unavailable.
	Reason string `json:"reason,omitempty"`

	// Findings counts violations reported by the instrument.
	Findings int `json:"findings"`

	// Units counts the units reported by the instrument.
	Units int `json:"units"`
}

// InventoryReport is the complete Periwinkle mechanisation inventory.
type InventoryReport struct {
	// DirectivesByVerb counts RocqHopper directives by verb.
	DirectivesByVerb map[string]int `json:"directives_by_verb"`

	// Schema identifies the JSON format and version.
	Schema string `json:"schema"`

	// Root locates the Periwinkle source tree.
	Root string `json:"root"`

	// Revision records the Git revision or "unreviewed" when Git HEAD is unreadable.
	Revision string `json:"revision"`

	// Packages lists the packages examined.
	Packages []PackageInventory `json:"packages"`

	// Instruments summarises the in-process measurements.
	Instruments []InstrumentSummary `json:"instruments"`

	// TotalExported counts exported functions and methods across packages.
	TotalExported int `json:"total_exported_functions"`

	// TotalDirectives counts RocqHopper directives across packages.
	TotalDirectives int `json:"total_directives"`

	// TotalSourceFiles counts non-test sources in the module.
	TotalSourceFiles int `json:"total_source_files"`

	// TotalTestFiles counts test sources in the module.
	TotalTestFiles int `json:"total_test_files"`
}

// WriteJSON encodes report as indented JSON with a trailing newline.
//
// Takes writer (io.Writer) which receives the report.
//
// Returns error which reports a JSON encoding or output failure.
func (r *InventoryReport) WriteJSON(writer io.Writer) error {
	encoded, err := json.MarshalIndent(r, "", "  ")
	if err != nil {
		return fmt.Errorf("encode inventory json: %w", err)
	}
	encoded = append(encoded, '\n')
	_, err = writer.Write(encoded)
	return err
}

// WriteText writes report as a concise human-readable table.
//
// Takes writer (io.Writer) which receives the report.
//
// Returns error which reports a failure to write the inventory.
func (r *InventoryReport) WriteText(writer io.Writer) error {
	if _, err := fmt.Fprintf(
		writer,
		"Periwinkle mechanisation inventory (rev %s)\n  packages=%d exported_funcs=%d directives=%d source_files=%d test_files=%d\n",
		r.Revision,
		len(r.Packages),
		r.TotalExported,
		r.TotalDirectives,
		r.TotalSourceFiles,
		r.TotalTestFiles,
	); err != nil {
		return err
	}
	if err := writePackagesSection(writer, r.Packages); err != nil {
		return err
	}
	if err := writeDirectivesSection(writer, r.DirectivesByVerb); err != nil {
		return err
	}
	return writeInstrumentsSection(writer, r.Instruments)
}

// inventoryTotals accumulates module-wide counts whilst scanning Go files.
type inventoryTotals struct {
	// allVerbs counts directives by verb across all packages.
	allVerbs map[string]int

	// totalExported counts exported functions and methods.
	totalExported int

	// totalDirectives counts directives across all packages.
	totalDirectives int

	// totalSource counts non-test Go files.
	totalSource int

	// totalTest counts Go test files.
	totalTest int
}

// BuildInventory counts source declarations and evaluates the four in-process
// instruments.
//
// Takes root (string) which identifies the Periwinkle source tree.
// Takes factsDirectory (string) which locates the reviewed facts or disables lookup when
// empty.
//
// Returns *InventoryReport which summarises sources, directives and measurements.
// Returns error which reports a scan, fact lookup or instrument failure.
func BuildInventory(
	ctx context.Context,
	root string,
	factsDirectory string,
) (*InventoryReport, error) {
	layout, err := locate(root)
	if err != nil {
		return nil, err
	}
	scan, err := walkModuleGoFiles(ctx, layout.Root)
	if err != nil {
		return nil, err
	}
	packageList, totals, err := scanInventoryPackages(ctx, layout.Root, scan)
	if err != nil {
		return nil, err
	}
	instruments, err := evaluateInstruments(ctx, layout.Root, factsDirectory)
	if err != nil {
		return nil, err
	}
	revision, err := gitRevision(layout.Root)
	if err != nil {
		revision = unreviewedRevision
	}

	return &InventoryReport{
		DirectivesByVerb: totals.allVerbs,
		Schema:           InventoryReportSchema,
		Root:             layout.Root,
		Revision:         revision,
		Packages:         packageList,
		Instruments:      instruments,
		TotalExported:    totals.totalExported,
		TotalDirectives:  totals.totalDirectives,
		TotalSourceFiles: totals.totalSource,
		TotalTestFiles:   totals.totalTest,
	}, nil
}

// scanInventoryPackages parses every Go file in scan to build per-package summaries.
//
// Takes root (string) which identifies the Periwinkle source tree.
// Takes scan (moduleScan) which lists the Go source files and packages to inspect.
//
// Returns []PackageInventory which lists the package summaries in path order.
// Returns inventoryTotals which contains the combined counts for the module.
// Returns error which reports cancellation or an unreadable Go file.
func scanInventoryPackages(ctx context.Context, root string, scan moduleScan) (packages []PackageInventory, totals inventoryTotals, err error) {
	sandbox, err := OpenDirectory(root, safedisk.ModeReadOnly)
	if err != nil {
		return nil, inventoryTotals{}, err
	}
	defer func() { err = errors.Join(err, sandbox.Close()) }()

	packagesByPath := make(map[string]*PackageInventory, len(scan.packages))
	for _, packagePath := range scan.packages {
		packagesByPath[packagePath] = &PackageInventory{
			DirectivesByVerb:  map[string]int{},
			Path:              packagePath,
			ExportedFunctions: []string{},
			SourceFiles:       0,
			TestFiles:         0,
			DirectiveCount:    0,
			HasGoleakTest:     false,
		}
	}

	totals = inventoryTotals{
		allVerbs:        make(map[string]int),
		totalExported:   0,
		totalDirectives: 0,
		totalSource:     0,
		totalTest:       0,
	}
	fileSet := token.NewFileSet()

	for _, filePath := range scan.goFiles {
		if err := context.Cause(ctx); err != nil {
			return nil, inventoryTotals{}, err
		}
		if err := scanInventoryFile(fileSet, sandbox, root, filePath, packagesByPath, &totals); err != nil {
			return nil, inventoryTotals{}, err
		}
	}

	packageList := make([]PackageInventory, 0, len(scan.packages))
	for _, packagePath := range scan.packages {
		entry := packagesByPath[packagePath]
		slices.Sort(entry.ExportedFunctions)
		packageList = append(packageList, *entry)
	}
	return packageList, totals, nil
}

// scanInventoryFile parses one Go file and updates its package inventory and totals.
//
// Takes fileSet (*token.FileSet) which maps source positions to filenames and lines.
// Takes sandbox (safedisk.Sandbox) which confines reads to root.
// Takes root (string) which identifies the Periwinkle source tree.
// Takes filePath (string) which locates the Go source file.
// Takes packagesByPath (map[string]*PackageInventory) which indexes package counts by
// module-relative directory.
// Takes totals (*inventoryTotals) which accumulates counts across the module.
//
// Returns error which reports a failure to resolve or parse the file.
func scanInventoryFile(
	fileSet *token.FileSet,
	sandbox safedisk.Sandbox,
	root string,
	filePath string,
	packagesByPath map[string]*PackageInventory,
	totals *inventoryTotals,
) error {
	relativePath, err := filepath.Rel(root, filePath)
	if err != nil {
		return err
	}
	packageInventory := packagesByPath[filepath.ToSlash(filepath.Dir(relativePath))]
	isTest := strings.HasSuffix(relativePath, "_test.go")
	if isTest {
		packageInventory.TestFiles++
		totals.totalTest++
		if filepath.Base(filePath) == "goleak_test.go" {
			packageInventory.HasGoleakTest = true
		}
	} else {
		packageInventory.SourceFiles++
		totals.totalSource++
	}

	parsed, err := parseSourceFromSandbox(fileSet, sandbox, root, relativePath, parser.ParseComments)
	if err != nil {
		return fmt.Errorf("parse %s: %w", relativePath, err)
	}
	if !isTest {
		exported := collectExportedFunctions(parsed)
		packageInventory.ExportedFunctions = append(packageInventory.ExportedFunctions, exported...)
		totals.totalExported += len(exported)
	}
	collectFileDirectives(parsed, packageInventory, totals)
	return nil
}

// collectFileDirectives counts RocqHopper directives in a parsed file.
//
// Takes parsed (*ast.File) which contains the parsed Go file.
// Takes packageInventory (*PackageInventory) which receives counts for the current
// package.
// Takes totals (*inventoryTotals) which accumulates counts across the module.
func collectFileDirectives(
	parsed *ast.File,
	packageInventory *PackageInventory,
	totals *inventoryTotals,
) {
	for _, commentGroup := range parsed.Comments {
		for _, comment := range commentGroup.List {
			verb, ok := parseDirectiveVerb(comment.Text)
			if !ok {
				continue
			}
			packageInventory.DirectivesByVerb[verb]++
			packageInventory.DirectiveCount++
			totals.allVerbs[verb]++
			totals.totalDirectives++
		}
	}
}

// writePackagesSection writes the package inventory table to writer.
//
// Takes writer (io.Writer) which receives the report.
// Takes packages ([]PackageInventory) which lists the packages in the report.
//
// Returns error which reports an output failure.
func writePackagesSection(writer io.Writer, packages []PackageInventory) error {
	if _, err := io.WriteString(writer, "\nPackages:\n"); err != nil {
		return err
	}
	for index := range packages {
		packageInventory := &packages[index]
		goleakFlag := "no"
		if packageInventory.HasGoleakTest {
			goleakFlag = "yes"
		}
		if _, err := fmt.Fprintf(
			writer,
			"  %-20s exported=%-3d directives=%-3d src=%-2d test=%-2d goleak=%s\n",
			packageInventory.Path,
			len(packageInventory.ExportedFunctions),
			packageInventory.DirectiveCount,
			packageInventory.SourceFiles,
			packageInventory.TestFiles,
			goleakFlag,
		); err != nil {
			return err
		}
	}
	return nil
}

// writeDirectivesSection writes the directives-by-family table to writer.
//
// Takes writer (io.Writer) which receives the report.
// Takes directivesByVerb (map[string]int) which counts directives by verb.
//
// Returns error which reports an output failure.
func writeDirectivesSection(writer io.Writer, directivesByVerb map[string]int) error {
	if _, err := io.WriteString(writer, "\nDirectives by family:\n"); err != nil {
		return err
	}
	if len(directivesByVerb) == 0 {
		_, err := io.WriteString(writer, "  (none)\n")
		return err
	}
	for _, verb := range slices.Sorted(maps.Keys(directivesByVerb)) {
		if _, err := fmt.Fprintf(writer, "  //rocq:%-18s %d\n", verb, directivesByVerb[verb]); err != nil {
			return err
		}
	}
	return nil
}

// writeInstrumentsSection writes the live instrument status summary to writer.
//
// Takes writer (io.Writer) which receives the report.
// Takes instruments ([]InstrumentSummary) which lists the instrument results to display.
//
// Returns error which reports an output failure.
func writeInstrumentsSection(writer io.Writer, instruments []InstrumentSummary) error {
	if _, err := io.WriteString(writer, "\nInstruments:\n"); err != nil {
		return err
	}
	for index := range instruments {
		summary := &instruments[index]
		if _, err := fmt.Fprintf(
			writer,
			"  %-26s status=%-12s findings=%-3d units=%d\n",
			summary.ID,
			summary.Status,
			summary.Findings,
			summary.Units,
		); err != nil {
			return err
		}
	}
	return nil
}

// evaluateInstruments runs all cheap in-process Periwinkle instruments against root using
// facts from factsDirectory if available.
//
// Takes root (string) which identifies the Periwinkle source tree.
// Takes factsDirectory (string) which locates the reviewed facts or disables lookup when
// empty.
//
// Returns []InstrumentSummary which summarises each instrument in evaluation order.
// Returns error which reports the first fact or measurement failure.
func evaluateInstruments(
	ctx context.Context,
	root string,
	factsDirectory string,
) ([]InstrumentSummary, error) {
	source := fact.DirSource(factsDirectory)
	subjects := []instrument.Instrument{
		WireLayout{},
		SchemaCorpus{},
		DependencyClosure{},
		LineageOracle{},
	}
	summaries := make([]InstrumentSummary, 0, len(subjects))

	for _, subject := range subjects {
		metadata := subject.Info()
		resolvedFacts, err := loadInstrumentFacts(ctx, source, metadata.ID, metadata.Facts)
		if err != nil {
			return nil, err
		}
		instrumentInputs := &instrument.Inputs{
			Facts: resolvedFacts,
			Tree:  instrument.Tree{Root: root},
			Shape: "periwinkle-source",
		}
		result, err := subject.Run(ctx, instrumentInputs)
		if err != nil {
			return nil, fmt.Errorf("run %s: %w", metadata.ID, err)
		}
		summaries = append(summaries, InstrumentSummary{
			ID:       metadata.ID,
			Status:   string(result.Status),
			Reason:   result.Reason,
			Findings: len(result.Findings),
			Units:    result.Units,
		})
	}
	return summaries, nil
}

// loadInstrumentFacts resolves facts for one instrument from source when present.
//
// Takes source (fact.Source) which provides the requested fact data.
// Takes instrumentID (string) which names the instrument that owns the fact.
// Takes specifications ([]fact.Spec) which lists the fact keys requested by the
// instrument.
//
// Returns map[string]fact.Resolved which contains the facts found by key.
// Returns error which reports a failed lookup and omits absent facts.
func loadInstrumentFacts(
	ctx context.Context,
	source fact.Source,
	instrumentID string,
	specifications []fact.Spec,
) (map[string]fact.Resolved, error) {
	resolved := make(map[string]fact.Resolved, len(specifications))
	if source == nil {
		return resolved, nil
	}
	for _, factSpecification := range specifications {
		raw, found, err := source.Lookup(ctx, instrumentID, factSpecification.Key)
		if err != nil {
			return nil, fmt.Errorf("read %s/%s: %w", instrumentID, factSpecification.Key, err)
		}
		if !found {
			continue
		}
		resolved[factSpecification.Key] = fact.Resolved{
			Key:    factSpecification.Key,
			Origin: fact.OriginSource,
			Path:   raw.Path,
			Label:  raw.Label,
			Bytes:  raw.Bytes,
		}
	}
	return resolved, nil
}

// collectExportedFunctions lists exported function and method names declared in file.
//
// Takes file (*ast.File) which contains the parsed Go declarations.
//
// Returns []string which lists the exported names in source order.
func collectExportedFunctions(file *ast.File) []string {
	var names []string
	for _, declaration := range file.Decls {
		functionDeclaration, ok := declaration.(*ast.FuncDecl)
		if !ok || !functionDeclaration.Name.IsExported() {
			continue
		}
		if functionDeclaration.Recv == nil || len(functionDeclaration.Recv.List) == 0 {
			names = append(names, functionDeclaration.Name.Name)
			continue
		}
		receiverName := formatReceiverType(functionDeclaration.Recv.List[0].Type)
		if receiverName == "" {
			continue
		}
		names = append(names, receiverName+"."+functionDeclaration.Name.Name)
	}
	return names
}

// formatReceiverType returns a display prefix for an exported method receiver, or empty
// if the receiver type itself is unexported.
//
// Takes expression (ast.Expr) which holds the expression to inspect.
//
// Returns string which names the receiver or is empty for an unexported type.
func formatReceiverType(expression ast.Expr) string {
	switch typed := expression.(type) {
	case *ast.StarExpr:
		inner := formatReceiverIdentifier(typed.X)
		if inner == "" {
			return ""
		}
		return "(*" + inner + ")"
	default:
		return formatReceiverIdentifier(expression)
	}
}

// formatReceiverIdentifier extracts the exported receiver type name.
//
// Takes expression (ast.Expr) which holds the expression to inspect.
//
// Returns string which gives the exported name without type arguments or is empty.
func formatReceiverIdentifier(expression ast.Expr) string {
	switch typed := expression.(type) {
	case *ast.Ident:
		if typed.IsExported() {
			return typed.Name
		}
	case *ast.IndexExpr:
		return formatReceiverIdentifier(typed.X)
	case *ast.IndexListExpr:
		return formatReceiverIdentifier(typed.X)
	}
	return ""
}

// parseDirectiveVerb extracts the verb from a RocqHopper directive.
//
// Takes commentText (string) which contains the original comment including its delimiter.
//
// Returns string which contains the directive verb.
// Returns bool which reports whether the comment names a directive.
func parseDirectiveVerb(commentText string) (string, bool) {
	trimmed := strings.TrimSpace(commentText)
	rest, ok := strings.CutPrefix(trimmed, rocqDirectivePrefix)
	if !ok {
		return "", false
	}
	fields := strings.Fields(rest)
	if len(fields) == 0 {
		return "", false
	}
	verb, _, _ := strings.Cut(fields[0], "(")
	verb, _, _ = strings.Cut(verb, "=")
	if verb == "" {
		return "", false
	}
	return verb, true
}
