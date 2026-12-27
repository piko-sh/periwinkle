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
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"

	"rocqhopper.sh/rocqhopper/kit/instrument"
)

const (
	// maxCommandBytes caps diagnostics and ordinary captured output.
	maxCommandBytes = 64 << 20

	// maxReportBytes caps a combined certification report, regardless of package count.
	maxReportBytes = 256 << 20

	// compilerTimeout limits one Go compiler invocation.
	compilerTimeout = 2 * time.Minute

	// drainTimeout bounds the wait for pipes left open by descendants.
	drainTimeout = 5 * time.Second
)

var (
	// errCompilerTimeout reports an expired compiler invocation.
	errCompilerTimeout = errors.New("compiler timed out")

	// errCommandOutput reports a stream that exceeds the capture limit.
	errCommandOutput = errors.New("command output exceeds limit")

	// errCommandUnavailable reports that no subprocess command was built.
	errCommandUnavailable = errors.New("command unavailable")
)

// compilerChecks indexes non-overlapping declaration ranges by module-relative path.
type compilerChecks map[string][]*compilerCheck

// add records the source range for each generated function subject to a budget.
//
// Takes fileSet (*token.FileSet) which maps source positions to filenames and lines.
// Takes file (*ast.File) which contains the parsed Go declarations.
// Takes path (string) which names the file relative to the staged module.
func (c compilerChecks) add(fileSet *token.FileSet, file *ast.File, path string) {
	for _, declaration := range file.Decls {
		function, ok := declaration.(*ast.FuncDecl)
		if !ok || function.Body == nil {
			continue
		}
		check, tracked := classifyCompilerCheck(fileSet, function)
		if !tracked {
			continue
		}
		c[path] = append(c[path], check)
	}
}

// check reports retained bounds checks and escapes at their original source positions.
//
// Each function needs a compiler decision so missing diagnostics cannot pass silently.
//
// Takes stagedPackage (*StagedPackage) which identifies the package being checked.
// Takes variant (string) which names the default or safe build.
// Takes output ([]byte) which contains compiler diagnostics for one build.
//
// Returns []instrument.Finding which lists the violations found by the check.
// Returns error which reports cancellation or excessive diagnostic volume.
func (c compilerChecks) check(ctx context.Context, stagedPackage *StagedPackage, variant string, output []byte) ([]instrument.Finding, error) {
	var findings []instrument.Finding
	for line := range bytes.SplitSeq(output, []byte{'\n'}) {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		path, number, message, ok := parseCompilerLine(string(line))
		if !ok {
			continue
		}
		ranges := c[path]
		index, found := slices.BinarySearchFunc(ranges, number, compareCompilerRange)
		if !found {
			continue
		}
		check := ranges[index]
		code := check.diagnose(number, message)
		if code != "" {
			findings = append(findings, compilerFinding(stagedPackage.Name, variant, path, number, code, check.name+": "+message))
			if len(findings) >= maxSourceFiles {
				return nil, fmt.Errorf("%w: compiler findings", errBudget)
			}
		}
	}
	return append(findings, c.missing(stagedPackage, variant)...), nil
}

// missing rejects absent decisions and resets the evidence for the next build.
//
// Takes stagedPackage (*StagedPackage) which identifies the package being checked.
// Takes variant (string) which names the default or safe build.
//
// Returns []instrument.Finding which lists the violations found by the check.
func (c compilerChecks) missing(stagedPackage *StagedPackage, variant string) []instrument.Finding {
	var findings []instrument.Finding
	sawInlineAccessor := false
	for path, ranges := range c {
		for _, check := range ranges {
			sawInlineAccessor = sawInlineAccessor || check.inline
			if !check.measured {
				findings = append(findings, compilerFinding(stagedPackage.Name, variant, path, check.first, codeCompileFailed, "no compiler decision for "+check.name))
			}
			check.measured = false
		}
	}
	if !sawInlineAccessor {
		findings = append(findings, compilerFinding(stagedPackage.Name, variant, stagedPackage.SourceFixture, 1, codeInlineRegressed, "no inline accessor found"))
	}
	return findings
}

// compilerCheck describes one declaration and the evidence seen for the current build.
type compilerCheck struct {
	// name identifies the generated declaration.
	name string

	// first records the first source line of the declaration.
	first int

	// last records the final source line of the declaration.
	last int

	// inline marks an accessor that must stay within the inlining budget.
	inline bool

	// fixed marks a function that must have no remaining bounds checks.
	fixed bool

	// noEscape marks a verifier or digest helper that must not allocate on the heap.
	noEscape bool

	// measured records whether the compiler reported an inlining decision.
	measured bool
}

// diagnose classifies one diagnostic in this declaration's range.
//
// Takes number (int) which identifies the source line of the diagnostic.
// Takes message (string) which contains the compiler diagnostic without its location.
//
// Returns string which identifies the failed budget or is empty when none failed.
func (c *compilerCheck) diagnose(number int, message string) string {
	if number == c.first && c.inlineRegression(message) {
		return codeInlineRegressed
	}
	if c.fixed && (strings.HasPrefix(message, "Found IsInBounds") || strings.HasPrefix(message, "Found IsSliceInBounds")) {
		return codeBCERegressed
	}
	if c.noEscape && (strings.Contains(message, "escapes to heap") || strings.HasPrefix(message, "moved to heap:")) {
		return codeAllocationRegressed
	}
	return ""
}

// inlineRegression records an inliner decision for the named declaration.
//
// Takes message (string) which contains the compiler diagnostic without its location.
//
// Returns bool which reports whether an accessor was refused inlining.
func (c *compilerCheck) inlineRegression(message string) bool {
	decision, canInline := strings.CutPrefix(message, "can inline ")
	if !canInline {
		decision, _ = strings.CutPrefix(message, "cannot inline ")
	}
	symbol, _, _ := strings.Cut(decision, " ")
	symbol = strings.TrimSuffix(symbol, ":")
	if decision == message || (symbol != c.name && !strings.HasSuffix(symbol, "."+c.name)) {
		return false
	}
	c.measured = true
	return c.inline && !canInline
}

// boundedOutput stops a subprocess stream once the byte budget is exhausted.
type boundedOutput struct {
	// destination receives accepted chunks.
	destination io.Writer

	// err records the stream failure even if the process also fails.
	err error

	// remaining counts the bytes still permitted on the stream.
	remaining int
}

// Write refuses an entire chunk that would exceed the command output budget.
//
// Takes chunk ([]byte) which contains the next bytes from the command.
//
// Returns int which counts the bytes accepted by the destination.
// Returns error which reports output overflow, a short write or a destination error.
func (o *boundedOutput) Write(chunk []byte) (int, error) {
	if len(chunk) > o.remaining {
		o.err = errCommandOutput
		return 0, o.err
	}
	written, err := o.destination.Write(chunk)
	o.remaining -= written
	if err == nil && written != len(chunk) {
		err = io.ErrShortWrite
	}
	o.err = err
	return written, err
}

// RunCommand runs a subprocess and captures bounded output.
//
// Cancellation interrupts the process group on Unix or the subprocess on other systems. A
// failed interrupt triggers a kill attempt. A subprocess still running after the drain
// timeout is killed. On Unix, cleanup also kills any remaining group members after the
// subprocess exits.
//
// Takes command (*exec.Cmd) which supplies a fresh command bound to cancellation.
// Takes standardError (io.Writer) which receives diagnostics or selects combined output
// when nil.
//
// Returns []byte which contains the captured bytes, including any output before failure.
// Returns error which combines cancellation, process, stream and clean-up failures.
func RunCommand(ctx context.Context, command *exec.Cmd, standardError io.Writer) ([]byte, error) {
	return runCommand(ctx, command, standardError, maxCommandBytes)
}

// RunCertifiedReport captures one JSON report under the rules of RunCommand.
//
// Each selected package allows 64 MiB of output, up to 256 MiB in total. Diagnostics keep
// their own 64 MiB limit.
//
// Takes command (*exec.Cmd) which supplies a fresh checker command.
// Takes standardError (io.Writer) which receives diagnostics, discarded if nil.
// Takes packages (int) which counts the packages selected for this report.
//
// Returns []byte which contains the captured report bytes, possibly incomplete on error.
// Returns error which combines cancellation, process, stream and clean-up failures.
func RunCertifiedReport(ctx context.Context, command *exec.Cmd, standardError io.Writer, packages int) ([]byte, error) {
	if standardError == nil {
		standardError = io.Discard
	}
	units := min(max(packages, 1), maxReportBytes/maxCommandBytes)
	return runCommand(ctx, command, standardError, units*maxCommandBytes)
}

// runCommand owns process-group cleanup for ordinary checks and certified reports.
//
// Takes command (*exec.Cmd) which supplies a fresh subprocess.
// Takes standardError (io.Writer) which receives diagnostics or combines them with
// stdout when nil.
// Takes stdoutLimit (int) which bounds the captured output.
//
// Returns []byte which contains the bytes accepted before completion or failure.
// Returns error which combines cancellation, process, stream and clean-up failures.
func runCommand(ctx context.Context, command *exec.Cmd, standardError io.Writer, stdoutLimit int) ([]byte, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if command == nil {
		return nil, errCommandUnavailable
	}
	startInOwnProcessGroup(command)
	command.Cancel = interruptCommand(command)
	output, err := runBounded(ctx, command, standardError, stdoutLimit)
	if cleanupErr := killCommandTree(command); cleanupErr != nil {
		err = errors.Join(err, fmt.Errorf("clean up command processes: %w", cleanupErr))
	}
	return output, err
}

// runBounded captures bounded output and waits for the command pipes to close.
//
// Takes command (*exec.Cmd) which supplies a fresh command bound to cancellation.
// Takes standardError (io.Writer) which receives diagnostics or selects combined output
// when nil.
// Takes stdoutLimit (int) which bounds the bytes retained for the caller.
//
// Returns []byte which contains the captured bytes, including any output before failure.
// Returns error which combines cancellation, process and stream failures.
func runBounded(ctx context.Context, command *exec.Cmd, standardError io.Writer, stdoutLimit int) ([]byte, error) {
	var buffer bytes.Buffer
	output := &boundedOutput{destination: &buffer, remaining: stdoutLimit, err: nil}
	diagnostic := output
	if standardError != nil {
		diagnostic = &boundedOutput{destination: standardError, remaining: maxCommandBytes, err: nil}
	}
	command.Stdout = output
	command.Stderr = diagnostic
	command.WaitDelay = drainTimeout
	err := command.Run()
	if diagnostic != output {
		err = errors.Join(err, diagnostic.err)
	}
	return buffer.Bytes(), errors.Join(context.Cause(ctx), err, output.err)
}

// interruptCommand builds the cancellation handler for the subprocess.
//
// Takes command (*exec.Cmd) which is the subprocess.
//
// Returns func() error which interrupts the subprocess or its group and attempts to kill
// them if the interrupt fails.
func interruptCommand(command *exec.Cmd) func() error {
	return func() error {
		err := interruptCommandTree(command)
		if err == nil || errors.Is(err, os.ErrProcessDone) {
			return nil
		}
		return errors.Join(err, killCommandTree(command))
	}
}

// auditAllStagedPackagesCompiler checks compiler budgets for every staged package using
// one default build and one safe build, falling back to per-package builds only on error.
//
// Takes instrumentInputs (*instrument.Inputs) which supplies the command runner.
// Takes stageDirectory (string) which locates the staged module.
// Takes packages ([]StagedPackage) which lists the staged packages.
// Takes perPackage ([]compilerChecks) which pairs each package with its declaration
// ranges.
//
// Returns []instrument.Finding which lists every violation across the staged packages.
// Returns error which reports cancellation or excessive diagnostic output.
func auditAllStagedPackagesCompiler(
	ctx context.Context,
	instrumentInputs *instrument.Inputs,
	stageDirectory string,
	packages []StagedPackage,
	perPackage []compilerChecks,
) ([]instrument.Finding, error) {
	var findings []instrument.Finding
	for _, variant := range []string{"default", "safe"} {
		output, err := runStageGoCommand(ctx, instrumentInputs, stageDirectory, "./...", variant)
		if cancellationErr := context.Cause(ctx); cancellationErr != nil {
			return nil, cancellationErr
		}
		if err != nil {
			fallback, fallbackErr := auditStagedPackagesIndividually(ctx, instrumentInputs, stageDirectory, packages, perPackage, variant)
			if fallbackErr != nil {
				return nil, fallbackErr
			}
			findings = append(findings, fallback...)
			continue
		}
		for index := range packages {
			regressions, checkErr := perPackage[index].check(ctx, &packages[index], variant, output)
			if checkErr != nil {
				return nil, checkErr
			}
			findings = append(findings, regressions...)
		}
	}
	return findings, nil
}

// auditStagedPackagesIndividually isolates compile failures to individual staged
// packages.
//
// Takes instrumentInputs (*instrument.Inputs) which supplies the command runner.
// Takes stageDirectory (string) which locates the staged module.
// Takes packages ([]StagedPackage) which lists the staged packages.
// Takes perPackage ([]compilerChecks) which pairs each package with its declaration
// ranges.
// Takes variant (string) which names the default or safe build.
//
// Returns []instrument.Finding which lists every violation across the staged packages.
// Returns error which reports cancellation or excessive diagnostic output.
func auditStagedPackagesIndividually(
	ctx context.Context,
	instrumentInputs *instrument.Inputs,
	stageDirectory string,
	packages []StagedPackage,
	perPackage []compilerChecks,
	variant string,
) ([]instrument.Finding, error) {
	var findings []instrument.Finding
	for index := range packages {
		stagedPackage := &packages[index]
		output, err := runStageGoCommand(ctx, instrumentInputs, stageDirectory, stagedPackage.RelPattern, variant)
		if cancellationErr := context.Cause(ctx); cancellationErr != nil {
			return nil, cancellationErr
		}
		if err != nil {
			code := codeCompileFailed
			if variant == "safe" {
				code = codeSafeParityFailed
			}
			message := fmt.Sprintf("%v (%s)", err, firstLine(string(output)))
			findings = append(findings, compilerFinding(stagedPackage.Name, variant, stagedPackage.SourceFixture, 1, code, message))
			continue
		}
		regressions, checkErr := perPackage[index].check(ctx, stagedPackage, variant, output)
		if checkErr != nil {
			return nil, checkErr
		}
		findings = append(findings, regressions...)
	}
	return findings, nil
}

// runStageGoCommand requests inlining, escape and bounds diagnostics in one build.
//
// Takes instrumentInputs (*instrument.Inputs) which supplies the source tree,
// configuration and available facts.
// Takes stageDirectory (string) which locates the staged module.
// Takes pattern (string) which selects the staged package for compilation.
// Takes variant (string) which names the default or safe build.
//
// Returns []byte which contains the combined compiler streams.
// Returns error which reports cancellation, timeout, output overflow or compiler failure.
func runStageGoCommand(ctx context.Context, instrumentInputs *instrument.Inputs, stageDirectory, pattern, variant string) ([]byte, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	ctx, cancel := context.WithTimeoutCause(ctx, compilerTimeout, errCompilerTimeout)
	defer cancel()
	arguments := []string{"build", "-gcflags=-m=2 -d=ssa/check_bce/debug=1"}
	if variant == "safe" {
		arguments = append(arguments, "-tags=safe")
	}
	command := instrumentInputs.Command(ctx, "go", append(arguments, pattern)...)
	if command == nil {
		return nil, fmt.Errorf("compiler: %w", errCommandUnavailable)
	}
	command.Dir = stageDirectory
	command.Env = append(command.Environ(), "GOWORK=off", "GOTOOLCHAIN=local")
	return RunCommand(ctx, command, nil)
}

// compareCompilerRange compares an inclusive function range with a line number.
//
// Takes check (*compilerCheck) which describes the inclusive declaration range.
// Takes line (int) which identifies the source line to locate.
//
// Returns int which is zero inside the range, negative before the line and positive
// after.
func compareCompilerRange(check *compilerCheck, line int) int {
	return cmp.Compare(min(max(line, check.first), check.last), line)
}

// parseCompilerLine extracts a module-relative Go source location and diagnostic.
//
// Takes line (string) which contains one compiler diagnostic.
//
// Returns string which identifies the source file.
// Returns int which gives the source line.
// Returns string which contains the diagnostic.
// Returns bool which reports whether the compiler location was valid.
func parseCompilerLine(line string) (string, int, string, bool) {
	path, remaining, ok := strings.Cut(line, ".go:")
	if !ok {
		return "", 0, "", false
	}
	lineText, remaining, ok := strings.Cut(remaining, ":")
	if !ok {
		return "", 0, "", false
	}
	columnText, message, ok := strings.Cut(remaining, ": ")
	number, lineErr := strconv.Atoi(lineText)
	column, columnErr := strconv.Atoi(columnText)
	if !ok || lineErr != nil || columnErr != nil || number <= 0 || column <= 0 {
		return "", 0, "", false
	}
	return filepath.ToSlash(filepath.Clean(path + ".go")), number, message, true
}

// classifyCompilerCheck maps a generated declaration onto its compiler ratchet budgets.
//
// Takes fileSet (*token.FileSet) which maps source positions to filenames and lines.
// Takes function (*ast.FuncDecl) which supplies the generated declaration.
//
// Returns *compilerCheck which holds the declaration line range and active budgets.
// Returns bool which reports whether the declaration is tracked by the ratchet.
func classifyCompilerCheck(fileSet *token.FileSet, function *ast.FuncDecl) (*compilerCheck, bool) {
	name := function.Name.Name
	receiverName := receiverTypeName(function)
	var inline, fixed, noEscape bool
	switch {
	case name == "RecordBytesAt" && receiverName != "":
		inline = true
	case receiverName == "" && strings.HasPrefix(name, "Open") && strings.HasSuffix(name, "Trusted"):
		inline = true
	case receiverName == "pwkDocument" && isDocumentInlineHelper(name):
		inline = true
	case strings.HasPrefix(name, "pwkVerifyStruct_"):
		fixed = true
		noEscape = true
	case isStackVerifier(name):
		noEscape = true
	case isDigestNoEscapeHelper(name):
		noEscape = true
	case isFixedWidthViewGetter(function, receiverName):
		inline = true
		fixed = !strings.HasSuffix(receiverName, "TrustedView")
	default:
		return nil, false
	}
	return &compilerCheck{
		name:     name,
		first:    fileSet.PositionFor(function.Pos(), false).Line,
		last:     fileSet.PositionFor(function.End(), false).Line,
		inline:   inline,
		fixed:    fixed,
		noEscape: noEscape,
		measured: false,
	}, true
}

// receiverTypeName extracts the base type identifier of a method receiver, or empty for
// top-level functions.
//
// Takes function (*ast.FuncDecl) which supplies the declaration to inspect.
//
// Returns string which gives the receiver type name or is empty for free functions.
func receiverTypeName(function *ast.FuncDecl) string {
	if function.Recv == nil || len(function.Recv.List) == 0 {
		return ""
	}
	expression := function.Recv.List[0].Type
	if star, ok := expression.(*ast.StarExpr); ok {
		expression = star.X
	}
	if identifier, ok := expression.(*ast.Ident); ok {
		return identifier.Name
	}
	return ""
}

// isDocumentInlineHelper reports whether name is one of the hot pwkDocument helpers
// enforced by the compiler ratchet.
//
// Takes name (string) which identifies the method on pwkDocument.
//
// Returns bool which is true for StringBytes, BlobBytes, pwkDecodeString and
// pwkDecodeBlob.
func isDocumentInlineHelper(name string) bool {
	switch name {
	case "StringBytes", "BlobBytes", "pwkDecodeString", "pwkDecodeBlob":
		return true
	default:
		return false
	}
}

// isDigestNoEscapeHelper reports whether name is a generated zero-allocation digest
// helper.
//
// Takes name (string) which identifies the generated function.
//
// Returns bool which is true for generated pwkDigest* helpers.
func isDigestNoEscapeHelper(name string) bool {
	for _, prefix := range []string{
		"pwkDigestStruct_",
		"pwkDigestStructCount_",
		"pwkDigestStructLoad_",
		"pwkDigestUnion_",
		"pwkDigestUnionView_",
		"pwkDigestArray_",
		"pwkDigestArrayPresent_",
		"pwkDigestNewerRevision",
	} {
		if strings.HasPrefix(name, prefix) {
			return true
		}
	}
	return false
}

// isFixedWidthViewGetter reports whether function is a zero-argument, single-return
// fixed-width scalar getter on a generated View type.
//
// Takes function (*ast.FuncDecl) which supplies the method declaration.
// Takes receiverName (string) which names the receiver type.
//
// Returns bool which is true when the method is a single-return fixed-width getter.
func isFixedWidthViewGetter(function *ast.FuncDecl, receiverName string) bool {
	if !strings.HasSuffix(receiverName, "View") || strings.HasPrefix(function.Name.Name, "pwk") || function.Name.Name == "Decode" {
		return false
	}
	if function.Type == nil || (function.Type.Params != nil && len(function.Type.Params.List) > 0) {
		return false
	}
	if function.Type.Results == nil || len(function.Type.Results.List) != 1 {
		return false
	}
	resultType, ok := function.Type.Results.List[0].Type.(*ast.Ident)
	if !ok || resultType.Name == "string" {
		return false
	}
	if function.Body == nil || len(function.Body.List) != 1 {
		return false
	}
	returnStatement, ok := function.Body.List[0].(*ast.ReturnStmt)
	return ok && len(returnStatement.Results) == 1 && expressionHasNoIndirectLookup(returnStatement.Results[0])
}

// expressionHasNoIndirectLookup filters out view getters that traverse variable sections
// rather than fixed-width record bytes.
//
// Takes expression (ast.Expr) which holds the returned expression of a view getter.
//
// Returns bool which is true when the expression reads fixed record storage directly.
func expressionHasNoIndirectLookup(expression ast.Expr) bool {
	fixed := true
	ast.Inspect(expression, func(node ast.Node) bool {
		if !fixed {
			return false
		}
		selector, ok := node.(*ast.SelectorExpr)
		if !ok {
			return true
		}
		switch selector.Sel.Name {
		case "StringBytes", "BlobBytes", "RecordBytesAt", "pwkDecodeString", "pwkDecodeBlob", "BytesToStringPinned":
			fixed = false
			return false
		}
		return true
	})
	return fixed
}

// isStackVerifier reports which generated helpers must keep scratch storage on the stack.
//
// Takes name (string) which identifies the generated function.
//
// Returns bool which reports whether the function must avoid heap allocation.
func isStackVerifier(name string) bool {
	for _, prefix := range []string{
		"pwkVerifyRecordsSeenStringsWord_", "pwkVerifyRecordsSeenStringsSmall_", "pwkVerifyRecordsSeenStringsMedium_",
		"pwkVerifyDAGSmall_", "pwkVerifyDAGMedium_", "pwkVerifyDAGReversePostorderSmall_", "pwkVerifyDAGCore_",
	} {
		if strings.HasPrefix(name, prefix) {
			return true
		}
	}
	prefix, tier, found := strings.Cut(name, "_VerifyRecords")
	if !found || !strings.HasPrefix(prefix, "pwk") {
		return false
	}
	switch tier {
	case "SeenStringsWord", "SeenStringsSmall", "SeenStringsMedium":
		_, versioned := parseVersionMarkerInIdentifier(prefix)
		return versioned
	default:
		return false
	}
}

// compilerFinding identifies the build variant and source of a failed budget.
//
// Takes packageName (string) which identifies the package being checked.
// Takes variant (string) which names the default or safe build.
// Takes path (string) which identifies the source of the diagnostic.
// Takes line (int) which identifies the source line.
// Takes code (string) which classifies the violation.
// Takes message (string) which describes the violation.
//
// Returns instrument.Finding which identifies the violation, source and suggested
// correction.
func compilerFinding(packageName, variant, path string, line int, code, message string) instrument.Finding {
	return instrument.Finding{
		Code: code, Subject: packageName, File: path, Line: line, Must: true,
		Message:    variant + " build: " + message,
		Suggestion: "check the generated source and its compiler diagnostics",
	}
}
