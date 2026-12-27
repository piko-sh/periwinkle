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

package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"piko.sh/periwinkle/cmd/periwinkle-rh/periwinkleinstrument"
	"piko.sh/safedisk"
	"rocqhopper.sh/rocqhopper"
	"rocqhopper.sh/rocqhopper/cmd/cli"
)

const (
	// generatedCommand names the command that checks generated packages.
	generatedCommand = "check-generated"

	// defaultPackageTimeout sets the default time limit for each package check.
	defaultPackageTimeout = 30 * time.Minute

	// defaultBuildConfig numbers the default build in a RocqHopper report.
	defaultBuildConfig = 1

	// safeBuildConfig numbers the build with the safe tag in a RocqHopper report.
	safeBuildConfig = 2

	// batchReportName names the report for a batched check.
	batchReportName = "generated_corpus.json"
)

var (
	// errPackageTimeout reports an expired package check.
	errPackageTimeout = errors.New("generated package check timed out")

	// errCheckerUnavailable reports that no checker subprocess could be built.
	errCheckerUnavailable = errors.New("checker command unavailable")

	// errOutput reports a failure to write command output or a report.
	errOutput = errors.New("cannot write output")

	// errInvalidTimeout rejects a package time limit that is not positive.
	errInvalidTimeout = errors.New("timeout must be positive")

	// errReportsNeedCertify rejects a report directory without certification.
	errReportsNeedCertify = errors.New("--reports-dir requires --certify")

	// errMissingToolchain reports a generated report without a proof toolchain.
	errMissingToolchain = errors.New("generated report is missing the proof toolchain")

	// errZeroCertified reports a generated report with no certified claims.
	errZeroCertified = errors.New("generated report has zero certified claims")
)

// commandFactory builds a checker subprocess bound to ctx.
type commandFactory func(ctx context.Context, name string, arguments ...string) *exec.Cmd

// checkFinding marks a completed check that reported a failure.
type checkFinding struct {
	// err describes the failed check.
	err error
}

// Error describes the failed check.
//
// Returns string which is the underlying message.
func (f *checkFinding) Error() string {
	return f.err.Error()
}

// Unwrap exposes the underlying failure.
//
// Returns error which describes the failed check.
func (f *checkFinding) Unwrap() error {
	return f.err
}

// generatedOptions holds the paths and limits for a generated corpus check.
type generatedOptions struct {
	// newCommand builds each checker subprocess.
	newCommand commandFactory

	// root identifies the Periwinkle source tree.
	root string

	// stage names the parent of the temporary or cached module.
	stage string

	// reports names the directory for JSON reports.
	reports string

	// configuration locates the checker configuration.
	configuration string

	// falsifyCache locates the optional persistent falsification run cache.
	falsifyCache string

	// only restricts checks to one package when set.
	only string

	// timeout bounds each package or batch check.
	timeout time.Duration

	// certify requests proof checking and JSON reports.
	certify bool

	// stableStage reuses a deterministic cache directory so compiler and falsify caches stay
	// warm.
	stableStage bool

	// batch checks all selected packages in a single RocqHopper invocation.
	batch bool
}

// run checks the selected packages in a temporary or cached module.
//
// Relative paths refer to the caller's working directory. The module and any report
// directory stay open until checking finishes.
//
// Takes environment (cli.Env) which supplies the command name and output streams.
//
// Returns int which gives the command's exit status.
// Returns error which reports staging, checking or clean-up failures.
func (o *generatedOptions) run(ctx context.Context, environment cli.Env) (code int, err error) {
	root, err := filepath.Abs(o.root)
	if err != nil {
		return cli.ExitUsage, fmt.Errorf("resolve root: %w", err)
	}
	if o.stage == "" {
		o.stage = filepath.Join(root, ".rocqhopper", "cache", "generated-corpus")
	}
	if o.configuration == "" {
		o.configuration = filepath.Join(root, "hack", "rocqhopper", "rocqhopper.generated.yaml")
	}
	if err := o.resolvePaths(); err != nil {
		return cli.ExitUsage, err
	}
	var staged *periwinkleinstrument.StagedCorpus
	if o.stableStage {
		staged, err = periwinkleinstrument.StageGeneratedCorpusStable(ctx, root, o.stage, true)
	} else {
		staged, err = periwinkleinstrument.StageGeneratedCorpus(ctx, root, o.stage, true)
	}
	if err != nil {
		return cli.ExitInternal, err
	}
	defer func() {
		if closeErr := staged.Close(); closeErr != nil {
			code, err = cli.ExitInternal, errors.Join(err, closeErr)
		}
	}()
	if !o.certify {
		return o.checkPackages(ctx, environment, staged, nil)
	}
	if o.reports == "" {
		o.reports = filepath.Join(root, ".rocqhopper", "cache", "reports")
	}
	reports, err := periwinkleinstrument.OpenDirectory(o.reports, safedisk.ModeReadWrite)
	if err != nil {
		return cli.ExitInternal, err
	}
	defer func() {
		if closeErr := reports.Close(); closeErr != nil {
			code, err = cli.ExitInternal, errors.Join(err, closeErr)
		}
	}()
	return o.checkPackages(ctx, environment, staged, reports)
}

// resolvePaths makes the paths passed to the checker subprocess absolute.
//
// Returns error which reports a path that cannot be resolved.
func (o *generatedOptions) resolvePaths() error {
	configuration, err := filepath.Abs(o.configuration)
	if err != nil {
		return fmt.Errorf("resolve config: %w", err)
	}
	o.configuration = configuration
	if o.falsifyCache == "" {
		return nil
	}
	falsifyCache, err := filepath.Abs(o.falsifyCache)
	if err != nil {
		return fmt.Errorf("resolve falsify cache: %w", err)
	}
	o.falsifyCache = falsifyCache
	return nil
}

// checkPackages checks each selected package (individually or as one batch) and collects
// independent failures.
//
// Takes environment (cli.Env) which supplies the command name and output streams.
// Takes staged (*periwinkleinstrument.StagedCorpus) which describes the temporary module
// and its packages.
// Takes reports (safedisk.Sandbox) which receives JSON reports when certification is
// enabled.
//
// Returns int which gives the command's exit status.
// Returns error which combines failed package checks and reports cancellation or output
// errors.
func (o *generatedOptions) checkPackages(ctx context.Context, environment cli.Env, staged *periwinkleinstrument.StagedCorpus, reports safedisk.Sandbox) (int, error) {
	selected := o.selectPackages(staged)
	if len(selected) == 0 {
		return cli.ExitUsage, fmt.Errorf("no staged package matched %q", o.only)
	}
	if o.batch && o.only == "" {
		return o.runBatchPackages(ctx, environment, staged.Dir, selected, reports)
	}
	return o.runSequentialPackages(ctx, environment, staged.Dir, selected, reports)
}

// selectPackages filters staged corpus packages according to options.only.
//
// Takes staged (*periwinkleinstrument.StagedCorpus) which lists all staged packages.
//
// Returns []*periwinkleinstrument.StagedPackage holding the selected packages.
func (o *generatedOptions) selectPackages(staged *periwinkleinstrument.StagedCorpus) []*periwinkleinstrument.StagedPackage {
	selected := make([]*periwinkleinstrument.StagedPackage, 0, len(staged.Packages))
	for index := range staged.Packages {
		stagedPackage := &staged.Packages[index]
		if o.only != "" && stagedPackage.Name != o.only {
			continue
		}
		selected = append(selected, stagedPackage)
	}
	return selected
}

// runBatchPackages executes a single batched RocqHopper check over all selected packages.
//
// Takes environment (cli.Env) which supplies the command name and output streams.
// Takes directory (string) which locates the staged Go module.
// Takes selected ([]*periwinkleinstrument.StagedPackage) which lists the packages to
// check.
// Takes reports (safedisk.Sandbox) which receives the JSON report when certifying.
//
// Returns int which gives the command's exit status.
// Returns error which reports a failed check or write.
func (o *generatedOptions) runBatchPackages(
	ctx context.Context,
	environment cli.Env,
	directory string,
	selected []*periwinkleinstrument.StagedPackage,
	reports safedisk.Sandbox,
) (int, error) {
	if _, err := fmt.Fprintf(environment.Stdout, "Checking %d generated packages in one batch\n", len(selected)); err != nil {
		return cli.ExitInternal, err
	}
	run := checkRun{
		reports:    reports,
		directory:  directory,
		reportName: batchReportName,
		patterns:   make([]string, len(selected)),
		names:      make([]string, len(selected)),
	}
	for index, stagedPackage := range selected {
		run.patterns[index] = stagedPackage.RelPattern
		run.names[index] = stagedPackage.Name
	}
	if err := o.runChecker(ctx, environment, run); err != nil {
		return checkExitCode(err), err
	}
	if _, err := fmt.Fprintf(environment.Stdout, "%s: checked %d generated packages\n", environment.Name, len(selected)); err != nil {
		return cli.ExitInternal, err
	}
	return cli.ExitClean, nil
}

// runSequentialPackages executes one RocqHopper check per selected package.
//
// Takes environment (cli.Env) which supplies the command name and output streams.
// Takes directory (string) which locates the staged Go module.
// Takes selected ([]*periwinkleinstrument.StagedPackage) which lists the packages to
// check.
// Takes reports (safedisk.Sandbox) which receives the JSON reports when certifying.
//
// Returns int which gives the command's exit status.
// Returns error which joins failed checks and cancellation, or reports a failed status
// write.
func (o *generatedOptions) runSequentialPackages(
	ctx context.Context,
	environment cli.Env,
	directory string,
	selected []*periwinkleinstrument.StagedPackage,
	reports safedisk.Sandbox,
) (int, error) {
	var failures error
	code := cli.ExitClean
	for _, stagedPackage := range selected {
		if err := context.Cause(ctx); err != nil {
			return cli.ExitInternal, errors.Join(failures, err)
		}
		if _, err := fmt.Fprintf(environment.Stdout, "Checking %s (%d files)\n", stagedPackage.Name, stagedPackage.FileCount); err != nil {
			return cli.ExitInternal, err
		}
		run := checkRun{
			reports:    reports,
			directory:  directory,
			reportName: "generated_" + stagedPackage.Name + ".json",
			patterns:   []string{stagedPackage.RelPattern},
			names:      []string{stagedPackage.Name},
		}
		if checkErr := o.runChecker(ctx, environment, run); checkErr != nil {
			failures = errors.Join(failures, fmt.Errorf("%s: %w", stagedPackage.Name, checkErr))
			code = max(code, checkExitCode(checkErr))
		}
	}
	if failures != nil {
		return code, failures
	}
	if _, err := fmt.Fprintf(environment.Stdout, "%s: checked %d generated packages\n", environment.Name, len(selected)); err != nil {
		return cli.ExitInternal, err
	}
	return cli.ExitClean, nil
}

// buildCheckArguments prepares the RocqHopper CLI arguments for one or more patterns.
//
// Takes patterns ([]string) which select the staged packages to check.
//
// Returns []string which holds the complete argument vector for the checker subprocess.
func (o *generatedOptions) buildCheckArguments(patterns []string) []string {
	arguments := []string{"check", "-c", o.configuration, "--claims"}
	if o.falsifyCache != "" {
		arguments = append(arguments, "--falsify-cache", o.falsifyCache)
	}
	if o.certify {
		arguments = append(arguments, "--format", "json", "--prove=auto", "--certify")
	} else {
		arguments = append(arguments, "--toolchain", "none")
	}
	return append(arguments, patterns...)
}

// runChecker runs one bounded checker invocation and publishes only complete, successful
// reports.
//
// Takes environment (cli.Env) which supplies the command name and output streams.
// Takes run (checkRun) which selects the packages, module and report.
//
// Returns error which reports a failed check, missing evidence, a timeout, an unavailable
// checker or an output failure.
func (o *generatedOptions) runChecker(ctx context.Context, environment cli.Env, run checkRun) error {
	executable, err := os.Executable()
	if err != nil {
		return fmt.Errorf("%w: resolve checker: %w", errCheckerUnavailable, err)
	}
	ctx, cancel := context.WithTimeoutCause(ctx, o.timeout, errPackageTimeout)
	defer cancel()
	command := o.newCommand(ctx, executable, o.buildCheckArguments(run.patterns)...)
	if command == nil {
		return errCheckerUnavailable
	}
	command.Dir = run.directory
	command.Env = append(command.Environ(), "GOWORK=off", "GOTOOLCHAIN=local")
	var output []byte
	var runErr error
	if o.certify {
		output, runErr = periwinkleinstrument.RunCertifiedReport(ctx, command, environment.Stderr, len(run.names))
	} else {
		output, runErr = periwinkleinstrument.RunCommand(ctx, command, environment.Stderr)
	}
	if runErr != nil {
		runErr = classifyRunError(ctx, runErr)
	}
	if !o.certify {
		return errors.Join(runErr, writeAll(environment.Stdout, output))
	}
	if runErr != nil {
		return runErr
	}
	certified, err := validateGeneratedReportPackages(output, run.names)
	if err != nil {
		return &checkFinding{err: err}
	}
	if err := context.Cause(ctx); err != nil {
		return err
	}
	if err := writeOutput(run.reports, run.reportName, output); err != nil {
		return fmt.Errorf("%w: %w", errOutput, err)
	}
	if _, err := fmt.Fprintf(environment.Stdout, "Recorded %s with %d certified claims across %d packages\n", run.reportName, certified, len(run.names)); err != nil {
		return fmt.Errorf("%w: %w", errOutput, err)
	}
	return nil
}

// checkRun describes one checker invocation over one or more staged packages.
type checkRun struct {
	// reports receives the JSON report when certifying.
	reports safedisk.Sandbox

	// directory locates the staged Go module.
	directory string

	// reportName names the published report.
	reportName string

	// patterns select the staged packages to check.
	patterns []string

	// names identify the staged packages whose evidence the report must contain.
	names []string
}

// generatedReport selects the evidence used to validate a generated report.
type generatedReport struct {
	// Meta identifies the proof toolchain.
	Meta struct{ Toolchain string }

	// Claims lists the subjects and evidence reported by RocqHopper.
	Claims []struct {
		Subject struct {
			Entity struct {
				Path   string
				Config int
			}
		}
		Evidence struct {
			Level     string
			Certified bool
		}
	}
}

// countEvidence distinguishes measured claims from certified claims.
//
// Takes name (string) which identifies the selected package.
//
// Returns int which counts the certified claims for the package.
// Returns error which reports missing evidence for either build.
func (r *generatedReport) countEvidence(name string) (int, error) {
	prefix := periwinkleinstrument.GeneratedModulePath + "/" + name
	var normal, safe bool
	certified := 0
	for index := range r.Claims {
		claim := &r.Claims[index]
		entity := claim.Subject.Entity
		if entity.Path != prefix && !strings.HasPrefix(entity.Path, prefix+".") {
			continue
		}
		if !hasEvidence(claim.Evidence.Level) {
			continue
		}
		switch entity.Config {
		case defaultBuildConfig:
			normal = true
		case safeBuildConfig:
			safe = true
		default:
			continue
		}
		if claim.Evidence.Certified {
			certified++
		}
	}
	if !normal || !safe {
		return 0, fmt.Errorf("missing evidence for %s in the default or safe build", name)
	}
	return certified, nil
}

// checkExitCode distinguishes a failed check from an operational failure.
//
// Takes err (error) which describes the failure of one checker run.
//
// Returns int which is cli.ExitFindings for a checkFinding, and cli.ExitInternal for
// cancellation, timeouts, a missing checker, output failures and other errors.
func checkExitCode(err error) int {
	var finding *checkFinding
	if errors.As(err, &finding) && !errors.Is(err, errOutput) {
		return cli.ExitFindings
	}
	return cli.ExitInternal
}

// classifyRunError marks a nonzero checker exit as a finding unless the run was cancelled
// or timed out.
//
// Takes err (error) which is the subprocess failure.
//
// Returns error which is a *checkFinding for a failed check, or err otherwise.
func classifyRunError(ctx context.Context, err error) error {
	var exitErr *exec.ExitError
	if context.Cause(ctx) == nil && errors.As(err, &exitErr) {
		return &checkFinding{err: err}
	}
	return err
}

// writeAll copies the checker output and rejects short writes.
//
// Takes writer (io.Writer) which receives the output.
// Takes data ([]byte) which holds the output.
//
// Returns error which wraps errOutput for a failed or short write.
func writeAll(writer io.Writer, data []byte) error {
	written, err := writer.Write(data)
	if err == nil && written != len(data) {
		err = io.ErrShortWrite
	}
	if err != nil {
		return fmt.Errorf("%w: %w", errOutput, err)
	}
	return nil
}

// hasEvidence recognises RocqHopper results at or above the inferred level.
//
// Takes level (string) which names the evidence in the JSON report.
//
// Returns bool which reports whether the result supports the claim.
func hasEvidence(level string) bool {
	switch level {
	case rocqhopper.LevelInferred.String(), rocqhopper.LevelTestedBounded.String(),
		rocqhopper.LevelCertifiedBounded.String(), rocqhopper.LevelProved.String(),
		rocqhopper.LevelProvedChecker.String():
		return true
	default:
		return false
	}
}

// validateGeneratedReport requires evidence for the selected package in both builds.
//
// Only claims marked certified by RocqHopper count towards the certified total.
//
// Takes output ([]byte) which contains the complete JSON report.
// Takes name (string) which identifies the selected package.
//
// Returns int which counts the certified claims for the package.
// Returns error which reports invalid JSON, a missing toolchain, zero certified claims or
// incomplete evidence.
func validateGeneratedReport(output []byte, name string) (int, error) {
	return validateGeneratedReportPackages(output, []string{name})
}

// validateGeneratedReportPackages requires evidence for every named package in both
// builds and at least one certified claim across the report.
//
// Takes output ([]byte) which contains the complete JSON report.
// Takes names ([]string) which identify the expected staged packages.
//
// Returns int which counts the certified claims across all named packages.
// Returns error which reports invalid JSON, a missing toolchain, zero certified claims or
// missing evidence.
func validateGeneratedReportPackages(output []byte, names []string) (int, error) {
	var report generatedReport
	if err := json.Unmarshal(output, &report); err != nil {
		return 0, fmt.Errorf("decode generated report: %w", err)
	}
	if report.Meta.Toolchain == "" || report.Meta.Toolchain == "none" {
		return 0, errMissingToolchain
	}
	totalCertified := 0
	for _, name := range names {
		certified, err := report.countEvidence(name)
		if err != nil {
			return 0, err
		}
		totalCertified += certified
	}
	if totalCertified == 0 {
		return 0, errZeroCertified
	}
	return totalCertified, nil
}

// checkGeneratedCommand binds the check-generated command to a subprocess factory.
//
// Takes newCommand (commandFactory) which builds each checker subprocess.
//
// Returns cli.CommandFunc which runs the command.
func checkGeneratedCommand(newCommand commandFactory) cli.CommandFunc {
	return func(ctx context.Context, environment cli.Env, arguments []string) int {
		return runCheckGenerated(ctx, environment, arguments, newCommand)
	}
}

// runCheckGenerated checks the corpus and optionally saves certification reports.
//
// Takes environment (cli.Env) which supplies the command name and output streams.
// Takes arguments ([]string) which supplies the command arguments without the command
// name.
// Takes newCommand (commandFactory) which builds each checker subprocess.
//
// Returns int which gives the command's exit status.
func runCheckGenerated(ctx context.Context, environment cli.Env, arguments []string, newCommand commandFactory) int {
	flags := flag.NewFlagSet(generatedCommand, flag.ContinueOnError)
	flags.SetOutput(environment.Stderr)
	var options generatedOptions
	options.newCommand = newCommand
	flags.StringVar(&options.root, "root", defaultRoot(), "Periwinkle source tree")
	flags.StringVar(&options.stage, "stage-dir", "", "parent of a temporary generated module")
	flags.StringVar(&options.configuration, "config", "", "RocqHopper configuration file")
	flags.StringVar(&options.only, "pkg", "", "check only the named package")
	flags.StringVar(&options.reports, "reports-dir", "", "directory for certification reports")
	flags.StringVar(&options.falsifyCache, "falsify-cache", "", "persistent falsification run cache directory")
	flags.DurationVar(&options.timeout, "timeout", defaultPackageTimeout, "time limit per package")
	flags.BoolVar(&options.certify, "certify", false, "run the prover and save JSON reports")
	flags.BoolVar(&options.stableStage, "stable-stage", false, "reuse a deterministic staging directory to keep caches warm; one run at a time")
	flags.BoolVar(&options.batch, "batch", false, "check all selected packages in a single RocqHopper invocation")
	if code, proceed := parseFlags(flags, arguments); !proceed {
		return code
	}
	if flags.NArg() != 0 {
		return commandError(environment, generatedCommand, cli.ExitUsage, errPositional)
	}
	if options.timeout <= 0 {
		return commandError(environment, generatedCommand, cli.ExitUsage, errInvalidTimeout)
	}
	if !options.certify && options.reports != "" {
		return commandError(environment, generatedCommand, cli.ExitUsage, errReportsNeedCertify)
	}
	ctx, stop := notifyInterrupt(ctx)
	defer stop()
	code, err := options.run(ctx, environment)
	if err != nil {
		return commandError(environment, generatedCommand, code, err)
	}
	return code
}
