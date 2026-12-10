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
	"bytes"
	"context"
	"errors"
	"flag"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"syscall"

	"piko.sh/safedisk"

	"piko.sh/periwinkle/cmd/periwinkle-rh/periwinkleinstrument"
	"rocqhopper.sh/rocqhopper"
	"rocqhopper.sh/rocqhopper/cmd/cli"
	"rocqhopper.sh/rocqhopper/kit/fact"
)

const (
	// inventoryCommand names the command that reports source and instrument counts.
	inventoryCommand = "inventory"

	// recordFactsCommand names the command that records or checks reviewed facts.
	recordFactsCommand = "record-facts"

	// binaryName identifies the checker in messages and recorded facts.
	binaryName = "periwinkle-rh"

	// factsDirectoryEnvironment selects the directory containing reviewed facts.
	factsDirectoryEnvironment = "PERIWINKLE_RH_FACTS"

	// rootEnvironment selects the Periwinkle source tree.
	rootEnvironment = "PERIWINKLE_ROOT"

	// factDirectoryMode sets permissions for new instrument directories.
	factDirectoryMode = 0o755

	// reviewedFlagUsage explains when to supply a revision because the checker cannot read
	// HEAD from reftable.
	reviewedFlagUsage = "reviewed revision (defaults to the recorded revision for --check and Git HEAD for writes; " +
		"required when HEAD cannot be read, such as in a reftable repository)"

	// factFileMode restricts published facts and reports to their owner.
	factFileMode = 0o600
)

var (
	// errPositional rejects positional arguments to a flag-only command.
	errPositional = errors.New("unexpected positional arguments")
)

// factOptions selects the source, destination and revision for record-facts.
type factOptions struct {
	// source names the Periwinkle source tree.
	source string

	// directory contains the recorded facts.
	directory string

	// reviewed overrides the recorded revision or the current Git commit.
	reviewed string

	// check requests comparison without writing.
	check bool
}

// factTarget pairs an output path with its encoded fact bytes.
type factTarget struct {
	// path names the file relative to the facts directory.
	path string

	// data holds the complete encoded fact.
	data []byte

	// existing holds the original bytes when the fact supplied the review label.
	existing []byte
}

// compare rejects missing, oversized or stale facts. A difference in length within the
// size limit counts as stale.
//
// Takes root (safedisk.Sandbox) which confines access to the selected directory.
//
// Returns error which reports a missing, unreadable or stale file.
func (t *factTarget) compare(root safedisk.Sandbox) error {
	existing := t.existing
	if existing == nil {
		var err error
		existing, err = periwinkleinstrument.ReadRegular(root, t.path, periwinkleinstrument.MaxFactBytes)
		if err != nil {
			return fmt.Errorf("check %s: %w", t.path, err)
		}
	}
	if !bytes.Equal(existing, t.data) {
		return fmt.Errorf("%s is stale, record the facts again and review the changes", t.path)
	}
	return nil
}

// record publishes the encoded fact atomically. The write is confined to the instrument
// directory.
//
// Takes root (safedisk.Sandbox) which confines access to the selected directory.
//
// Returns error which reports a directory or publication failure.
func (t *factTarget) record(root safedisk.Sandbox) (err error) {
	directory := filepath.Dir(t.path)
	if err := root.MkdirAll(directory, factDirectoryMode); err != nil {
		return fmt.Errorf("create fact directory: %w", err)
	}
	parent, err := root.OpenRoot(directory, safedisk.ModeReadWrite)
	if err != nil {
		return fmt.Errorf("open fact directory: %w", err)
	}
	defer func() { err = errors.Join(err, parent.Close()) }()
	return writeOutput(parent, filepath.Base(t.path), t.data)
}

// main runs the CLI and terminates with the resulting exit code.
func main() {
	os.Exit(runMain(os.Args[1:], exec.CommandContext))
}

// runMain composes the RocqHopper checker with Periwinkle instruments and runs the CLI.
//
// Takes arguments ([]string) which lists the command arguments after the program name.
// Takes newCommand (commandFactory) which builds the checker subprocesses of
// check-generated.
//
// Returns int which gives the exit status.
func runMain(arguments []string, newCommand commandFactory) int {
	checker, err := rocqhopper.New(
		rocqhopper.WithLanguages(rocqhopper.Go()),
		rocqhopper.WithInstruments(
			periwinkleinstrument.WireLayout{},
			periwinkleinstrument.SchemaCorpus{},
			periwinkleinstrument.DependencyClosure{},
			periwinkleinstrument.LineageOracle{},
			periwinkleinstrument.GeneratedCode{},
		),
		rocqhopper.WithFactSource(fact.DirSource(defaultFactsDirectory())),
	)
	if err != nil {
		fmt.Fprintln(os.Stderr, binaryName+":", err)
		return cli.ExitInternal
	}
	return cli.Main(
		arguments,
		cli.WithName(binaryName),
		cli.WithChecker(checker),
		cli.WithCommand(
			inventoryCommand,
			"print Periwinkle mechanisation inventory, directives, and instrument status",
			runInventory,
		),
		cli.WithCommand(
			recordFactsCommand,
			"record or verify reviewed baseline facts under hack/rocqhopper/facts/",
			runRecordFacts,
		),
		cli.WithCommand(
			generatedCommand,
			"check generated schemas and lineage fixtures one package at a time",
			checkGeneratedCommand(newCommand),
		),
	)
}

// defaultFactsDirectory resolves the directory containing reviewed facts.
//
// Returns string which names the facts directory or is empty if the working directory is
// unavailable.
func defaultFactsDirectory() string {
	if directory := os.Getenv(factsDirectoryEnvironment); directory != "" {
		return directory
	}
	working, err := os.Getwd()
	if err != nil {
		return ""
	}
	return filepath.Join(working, "hack", "rocqhopper", "facts")
}

// defaultRoot selects the Periwinkle source tree.
//
// Returns string which names the selected source tree or defaults to the current
// directory.
func defaultRoot() string {
	if root := os.Getenv(rootEnvironment); root != "" {
		return root
	}
	return "."
}

// runInventory implements the `periwinkle-rh inventory` subcommand.
//
// Takes environment (cli.Env) which supplies the command name and output streams.
// Takes arguments ([]string) which supplies the command arguments without the command
// name.
//
// Returns int which gives the command's exit status.
func runInventory(ctx context.Context, environment cli.Env, arguments []string) int {
	flags := flag.NewFlagSet(inventoryCommand, flag.ContinueOnError)
	flags.SetOutput(environment.Stderr)
	root := flags.String("root", defaultRoot(), "Periwinkle source tree root")
	factsDirectory := flags.String("facts", defaultFactsDirectory(), "reviewed facts directory")
	asJSON := flags.Bool("json", false, "emit the inventory as JSON")
	if code, proceed := parseFlags(flags, arguments); !proceed {
		return code
	}
	if flags.NArg() > 0 {
		return commandError(environment, inventoryCommand, cli.ExitUsage, errPositional)
	}
	ctx, stop := notifyInterrupt(ctx)
	defer stop()

	report, err := periwinkleinstrument.BuildInventory(ctx, *root, *factsDirectory)
	if err != nil {
		return commandError(environment, inventoryCommand, argumentExitCode(err), err)
	}
	if *asJSON {
		err = report.WriteJSON(environment.Stdout)
	} else {
		err = report.WriteText(environment.Stdout)
	}
	if err != nil {
		return commandError(environment, inventoryCommand, cli.ExitInternal, err)
	}
	return cli.ExitClean
}

// runRecordFacts implements the `periwinkle-rh record-facts` subcommand.
//
// Takes environment (cli.Env) which supplies the command name and output streams.
// Takes arguments ([]string) which supplies the command arguments without the command
// name.
//
// Returns int which gives the command's exit status.
func runRecordFacts(ctx context.Context, environment cli.Env, arguments []string) int {
	flags := flag.NewFlagSet(recordFactsCommand, flag.ContinueOnError)
	flags.SetOutput(environment.Stderr)
	var options factOptions
	flags.StringVar(&options.source, "root", defaultRoot(), "Periwinkle source tree root")
	flags.StringVar(&options.directory, "out", defaultFactsDirectory(), "directory for recorded facts")
	flags.StringVar(&options.reviewed, "reviewed", "", reviewedFlagUsage)
	flags.BoolVar(&options.check, "check", false, "verify recorded facts without writing")
	if code, proceed := parseFlags(flags, arguments); !proceed {
		return code
	}
	if flags.NArg() > 0 {
		return commandError(environment, recordFactsCommand, cli.ExitUsage, errPositional)
	}
	ctx, stop := notifyInterrupt(ctx)
	defer stop()

	code, err := writeOrCheckFacts(ctx, environment, options)
	if err != nil {
		return commandError(environment, recordFactsCommand, code, err)
	}
	return code
}

// buildFactTargets computes and serialises all four Periwinkle baseline facts.
//
// By default a check uses the revision from the wire layout. Comparing the complete files
// also checks that the other three revisions match.
//
// Takes options (factOptions) which selects the source tree and revision.
// Takes recordedBy (string) which identifies the command that records the facts.
// Takes root (safedisk.Sandbox) which supplies recorded facts during checks and is nil
// when recording new facts.
//
// Returns []factTarget which pairs each fact with its relative destination.
// Returns int which gives the command's exit status.
// Returns error which reports a failure to generate or encode the facts.
func buildFactTargets(ctx context.Context, options factOptions, recordedBy string, root safedisk.Sandbox) ([]factTarget, int, error) {
	wire := makeFactTarget(periwinkleinstrument.WireLayoutID, periwinkleinstrument.WireLayoutFactKey, nil)
	if options.check && options.reviewed == "" {
		var err error
		options.reviewed, wire.existing, err = periwinkleinstrument.ReadWireLayoutRevision(root, wire.path)
		if err != nil {
			return nil, cli.ExitFindings, fmt.Errorf("check %s: %w", wire.path, err)
		}
	}
	baselines, err := periwinkleinstrument.RecordBaselines(ctx, options.source, options.reviewed, recordedBy)
	if err != nil {
		return nil, argumentExitCode(err), err
	}
	wire.data, err = periwinkleinstrument.EncodeWireLayoutFact(baselines.WireLayout)
	if err != nil {
		return nil, cli.ExitInternal, err
	}
	corpusBytes, err := periwinkleinstrument.EncodeSchemaCorpusFact(baselines.SchemaCorpus)
	if err != nil {
		return nil, cli.ExitInternal, err
	}
	lineageBytes, err := periwinkleinstrument.EncodeLineageCorpusFact(baselines.LineageCorpus)
	if err != nil {
		return nil, cli.ExitInternal, err
	}
	budgetsBytes, err := periwinkleinstrument.EncodeGeneratedBudgetsFact(baselines.GeneratedBudgets)
	if err != nil {
		return nil, cli.ExitInternal, err
	}
	return []factTarget{
		wire,
		makeFactTarget(periwinkleinstrument.SchemaCorpusID, periwinkleinstrument.SchemaCorpusFactKey, corpusBytes),
		makeFactTarget(periwinkleinstrument.LineageOracleID, periwinkleinstrument.LineageCorpusFactKey, lineageBytes),
		makeFactTarget(periwinkleinstrument.GeneratedCodeID, periwinkleinstrument.GeneratedBudgetsFactKey, budgetsBytes),
	}, cli.ExitClean, nil
}

// makeFactTarget pairs a relative JSON path with the encoded fact.
//
// Takes instrumentID (string) which names the instrument that owns the fact.
// Takes key (string) which identifies the fact within the instrument.
// Takes data ([]byte) which contains the encoded fact.
//
// Returns factTarget which pairs the relative filename with the encoded fact.
func makeFactTarget(instrumentID, key string, data []byte) factTarget {
	return factTarget{
		path:     filepath.Join(instrumentID, key+".json"),
		data:     data,
		existing: nil,
	}
}

// writeOrCheckFacts replaces each fact atomically or compares all four files.
//
// Recording opens the output directory only after all facts are ready so a generation
// failure leaves the destination untouched.
//
// Takes environment (cli.Env) which supplies the command name and output streams.
// Takes options (factOptions) which selects the source, destination and revision.
//
// Returns int which gives the command's exit status.
// Returns error which reports validation, output or clean-up failures.
func writeOrCheckFacts(ctx context.Context, environment cli.Env, options factOptions) (code int, err error) {
	if err := context.Cause(ctx); err != nil {
		return cli.ExitInternal, err
	}
	var root safedisk.Sandbox
	defer func() {
		if root == nil {
			return
		}
		if closeErr := root.Close(); closeErr != nil {
			code, err = cli.ExitInternal, errors.Join(err, closeErr)
		}
	}()
	if options.check {
		root, err = periwinkleinstrument.OpenDirectory(options.directory, safedisk.ModeReadOnly)
		if errors.Is(err, fs.ErrNotExist) {
			return cli.ExitFindings, err
		}
		if err != nil {
			return cli.ExitInternal, err
		}
	}
	targets, code, err := buildFactTargets(ctx, options, environment.Name+" "+recordFactsCommand, root)
	if err != nil {
		return code, err
	}
	if !options.check {
		root, err = periwinkleinstrument.OpenDirectory(options.directory, safedisk.ModeReadWrite)
		if err != nil {
			return cli.ExitInternal, err
		}
	}
	return processFacts(ctx, environment, root, targets, options.check)
}

// processFacts checks every baseline for drift but stops on a failed write.
//
// Takes environment (cli.Env) which supplies the command name and output streams.
// Takes root (safedisk.Sandbox) which confines access to the selected directory.
// Takes targets ([]factTarget) which lists the facts to record or verify.
// Takes checkOnly (bool) which selects comparison without writing.
//
// Returns int which gives the command's exit status.
// Returns error which combines differences or reports the first output failure.
func processFacts(ctx context.Context, environment cli.Env, root safedisk.Sandbox, targets []factTarget, checkOnly bool) (int, error) {
	var drift error
	for index := range targets {
		if err := context.Cause(ctx); err != nil {
			return cli.ExitInternal, err
		}
		target := &targets[index]
		if checkOnly {
			if err := target.compare(root); err != nil {
				drift = errors.Join(drift, err)
				continue
			}
		} else if err := target.record(root); err != nil {
			return cli.ExitInternal, err
		}
		if _, err := fmt.Fprintf(environment.Stdout, "%s: %s is current\n", environment.Name, filepath.Join(root.Root(), target.path)); err != nil {
			return cli.ExitInternal, err
		}
	}
	if drift != nil {
		return cli.ExitFindings, drift
	}
	return cli.ExitClean, nil
}

// writeOutput replaces regular files atomically and rejects special destinations.
//
// Takes root (safedisk.Sandbox) which confines access to the selected directory.
// Takes path (string) which names the file relative to the sandbox.
// Takes data ([]byte) which contains the complete file contents.
//
// Returns error which reports an invalid destination or a failed replacement.
func writeOutput(root safedisk.Sandbox, path string, data []byte) error {
	metadata, err := root.Lstat(path)
	switch {
	case err == nil && !metadata.Mode().IsRegular():
		return fmt.Errorf("expected a regular output file at %s", path)
	case err != nil && !errors.Is(err, fs.ErrNotExist):
		return fmt.Errorf("stat %s: %w", path, err)
	}
	if err := root.WriteFileAtomic(path, data, factFileMode); err != nil {
		return fmt.Errorf("write %s: %w", path, err)
	}
	return nil
}

// argumentExitCode classifies errors from resolving --root and --reviewed.
//
// Takes err (error) which describes the failure.
//
// Returns int which gives the usage exit status for a refused link, an invalid Periwinkle
// tree, or an invalid or unavailable revision. Other failures give the internal error
// exit status.
func argumentExitCode(err error) int {
	switch {
	case errors.Is(err, periwinkleinstrument.ErrNotPeriwinkleTree),
		errors.Is(err, periwinkleinstrument.ErrInvalidRevision),
		errors.Is(err, periwinkleinstrument.ErrRevisionUnavailable),
		errors.Is(err, periwinkleinstrument.ErrRefusedLink):
		return cli.ExitUsage
	default:
		return cli.ExitInternal
	}
}

// parseFlags parses subcommand flags and handles help requests.
//
// Takes flags (*flag.FlagSet) which holds the command flags.
// Takes arguments ([]string) which lists the command arguments.
//
// Returns int which is cli.ExitUsage for invalid flags or cli.ExitClean otherwise.
// Returns bool which reports whether the command should run.
func parseFlags(flags *flag.FlagSet, arguments []string) (int, bool) {
	err := flags.Parse(arguments)
	switch {
	case err == nil:
		return cli.ExitClean, true
	case errors.Is(err, flag.ErrHelp):
		return cli.ExitClean, false
	default:
		return cli.ExitUsage, false
	}
}

// notifyInterrupt cancels the context on an interrupt or termination signal. Once
// cancellation stops signal handling, later signals resume their usual effect.
//
// Returns context.Context which records the first signal as the cancellation cause.
// Returns context.CancelFunc which stops the signal handling and must be called.
func notifyInterrupt(ctx context.Context) (context.Context, context.CancelFunc) {
	ctx, stop := signal.NotifyContext(ctx, os.Interrupt, syscall.SIGTERM)
	unregister := context.AfterFunc(ctx, stop)
	return ctx, func() {
		unregister()
		stop()
	}
}

// commandError writes a single diagnostic and treats output failure as an internal error.
//
// Takes environment (cli.Env) which supplies the command name and output streams.
// Takes command (string) which names the command reporting the error.
// Takes code (int) which sets the exit status if the diagnostic is written.
// Takes err (error) which describes the failure.
//
// Returns int which gives the command's exit status.
func commandError(environment cli.Env, command string, code int, err error) int {
	if _, writeErr := fmt.Fprintf(environment.Stderr, "%s: %s: %v\n", environment.Name, command, err); writeErr != nil {
		return cli.ExitInternal
	}
	return code
}
