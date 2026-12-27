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
	"io"
	"io/fs"
	"math"
	"os"
	"os/signal"
	"path/filepath"
	"runtime"
	"syscall"

	"piko.sh/safedisk"

	"piko.sh/periwinkle"
)

const (
	// exitSuccess signals a successful command.
	exitSuccess = 0

	// exitFailure signals a failed check or rejected input.
	exitFailure = 1

	// exitUsage signals invalid command arguments.
	exitUsage = 2

	// exitInternal signals cancellation or an operational failure.
	exitInternal = 3

	// schemaInputOptionCount allows a file limit, an import loader and a total limit.
	schemaInputOptionCount = 3

	// compatibilityArgumentCount counts the paths in a comparison.
	compatibilityArgumentCount = 2

	// compatibilityCommand names the subcommand that compares schemas or lineages.
	compatibilityCommand = "compatibility"

	// currentDirectory names the sandbox root itself in root-relative paths.
	currentDirectory = "."
)

var (
	// errInputTooLarge reports a byte limit violation or invalid read budget.
	errInputTooLarge = errors.New("input exceeds maximum byte limit")
)

// checkedWriter remembers the first output failure across command helpers.
type checkedWriter struct {
	// destination receives the command output.
	destination io.Writer

	// err records the first write failure.
	err error

	// cancel stops command processing after a write failure.
	cancel context.CancelCauseFunc
}

// Write rejects short writes and stops the command on the first output error.
//
// Takes data ([]byte) which supplies the bytes to write.
//
// Returns int which counts bytes accepted by the destination.
// Returns error which reports the first failure, including a short write.
//
//rocq:ensures 0 <= result.0 && result.0 <= len(data) claim=P-CLI-EXIT
//rocq:ensures result.1 == nil ==> result.0 == len(data) claim=P-CLI-EXIT
//rocq:ensures result.1 != nil ==> self.err != nil claim=P-CLI-EXIT
//rocq:requires self != nil && (self.err != nil || self.destination != nil) claim=P-CLI-EXIT
func (w *checkedWriter) Write(data []byte) (int, error) {
	if w.err != nil {
		return 0, w.err
	}
	count, err := w.destination.Write(data)
	if err == nil && count != len(data) {
		err = io.ErrShortWrite
	}
	if count < 0 || count > len(data) {
		count = 0
	}
	if err != nil {
		w.err = err
		if w.cancel != nil {
			w.cancel(err)
		}
	}
	return count, err
}

// main executes the Periwinkle CLI and terminates with the resulting exit code.
func main() {
	arguments := os.Args
	if len(arguments) > 0 {
		arguments = arguments[1:]
	}
	input := processInput{Reader: os.Stdin, interrupt: exitOnInterrupt}
	os.Exit(run(arguments, input, os.Stdout, os.Stderr))
}

// exitOnInterrupt reports the cause and ends the process when a signal arrives during a
// read of standard input that cannot be stopped any other way.
//
// Takes cause (error) which describes the signal.
func exitOnInterrupt(cause error) {
	fmt.Fprintf(os.Stderr, "periwinkle: %v\n", cause)
	os.Exit(exitInternal)
}

// run handles termination signals on platforms that deliver them.
//
// Takes arguments ([]string) which lists the command arguments.
// Takes stdin (io.Reader) which supplies the source when no path is given.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:ensures exitSuccess <= result && result <= exitInternal claim=P-CLI-EXIT
//rocq:ensures len(arguments)==0 ==> result == exitUsage || result == exitInternal claim=P-CLI-EXIT
func run(arguments []string, stdin io.Reader, stdout, stderr io.Writer) int {
	if runtime.GOARCH == "wasm" {
		return runContext(context.Background(), arguments, stdin, stdout, stderr)
	}
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()
	unregister := context.AfterFunc(ctx, stop)
	defer unregister()
	return runContext(ctx, arguments, stdin, stdout, stderr)
}

// runContext runs a command and makes cancellation and output failures visible.
//
// Takes arguments ([]string) which lists the command arguments.
// Takes stdin (io.Reader) which supplies the source when no path is given.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil claim=P-CLI-EXIT
//rocq:ensures exitSuccess <= result && result <= exitInternal claim=P-CLI-EXIT
func runContext(ctx context.Context, arguments []string, stdin io.Reader, stdout, stderr io.Writer) int {
	if stdin == nil {
		stdin = bytes.NewReader(nil)
	}
	if stdout == nil {
		stdout = io.Discard
	}
	if stderr == nil {
		stderr = io.Discard
	}
	ctx, cancel := context.WithCancelCause(ctx)
	defer cancel(nil)
	output := &checkedWriter{err: nil, destination: stdout, cancel: cancel}
	report := &checkedWriter{err: nil, destination: stderr, cancel: cancel}
	code := dispatch(ctx, arguments, stdin, output, report)
	if code == exitInternal || report.err != nil {
		return exitInternal
	}
	if err := context.Cause(ctx); err != nil {
		fmt.Fprintf(report, "periwinkle: %v\n", err)
		return exitInternal
	}
	return code
}

// dispatch routes the command to its argument parser.
//
// Takes arguments ([]string) which lists the command arguments.
// Takes stdin (io.Reader) which supplies the source when no path is given.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stdin != nil && stdout != nil && stderr != nil claim=P-CLI-EXIT
//rocq:ensures exitSuccess <= result && result <= exitInternal claim=P-CLI-EXIT
//rocq:ensures len(arguments) == 0 ==> result == exitUsage claim=P-CLI-EXIT
func dispatch(ctx context.Context, arguments []string, stdin io.Reader, stdout, stderr io.Writer) int {
	//rocq:meter name=cli_dispatch
	if len(arguments) == 0 {
		writeUsage(stderr)
		return exitUsage
	}

	switch arguments[0] {
	case "-h", "--help", "help":
		writeUsage(stdout)
		return exitSuccess
	case "generate":
		return runGenerate(ctx, arguments[1:], stdout, stderr)
	case "vet":
		return runVet(ctx, arguments[1:], stderr)
	case compatibilityCommand:
		return runCompatibility(ctx, arguments[1:], stderr)
	case "fmt":
		return runFormat(ctx, arguments[1:], stdin, stdout, stderr)
	case "inspect":
		return runInspect(ctx, arguments[1:], stdout, stderr)
	case "version":
		return runVersion(arguments[1:], stdout, stderr)
	default:
		fmt.Fprintf(stderr, "periwinkle: unknown subcommand %q\n", arguments[0])
		writeUsage(stderr)
		return exitUsage
	}
}

// writeUsage prints the top-level CLI command summary to writer.
//
// Takes writer (io.Writer) which receives the output.
//
//rocq:requires writer != nil claim=P-CLI-EXIT
func writeUsage(writer io.Writer) {
	fmt.Fprintln(writer, "Usage: periwinkle <command> [flags] [args]")
	fmt.Fprintln(writer, "")
	fmt.Fprintln(writer, "Commands:")
	fmt.Fprintln(writer, "  generate       Generate Go code from schemas or a lineage directory")
	fmt.Fprintln(writer, "  vet            Check schemas or a lineage directory for errors")
	fmt.Fprintln(writer, "  compatibility  Compare schemas or lineages, or validate a single lineage")
	fmt.Fprintln(writer, "  fmt            Format schema files or standard input")
	fmt.Fprintln(writer, "  inspect        Inspect a binary frame and check its structure")
	fmt.Fprintln(writer, "  version        Print Periwinkle compiler, wire, and Go versions")
}

// runVersion handles `periwinkle version`.
//
// Takes arguments ([]string) which lists the command arguments.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires stdout != nil && stderr != nil claim=P-CLI-EXIT
//rocq:ensures result == exitSuccess || result == exitUsage claim=P-CLI-EXIT
//rocq:ensures len(arguments) == 0 ==> result == exitSuccess claim=P-CLI-EXIT
func runVersion(arguments []string, stdout, stderr io.Writer) int {
	flagSet := flag.NewFlagSet("version", flag.ContinueOnError)
	flagSet.SetOutput(stderr)
	if code, proceed := parseCommandFlags(flagSet, arguments); !proceed {
		return code
	}
	if flagSet.NArg() > 0 {
		fmt.Fprintln(stderr, "periwinkle version: unexpected arguments")
		return exitUsage
	}
	fmt.Fprintf(
		stdout,
		"periwinkle %s (wire %s, %s)\n",
		periwinkle.ModuleVersion(),
		periwinkle.WireFormatVersion,
		runtime.Version(),
	)
	return exitSuccess
}

// runVet handles `periwinkle vet`.
//
// Takes arguments ([]string) which lists the command arguments.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil claim=P-CLI-EXIT
//rocq:ensures exitSuccess <= result && result <= exitInternal claim=P-CLI-EXIT
func runVet(ctx context.Context, arguments []string, stderr io.Writer) int {
	var options lineageOptions
	var isLineage bool
	flagSet := flag.NewFlagSet("vet", flag.ContinueOnError)
	flagSet.SetOutput(stderr)
	registerLineageFlags(flagSet, &isLineage, &options)

	if code, proceed := parseCommandFlags(flagSet, arguments); !proceed {
		return code
	}
	if !options.validate(flagSet) {
		return exitUsage
	}
	paths := flagSet.Args()
	if len(paths) == 0 {
		fmt.Fprintln(stderr, "periwinkle vet: at least one schema file or lineage directory is required")
		return exitUsage
	}
	if isLineage {
		if len(paths) != 1 {
			fmt.Fprintln(stderr, "periwinkle vet: --lineage expects exactly one directory path")
			return exitUsage
		}
		return runVetLineage(ctx, paths[0], options, stderr)
	}
	return dispatchVetPaths(ctx, paths, options, stderr)
}

// dispatchVetPaths validates a lineage directory or a batch of schemas.
//
// Takes paths ([]string) which lists the input paths.
// Takes options (lineageOptions) which supplies lineage settings and input limits.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil && len(paths) > 0 claim=P-CLI-EXIT
func dispatchVetPaths(ctx context.Context, paths []string, options lineageOptions, stderr io.Writer) int {
	directoryCount, statErr := countDirectoryPaths(ctx, options.rootDirectory, paths)
	if statErr != nil {
		fmt.Fprintf(stderr, "periwinkle vet: %v\n", statErr)
		return classifyReadError(statErr)
	}
	if directoryCount == 1 && len(paths) == 1 {
		return runVetLineage(ctx, paths[0], options, stderr)
	}
	if directoryCount > 0 {
		fmt.Fprintln(stderr, "periwinkle vet: cannot mix directories and schema files")
		return exitUsage
	}
	if options.packageName != "" {
		fmt.Fprintln(stderr, "periwinkle vet: --pkg applies only to a lineage directory")
		return exitUsage
	}

	exitCode := exitSuccess
	for _, schemaPath := range paths {
		_, code := loadAndVetSchema(ctx, "vet", options.rootDirectory, schemaPath, options.maxBytes, &options.maxTotalBytes, stderr)
		if code == exitInternal {
			return exitInternal
		}
		if code != exitSuccess {
			exitCode = exitFailure
		}
	}
	return exitCode
}

// runCompatibility handles `periwinkle compatibility` for schemas or lineages.
//
// Takes arguments ([]string) which lists the command arguments.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil claim=P-CLI-EXIT
//rocq:ensures exitSuccess <= result && result <= exitInternal claim=P-CLI-EXIT
func runCompatibility(ctx context.Context, arguments []string, stderr io.Writer) int {
	var options lineageOptions
	var isLineage bool
	flagSet := flag.NewFlagSet(compatibilityCommand, flag.ContinueOnError)
	flagSet.SetOutput(stderr)
	registerLineageFlags(flagSet, &isLineage, &options)

	if code, proceed := parseCommandFlags(flagSet, arguments); !proceed {
		return code
	}
	if !options.validate(flagSet) {
		return exitUsage
	}
	paths := flagSet.Args()
	if len(paths) == 0 || len(paths) > compatibilityArgumentCount {
		fmt.Fprintln(stderr, "periwinkle compatibility: expected <old.pwk> <new.pwk> or lineage directory arguments")
		return exitUsage
	}
	if isLineage {
		if len(paths) == 1 {
			return runCompatibilityLineageSingle(ctx, paths[0], options, stderr)
		}
		return runCompatibilityLineageCompare(ctx, paths[0], paths[1], options, stderr)
	}
	return dispatchCompatibilityPaths(ctx, paths, options, stderr)
}

// dispatchCompatibilityPaths compares two schemas or checks a lineage.
//
// Takes paths ([]string) which lists the input paths.
// Takes options (lineageOptions) which supplies lineage settings and input limits.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil && (len(paths) == 1 || len(paths) == compatibilityArgumentCount) claim=P-CLI-EXIT
func dispatchCompatibilityPaths(ctx context.Context, paths []string, options lineageOptions, stderr io.Writer) int {
	directoryCount, statErr := countDirectoryPaths(ctx, options.rootDirectory, paths)
	if statErr != nil {
		fmt.Fprintf(stderr, "periwinkle compatibility: %v\n", statErr)
		return classifyReadError(statErr)
	}
	if len(paths) == 1 {
		if directoryCount == 1 {
			return runCompatibilityLineageSingle(ctx, paths[0], options, stderr)
		}
		fmt.Fprintln(stderr, "periwinkle compatibility: expected <old.pwk> <new.pwk>")
		return exitUsage
	}
	if directoryCount == compatibilityArgumentCount {
		return runCompatibilityLineageCompare(ctx, paths[0], paths[1], options, stderr)
	}
	if directoryCount > 0 {
		fmt.Fprintln(stderr, "periwinkle compatibility: cannot mix lineage directories and schema files")
		return exitUsage
	}
	if options.packageName != "" {
		fmt.Fprintln(stderr, "periwinkle compatibility: --pkg applies only to lineage directories")
		return exitUsage
	}

	oldSchema, code := loadAndVetSchema(ctx, compatibilityCommand, options.rootDirectory, paths[0], options.maxBytes, &options.maxTotalBytes, stderr)
	if code != exitSuccess {
		return code
	}
	newSchema, code := loadAndVetSchema(ctx, compatibilityCommand, options.rootDirectory, paths[1], options.maxBytes, &options.maxTotalBytes, stderr)
	if code != exitSuccess {
		return code
	}

	compatibilityErrors, err := periwinkle.CheckCompatibilityContext(ctx, oldSchema, newSchema)
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle compatibility: %v\n", err)
		return exitInternal
	}
	for index := range compatibilityErrors {
		if ctx.Err() != nil {
			return exitInternal
		}
		fmt.Fprintln(stderr, compatibilityErrors[index].String())
	}
	if len(compatibilityErrors) > 0 {
		return exitFailure
	}
	return exitSuccess
}

// loadSchema reads and parses one schema file without running semantic vetting.
//
// Takes command (string) which names the subcommand in diagnostics.
// Takes rootDirectory (string) which confines access when set.
// Takes schemaPath (string) which identifies the schema file.
// Takes maxBytes (int64) which limits the size of this schema.
// Takes remaining (*int64) which tracks the remaining batch budget when non-nil.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns *periwinkle.Schema which contains the parsed schema on success.
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil claim=P-CLI-EXIT
func loadSchema(ctx context.Context,
	command string,
	rootDirectory string,
	schemaPath string,
	maxBytes int64, remaining *int64,
	stderr io.Writer,
) (*periwinkle.Schema, int) {
	if ctx.Err() != nil {
		return nil, exitInternal
	}
	if remaining != nil {
		limit, err := limitWithinBudget(*remaining, maxBytes, schemaPath)
		if err != nil {
			fmt.Fprintf(stderr, "periwinkle %s: read %s: %v\n", command, schemaPath, err)
			return nil, classifyReadError(err)
		}
		maxBytes = limit
	}
	source, err := readFileBounded(rootDirectory, schemaPath, maxBytes)
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle %s: read %s: %v\n", command, schemaPath, err)
		return nil, classifyReadError(err)
	}
	if remaining != nil {
		*remaining -= int64(len(source))
	}
	parseOptions := schemaParseOptionsWithImports(rootDirectory, filepath.Dir(schemaPath), maxBytes, int64(len(source)), remaining)
	parsed, err := periwinkle.ParseNamedContext(ctx, schemaPath, source, parseOptions...)
	if err != nil {
		if cause := context.Cause(ctx); cause != nil {
			fmt.Fprintf(stderr, "periwinkle %s: %v\n", command, cause)
			return nil, exitInternal
		}
		fmt.Fprintln(stderr, err.Error())
		if _, ok := errors.AsType[*periwinkle.ParseError](err); ok {
			return nil, exitFailure
		}
		return nil, classifyReadError(err)
	}
	return parsed, exitSuccess
}

// loadAndVetSchema reads, parses, and vets one schema file, printing diagnostics.
//
// Takes command (string) which names the subcommand in diagnostics.
// Takes rootDirectory (string) which confines access when set.
// Takes schemaPath (string) which identifies the schema file.
// Takes maxBytes (int64) which limits the size of this schema.
// Takes remaining (*int64) which tracks the remaining batch budget when non-nil.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns *periwinkle.Schema which contains the validated schema on success.
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil claim=P-CLI-EXIT
func loadAndVetSchema(ctx context.Context,
	command string,
	rootDirectory string,
	schemaPath string,
	maxBytes int64, remaining *int64,
	stderr io.Writer,
) (*periwinkle.Schema, int) {
	parsed, code := loadSchema(ctx, command, rootDirectory, schemaPath, maxBytes, remaining, stderr)
	if code != exitSuccess {
		return nil, code
	}
	diagnostics, err := periwinkle.VetContext(ctx, parsed)
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle %s: %v\n", command, err)
		return nil, exitInternal
	}
	if printDiagnostics(ctx, diagnostics, stderr) {
		if ctx.Err() != nil {
			return nil, exitInternal
		}
		return nil, exitFailure
	}
	return parsed, exitSuccess
}

// schemaParseOptionsWithImports sets the import root and schema byte limits.
//
// With --root, the sandbox resolves imports relative to that root exactly once.
// Otherwise, imports resolve relative to the entry schema.
//
// Takes rootDirectory (string) which confines access and is the import root when set.
// Takes entryDirectory (string) which locates the entry schema's directory.
// Takes maxBytes (int64) which bounds each schema file size in bytes.
// Takes entryBytes (int64) which gives the size of the entry schema already read.
// Takes remaining (*int64) which tracks the remaining batch byte budget, already reduced
// by entryBytes, when non-nil.
//
// Returns []periwinkle.ParseOption which limits source bytes and configures import
// loading.
//
//rocq:requires entryBytes >= 0 claim=P-CLI-EXIT
func schemaParseOptionsWithImports(
	rootDirectory string,
	entryDirectory string,
	maxBytes int64,
	entryBytes int64,
	remaining *int64,
) []periwinkle.ParseOption {
	options := make([]periwinkle.ParseOption, 0, schemaInputOptionCount)
	options = append(options, schemaParseOptions(maxBytes)...)
	importRoot := entryDirectory
	if rootDirectory != "" {
		importRoot = currentDirectory
	}
	loader := &safediskImportLoader{
		remaining:     remaining,
		rootDirectory: rootDirectory,
		importRoot:    importRoot,
		maxFileBytes:  maxBytes,
	}
	options = append(options, periwinkle.WithImportLoader(loader))
	if remaining != nil {
		totalCap := entryBytes + min(*remaining, int64(math.MaxInt)-entryBytes)
		options = append(options, periwinkle.WithMaxTotalSchemaBytes(int(totalCap)))
	}
	return options
}

// schemaParseOptions converts a bounded int64 limit into a slice of ParseOption.
//
// Takes maxBytes (int64) which bounds the input size in bytes.
//
// Returns []periwinkle.ParseOption which limits the number of source bytes.
func schemaParseOptions(maxBytes int64) []periwinkle.ParseOption {
	capped := min(maxBytes, int64(math.MaxInt))
	return []periwinkle.ParseOption{periwinkle.WithMaxSchemaBytes(int(capped))}
}

// classifyReadError distinguishes rejected paths and inputs from operational failures.
//
// Cancellation takes precedence over a rejected input or output.
//
// Takes err (error) which supplies the error to classify.
//
// Returns int which is exitFailure for missing, inaccessible, oversized or invalid paths,
// refused links or the wrong file type, and exitInternal otherwise.
//
//rocq:nopanic claim=P-FS-CONFINED,P-CLI-EXIT
//rocq:ensures result == exitFailure || result == exitInternal claim=P-FS-CONFINED,P-CLI-EXIT
func classifyReadError(err error) (code int) {
	defer func() {
		if recover() != nil {
			code = exitInternal
		}
	}()
	switch {
	case errors.Is(err, context.Canceled), errors.Is(err, context.DeadlineExceeded):
		return exitInternal
	case errors.Is(err, errInputTooLarge),
		onlyFileError(err, fs.ErrNotExist),
		errors.Is(err, fs.ErrPermission),
		errors.Is(err, errNotRegularFile),
		errors.Is(err, errNotDirectory),
		errors.Is(err, periwinkle.ErrInvalidPath),
		errors.Is(err, syscall.ENOTDIR),
		errors.Is(err, syscall.EISDIR),
		errors.Is(err, syscall.ELOOP),
		safedisk.IsEscape(err):
		return exitFailure
	default:
		return exitInternal
	}
}
