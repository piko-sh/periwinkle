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
	"math"

	"piko.sh/safedisk"

	"piko.sh/periwinkle"
)

const (
	// maxEmptyReads limits consecutive reads that return neither data nor an error.
	maxEmptyReads = 100

	// standardInputName names standard input in the list of unformatted files.
	standardInputName = "<stdin>"

	// writeStdoutFailureFormat reports a failed write to standard output.
	writeStdoutFailureFormat = "periwinkle fmt: write stdout: %v\n"
)

var (
	// errInvalidReadCount rejects a reader count outside the supplied buffer.
	errInvalidReadCount = errors.New("invalid input reader byte count")
)

// formatFlags holds parsed flags for the fmt subcommand.
type formatFlags struct {
	// schemaInputFlags sets the input directory and byte limits.
	schemaInputFlags

	// write requests in-place formatting.
	write bool

	// check reports files that would change without writing them.
	check bool
}

// formatTarget identifies one open sandboxed file being formatted.
type formatTarget struct {
	// sandbox confines access to the formatting target.
	sandbox safedisk.Sandbox

	// relativeName locates the file inside the sandbox.
	relativeName string

	// displayPath preserves the user-supplied path for diagnostics.
	displayPath string
}

// processInput marks the command's own standard input. An inherited pipe may not support
// read deadlines, so cancellation must also work during a blocking read.
type processInput struct {
	// Reader supplies standard input.
	io.Reader

	// interrupt ends the command if a signal arrives during a blocking read.
	//
	// Takes cause (error) which identifies the signal.
	interrupt func(cause error)
}

// inputReader adapts a cancellation-aware read function to io.Reader.
type inputReader func([]byte) (int, error)

// Read reads a chunk of standard input.
//
// Takes buffer ([]byte) which receives the next bytes.
//
// Returns int which counts the bytes read.
// Returns error which reports cancellation, a read failure or repeated empty reads.
//
//rocq:ensures result.0 != 0 || result.1 != nil claim=P-CLI-EXIT
func (r inputReader) Read(buffer []byte) (int, error) {
	for range maxEmptyReads {
		count, err := r(buffer)
		if count != 0 || err != nil {
			return count, err
		}
	}
	return 0, io.ErrNoProgress
}

// runFormat handles `periwinkle fmt [-w] [--check] [<schema.pwk ...>]`.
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
func runFormat(ctx context.Context, arguments []string, stdin io.Reader, stdout, stderr io.Writer) int {
	configuration, paths, code, proceed := parseFormatFlags(arguments, stderr)
	if !proceed {
		return code
	}
	if len(paths) == 0 {
		return formatStdin(ctx, configuration, stdin, stdout, stderr)
	}
	return formatFiles(ctx, configuration, paths, stdout, stderr)
}

// parseFormatFlags parses CLI flags and validates arguments for fmt.
//
// Takes arguments ([]string) which lists the command arguments.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns formatFlags which holds the parsed formatting settings.
// Returns []string which lists the remaining input paths.
// Returns int which gives the exit status when the command stops.
// Returns bool which reports whether the command should run.
//
//rocq:requires stderr != nil claim=P-CLI-EXIT
//rocq:ensures result.2 == exitSuccess || result.2 == exitUsage claim=P-CLI-EXIT
//rocq:ensures result.3 ==> result.2 == exitSuccess claim=P-CLI-EXIT
func parseFormatFlags(arguments []string, stderr io.Writer) (formatFlags, []string, int, bool) {
	var configuration formatFlags
	flagSet := flag.NewFlagSet("fmt", flag.ContinueOnError)
	flagSet.SetOutput(stderr)
	configuration.registerInputs(flagSet)
	flagSet.BoolVar(&configuration.write, "w", false, "write result back to source files")
	flagSet.BoolVar(&configuration.check, "check", false, "exit 1 if any file is not formatted")

	if code, proceed := parseCommandFlags(flagSet, arguments); !proceed {
		return configuration, nil, code, false
	}
	if !configuration.validateTotalLimit(flagSet) || !configuration.validateFileLimit(flagSet) {
		return configuration, nil, exitUsage, false
	}
	if configuration.write && configuration.check {
		fmt.Fprintln(stderr, "periwinkle fmt: -w and --check cannot be combined")
		return configuration, nil, exitUsage, false
	}
	paths := flagSet.Args()
	if configuration.write && len(paths) == 0 {
		fmt.Fprintln(stderr, "periwinkle fmt: -w requires at least one file path")
		return configuration, nil, exitUsage, false
	}
	return configuration, paths, exitSuccess, true
}

// formatStdin formats bounded schema bytes read from stdin.
//
// Takes configuration (formatFlags) which supplies the effective limits and settings.
// Takes stdin (io.Reader) which supplies the source when no path is given.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stdin != nil && stdout != nil && stderr != nil claim=P-CLI-EXIT
func formatStdin(ctx context.Context,
	configuration formatFlags,
	stdin io.Reader,
	stdout, stderr io.Writer,
) int {
	source, err := readBounded(ctx, stdin, min(configuration.maxBytes, configuration.maxTotalBytes))
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle fmt: read stdin: %v\n", err)
		return classifyReadError(err)
	}
	formatted, err := periwinkle.FormatContext(ctx, source, schemaParseOptions(configuration.maxBytes)...)
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle fmt: %v\n", err)
		return exitFailure
	}
	if configuration.check {
		if !bytes.Equal(source, formatted) {
			if _, err := fmt.Fprintln(stdout, standardInputName); err != nil {
				fmt.Fprintf(stderr, writeStdoutFailureFormat, err)
				return exitInternal
			}
			return exitFailure
		}
		return exitSuccess
	}
	if _, err := stdout.Write(formatted); err != nil {
		fmt.Fprintf(stderr, writeStdoutFailureFormat, err)
		return exitInternal
	}
	return exitSuccess
}

// formatFiles formats schemas within a shared input budget.
//
// Invalid input marks the check as failed but leaves the remaining files to be formatted.
// An operational failure stops the run immediately.
//
// Takes configuration (formatFlags) which supplies the effective limits and settings.
// Takes paths ([]string) which lists the input paths.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stdout != nil && stderr != nil && len(paths) > 0 claim=P-CLI-EXIT
func formatFiles(ctx context.Context,
	configuration formatFlags,
	paths []string,
	stdout, stderr io.Writer,
) int {
	failed, unformatted := false, false
	for _, schemaPath := range paths {
		code, changed := formatOneFile(ctx, &configuration, schemaPath, stdout, stderr)
		switch code {
		case exitSuccess:
		case exitFailure:
			failed = true
		default:
			return code
		}
		if changed {
			unformatted = true
		}
	}
	if failed || configuration.check && unformatted {
		return exitFailure
	}
	return exitSuccess
}

// formatOneFile formats one schema within a single sandbox.
//
// Takes configuration (*formatFlags) which tracks the remaining input budget.
// Takes schemaPath (string) which identifies the schema file.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
// Returns bool which reports whether formatting changes the source.
//
//rocq:requires ctx != nil && configuration != nil && stdout != nil && stderr != nil claim=P-CLI-EXIT
func formatOneFile(ctx context.Context,
	configuration *formatFlags,
	schemaPath string,
	stdout, stderr io.Writer,
) (int, bool) {
	if ctx.Err() != nil {
		return exitInternal, false
	}
	mode := safedisk.ModeReadOnly
	if configuration.write {
		mode = safedisk.ModeReadWrite
	}
	sandbox, relativeName, err := openFileSandbox(configuration.rootDirectory, schemaPath, mode)
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle fmt: %s: %v\n", schemaPath, err)
		return classifyReadError(err), false
	}

	limit, readErr := limitWithinBudget(configuration.maxTotalBytes, configuration.maxBytes, schemaPath)
	var source []byte
	if readErr == nil {
		source, readErr = readFileInSandbox(sandbox, relativeName, limit)
	}
	configuration.maxTotalBytes -= int64(len(source))
	if readErr != nil {
		readErr = errors.Join(readErr, sandbox.Close())
		fmt.Fprintf(stderr, "periwinkle fmt: %s: %v\n", schemaPath, readErr)
		return classifyReadError(readErr), false
	}
	formatted, err := periwinkle.FormatContext(ctx, source, schemaParseOptions(configuration.maxBytes)...)
	if err != nil {
		closeErr := sandbox.Close()
		fmt.Fprintf(stderr, "periwinkle fmt: %s: %v\n", schemaPath, errors.Join(err, closeErr))
		if ctx.Err() != nil || closeErr != nil {
			return exitInternal, false
		}
		return exitFailure, false
	}
	target := formatTarget{
		sandbox:      sandbox,
		relativeName: relativeName,
		displayPath:  schemaPath,
	}
	code, changed := applyFormattedFile(ctx, *configuration, target, source, formatted, stdout, stderr)
	if closeErr := sandbox.Close(); closeErr != nil {
		fmt.Fprintf(stderr, "periwinkle fmt: close %s: %v\n", schemaPath, closeErr)
		if code == exitSuccess {
			return exitInternal, changed
		}
	}
	return code, changed
}

// applyFormattedFile outputs, checks, or atomically rewrites one formatted file.
//
// Takes configuration (formatFlags) which supplies the effective limits and settings.
// Takes target (formatTarget) which identifies the source and its sandbox.
// Takes original ([]byte) which supplies the unformatted source.
// Takes formatted ([]byte) which supplies the canonical schema bytes.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
// Returns bool which reports whether formatting changes the source.
//
//rocq:requires ctx != nil && stdout != nil && stderr != nil claim=P-CLI-EXIT
func applyFormattedFile(ctx context.Context,
	configuration formatFlags,
	target formatTarget,
	original, formatted []byte,
	stdout, stderr io.Writer,
) (int, bool) {
	if ctx.Err() != nil {
		return exitInternal, false
	}
	changed := !bytes.Equal(original, formatted)
	if configuration.check {
		if changed {
			if _, err := fmt.Fprintln(stdout, target.displayPath); err != nil {
				fmt.Fprintf(stderr, writeStdoutFailureFormat, err)
				return exitInternal, true
			}
		}
		return exitSuccess, changed
	}
	if configuration.write {
		if !changed {
			return exitSuccess, false
		}
		if err := rewriteFilePreservingMode(target.sandbox, target.relativeName, formatted); err != nil {
			fmt.Fprintf(stderr, "periwinkle fmt: write %s: %v\n", target.displayPath, err)
			return exitInternal, true
		}
		return exitSuccess, true
	}
	if _, err := stdout.Write(formatted); err != nil {
		fmt.Fprintf(stderr, writeStdoutFailureFormat, err)
		return exitInternal, changed
	}
	return exitSuccess, changed
}

// readBounded reads up to maxBytes from reader and fails if more bytes remain.
//
// Takes reader (io.Reader) which supplies the input stream.
// Takes maxBytes (int64) which bounds the input size in bytes.
//
// Returns []byte which contains the input bytes on success.
// Returns error which reports an invalid limit, oversized input, cancellation or a read
// error.
//
//rocq:requires ctx != nil && reader != nil claim=P-CLI-EXIT
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-CLI-EXIT
//rocq:ensures result.1 == nil ==> int64(len(result.0)) <= maxBytes claim=P-CLI-EXIT
//rocq:ensures maxBytes <= 0 ==> result.1 != nil claim=P-CLI-EXIT
func readBounded(ctx context.Context, reader io.Reader, maxBytes int64) ([]byte, error) {
	if maxBytes <= 0 || maxBytes >= math.MaxInt {
		return nil, fmt.Errorf("%w: invalid byte limit %d", errInputTooLarge, maxBytes)
	}
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if input, owned := reader.(processInput); owned {
		stop := context.AfterFunc(ctx, func() { input.interrupt(context.Cause(ctx)) })
		defer stop()
	}
	read := inputReader(func(buffer []byte) (int, error) {
		if err := context.Cause(ctx); err != nil {
			return 0, err
		}
		count, err := reader.Read(buffer)
		if count < 0 || count > len(buffer) {
			return 0, errors.Join(errInvalidReadCount, err)
		}
		return count, err
	})
	data, err := io.ReadAll(io.LimitReader(read, maxBytes+1))
	if cause := context.Cause(ctx); cause != nil && !errors.Is(err, cause) {
		return nil, errors.Join(err, cause)
	}
	if err != nil {
		return nil, err
	}
	if int64(len(data)) > maxBytes {
		return nil, fmt.Errorf("%w (%d bytes)", errInputTooLarge, maxBytes)
	}
	return data, nil
}
