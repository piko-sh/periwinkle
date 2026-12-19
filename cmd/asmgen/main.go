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
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/signal"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"piko.sh/asmgen"

	"piko.sh/periwinkle/cmd/asmgen/internal/wireasm"
	"piko.sh/periwinkle/cmd/asmgen/internal/zstdasm"
)

const (
	// errorFormat prefixes file system open and close errors with the command name.
	errorFormat = "cmd/asmgen: %w"

	// generatedHeader gives the generated assembly its licence and values statement.
	generatedHeader = `// Copyright 2026 PolitePixels Limited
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
// strip others of their rights and dignity.`

	// hostModulePath is the module path whose go.mod marks the repository root.
	hostModulePath = "piko.sh/periwinkle"

	// goModFile is the module declaration filename checked when locating the root.
	goModFile = "go.mod"

	// toolName identifies this generator in the generated-file marker and messages.
	toolName = "cmd/asmgen"

	// exitSuccess reports a clean generation or validation run.
	exitSuccess = 0

	// exitFailure reports stale assembly, a missing module root or a failed run.
	exitFailure = 1

	// exitUsage reports invalid command-line flags or positional arguments.
	exitUsage = 2
)

var (
	// errModuleRootNotFound is returned when no ancestor directory holds the host go.mod.
	errModuleRootNotFound = errors.New("cmd/asmgen: module root not found")

	// errValidationMismatch is returned when -validate detects stale assembly files.
	errValidationMismatch = errors.New("cmd/asmgen: generated assembly differs from files on disk")

	// errPositional reports an unexpected positional argument.
	errPositional = errors.New("cmd/asmgen: unexpected positional arguments")
)

// main parses flags and writes or validates the assembly for packages wire and zstd,
// stopping on an interrupt.
func main() {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	code := run(ctx, os.Args[1:], os.Stdout, os.Stderr)
	stop()
	os.Exit(code)
}

// run parses command-line flags and generates or validates all assembly files.
//
// Takes arguments ([]string) which are the command-line flags after the program name.
// Takes stdout (io.Writer) which receives status lines.
// Takes stderr (io.Writer) which receives diagnostics and mismatch reports.
//
// Returns int which is the process exit code.
func run(ctx context.Context, arguments []string, stdout io.Writer, stderr io.Writer) int {
	flags := flag.NewFlagSet(toolName, flag.ContinueOnError)
	flags.SetOutput(stderr)
	validate := flags.Bool("validate", false, "compare generated output against files on disk without writing")
	root := flags.String("root", "", "repository root directory to generate into or validate against; when empty, locate go.mod above the working directory")
	if err := flags.Parse(arguments); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return exitSuccess
		}
		return exitUsage
	}
	if flags.NArg() > 0 {
		_, _ = fmt.Fprintf(stderr, "%v: %q\n", errPositional, flags.Args())
		return exitUsage
	}

	targetRoot, err := resolveRoot(*root)
	if err != nil {
		_, _ = fmt.Fprintf(stderr, "%v\n", err)
		return exitFailure
	}
	if *validate {
		err = validateRepository(ctx, targetRoot, stdout, stderr)
	} else {
		err = generateRepository(ctx, targetRoot, stdout)
	}
	if err != nil {
		_, _ = fmt.Fprintf(stderr, "%v\n", err)
		return exitFailure
	}
	return exitSuccess
}

// resolveRoot returns root when set, or walks up from the working directory to find the
// repository's go.mod.
//
// Takes root (string) which is the explicit -root flag value, or empty to auto-detect.
//
// Returns string which is the resolved repository root path.
// Returns error when the working directory or module root cannot be found.
func resolveRoot(root string) (string, error) {
	if root != "" {
		return root, nil
	}
	workingDirectory, err := os.Getwd()
	if err != nil {
		return "", fmt.Errorf("cmd/asmgen: reading working directory: %w", err)
	}
	return findModuleRoot(workingDirectory)
}

// generateRepository writes every generated assembly file beneath root.
//
// Takes root (string) which is the repository root path.
// Takes stdout (io.Writer) which receives the completion message.
//
// Returns error which reports cancellation or a failure to open, generate, write or close
// the output.
func generateRepository(ctx context.Context, root string, stdout io.Writer) (err error) {
	fileSystem, err := asmgen.NewDiskFileSystem(root)
	if err != nil {
		return fmt.Errorf(errorFormat, err)
	}
	defer func() {
		if closeErr := fileSystem.Close(); closeErr != nil {
			err = errors.Join(err, fmt.Errorf(errorFormat, closeErr))
		}
	}()

	options := assemblyOptions()
	if err := asmgen.GenerateFiles(ctx, fileSystem, wireasm.Architectures(), wireasm.FileGroups(), nil, nil, options...); err != nil {
		return fmt.Errorf("cmd/asmgen: generating wire assembly: %w", err)
	}
	if err := asmgen.GenerateFiles(ctx, fileSystem, zstdasm.Architectures(), zstdasm.FileGroups(), nil, nil, options...); err != nil {
		return fmt.Errorf("cmd/asmgen: generating zstd assembly: %w", err)
	}
	_, _ = fmt.Fprintln(stdout, "generated all wire and zstd assembly files")
	return nil
}

// validateRepository compares freshly rendered assembly against the files beneath root.
//
// Takes root (string) which is the repository root path.
// Takes stdout (io.Writer) which receives confirmation when all files match.
// Takes stderr (io.Writer) which receives each file mismatch.
//
// Returns error which reports cancellation, a validation failure or a file mismatch.
func validateRepository(ctx context.Context, root string, stdout io.Writer, stderr io.Writer) (err error) {
	fileSystem, err := asmgen.NewReadOnlyDiskFileSystem(root)
	if err != nil {
		return fmt.Errorf(errorFormat, err)
	}
	defer func() {
		if closeErr := fileSystem.Close(); closeErr != nil {
			err = errors.Join(err, fmt.Errorf(errorFormat, closeErr))
		}
	}()

	options := assemblyOptions()
	wireMismatches, err := asmgen.GenerateAndValidate(ctx, fileSystem, wireasm.Architectures(), wireasm.FileGroups(), nil, nil, options...)
	if err != nil {
		return fmt.Errorf("cmd/asmgen: validating wire assembly: %w", err)
	}
	zstdMismatches, err := asmgen.GenerateAndValidate(ctx, fileSystem, zstdasm.Architectures(), zstdasm.FileGroups(), nil, nil, options...)
	if err != nil {
		return fmt.Errorf("cmd/asmgen: validating zstd assembly: %w", err)
	}

	mismatches := slices.Concat(wireMismatches, zstdMismatches)
	if len(mismatches) == 0 {
		_, _ = fmt.Fprintln(stdout, "all generated assembly files match files on disk")
		return nil
	}
	for _, mismatch := range mismatches {
		_, _ = fmt.Fprintf(stderr, "mismatch in %s at line %d:\n  on disk:   %q\n  generated: %q\n",
			mismatch.File, mismatch.Line, mismatch.OnDisk, mismatch.Generated)
	}
	return fmt.Errorf("%w: %d file(s)", errValidationMismatch, len(mismatches))
}

// assemblyOptions sets the generated file marker and licence header.
//
// Returns []asmgen.Option which identifies the generator and sets the header text.
func assemblyOptions() []asmgen.Option {
	return []asmgen.Option{
		asmgen.WithGeneratedByTool(toolName),
		asmgen.WithFileHeader(generatedHeader),
	}
}

// findModuleRoot walks up from start to the directory whose go.mod declares the
// Periwinkle root module.
//
// Takes start (string) which is the directory to begin from.
//
// Returns string which is the repository root.
// Returns error when no ancestor holds the host go.mod or reading fails.
func findModuleRoot(start string) (string, error) {
	directory, err := filepath.Abs(start)
	if err != nil {
		return "", fmt.Errorf("cmd/asmgen: resolving %q: %w", start, err)
	}
	for {
		found, err := declaresHostModule(directory)
		if err != nil {
			return "", err
		}
		if found {
			return directory, nil
		}
		parent := filepath.Dir(directory)
		if parent == directory {
			return "", fmt.Errorf("%w: no %s declaring %s above %q", errModuleRootNotFound, goModFile, hostModulePath, start)
		}
		directory = parent
	}
}

// declaresHostModule reports whether directory holds a go.mod declaring hostModulePath.
//
// Takes directory (string) which is the candidate directory.
//
// Returns bool which is true when directory/go.mod declares the host module.
// Returns error when the directory or its go.mod exists but cannot be read.
func declaresHostModule(directory string) (found bool, err error) {
	root, err := os.OpenRoot(directory)
	if err != nil {
		return false, fmt.Errorf("cmd/asmgen: opening %q: %w", directory, err)
	}
	defer func() {
		if closeErr := root.Close(); closeErr != nil {
			err = errors.Join(err, fmt.Errorf("cmd/asmgen: closing %q: %w", directory, closeErr))
		}
	}()
	data, err := root.ReadFile(goModFile)
	if errors.Is(err, fs.ErrNotExist) {
		return false, nil
	}
	if err != nil {
		return false, fmt.Errorf("cmd/asmgen: reading %s in %q: %w", goModFile, directory, err)
	}
	declared, ok := modulePath(data)
	return ok && declared == hostModulePath, nil
}

// modulePath returns the module path declared by go.mod content, skipping blank lines and
// comments before the module directive.
//
// Takes data ([]byte) which is the go.mod content.
//
// Returns string which is the declared module path.
// Returns bool which is false when no module directive is found.
func modulePath(data []byte) (string, bool) {
	for line := range strings.Lines(string(data)) {
		line = strings.TrimSpace(line)
		if line == "" || strings.HasPrefix(line, "//") {
			continue
		}
		rest, ok := strings.CutPrefix(line, "module")
		if !ok || rest == "" || (rest[0] != ' ' && rest[0] != '\t') {
			return "", false
		}
		path, _, _ := strings.Cut(strings.TrimSpace(rest), "//")
		path = strings.TrimSpace(path)
		if unquoted, err := strconv.Unquote(path); err == nil {
			path = unquoted
		}
		return path, path != ""
	}
	return "", false
}
