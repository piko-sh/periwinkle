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
	"math/bits"
	"strings"

	"piko.sh/safedisk"

	"piko.sh/periwinkle"
)

const (
	// generatedBaseOptions counts the fixed options before surface overrides.
	generatedBaseOptions = 7

	// generateErrorFormat reports a generate failure with the command prefix.
	generateErrorFormat = "periwinkle generate: %v\n"

	// flagEmitPartialViews names the partial views CLI flag.
	flagEmitPartialViews = "emit-partial-views"

	// flagEmitTrustedView names the trusted root view CLI flag.
	flagEmitTrustedView = "emit-trusted-view"

	// flagEmitEncoder names the encoder CLI flag.
	flagEmitEncoder = "emit-encoder"

	// flagEmitBuilder names the builder CLI flag.
	flagEmitBuilder = "emit-builder"

	// flagEmitViews names the views CLI flag.
	flagEmitViews = "emit-views"

	// flagEmitDecode names the boolean decode CLI flag.
	flagEmitDecode = "emit-decode"

	// flagEmitDecodeMode names the decode mode CLI flag.
	flagEmitDecodeMode = "emit-decode-mode"

	// flagEmitSaltedIdentity names the salted identity CLI flag.
	flagEmitSaltedIdentity = "emit-salted-identity"

	// flagEmitVerifyOnEncode names the encode-time verification CLI flag.
	flagEmitVerifyOnEncode = "emit-verify-on-encode"

	// flagAccessors names the optional accessors CLI flag.
	flagAccessors = "accessors"
)

// generateSurfaceMask tracks which surface flags were explicitly passed on the CLI.
type generateSurfaceMask uint16

const (
	// explicitPartialViews records an explicit --emit-partial-views flag.
	explicitPartialViews generateSurfaceMask = 1 << iota

	// explicitTrustedView records an explicit --emit-trusted-view flag.
	explicitTrustedView

	// explicitEncoder records an explicit --emit-encoder flag.
	explicitEncoder

	// explicitBuilder records an explicit --emit-builder flag.
	explicitBuilder

	// explicitViews records an explicit --emit-views flag.
	explicitViews

	// explicitDecode records an explicit --emit-decode flag.
	explicitDecode

	// explicitDecodeMode records an explicit --emit-decode-mode flag.
	explicitDecodeMode

	// explicitSaltedIdentity records an explicit --emit-salted-identity flag.
	explicitSaltedIdentity

	// explicitVerifyOnEncode records an explicit --emit-verify-on-encode flag.
	explicitVerifyOnEncode

	// explicitAccessors records an explicit --accessors flag.
	explicitAccessors

	// explicitSurfaceLimit is one bit past the last surface flag. Keep it last so that every
	// flag above stays below it.
	explicitSurfaceLimit
)

// existingState classifies an existing output file during --check or --diff.
type existingState uint8

const (
	// existingCurrent marks a file whose bytes match the generated output.
	existingCurrent existingState = iota

	// existingMissing marks a file that does not exist.
	existingMissing

	// existingStale marks a file whose bytes differ from the generated output.
	existingStale

	// existingOversized marks a stale file too large to read within the limits.
	existingOversized

	// existingStateCount sizes tables indexed by existingState.
	existingStateCount
)

var (
	// errEmptyAccessorItem reports an empty item in the --accessors list.
	errEmptyAccessorItem = errors.New("empty item in --accessors")

	// errUnknownAccessorFamily reports an unrecognised name in --accessors.
	errUnknownAccessorFamily = errors.New("unknown accessor family")

	// errUnknownDecodeMode reports an unrecognised value in --emit-decode-mode.
	errUnknownDecodeMode = errors.New("unknown decode mode")

	// existingStateLabels names each stale state in --check output.
	existingStateLabels = [existingStateCount]string{
		existingCurrent:   "current",
		existingMissing:   "missing",
		existingStale:     "stale",
		existingOversized: "stale (existing file exceeds the read limit)",
	}
)

// generateFlags holds parsed flags for the generate subcommand.
type generateFlags struct {
	// outputDirectory names the directory containing generated files.
	outputDirectory string

	// prefix overrides the generated filename prefix when set.
	prefix string

	// inputs holds the schema and lineage input limits.
	inputs lineageOptions

	// maxGeneratedFileBytes limits each generated file in bytes.
	maxGeneratedFileBytes int

	// maxGeneratedTotalBytes caps the combined size of generated files in bytes.
	maxGeneratedTotalBytes int

	// explicitSurface marks surface flags explicitly supplied on the command line.
	explicitSurface generateSurfaceMask

	// accessors lists the optional accessor families to generate.
	accessors periwinkle.AccessorSet

	// decodeMode selects none, root or full owned decoding.
	decodeMode periwinkle.DecodeMode

	// check requests a comparison without writing files.
	check bool

	// diff requests a unified diff for stale output.
	diff bool

	// emitTests requests generated Go tests.
	emitTests bool

	// emitJSONInspect requests JSON inspection helpers.
	emitJSONInspect bool

	// emitDigest requests logical value digest functions.
	emitDigest bool

	// emitPartialViews requests section and directory views.
	emitPartialViews bool

	// emitTrustedView requests TrustedView and Open<Root>Trusted.
	emitTrustedView bool

	// emitEncoder requests the encoder and Encode entry points.
	emitEncoder bool

	// emitBuilder requests the arena builder.
	emitBuilder bool

	// emitViews requests all views and their openers.
	emitViews bool

	// emitDecode requests Decode, DecodeInto and the reusable decoder.
	emitDecode bool

	// emitSaltedIdentity requests Identity, *WithIdentity and embedded AST literals.
	emitSaltedIdentity bool

	// emitVerifyOnEncode requests encoder-side verification under Limits.
	emitVerifyOnEncode bool

	// lineage selects directory-based revision processing.
	lineage bool
}

// generateOptions applies the remaining output budget to a generation request.
//
// Takes remaining (int) which limits the remaining byte count.
//
// Returns []periwinkle.GenerateOption which configures generation within the remaining
// budget.
//
//rocq:requires remaining > 0 claim=P-CLI-EXIT
func (f generateFlags) generateOptions(remaining int) []periwinkle.GenerateOption {
	mask := f.explicitSurface & (explicitSurfaceLimit - 1)
	if mask&explicitDecodeMode != 0 {
		mask &^= explicitDecode
	}
	options := make([]periwinkle.GenerateOption, 0, generatedBaseOptions+bits.OnesCount16(uint16(mask)))
	options = append(options,
		periwinkle.WithMaxGeneratedFileBytes(f.maxGeneratedFileBytes),
		periwinkle.WithMaxGeneratedTotalBytes(remaining),
		periwinkle.WithEmitTests(f.emitTests),
		periwinkle.WithEmitJSONInspect(f.emitJSONInspect),
		periwinkle.WithEmitDigest(f.emitDigest),
		periwinkle.WithPackageOverride(f.inputs.packageName),
		periwinkle.WithFilePrefix(f.prefix),
	)
	return f.appendSurfaceOptions(options, mask)
}

// appendSurfaceOptions appends only the surface overrides explicitly passed on the CLI so
// defaults from a schema's emit block remain intact when flags are omitted.
//
// Takes options ([]periwinkle.GenerateOption) which holds the base generation options.
// Takes mask (generateSurfaceMask) which selects one bit per emitted option.
//
// Returns []periwinkle.GenerateOption which includes any explicit CLI surface overrides.
//
//rocq:requires mask < explicitSurfaceLimit claim=P-CLI-EXIT
//rocq:requires (mask & explicitDecodeMode) == 0 || (mask & explicitDecode) == 0 claim=P-CLI-EXIT
func (f generateFlags) appendSurfaceOptions(options []periwinkle.GenerateOption, mask generateSurfaceMask) []periwinkle.GenerateOption {
	if mask&explicitPartialViews != 0 {
		options = append(options, periwinkle.WithEmitPartialViews(f.emitPartialViews))
	}
	if mask&explicitTrustedView != 0 {
		options = append(options, periwinkle.WithEmitTrustedView(f.emitTrustedView))
	}
	if mask&explicitEncoder != 0 {
		options = append(options, periwinkle.WithEmitEncoder(f.emitEncoder))
	}
	if mask&explicitBuilder != 0 {
		options = append(options, periwinkle.WithEmitBuilder(f.emitBuilder))
	}
	if mask&explicitViews != 0 {
		options = append(options, periwinkle.WithEmitViews(f.emitViews))
	}
	if mask&explicitDecodeMode != 0 {
		options = append(options, periwinkle.WithDecodeMode(f.decodeMode))
	} else if mask&explicitDecode != 0 {
		options = append(options, periwinkle.WithEmitDecode(f.emitDecode))
	}
	if mask&explicitSaltedIdentity != 0 {
		options = append(options, periwinkle.WithEmitSaltedIdentity(f.emitSaltedIdentity))
	}
	if mask&explicitVerifyOnEncode != 0 {
		options = append(options, periwinkle.WithEmitVerifyOnEncode(f.emitVerifyOnEncode))
	}
	if mask&explicitAccessors != 0 {
		options = append(options, periwinkle.WithAccessors(f.accessors))
	}
	return options
}

// classifyGenerationError distinguishes incompatible flags, invalid schemas and budget
// failures. An invalid filename prefix is a usage error when --prefix set it and a schema
// diagnostic when it comes from the schema name.
//
// Takes err (error) which supplies the error to classify.
//
// Returns int which gives the command exit status.
//
//rocq:ensures result == exitUsage || result == exitFailure || result == exitInternal claim=P-CLI-EXIT
//rocq:ensures err == nil ==> result == exitInternal claim=P-CLI-EXIT
func (f generateFlags) classifyGenerationError(err error) int {
	if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
		return exitInternal
	}
	if errors.Is(err, periwinkle.ErrIncompatibleGenerateOptions) {
		return exitUsage
	}
	if errors.Is(err, periwinkle.ErrInvalidPath) && f.prefix != "" {
		return exitUsage
	}
	if errors.Is(err, periwinkle.ErrVetFailed) || errors.Is(err, periwinkle.ErrGeneratedOutputLimit) || errors.Is(err, periwinkle.ErrInvalidPath) {
		return exitFailure
	}
	return exitInternal
}

// reportGenerationError reports the failure of a single schema or lineage.
//
// A vet error prints its own diagnostics. Any other error prints with the input path.
//
// Takes path (string) which names the schema file or lineage directory.
// Takes err (error) which gives the failure to report.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil && err != nil claim=P-CLI-EXIT
//rocq:ensures result == exitUsage || result == exitFailure || result == exitInternal claim=P-CLI-EXIT
func (f generateFlags) reportGenerationError(ctx context.Context, path string, err error, stderr io.Writer) int {
	if vetErr, ok := errors.AsType[*periwinkle.VetError](err); ok && vetErr != nil {
		printDiagnostics(ctx, vetErr.Diagnostics, stderr)
		if ctx.Err() != nil {
			return exitInternal
		}
		return exitFailure
	}
	fmt.Fprintf(stderr, "periwinkle generate: %s: %v\n", path, err)
	if ctx.Err() != nil {
		return exitInternal
	}
	return f.classifyGenerationError(err)
}

// runGenerate handles `periwinkle generate`.
//
// Takes arguments ([]string) which lists the command arguments.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stdout != nil && stderr != nil claim=P-CLI-EXIT
//rocq:ensures exitSuccess <= result && result <= exitInternal claim=P-CLI-EXIT
func runGenerate(ctx context.Context, arguments []string, stdout, stderr io.Writer) int {
	configuration, fileArguments, code, proceed := parseGenerateFlags(arguments, stderr)
	if !proceed {
		return code
	}
	if configuration.lineage {
		if len(fileArguments) != 1 {
			fmt.Fprintln(stderr, "periwinkle generate: --lineage expects exactly one directory path")
			return exitUsage
		}
		return runGenerateLineage(ctx, configuration, fileArguments[0], stdout, stderr)
	}
	directoryCount, statErr := countDirectoryPaths(ctx, configuration.inputs.rootDirectory, fileArguments)
	if statErr != nil {
		fmt.Fprintf(stderr, generateErrorFormat, statErr)
		return classifyReadError(statErr)
	}
	if directoryCount == 1 && len(fileArguments) == 1 {
		return runGenerateLineage(ctx, configuration, fileArguments[0], stdout, stderr)
	}
	if directoryCount > 0 {
		fmt.Fprintln(stderr, "periwinkle generate: cannot mix directories and schema files")
		return exitUsage
	}

	generated, generateCode := buildGeneratedFiles(ctx, configuration, fileArguments, stderr)
	if generateCode != exitSuccess {
		return generateCode
	}
	return publishGeneratedFiles(ctx, configuration, generated, stdout, stderr)
}

// publishGeneratedFiles checks, compares or writes a complete generation result.
//
// Takes configuration (generateFlags) which selects the output directory and operation.
// Takes files ([]periwinkle.GeneratedFile) which contains all generated files.
// Takes stdout (io.Writer) which receives unified diffs.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil && (!configuration.diff || stdout != nil) claim=P-CLI-EXIT
func publishGeneratedFiles(
	ctx context.Context,
	configuration generateFlags,
	files []periwinkle.GeneratedFile,
	stdout, stderr io.Writer,
) int {
	if configuration.check || configuration.diff {
		return verifyGeneratedFiles(ctx, configuration, files, stdout, stderr)
	}
	return writeGeneratedFiles(ctx, configuration.inputs.rootDirectory, configuration.outputDirectory, files, stderr)
}

// parseGenerateFlags parses CLI flags and validates arguments for generate.
//
// Takes arguments ([]string) which lists the command arguments.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns generateFlags which holds the parsed generation settings.
// Returns []string which lists the remaining input paths.
// Returns int which gives the exit status when the command stops.
// Returns bool which reports whether the command should run.
//
//rocq:requires stderr != nil claim=P-CLI-EXIT
//rocq:ensures result.2 == exitSuccess || result.2 == exitUsage claim=P-CLI-EXIT
//rocq:ensures result.3 ==> result.2 == exitSuccess claim=P-CLI-EXIT
//rocq:generator []string generateParsedOperands
func parseGenerateFlags(arguments []string, stderr io.Writer) (generateFlags, []string, int, bool) {
	var configuration generateFlags
	flagSet := flag.NewFlagSet("generate", flag.ContinueOnError)
	flagSet.SetOutput(stderr)
	flagSet.StringVar(&configuration.outputDirectory, "out", ".", "output directory")
	flagSet.BoolVar(&configuration.check, "check", false, "check existing files without writing")
	flagSet.BoolVar(&configuration.diff, "diff", false, "print unified diff of stale files")
	flagSet.BoolVar(&configuration.emitTests, "emit-tests", false, "generate Go tests for the schema")
	flagSet.BoolVar(&configuration.emitJSONInspect, "emit-json-inspect", false, "generate JSON inspection helpers")
	flagSet.BoolVar(&configuration.emitDigest, "emit-digest", false, "generate logical value digest functions (pwkd1-sha256) in <prefix>_digest_pwk.go")
	flagSet.BoolVar(&configuration.emitPartialViews, flagEmitPartialViews, true, "generate section and directory views (and trusted views unless --emit-trusted-view is set)")
	flagSet.BoolVar(&configuration.emitTrustedView, flagEmitTrustedView, true, "generate TrustedView and Open<Root>Trusted independently of partial views")
	flagSet.BoolVar(&configuration.emitEncoder, flagEmitEncoder, true, "generate the encoder and Encode entry points")
	flagSet.BoolVar(&configuration.emitBuilder, flagEmitBuilder, true, "generate the reusable arena builder")
	flagSet.BoolVar(&configuration.emitViews, flagEmitViews, true, "generate views, Open entry points, decoding and partial views")
	flagSet.BoolVar(&configuration.emitDecode, flagEmitDecode, true, "generate Decode, DecodeInto and the reusable decoder")
	decodeMode := flagSet.String(flagEmitDecodeMode, "full", "owned decoding surface: full, root or none")
	flagSet.BoolVar(&configuration.emitSaltedIdentity, flagEmitSaltedIdentity, true, "generate Identity, *WithIdentity entry points and embedded canonical AST literals")
	flagSet.BoolVar(&configuration.emitVerifyOnEncode, flagEmitVerifyOnEncode, true, "verify encoded frames when EncodeOptions.Limits is set; disabling with --emit-views=false omits the verifier")
	accessors := flagSet.String(flagAccessors, "all", "optional view accessors: all, none, or a comma-separated list of pinned, bytes, reference, iter and counts; "+
		"counts adds <Record>Count and <Record><Field>ElementCount to root views, and vet rejects a root field with one of those names")
	flagSet.StringVar(&configuration.prefix, "prefix", "", "override generated filename prefix")
	registerLineageFlags(flagSet, &configuration.lineage, &configuration.inputs)
	flagSet.IntVar(&configuration.maxGeneratedFileBytes, "max-generated-file-bytes", periwinkle.DefaultMaxGeneratedFileBytes, "maximum bytes in one generated file")
	flagSet.IntVar(&configuration.maxGeneratedTotalBytes, "max-generated-total-bytes", periwinkle.DefaultMaxGeneratedTotalBytes, "maximum total generated bytes")

	if code, proceed := parseCommandFlags(flagSet, arguments); !proceed {
		return configuration, nil, code, false
	}
	configuration.explicitSurface = collectExplicitSurfaceFlags(flagSet)
	if !configuration.inputs.validate(flagSet) {
		return configuration, nil, exitUsage, false
	}
	if !validateGenerateSurfaceFlags(&configuration, *accessors, *decodeMode, stderr) {
		return configuration, nil, exitUsage, false
	}
	if configuration.maxGeneratedFileBytes <= 0 || configuration.maxGeneratedFileBytes == math.MaxInt || configuration.maxGeneratedTotalBytes <= 0 {
		fmt.Fprintln(stderr, "periwinkle generate: invalid generated output byte limit")
		return configuration, nil, exitUsage, false
	}
	paths := flagSet.Args()
	if len(paths) == 0 {
		fmt.Fprintln(stderr, "periwinkle generate: at least one schema file or lineage directory is required")
		return configuration, nil, exitUsage, false
	}
	return configuration, paths, exitSuccess, true
}

// collectExplicitSurfaceFlags records which surface flags were explicitly supplied on the
// command line.
//
// Takes flagSet (*flag.FlagSet) which holds the parsed command flags.
//
// Returns generateSurfaceMask which marks each explicitly supplied surface flag.
//
//rocq:requires flagSet != nil claim=P-CLI-EXIT
//rocq:ensures result < explicitSurfaceLimit claim=P-CLI-EXIT
func collectExplicitSurfaceFlags(flagSet *flag.FlagSet) generateSurfaceMask {
	var mask generateSurfaceMask
	flagSet.Visit(func(visited *flag.Flag) {
		switch visited.Name {
		case flagEmitPartialViews:
			mask |= explicitPartialViews
		case flagEmitTrustedView:
			mask |= explicitTrustedView
		case flagEmitEncoder:
			mask |= explicitEncoder
		case flagEmitBuilder:
			mask |= explicitBuilder
		case flagEmitViews:
			mask |= explicitViews
		case flagEmitDecode:
			mask |= explicitDecode
		case flagEmitDecodeMode:
			mask |= explicitDecodeMode
		case flagEmitSaltedIdentity:
			mask |= explicitSaltedIdentity
		case flagEmitVerifyOnEncode:
			mask |= explicitVerifyOnEncode
		case flagAccessors:
			mask |= explicitAccessors
		}
	})
	return mask
}

// validateGenerateSurfaceFlags parses --accessors and --emit-decode-mode and checks for
// conflicting decode flags.
//
// Takes configuration (*generateFlags) which receives the parsed accessor set and decode
// mode.
// Takes accessorsValue (string) which supplies the raw --accessors value.
// Takes decodeModeValue (string) which supplies the raw --emit-decode-mode value.
// Takes stderr (io.Writer) which receives usage diagnostics.
//
// Returns bool which reports whether the surface flags are valid.
//
//rocq:requires configuration != nil && stderr != nil claim=P-CLI-EXIT
//rocq:ensures result ==> configuration.accessors <= periwinkle.AccessorsAll && configuration.decodeMode != periwinkle.DecodeModeDefault claim=P-CLI-EXIT
//rocq:generator params=accessorsValue,decodeModeValue generateSurfacePair
func validateGenerateSurfaceFlags(
	configuration *generateFlags,
	accessorsValue, decodeModeValue string,
	stderr io.Writer,
) bool {
	parsedAccessors, accessorsErr := parseAccessors(accessorsValue)
	if accessorsErr != nil {
		fmt.Fprintf(stderr, generateErrorFormat, accessorsErr)
		return false
	}
	configuration.accessors = parsedAccessors
	parsedDecodeMode, decodeModeErr := parseDecodeMode(decodeModeValue)
	if decodeModeErr != nil {
		fmt.Fprintf(stderr, generateErrorFormat, decodeModeErr)
		return false
	}
	configuration.decodeMode = parsedDecodeMode
	bothDecodeFlags := configuration.explicitSurface&(explicitDecode|explicitDecodeMode) == (explicitDecode | explicitDecodeMode)
	if bothDecodeFlags && ((!configuration.emitDecode && parsedDecodeMode != periwinkle.DecodeModeNone) || (configuration.emitDecode && parsedDecodeMode == periwinkle.DecodeModeNone)) {
		fmt.Fprintln(stderr, "periwinkle generate: conflicting --emit-decode and --emit-decode-mode flags")
		return false
	}
	return true
}

// parseDecodeMode parses the --emit-decode-mode flag value.
//
// Takes value (string) which selects "full", "root" or "none".
//
// Returns periwinkle.DecodeMode which gives the parsed decode mode.
// Returns error which wraps errUnknownDecodeMode for an unknown value.
//
//rocq:ensures result.1 != nil ==> result.0 == 0 claim=P-CLI-EXIT
//rocq:ensures result.1 == nil ==> result.0 == periwinkle.DecodeModeFull || result.0 == periwinkle.DecodeModeRoot || result.0 == periwinkle.DecodeModeNone claim=P-CLI-EXIT
//rocq:ensures value == "" ==> result.1 != nil claim=P-CLI-EXIT
func parseDecodeMode(value string) (periwinkle.DecodeMode, error) {
	switch strings.TrimSpace(value) {
	case "full":
		return periwinkle.DecodeModeFull, nil
	case "root":
		return periwinkle.DecodeModeRoot, nil
	case "none":
		return periwinkle.DecodeModeNone, nil
	default:
		return 0, fmt.Errorf("%w %q in --emit-decode-mode; expected full, root or none", errUnknownDecodeMode, value)
	}
}

// parseAccessors selects accessor families from the --accessors flag.
//
// Takes value (string) which selects "all", "none" or a comma-separated list of pinned,
// bytes, reference, iter and counts. An empty value selects no families.
//
// Returns periwinkle.AccessorSet which lists the selected accessor families.
// Returns error which wraps errEmptyAccessorItem for an empty item or
// errUnknownAccessorFamily for an unknown family.
//
//rocq:ensures result.1 != nil ==> result.0 == 0 claim=P-CLI-EXIT
//rocq:ensures result.0 <= periwinkle.AccessorsAll claim=P-CLI-EXIT
//rocq:ensures value == "" ==> result.1 == nil && result.0 == 0 claim=P-CLI-EXIT
func parseAccessors(value string) (periwinkle.AccessorSet, error) {
	switch strings.TrimSpace(value) {
	case "all":
		return periwinkle.AccessorsAll, nil
	case "none", "":
		return 0, nil
	}
	var accessors periwinkle.AccessorSet
	position := 0
	for item := range strings.SplitSeq(value, ",") {
		position++
		name := strings.TrimSpace(item)
		switch name {
		case "pinned":
			accessors |= periwinkle.AccessorPinned
		case "bytes":
			accessors |= periwinkle.AccessorBytes
		case "reference":
			accessors |= periwinkle.AccessorReference
		case "iter":
			accessors |= periwinkle.AccessorIter
		case "counts":
			accessors |= periwinkle.AccessorCounts
		case "":
			return 0, fmt.Errorf("%w: item %d of %q; remove the extra comma", errEmptyAccessorItem, position, value)
		default:
			return 0, fmt.Errorf("%w %q in --accessors", errUnknownAccessorFamily, name)
		}
	}
	return accessors, nil
}

// buildGeneratedFiles parses, vets, and generates code in memory for each schema.
//
// Takes configuration (generateFlags) which supplies the effective limits and settings.
// Takes paths ([]string) which lists the input paths.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns []periwinkle.GeneratedFile which lists outputs with unique relative paths.
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil claim=P-CLI-EXIT
func buildGeneratedFiles(ctx context.Context,
	configuration generateFlags,
	paths []string,
	stderr io.Writer,
) ([]periwinkle.GeneratedFile, int) {
	remainingOutput := configuration.maxGeneratedTotalBytes
	var allFiles []periwinkle.GeneratedFile
	seenNames := make(map[string]struct{}, len(paths))

	for _, schemaPath := range paths {
		parsed, code := loadSchema(ctx, "generate", configuration.inputs.rootDirectory, schemaPath, configuration.inputs.maxBytes, &configuration.inputs.maxTotalBytes, stderr)
		if code != exitSuccess {
			return nil, code
		}
		if remainingOutput <= 0 {
			fmt.Fprintf(stderr, generateErrorFormat, periwinkle.ErrGeneratedOutputLimit)
			return nil, exitFailure
		}
		result, err := periwinkle.GenerateWithDiagnosticsContext(ctx, parsed, configuration.generateOptions(remainingOutput)...)
		if err != nil {
			return nil, configuration.reportGenerationError(ctx, schemaPath, err, stderr)
		}
		printDiagnostics(ctx, result.Diagnostics, stderr)
		if ctx.Err() != nil {
			return nil, exitInternal
		}
		files := result.Files
		for index := range files {
			name := files[index].Name
			if _, exists := seenNames[name]; exists {
				fmt.Fprintf(stderr, "periwinkle generate: duplicate output file %q\n", name)
				return nil, exitFailure
			}
			seenNames[name] = struct{}{}
			remainingOutput -= len(files[index].Content)
			allFiles = append(allFiles, files[index])
		}
	}
	if ctx.Err() != nil {
		return nil, exitInternal
	}
	return allFiles, exitSuccess
}

// verifyGeneratedFilesLoop compares each generated file with the output under sandbox and
// reports every stale or missing file.
//
// Takes configuration (generateFlags) which supplies the read limits and the diff choice.
// Takes sandbox (safedisk.Sandbox) which controls file access, or is nil when the output
// directory is missing.
// Takes files ([]periwinkle.GeneratedFile) which lists the generated files.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns bool which reports whether any file checked so far is stale or missing.
// Returns error which reports cancellation, a read failure or an output failure.
func verifyGeneratedFilesLoop(
	ctx context.Context,
	configuration generateFlags,
	sandbox safedisk.Sandbox,
	files []periwinkle.GeneratedFile,
	stdout, stderr io.Writer,
) (bool, error) {
	remaining := int64(configuration.maxGeneratedTotalBytes)
	stale := false
	for index := range files {
		if err := context.Cause(ctx); err != nil {
			return stale, err
		}
		file := files[index]
		existing, state, readErr := readExistingForCheck(sandbox, file, configuration.diff, &remaining, int64(configuration.maxGeneratedFileBytes))
		if readErr != nil {
			return stale, fmt.Errorf("read %s: %w", file.Name, readErr)
		}
		if state == existingCurrent {
			continue
		}
		stale = true
		if err := reportStaleFile(ctx, configuration, file, existing, state, stdout, stderr); err != nil {
			return stale, err
		}
	}
	return stale, nil
}

// verifyGeneratedFiles compares generated bytes with existing output files.
//
// Every stale or missing file is reported, including an existing file too large to read
// within the limits.
//
// Takes configuration (generateFlags) which supplies the effective limits and settings.
// Takes files ([]periwinkle.GeneratedFile) which lists the generated files.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil && (!configuration.diff || stdout != nil) claim=P-CLI-EXIT
func verifyGeneratedFiles(ctx context.Context,
	configuration generateFlags,
	files []periwinkle.GeneratedFile,
	stdout, stderr io.Writer,
) int {
	if ctx.Err() != nil {
		return exitInternal
	}
	if err := periwinkle.ValidateOutputPaths(ctx, files); err != nil {
		fmt.Fprintf(stderr, "periwinkle generate: %v\n", err)
		return classifyReadError(err)
	}
	sandbox, err := openDirectorySandbox(configuration.inputs.rootDirectory, configuration.outputDirectory, safedisk.ModeReadOnly, false)
	if err != nil && !onlyFileError(err, fs.ErrNotExist) {
		fmt.Fprintf(stderr, "periwinkle generate: open %s: %v\n", configuration.outputDirectory, err)
		return classifyReadError(err)
	}
	stale, operationErr := verifyGeneratedFilesLoop(ctx, configuration, sandbox, files, stdout, stderr)
	if sandbox != nil {
		operationErr = errors.Join(operationErr, sandbox.Close())
	}
	if operationErr != nil {
		fmt.Fprintf(stderr, generateErrorFormat, operationErr)
		return classifyReadError(operationErr)
	}
	if stale {
		return exitFailure
	}
	return exitSuccess
}

// readExistingForCheck reads an existing output file and compares it with the generated
// bytes.
//
// Without a diff, a file longer than the generated bytes is stale, so the read never
// exceeds the generated size. With a diff, the read may also use the per-file limit
// within the remaining total budget.
//
// Takes sandbox (safedisk.Sandbox) which controls file access, or is nil when the output
// directory is missing.
// Takes file (periwinkle.GeneratedFile) which supplies the expected output file.
// Takes diff (bool) which requests the existing contents for a diff.
// Takes remaining (*int64) which is the part of the total diff budget not yet used.
// Takes perFile (int64) which bounds one existing file for a diff.
//
// Returns []byte which contains the existing contents when they were read.
// Returns existingState which classifies the existing file.
// Returns error which reports an access or read failure.
//
//rocq:requires remaining != nil claim=P-CLI-EXIT
func readExistingForCheck(
	sandbox safedisk.Sandbox,
	file periwinkle.GeneratedFile,
	diff bool,
	remaining *int64,
	perFile int64,
) ([]byte, existingState, error) {
	limit := max(int64(len(file.Content)), 1)
	if diff {
		limit = max(limit, min(*remaining, perFile))
	}
	existing, exists, err := readExistingSandboxFile(sandbox, file.Name, limit)
	*remaining -= int64(len(existing))
	switch {
	case errors.Is(err, errInputTooLarge):
		return nil, existingOversized, nil
	case err != nil:
		return nil, existingStale, err
	case !exists:
		return nil, existingMissing, nil
	case bytes.Equal(existing, file.Content):
		return existing, existingCurrent, nil
	default:
		return existing, existingStale, nil
	}
}

// reportStaleFile writes diff or check output for a missing or outdated file.
//
// A diff for a missing file compares with /dev/null. An existing file too large to read
// is reported on stderr without a diff.
//
// Takes configuration (generateFlags) which supplies the effective limits and settings.
// Takes file (periwinkle.GeneratedFile) which supplies the expected output file.
// Takes existing ([]byte) which supplies the current file contents.
// Takes state (existingState) which classifies the existing file.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns error which reports cancellation or an output error.
//
//rocq:requires ctx != nil && existingMissing <= state && state <= existingOversized && stderr != nil && (!configuration.diff || stdout != nil) claim=P-CLI-EXIT
func reportStaleFile(ctx context.Context,
	configuration generateFlags,
	file periwinkle.GeneratedFile,
	existing []byte,
	state existingState,
	stdout, stderr io.Writer,
) error {
	if err := context.Cause(ctx); err != nil {
		return err
	}
	if configuration.diff && state != existingOversized {
		return writeUnifiedDiff(ctx, stdout, file.Name, existing, file.Content, state == existingStale)
	}
	if _, err := fmt.Fprintf(stderr, "%s: %s\n", existingStateLabels[state], file.Name); err != nil {
		return err
	}
	return context.Cause(ctx)
}

// writeGeneratedFiles creates the output directory and replaces each file atomically.
//
// Files replaced before a write failure or cancellation stay in place. A refused or
// invalid destination exits with status 1, as for inputs.
//
// Takes rootDirectory (string) which confines access when set.
// Takes outputDirectory (string) which names the generated file directory.
// Takes files ([]periwinkle.GeneratedFile) which lists the generated files.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stderr != nil claim=P-CLI-EXIT
func writeGeneratedFiles(ctx context.Context,
	rootDirectory string,
	outputDirectory string,
	files []periwinkle.GeneratedFile,
	stderr io.Writer,
) int {
	if ctx.Err() != nil {
		return exitInternal
	}
	sandbox, err := openDirectorySandbox(rootDirectory, outputDirectory, safedisk.ModeReadWrite, true)
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle generate: open %s: %v\n", outputDirectory, err)
		return classifyReadError(err)
	}

	writeErr := writeFilesInSandbox(ctx, sandbox, files)
	closeErr := sandbox.Close()
	if err := errors.Join(writeErr, closeErr); err != nil {
		fmt.Fprintf(stderr, "periwinkle generate: write files: %v\n", err)
		return classifyReadError(err)
	}
	return exitSuccess
}
