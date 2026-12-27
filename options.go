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

package periwinkle

import (
	"fmt"

	"piko.sh/periwinkle/internal/codegen"
	"piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

const (
	// maxGeneratorVersionBytes bounds a WithGeneratorVersion value.
	maxGeneratorVersionBytes = 128

	// DefaultMaxGeneratedFileBytes caps each generated file at 64 MiB.
	DefaultMaxGeneratedFileBytes = codegen.DefaultMaxFileBytes

	// DefaultMaxGeneratedTotalBytes caps the combined size of generated files at 256 MiB.
	DefaultMaxGeneratedTotalBytes = codegen.DefaultMaxTotalBytes

	// DefaultMaxSchemaBytes caps one schema source at 16 MiB.
	DefaultMaxSchemaBytes = parser.DefaultMaxSchemaBytes

	// DefaultMaxTokens caps the entry file and all its imports together at one million
	// tokens, counting comments.
	DefaultMaxTokens = parser.DefaultMaxTokens

	// DefaultMaxTypeDepth caps type expression and struct nesting at 32 levels.
	DefaultMaxTypeDepth = parser.DefaultMaxTypeDepth

	// MaximumTypeDepth caps the configured nesting limit at 256 levels.
	MaximumTypeDepth = schema.MaximumTypeDepth

	// DefaultMaxDeclarations caps one schema at 16,384 top-level declarations.
	DefaultMaxDeclarations = parser.DefaultMaxDeclarations

	// DefaultMaxRoots caps one schema at 1,024 @root records.
	DefaultMaxRoots = parser.DefaultMaxRoots

	// DefaultMaxFields limits the combined number of fields, enum members and union variants
	// to 65,536.
	DefaultMaxFields = parser.DefaultMaxFields

	// DefaultMaxIdentifierBytes caps one identifier at 4,096 bytes.
	DefaultMaxIdentifierBytes = parser.DefaultMaxIdentifierBytes

	// DefaultMaxDiagnostics caps one report at 64 findings.
	DefaultMaxDiagnostics = parser.DefaultMaxDiagnostics

	// DefaultMaxFormattedBytes caps Format output at 64 MiB.
	DefaultMaxFormattedBytes = parser.DefaultMaxFormattedBytes

	// DefaultMaxTypeExpansion caps expanded inline fields, union cases and type nodes at
	// 1,048,576 per schema.
	DefaultMaxTypeExpansion = schema.DefaultMaxTypeExpansion

	// DefaultMaxGraphWalkSteps allows 65,536 steps per recursive group.
	DefaultMaxGraphWalkSteps = schema.DefaultMaxGraphWalkSteps

	// DefaultMaxGraphPathDepth allows up to 12 records and unions between graph vertices.
	DefaultMaxGraphPathDepth = schema.DefaultMaxGraphPathDepth

	// DefaultMaxImportDepth caps nested schema imports at 16 levels.
	DefaultMaxImportDepth = parser.DefaultMaxImportDepth

	// MaximumImportDepth caps the configured import nesting limit at 64 levels.
	MaximumImportDepth = parser.MaximumImportDepth

	// DefaultMaxImportedFiles caps distinct imported schema files at 64 per parse.
	DefaultMaxImportedFiles = parser.DefaultMaxImportedFiles

	// MaximumImportedFiles caps the configured imported file limit at 1,024 per parse.
	MaximumImportedFiles = parser.MaximumImportedFiles

	// DefaultMaxTotalSchemaBytes caps combined bytes across root and imported schemas at 16
	// MiB.
	DefaultMaxTotalSchemaBytes = parser.DefaultMaxTotalSchemaBytes
)

// ParseOption configures resource limits enforced by Parse, ParseNamed, and Format.
type ParseOption func(*parseConfig)

// GenerateOption configures source generation for a schema or lineage.
type GenerateOption func(*generateConfig)

// AccessorSet selects optional families of generated view accessors.
type AccessorSet uint8

const (
	// AccessorPinned selects <Field>Pinned methods. Safe builds copy strings.
	AccessorPinned = AccessorSet(codegen.AccessorPinned)

	// AccessorBytes selects the borrowed <Field>Bytes string accessors.
	AccessorBytes = AccessorSet(codegen.AccessorBytes)

	// AccessorReference selects the exported raw string and blob reference accessors.
	AccessorReference = AccessorSet(codegen.AccessorReference)

	// AccessorIter selects the iter.Seq and iter.Seq2 accessors on slices and maps.
	AccessorIter = AccessorSet(codegen.AccessorIter)

	// AccessorCounts enables record and vector counts on root views.
	//
	// <Record>Count counts records of one type. <Record><Field>ElementCount counts slice
	// elements for a field with a vector section. Vet reserves both names even when
	// generation omits the accessors.
	AccessorCounts = AccessorSet(codegen.AccessorCounts)

	// AccessorsAll selects every optional accessor family by default.
	AccessorsAll = AccessorPinned | AccessorBytes | AccessorReference | AccessorIter | AccessorCounts
)

// DecodeMode selects how much owned decoding code is generated.
type DecodeMode uint8

const (
	// DecodeModeDefault is the zero value and uses the schema's decode mode or
	// DecodeModeFull if unspecified.
	DecodeModeDefault = DecodeMode(codegen.DecodeModeDefault)

	// DecodeModeNone omits Decode, DecodeInto and the reusable decoder.
	DecodeModeNone = DecodeMode(codegen.DecodeModeNone)

	// DecodeModeRoot emits root Decode, DecodeInto and Decoder without child decoders.
	DecodeModeRoot = DecodeMode(codegen.DecodeModeRoot)

	// DecodeModeFull emits root and child decoders.
	DecodeModeFull = DecodeMode(codegen.DecodeModeFull)
)

// parseConfig holds the parser settings exposed through ParseOption.
type parseConfig parser.ParseOptions

// generateConfig holds the generator settings exposed through GenerateOption.
type generateConfig codegen.Options

// WithImportLoader configures the loader used to resolve schema import directives.
//
// Takes loader (SchemaLoader) which reads imported schema files by clean relative path.
//
// Returns ParseOption which applies the setting.
func WithImportLoader(loader SchemaLoader) ParseOption {
	return func(configuration *parseConfig) {
		configuration.ImportLoader = loader
	}
}

// WithMaxImportDepth limits nested schema import depth.
//
// Values above MaximumImportDepth are clamped to MaximumImportDepth.
//
// Takes limit (int) which uses DefaultMaxImportDepth when non-positive.
//
// Returns ParseOption which applies the setting.
func WithMaxImportDepth(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxImportDepth = limit
	}
}

// WithMaxImportedFiles limits the total number of distinct imported schema files.
//
// Values above MaximumImportedFiles are clamped to MaximumImportedFiles.
//
// Takes limit (int) which uses DefaultMaxImportedFiles when non-positive.
//
// Returns ParseOption which applies the setting.
func WithMaxImportedFiles(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxImportedFiles = limit
	}
}

// WithMaxTotalSchemaBytes limits cumulative source bytes across root and imported
// schemas.
//
// Takes limit (int) which uses DefaultMaxTotalSchemaBytes when non-positive.
//
// Returns ParseOption which applies the setting.
func WithMaxTotalSchemaBytes(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxTotalSchemaBytes = limit
	}
}

// WithMaxSchemaBytes limits source bytes per schema.
//
// Takes limit (int) which uses DefaultMaxSchemaBytes when non-positive.
//
// Returns ParseOption which applies the setting.
func WithMaxSchemaBytes(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxSchemaBytes = limit
	}
}

// WithMaxTokens limits the combined tokens and comments of the entry file and all its
// imports.
//
// Takes limit (int) which uses DefaultMaxTokens when non-positive.
//
// Returns ParseOption which applies the setting.
func WithMaxTokens(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxTokens = limit
	}
}

// WithMaxTypeDepth limits type expression nesting and structs nested within structs.
//
// Takes limit (int) which defaults to DefaultMaxTypeDepth when non-positive. Values above
// MaximumTypeDepth use that maximum.
//
// Returns ParseOption which applies the setting.
func WithMaxTypeDepth(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxTypeDepth = limit
	}
}

// WithMaxDeclarations limits top-level declarations per schema.
//
// Takes limit (int) which uses DefaultMaxDeclarations when non-positive.
//
// Returns ParseOption which applies the setting.
func WithMaxDeclarations(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxDeclarations = limit
	}
}

// WithMaxRoots limits @root records per schema.
//
// Takes limit (int) which uses DefaultMaxRoots when non-positive.
//
// Returns ParseOption which applies the setting.
func WithMaxRoots(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxRoots = limit
	}
}

// WithMaxFields limits fields, enum members and union variants per schema.
//
// Takes limit (int) which uses DefaultMaxFields when non-positive.
//
// Returns ParseOption which applies the setting.
func WithMaxFields(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxFields = limit
	}
}

// WithMaxTypeExpansion limits the total expansion of inline fields, union cases and type
// nodes during layout.
//
// Takes limit (int) which defaults to DefaultMaxTypeExpansion when non-positive and is
// capped at 1,073,741,824.
//
// Returns ParseOption which applies the setting.
func WithMaxTypeExpansion(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxTypeExpansion = limit
	}
}

// WithMaxGraphWalkSteps limits path steps in each recursive group of records.
//
// All groups together may take up to 16 times the per-group limit, capped at
// 1,073,741,824.
//
// Takes limit (int) which defaults to DefaultMaxGraphWalkSteps when non-positive and is
// capped at 1,073,741,824.
//
// Returns ParseOption which applies the setting.
func WithMaxGraphWalkSteps(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxGraphWalkSteps = limit
	}
}

// WithMaxGraphPathDepth limits records and unions between graph vertices on one path.
//
// Takes limit (int) which defaults to DefaultMaxGraphPathDepth when non-positive. Values
// above MaximumTypeDepth use that maximum.
//
// Returns ParseOption which applies the setting.
func WithMaxGraphPathDepth(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxGraphPathDepth = limit
	}
}

// WithEmitTests controls generation of Go test files.
//
// Takes enabled (bool) which defaults to false.
//
// Returns GenerateOption which applies the setting.
func WithEmitTests(enabled bool) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.EmitTests = enabled
	}
}

// WithEmitJSONInspect controls generation of JSON inspection helpers.
//
// Takes enabled (bool) which defaults to false.
//
// Returns GenerateOption which applies the setting.
func WithEmitJSONInspect(enabled bool) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.EmitJSONInspect = enabled
	}
}

// WithEmitDigest controls generation of logical value digest functions.
//
// With views enabled, digests require byte accessors. Without views, only Go values can
// be hashed. Generated digest functions and tests use separate files.
//
// Generation rejects deprecated fields with nonzero defaults (P096). VetLineage also
// checks for incompatible reuse of field IDs (P095).
//
// Takes enabled (bool) which defaults to false.
//
// Returns GenerateOption which applies the setting.
func WithEmitDigest(enabled bool) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.EmitDigest = enabled
	}
}

// WithEmitRocqDirectives controls whether generated files include RocqHopper directives.
//
// Takes enabled (bool) which defaults to false.
//
// Returns GenerateOption which applies the setting.
func WithEmitRocqDirectives(enabled bool) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.EmitRocqDirectives = enabled
	}
}

// WithPackageOverride selects the package name for generated files.
//
// Takes packageName (string) which overrides the declared name when non-empty.
//
// Returns GenerateOption which applies the setting.
func WithPackageOverride(packageName string) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.PackageOverride = packageName
	}
}

// WithFilePrefix selects the filename prefix for generated files.
//
// The final component must start with an ASCII letter, a digit or a non-ASCII character.
// The Go tool ignores or rejects files with other initial characters.
//
// Takes prefix (string) which supplies a local slash-separated path or uses the schema
// name when empty.
//
// Returns GenerateOption which applies the setting.
func WithFilePrefix(prefix string) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.FilePrefix = prefix
	}
}

// WithGeneratorVersion overrides the version recorded in generated file headers.
//
// An empty version keeps automatic module version resolution. Any other value must start
// with a digit (after an optional "v"), use only the characters 0-9, A-Z, a-z, ".", "+"
// and "-", and be at most 128 bytes long. Otherwise generation fails with
// ErrInvalidGeneratorVersion.
//
// Takes version (string) which supplies the semantic version with or without a leading
// "v".
//
// Returns GenerateOption which applies the setting.
func WithGeneratorVersion(version string) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.GeneratorVersion = version
	}
}

// WithEmitPartialViews controls generation of partial record, section and directory
// views. Unless WithEmitTrustedView is also passed, it also controls trusted root views.
//
// Takes enabled (bool) which defaults to true when views are enabled.
//
// Returns GenerateOption which applies the setting.
func WithEmitPartialViews(enabled bool) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.OmitPartialViews = !enabled
		configuration.ExplicitSurface |= codegen.SurfacePartialViews
	}
}

// WithEmitTrustedView controls generation of <Root>TrustedView and Open<Root>Trusted
// independently of partial views.
//
// Takes enabled (bool) which defaults to true when views are enabled.
//
// Returns GenerateOption which applies the setting.
func WithEmitTrustedView(enabled bool) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.OmitTrustedView = !enabled
		configuration.ExplicitSurface |= codegen.SurfaceTrustedView
	}
}

// WithEmitEncoder controls generation of the encoder, Encode functions and builder.
//
// Takes enabled (bool) which defaults to true.
//
// Returns GenerateOption which applies the setting.
func WithEmitEncoder(enabled bool) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.OmitEncoder = !enabled
		configuration.ExplicitSurface |= codegen.SurfaceEncoder
	}
}

// WithEmitBuilder controls generation of the reusable arena <Root>Builder.
//
// Takes enabled (bool) which defaults to true when the encoder is enabled.
//
// Returns GenerateOption which applies the setting.
func WithEmitBuilder(enabled bool) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.OmitBuilder = !enabled
		configuration.ExplicitSurface |= codegen.SurfaceBuilder
	}
}

// WithEmitViews controls generation of all views, their openers and decoders.
//
// Verifiers and Open<Root>Header remain available when views are disabled, unless
// WithEmitVerifyOnEncode(false) also disables verification.
//
// Takes enabled (bool) which defaults to true.
//
// Returns GenerateOption which applies the setting.
func WithEmitViews(enabled bool) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.OmitViews = !enabled
		configuration.ExplicitSurface |= codegen.SurfaceViews
	}
}

// WithEmitDecode controls generation of Decode, DecodeInto and the reusable decoder.
//
// Enabling decoding preserves an earlier DecodeModeRoot and otherwise selects
// DecodeModeFull. Both settings override the schema's emit block.
//
// Takes enabled (bool) which selects DecodeModeNone when false.
//
// Returns GenerateOption which applies the setting.
func WithEmitDecode(enabled bool) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.OmitDecode = !enabled
		switch {
		case !enabled:
			configuration.DecodeMode = codegen.DecodeModeNone
		case configuration.DecodeMode != codegen.DecodeModeRoot:
			configuration.DecodeMode = codegen.DecodeModeFull
		}
		configuration.ExplicitSurface |= codegen.SurfaceDecode
	}
}

// WithDecodeMode selects the scope of owned decoding.
//
// DecodeModeDefault clears earlier decode options and restores the schema's setting. A
// later WithEmitDecode(true) preserves DecodeModeRoot and otherwise selects
// DecodeModeFull.
//
// Takes mode (DecodeMode) which selects DecodeModeDefault, DecodeModeNone, DecodeModeRoot
// or DecodeModeFull.
//
// Returns GenerateOption which applies the setting.
func WithDecodeMode(mode DecodeMode) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.DecodeMode = codegen.DecodeMode(mode)
		configuration.OmitDecode = mode == DecodeModeNone
		if mode == DecodeModeDefault {
			configuration.ExplicitSurface &^= codegen.SurfaceDecode
			return
		}
		configuration.ExplicitSurface |= codegen.SurfaceDecode
	}
}

// WithEmitSaltedIdentity controls generation of <Root>Identity, New<Root>Identity,
// *WithIdentity entry points and embedded canonical AST literals.
//
// When disabled, encoding with a non-empty FingerprintSalt returns
// wire.ErrUnsupportedFlags.
//
// Takes enabled (bool) which defaults to true.
//
// Returns GenerateOption which applies the setting.
func WithEmitSaltedIdentity(enabled bool) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.OmitSaltedIdentity = !enabled
		configuration.ExplicitSurface |= codegen.SurfaceSaltedIdentity
	}
}

// WithEmitVerifyOnEncode controls whether the encoder verifies encoded frames under
// EncodeOptions.Limits. When disabled alongside WithEmitViews(false), the verifier is
// omitted altogether for write-only producers.
//
// Takes enabled (bool) which defaults to true.
//
// Returns GenerateOption which applies the setting.
func WithEmitVerifyOnEncode(enabled bool) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.OmitVerifyOnEncode = !enabled
		configuration.ExplicitSurface |= codegen.SurfaceVerifyOnEncode
	}
}

// WithAccessors selects the optional accessor families of the generated views.
//
// Generation includes every family by default. Decoding keeps AccessorReference. JSON
// inspection keeps AccessorBytes and AccessorReference. Generated tests keep all
// families. Digest generation fails if views lack AccessorBytes.
//
// Takes accessors (AccessorSet) which lists the families to generate.
//
// Returns GenerateOption which applies the setting.
func WithAccessors(accessors AccessorSet) GenerateOption {
	return func(configuration *generateConfig) {
		configuration.OmitAccessors = codegen.AccessorsAll &^ codegen.AccessorSet(accessors)
		configuration.ExplicitSurface |= codegen.SurfaceAccessors
	}
}

// WithMaxIdentifierBytes limits the bytes of each ASCII identifier.
//
// Takes limit (int) which uses DefaultMaxIdentifierBytes when non-positive.
//
// Returns ParseOption which applies the limit.
func WithMaxIdentifierBytes(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxIdentifierBytes = limit
	}
}

// WithMaxDiagnostics limits the findings in each report.
//
// The last diagnostic reports omitted findings as an error when the limit is exceeded.
//
// Takes limit (int) which uses DefaultMaxDiagnostics when non-positive.
//
// Returns ParseOption which applies the limit.
func WithMaxDiagnostics(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxDiagnostics = limit
	}
}

// WithMaxFormattedBytes limits canonical Format output.
//
// Takes limit (int) which uses DefaultMaxFormattedBytes when non-positive.
//
// Returns ParseOption which applies the limit.
func WithMaxFormattedBytes(limit int) ParseOption {
	return func(configuration *parseConfig) {
		configuration.MaxFormattedBytes = limit
	}
}

// WithMaxGeneratedFileBytes limits the size of each generated file.
//
// Takes limit (int) which restores the default when non-positive.
//
// Returns GenerateOption which applies the budget.
func WithMaxGeneratedFileBytes(limit int) GenerateOption {
	return func(configuration *generateConfig) { configuration.MaxFileBytes = limit }
}

// WithMaxGeneratedTotalBytes limits the size of the combined generated output.
//
// Takes limit (int) which restores the default when non-positive.
//
// Returns GenerateOption which applies the budget.
func WithMaxGeneratedTotalBytes(limit int) GenerateOption {
	return func(configuration *generateConfig) { configuration.MaxTotalBytes = limit }
}

// applyParseOptions applies the caller's settings before the parser normalises limits.
//
// Takes options ([]ParseOption) which supplies settings in application order.
//
// Returns parser.ParseOptions which holds the requested limits.
func applyParseOptions(options []ParseOption) parser.ParseOptions {
	var configuration parseConfig
	for _, option := range options {
		if option != nil {
			option(&configuration)
		}
	}
	return parser.ParseOptions(configuration)
}

// applyGenerateOptions applies generation settings in order.
//
// Takes options ([]GenerateOption) which lists the settings in application order.
//
// Returns codegen.Options which contains the effective generation settings.
func applyGenerateOptions(options []GenerateOption) codegen.Options {
	var configuration generateConfig
	for _, option := range options {
		if option != nil {
			option(&configuration)
		}
	}
	return codegen.Options(configuration)
}

// checkGeneratorVersion rejects a non-empty WithGeneratorVersion value that is not a
// plain semantic version.
//
// Takes version (string) which holds the requested version, or is empty for automatic
// resolution.
//
// Returns error which wraps ErrInvalidGeneratorVersion for a rejected value.
func checkGeneratorVersion(version string) error {
	if version == "" {
		return nil
	}
	if !validGeneratorVersion(version) {
		return fmt.Errorf("%w: %q", ErrInvalidGeneratorVersion, version)
	}
	return nil
}

// validGeneratorVersion reports whether version looks like a semantic version.
//
// Takes version (string) which holds the candidate version.
//
// Returns bool which is true when version starts with a digit after an optional "v" and
// holds only semantic version characters.
func validGeneratorVersion(version string) bool {
	if len(version) > maxGeneratorVersionBytes {
		return false
	}
	trimmed := version
	if trimmed != "" && trimmed[0] == 'v' {
		trimmed = trimmed[1:]
	}
	if trimmed == "" || trimmed[0] < '0' || trimmed[0] > '9' {
		return false
	}
	for index := range len(trimmed) {
		character := trimmed[index]
		switch {
		case character >= '0' && character <= '9',
			character >= 'A' && character <= 'Z',
			character >= 'a' && character <= 'z',
			character == '.', character == '+', character == '-':
		default:
			return false
		}
	}
	return true
}
