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

package parser

import (
	"context"
	"errors"
	"strings"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// cancellationInterval counts lexical units between cancellation checks.
	cancellationInterval = 256

	// DefaultMaxFormattedBytes sets the default format output budget.
	DefaultMaxFormattedBytes = 64 << 20

	// DefaultMaxDiagnostics sets the default diagnostic count limit.
	DefaultMaxDiagnostics = schema.DefaultMaxDiagnostics

	// DefaultMaxIdentifierBytes sets the default ASCII identifier length limit.
	DefaultMaxIdentifierBytes = 4096

	// DefaultMaxSchemaBytes is the default maximum input size accepted by Parse.
	DefaultMaxSchemaBytes = 16 << 20

	// DefaultMaxTokens caps the combined token and comment count of the entry file and all
	// its imports by default.
	DefaultMaxTokens = 1_000_000

	// DefaultMaxTypeDepth is the default maximum nesting depth of type expressions.
	DefaultMaxTypeDepth = schema.DefaultMaxTypeDepth

	// DefaultMaxDeclarations is the default maximum number of top-level declarations.
	DefaultMaxDeclarations = 16_384

	// DefaultMaxRoots caps the number of @root records in one schema by default.
	DefaultMaxRoots = 1024

	// DefaultMaxFields is the default maximum total fields and variants per schema.
	DefaultMaxFields = 65_536

	// DefaultMaxImportDepth caps nested schema imports by default.
	DefaultMaxImportDepth = 16

	// MaximumImportDepth is the hard upper cap on nested schema import depth.
	MaximumImportDepth = 64

	// DefaultMaxImportedFiles caps total distinct imported files per parse by default.
	DefaultMaxImportedFiles = 64

	// MaximumImportedFiles is the hard upper cap on distinct imported files per parse.
	MaximumImportedFiles = 1024

	// DefaultMaxTotalSchemaBytes caps combined source bytes across the entry schema and all
	// imported schemas by default.
	DefaultMaxTotalSchemaBytes = 16 << 20
)

var (
	// ErrInvalidUTF8 indicates that the schema source contains invalid UTF-8 bytes.
	ErrInvalidUTF8 = errors.New("periwinkle: invalid UTF-8 in schema source")

	// ErrLimitExceeded indicates that a parser resource limit was exceeded.
	ErrLimitExceeded = errors.New("periwinkle: schema limit exceeded")

	// ErrSyntax indicates that the schema source contains one or more syntax errors.
	ErrSyntax = errors.New("periwinkle: schema syntax error")
)

// SchemaLoader reads imported schema files by clean relative slash-separated path.
//
// Paths are resolved from the import root, not from the importing file. The parser
// compares paths byte for byte, so two spellings of one file, such as a different letter
// case on a case-insensitive file system or a link, load as two separate schemas. A
// loader that also has a LoadSchemaWithLimit(ctx, path, maxBytes) method receives the
// remaining byte budget and should fail with an error wrapping ErrLimitExceeded when a
// file is larger.
type SchemaLoader interface {
	// LoadSchema reads the imported schema file at path.
	//
	// Takes path (string) which names the clean relative schema file.
	//
	// Returns []byte which contains the file contents on success.
	// Returns error which reports cancellation, invalid paths or I/O failures.
	LoadSchema(ctx context.Context, path string) ([]byte, error)
}

// ParseOptions configures resource bounds enforced during lexing and parsing, and the
// work budgets that the parsed schema carries into resolution and vetting. A non-positive
// field selects its default.
type ParseOptions struct {
	// ImportLoader resolves relative schema paths referenced by import directives.
	ImportLoader SchemaLoader

	// MaxFormattedBytes limits the byte count of canonical output.
	MaxFormattedBytes int

	// MaxDiagnostics caps retained diagnostics including any omission notice.
	MaxDiagnostics int

	// MaxIdentifierBytes limits ASCII identifier length in bytes.
	MaxIdentifierBytes int

	// MaxSchemaBytes limits the byte count of the source.
	MaxSchemaBytes int

	// MaxTokens caps the scanned tokens and comments across the entry file and all its
	// imports together.
	MaxTokens int

	// MaxTypeDepth caps nesting of type expressions and inline structs.
	MaxTypeDepth int

	// MaxDeclarations caps top-level declarations.
	MaxDeclarations int

	// MaxRoots caps the number of @root records.
	MaxRoots int

	// MaxFields caps the total number of declaration items.
	MaxFields int

	// MaxTypeExpansion limits inline expansion during resolution.
	MaxTypeExpansion int

	// MaxGraphWalkSteps limits path steps walked inside one recursive group, and 16 times as
	// many across the schema.
	MaxGraphWalkSteps int

	// MaxGraphPathDepth limits records and unions between two graph vertices.
	MaxGraphPathDepth int

	// MaxImportDepth limits nested schema import depth.
	MaxImportDepth int

	// MaxImportedFiles limits the total number of distinct imported schema files.
	MaxImportedFiles int

	// MaxTotalSchemaBytes limits cumulative bytes across the root and imported schemas.
	MaxTotalSchemaBytes int
}

// normalised applies defaults to non-positive parser limits and caps type nesting at
// schema.MaximumTypeDepth.
//
// Returns ParseOptions which contains the effective limits.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-PARSER-LIMITS
//rocq:ensures result.MaxSchemaBytes > 0 claim=P-PARSER-LIMITS
//rocq:ensures result.MaxTokens > 0 claim=P-PARSER-LIMITS
//rocq:ensures result.MaxTypeDepth > 0 && result.MaxTypeDepth <= schema.MaximumTypeDepth claim=P-PARSER-LIMITS
//rocq:ensures result.MaxDeclarations > 0 claim=P-PARSER-LIMITS
//rocq:ensures result.MaxRoots > 0 claim=P-PARSER-LIMITS
//rocq:ensures result.MaxFields > 0 claim=P-PARSER-LIMITS
func (o ParseOptions) normalised() ParseOptions {
	if o.MaxSchemaBytes <= 0 {
		o.MaxSchemaBytes = DefaultMaxSchemaBytes
	}
	if o.MaxTokens <= 0 {
		o.MaxTokens = DefaultMaxTokens
	}
	if o.MaxDeclarations <= 0 {
		o.MaxDeclarations = DefaultMaxDeclarations
	}
	if o.MaxRoots <= 0 {
		o.MaxRoots = DefaultMaxRoots
	}
	if o.MaxFields <= 0 {
		o.MaxFields = DefaultMaxFields
	}
	if o.MaxIdentifierBytes <= 0 {
		o.MaxIdentifierBytes = DefaultMaxIdentifierBytes
	}
	if o.MaxDiagnostics <= 0 {
		o.MaxDiagnostics = DefaultMaxDiagnostics
	}
	if o.MaxFormattedBytes <= 0 {
		o.MaxFormattedBytes = DefaultMaxFormattedBytes
	}
	if o.MaxTypeDepth <= 0 {
		o.MaxTypeDepth = DefaultMaxTypeDepth
	}
	o.MaxTypeDepth = min(o.MaxTypeDepth, schema.MaximumTypeDepth)
	if o.MaxImportDepth <= 0 {
		o.MaxImportDepth = DefaultMaxImportDepth
	}
	o.MaxImportDepth = min(o.MaxImportDepth, MaximumImportDepth)
	if o.MaxImportedFiles <= 0 {
		o.MaxImportedFiles = DefaultMaxImportedFiles
	}
	o.MaxImportedFiles = min(o.MaxImportedFiles, MaximumImportedFiles)
	if o.MaxTotalSchemaBytes <= 0 {
		o.MaxTotalSchemaBytes = DefaultMaxTotalSchemaBytes
	}
	return o
}

// workLimits selects the budgets that the parsed schema carries into resolution.
//
// Returns schema.WorkLimits which holds the normalised budgets.
func (o ParseOptions) workLimits() schema.WorkLimits {
	return schema.WorkLimits{
		MaxTypeDepth:      o.MaxTypeDepth,
		MaxTypeExpansion:  o.MaxTypeExpansion,
		MaxGraphWalkSteps: o.MaxGraphWalkSteps,
		MaxGraphPathDepth: o.MaxGraphPathDepth,
	}.Normalised()
}

// ParseError reports one or more structured parse diagnostics with a sentinel cause.
type ParseError struct {
	// Cause identifies the kind of parse failure.
	Cause error

	// Diagnostics holds the reported errors in discovery order.
	Diagnostics []schema.Diagnostic
}

// Error formats all diagnostics in e separated by newlines.
//
// Returns string which describes the diagnostics or the underlying failure.
func (e *ParseError) Error() string {
	if e == nil {
		return ""
	}
	if len(e.Diagnostics) == 0 {
		if e.Cause != nil {
			return e.Cause.Error()
		}
		return ErrSyntax.Error()
	}
	var builder strings.Builder
	for index := range e.Diagnostics {
		if index > 0 {
			builder.WriteByte('\n')
		}
		builder.WriteString(e.Diagnostics[index].String())
	}
	return builder.String()
}

// Unwrap exposes the underlying sentinel error for errors.Is checks.
//
// Returns error which exposes the cause or nil when none is recorded.
func (e *ParseError) Unwrap() error {
	if e == nil {
		return nil
	}
	return e.Cause
}

// newDiagnostic creates an error-severity schema.Diagnostic at position.
//
// Takes code (string) which identifies the diagnostic category.
// Takes position (schema.Position) which locates the input in the source.
// Takes message (string) which describes the failure.
//
// Returns schema.Diagnostic which records the error and its source position.
func newDiagnostic(code string, position schema.Position, message string) schema.Diagnostic {
	return schema.Diagnostic{
		Code:     code,
		Message:  message,
		Position: position,
		Severity: schema.SeverityError,
	}
}

// newEmptySchema allocates an empty Schema with RootRecordIndex initialised to -1.
//
// Returns *schema.Schema which contains no declarations and has no selected root.
func newEmptySchema() *schema.Schema {
	return &schema.Schema{
		ResolutionDiagnostics:  nil,
		Resolved:               false,
		MaxDiagnostics:         0,
		Limits:                 schema.WorkLimits{},
		Emit:                   nil,
		Imports:                nil,
		Enums:                  nil,
		Structs:                nil,
		Unions:                 nil,
		Records:                nil,
		Sections:               nil,
		SCCs:                   nil,
		TopologicalVerifyOrder: nil,
		TopologicalRecordOrder: nil,
		CanonicalASTBytes:      nil,
		LineageASTBytes:        nil,
		Name:                   "",
		Package:                "",
		FileComment:            "",
		Position:               schema.Position{},
		RootRecordIndex:        -1,
		RootRecordIndices:      nil,
		CompatibilityID:        0,
		ValueIntroducedEpoch:   0,
		Fingerprint:            [schema.FingerprintBytes]byte{},
		RootSectionID:          0,
		ValueNodeSectionID:     0,
		ValueNodeSlot:          0,
		ValueMapSectionID:      0,
		ValueMapSlot:           0,
		UsesStrings:            false,
		UsesBlobs:              false,
		UsesValue:              false,
		Epoch0UsesStrings:      false,
		Epoch0UsesBlobs:        false,
	}
}
