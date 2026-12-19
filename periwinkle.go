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
	"context"
	"errors"
	"fmt"

	"piko.sh/periwinkle/internal/codegen"
	"piko.sh/periwinkle/internal/compatibility"
	"piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

const (
	// FingerprintSize is the byte length of a canonical schema fingerprint.
	FingerprintSize = schema.FingerprintBytes
)

var (
	// ErrGeneratedOutputLimit reports that source files exceed a generation budget.
	ErrGeneratedOutputLimit = codegen.ErrOutputLimit

	// ErrIncompatibleGenerateOptions reports conflicting settings, such as JSON inspection
	// without views.
	ErrIncompatibleGenerateOptions = codegen.ErrIncompatibleOptions

	// ErrInvalidPackageName reports a WithPackageOverride name that is not a valid Go
	// package name.
	ErrInvalidPackageName = codegen.ErrInvalidPackage

	// ErrSchemaLimit reports a size or complexity limit during parsing or formatting.
	ErrSchemaLimit = parser.ErrLimitExceeded

	// ErrSchemaSyntax reports schema text that does not follow the grammar.
	ErrSchemaSyntax = parser.ErrSyntax

	// ErrSchemaEncoding reports schema text that is not valid UTF-8.
	ErrSchemaEncoding = parser.ErrInvalidUTF8

	// ErrNilSchema reports a nil or uninitialised schema.
	ErrNilSchema = codegen.ErrNilSchema

	// ErrInvalidGeneratorVersion reports a WithGeneratorVersion value that is not a semantic
	// version.
	ErrInvalidGeneratorVersion = errors.New("periwinkle: invalid generator version")
)

// Schema holds parsed declarations and their wire layout.
//
// A parsed schema can be read concurrently. Check Vet before using layout metadata.
type Schema struct {
	// definition points to the immutable parsed declarations and layout.
	definition *schema.Schema

	// inspect lazily caches immutable runtime JSON inspection descriptors.
	inspect *schemaInspectState
}

// Name returns the declared schema name.
//
// Returns string which contains the schema name or is empty for a nil receiver.
func (s *Schema) Name() string {
	if s == nil || s.definition == nil {
		return ""
	}
	return s.definition.Name
}

// Package returns the target Go package name.
//
// Returns string which contains the target package or is empty for a nil receiver.
func (s *Schema) Package() string {
	if s == nil || s.definition == nil {
		return ""
	}
	return s.definition.Package
}

// RootRecord looks up the primary root record name.
//
// RootSectionID and schema fingerprints use the first declared @root record.
//
// Returns string which names the primary root or is empty when absent.
func (s *Schema) RootRecord() string {
	if s == nil || s.definition == nil {
		return ""
	}
	root, ok := s.definition.RootRecord()
	if !ok {
		return ""
	}
	return root.Name
}

// Roots lists every root record name in declaration order, primary root first.
//
// Returns []string which holds a fresh copy of the names or is nil when the schema has no
// root.
func (s *Schema) Roots() []string {
	if s == nil || s.definition == nil {
		return nil
	}
	roots := s.definition.RootRecords()
	if len(roots) == 0 {
		return nil
	}
	names := make([]string, len(roots))
	for index, root := range roots {
		names[index] = root.Name
	}
	return names
}

// RootSectionID looks up the primary root record table in the wire directory.
//
// Returns uint16 which identifies the primary root section or is zero when unresolved.
func (s *Schema) RootSectionID() uint16 {
	if s == nil || s.definition == nil {
		return 0
	}
	return s.definition.RootSectionID
}

// Fingerprint returns the 16-byte digest of the complete resolved schema.
//
// Returns [FingerprintSize]byte which contains the digest or is all zeroes for an
// unresolved schema.
func (s *Schema) Fingerprint() [FingerprintSize]byte {
	if s == nil || s.definition == nil {
		return [FingerprintSize]byte{}
	}
	return s.definition.Fingerprint
}

// CompatibilityID returns the 64-bit identifier of the epoch-zero wire contract.
//
// Returns uint64 which contains the identifier or is zero for an unresolved schema.
func (s *Schema) CompatibilityID() uint64 {
	if s == nil || s.definition == nil {
		return 0
	}
	return s.definition.CompatibilityID
}

// Sections copies the wire section metadata in ascending section ID order.
//
// Returns []SectionInfo which includes independent stride slices or is nil without
// sections.
func (s *Schema) Sections() []SectionInfo {
	if s == nil || s.definition == nil || len(s.definition.Sections) == 0 {
		return nil
	}
	result := make([]SectionInfo, len(s.definition.Sections))
	for index := range s.definition.Sections {
		section := &s.definition.Sections[index]
		info := SectionInfo{
			Name:            section.Name,
			EpochStrides:    nil,
			Stride:          section.Stride,
			ID:              section.SectionID,
			Kind:            section.Kind,
			IsRoot:          false,
			IsRecursiveRoot: false,
		}
		if section.RecordIndex >= 0 && section.RecordIndex < len(s.definition.Records) {
			record := &s.definition.Records[section.RecordIndex]
			info.IsRoot = record.IsRoot
			info.IsRecursiveRoot = record.IsRoot && record.InCyclicSCC
			if len(record.Epochs) > 0 {
				strides := make([]uint32, len(record.Epochs))
				for epochIndex := range record.Epochs {
					strides[epochIndex] = record.Epochs[epochIndex].EndOffset
				}
				info.EpochStrides = strides
			}
		}
		result[index] = info
	}
	return result
}

// GenerateResult holds generated Go files alongside any non-error diagnostics reported
// during validation.
type GenerateResult struct {
	// Files owns the generated Go source buffers.
	Files []GeneratedFile

	// Diagnostics lists any warnings reported while validating the schema or lineage.
	Diagnostics []Diagnostic
}

// SectionInfo describes a resolved section in a Periwinkle v1 wire directory.
type SectionInfo struct {
	// Name identifies the wire section.
	Name string

	// EpochStrides gives the record size in bytes through each successive epoch.
	EpochStrides []uint32

	// Stride counts bytes between consecutive fixed-width entries.
	Stride uint32

	// ID identifies the section on the wire.
	ID uint16

	// Kind distinguishes record tables, vector sections and slabs.
	Kind uint8

	// IsRoot marks a record table declared as a root.
	IsRoot bool

	// IsRecursiveRoot marks a root record that participates in a cycle.
	IsRecursiveRoot bool
}

// Parse parses an unnamed schema and resolves its wire layout.
//
// Use Vet to check semantic errors before relying on the layout.
//
// Takes source ([]byte) which supplies the UTF-8 schema text.
// Takes options (...ParseOption) which configure parsing and resource limits.
//
// Returns *Schema which holds the parsed declarations on success.
// Returns error which wraps a *ParseError for syntax, encoding or input limit failures.
func Parse(source []byte, options ...ParseOption) (*Schema, error) {
	return ParseContext(context.Background(), source, options...)
}

// ParseContext parses an unnamed schema and resolves its wire layout.
//
// Use VetContext to check semantic errors before relying on the layout.
//
// Takes source ([]byte) which supplies the UTF-8 schema text.
// Takes options (...ParseOption) which configure parsing and resource limits.
//
// Returns *Schema which holds the parsed declarations on success.
// Returns error which wraps a *ParseError for syntax, encoding or input limit failures,
// or reports cancellation.
func ParseContext(ctx context.Context, source []byte, options ...ParseOption) (*Schema, error) {
	return ParseNamedContext(ctx, "", source, options...)
}

// ParseNamed parses a schema with a filename for diagnostics.
//
// Use Vet to check semantic errors before relying on the resolved layout.
//
// Takes filename (string) which identifies the source in diagnostics.
// Takes source ([]byte) which supplies the UTF-8 schema text.
// Takes options (...ParseOption) which configure parsing and resource limits.
//
// Returns *Schema which holds the parsed declarations on success.
// Returns error which wraps a *ParseError for syntax, encoding or input limit failures.
func ParseNamed(filename string, source []byte, options ...ParseOption) (*Schema, error) {
	return ParseNamedContext(context.Background(), filename, source, options...)
}

// ParseNamedContext parses a schema with a filename for diagnostics.
//
// Use VetContext to check semantic errors before relying on the resolved layout.
//
// Takes filename (string) which identifies the source in diagnostics.
// Takes source ([]byte) which supplies the UTF-8 schema text.
// Takes options (...ParseOption) which configure parsing and resource limits.
//
// Returns *Schema which holds the parsed declarations on success.
// Returns error which wraps a *ParseError for syntax, encoding or input limit failures,
// or reports cancellation.
func ParseNamedContext(ctx context.Context, filename string, source []byte, options ...ParseOption) (*Schema, error) {
	parsed, err := parser.ParseContext(ctx, filename, source, applyParseOptions(options))
	if err != nil {
		return nil, fmt.Errorf("parse schema: %w", parseError(err))
	}
	if _, err := schema.ResolveContext(ctx, parsed); err != nil {
		return nil, fmt.Errorf("resolve schema: %w", err)
	}
	return &Schema{definition: parsed, inspect: newSchemaInspectState()}, nil
}

// Vet reports semantic errors and warnings for a parsed schema.
//
// A nil schema yields one error diagnostic with code P002. A check that cannot finish
// yields one error diagnostic with code P000.
//
// Takes parsedSchema (*Schema) which supplies the parsed schema.
//
// Returns []Diagnostic which lists the findings or is nil when none were reported.
func Vet(parsedSchema *Schema) []Diagnostic {
	diagnostics, err := VetContext(context.Background(), parsedSchema)
	if err != nil {
		return []Diagnostic{failureDiagnostic(err, schema.CodeNilSchema)}
	}
	return diagnostics
}

// VetContext checks schema semantics and returns no diagnostics on cancellation.
//
// Takes parsedSchema (*Schema) which supplies the parsed schema.
//
// Returns []Diagnostic which lists the findings or is nil when none were reported.
// Returns error which is ErrNilSchema for a nil or uninitialised schema, or reports
// cancellation and its cause.
func VetContext(ctx context.Context, parsedSchema *Schema) ([]Diagnostic, error) {
	if parsedSchema == nil || parsedSchema.definition == nil {
		return nil, ErrNilSchema
	}
	diagnostics, err := compatibility.VetContext(ctx, parsedSchema.definition)
	if err != nil {
		return nil, fmt.Errorf("vet schema: %w", err)
	}
	return convertDiagnostics(diagnostics), nil
}

// CheckCompatibility checks whether a proposed schema preserves the published wire
// contract.
//
// Validate both schemas with Vet before comparing them. A nil schema yields one finding
// with code P002. A check that cannot finish yields one finding with code P000.
//
// Takes oldSchema (*Schema) which supplies the published schema.
// Takes newSchema (*Schema) which supplies the proposed replacement.
//
// Returns []CompatibilityError which lists breaking changes or is nil when compatible.
func CheckCompatibility(oldSchema, newSchema *Schema) []CompatibilityError {
	issues, err := CheckCompatibilityContext(context.Background(), oldSchema, newSchema)
	if err != nil {
		return []CompatibilityError{{Code: failureCode(err, schema.CodeNilSchema), Message: err.Error(), Subject: "schema"}}
	}
	return issues
}

// CheckCompatibilityContext checks whether the proposed schema preserves the published
// wire contract.
//
// Validate both schemas with VetContext before comparing them.
//
// Takes oldSchema (*Schema) which supplies the published schema.
// Takes newSchema (*Schema) which supplies the proposed replacement.
//
// Returns []CompatibilityError which lists breaking changes or is nil when compatible.
// Returns error which is ErrNilSchema if either schema is nil or uninitialised, or
// reports cancellation and its cause.
func CheckCompatibilityContext(ctx context.Context, oldSchema, newSchema *Schema) ([]CompatibilityError, error) {
	if oldSchema == nil || oldSchema.definition == nil || newSchema == nil || newSchema.definition == nil {
		return nil, ErrNilSchema
	}
	internalErrors, err := compatibility.CheckContext(ctx, oldSchema.definition, newSchema.definition)
	if err != nil {
		return nil, fmt.Errorf("check compatibility: %w", err)
	}
	if len(internalErrors) == 0 {
		return nil, nil
	}
	result := make([]CompatibilityError, len(internalErrors))
	for index := range internalErrors {
		result[index] = CompatibilityError{
			Code:    internalErrors[index].Code,
			Message: internalErrors[index].Message,
			Subject: internalErrors[index].Subject,
		}
	}
	return result, nil
}

// Format parses source and returns its canonical, idempotent .pwk representation.
//
// Takes source ([]byte) which supplies the UTF-8 schema text.
// Takes options (...ParseOption) which configure parsing and resource limits.
//
// Returns []byte which contains the formatted source or is nil on failure.
// Returns error which wraps a *ParseError for parsing failures or ErrSchemaLimit when the
// formatted output exceeds its budget.
func Format(source []byte, options ...ParseOption) ([]byte, error) {
	return FormatContext(context.Background(), source, options...)
}

// FormatContext formats a schema and discards partial output on failure.
//
// Takes source ([]byte) which supplies the UTF-8 schema text.
// Takes options (...ParseOption) which configure parsing and resource limits.
//
// Returns []byte which contains the formatted source or is nil on failure.
// Returns error which wraps a *ParseError for parsing failures or ErrSchemaLimit for
// oversized output, or reports cancellation.
func FormatContext(ctx context.Context, source []byte, options ...ParseOption) ([]byte, error) {
	formatted, err := parser.FormatContext(ctx, source, applyParseOptions(options))
	if err != nil {
		return nil, fmt.Errorf("format schema: %w", parseError(err))
	}
	return formatted, nil
}

// Generate validates a schema and generates formatted Go files.
//
// Takes parsedSchema (*Schema) which supplies the parsed schema.
// Takes options (...GenerateOption) which configure generation and output limits.
//
// Returns []GeneratedFile which owns its source buffers or is nil on failure.
// Returns error which is ErrNilSchema for a missing schema, a *VetError for semantic
// errors or the cause of a generation failure.
func Generate(parsedSchema *Schema, options ...GenerateOption) ([]GeneratedFile, error) {
	return GenerateContext(context.Background(), parsedSchema, options...)
}

// GenerateContext validates a schema and generates formatted Go files.
//
// Takes parsedSchema (*Schema) which supplies the parsed schema.
// Takes options (...GenerateOption) which configure generation and output limits.
//
// Returns []GeneratedFile which owns its source buffers or is nil on failure.
// Returns error which is ErrNilSchema for a missing schema, a *VetError for semantic
// errors or the cause of a generation failure or cancellation.
func GenerateContext(ctx context.Context, parsedSchema *Schema, options ...GenerateOption) ([]GeneratedFile, error) {
	result, err := GenerateWithDiagnosticsContext(ctx, parsedSchema, options...)
	if err != nil {
		return nil, err
	}
	return result.Files, nil
}

// GenerateWithDiagnostics validates a schema once and returns generated Go files
// alongside any non-error diagnostics such as warnings.
//
// Takes parsedSchema (*Schema) which supplies the parsed schema.
// Takes options (...GenerateOption) which configure generation and output limits.
//
// Returns GenerateResult which holds the generated files and any warnings on success.
// Returns error which is ErrNilSchema for a missing schema, a *VetError for semantic
// errors or the cause of a generation failure.
func GenerateWithDiagnostics(parsedSchema *Schema, options ...GenerateOption) (GenerateResult, error) {
	return GenerateWithDiagnosticsContext(context.Background(), parsedSchema, options...)
}

// GenerateWithDiagnosticsContext validates a schema once and returns generated Go files
// alongside any non-error diagnostics such as warnings.
//
// Takes parsedSchema (*Schema) which supplies the parsed schema.
// Takes options (...GenerateOption) which configure generation and output limits.
//
// Returns GenerateResult which holds the generated files and any warnings on success.
// Returns error which is ErrNilSchema for a missing schema, a *VetError for semantic
// errors or the cause of a generation failure or cancellation.
func GenerateWithDiagnosticsContext(ctx context.Context, parsedSchema *Schema, options ...GenerateOption) (GenerateResult, error) {
	if parsedSchema == nil || parsedSchema.definition == nil {
		return GenerateResult{Files: nil, Diagnostics: nil}, ErrNilSchema
	}
	generationOptions := applyGenerateOptions(options)
	if err := checkGeneratorVersion(generationOptions.GeneratorVersion); err != nil {
		return GenerateResult{Files: nil, Diagnostics: nil}, err
	}
	diagnostics, err := VetContext(ctx, parsedSchema)
	if err != nil {
		return GenerateResult{Files: nil, Diagnostics: nil}, err
	}
	if generationOptions.EmitDigest {
		diagnostics = append(diagnostics, convertDiagnostics(compatibility.VetDigest(parsedSchema.definition))...)
	}
	if hasErrorDiagnostic(diagnostics) {
		return GenerateResult{Files: nil, Diagnostics: nil}, &VetError{Diagnostics: diagnostics}
	}
	internalFiles, err := codegen.GenerateContext(ctx, parsedSchema.definition, generationOptions)
	if err != nil {
		return GenerateResult{Files: nil, Diagnostics: nil}, generationError(err)
	}
	return GenerateResult{
		Files:       generatedFiles(internalFiles),
		Diagnostics: diagnostics,
	}, nil
}

// parseError converts a parser failure into a *ParseError and passes other errors on.
//
// Takes err (error) which comes from the parser or formatter.
//
// Returns error which is a *ParseError for structured parse failures.
func parseError(err error) error {
	internalError, ok := errors.AsType[*parser.ParseError](err)
	if !ok {
		return err
	}
	return &ParseError{Diagnostics: convertDiagnostics(internalError.Diagnostics), cause: internalError.Cause}
}

// failureDiagnostic converts a failed check into an error diagnostic.
//
// Takes err (error) which explains why the check could not run or finish.
// Takes missingInputCode (string) which identifies a nil or empty input.
//
// Returns Diagnostic which carries the classified code and the error message.
func failureDiagnostic(err error, missingInputCode string) Diagnostic {
	return Diagnostic{Code: failureCode(err, missingInputCode), Message: err.Error(), File: "", Line: 0, Column: 0, Severity: SeverityError}
}

// generationError preserves both the invalid path and prefix errors for callers.
//
// Takes err (error) which identifies the generation failure.
//
// Returns error which preserves the cause and matches ErrInvalidPath for invalid
// prefixes.
func generationError(err error) error {
	if errors.Is(err, codegen.ErrInvalidPrefix) {
		return fmt.Errorf("generate code: %w: %w", ErrInvalidPath, err)
	}
	return fmt.Errorf("generate code: %w", err)
}

// generatedFiles transfers ownership of the source buffers to the caller.
//
// Takes internalFiles ([]codegen.GeneratedFile) which contains the generated source
// buffers.
//
// Returns []GeneratedFile which contains the original buffers without copying their
// bytes.
func generatedFiles(internalFiles []codegen.GeneratedFile) []GeneratedFile {
	result := make([]GeneratedFile, len(internalFiles))
	for index := range internalFiles {
		result[index] = GeneratedFile{
			Name:    internalFiles[index].Name,
			Content: internalFiles[index].Content,
		}
	}
	return result
}
