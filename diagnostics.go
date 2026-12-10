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
	"errors"
	"fmt"
	"slices"
	"strconv"
	"strings"

	"piko.sh/periwinkle/internal/schema"
)

// Severity distinguishes errors from warnings.
type Severity uint8

const (
	// SeverityError marks a finding that prevents generation.
	SeverityError Severity = iota

	// SeverityWarning marks a finding that allows generation to proceed.
	SeverityWarning
)

var (
	// ErrVetFailed identifies a semantic error that prevented generation.
	ErrVetFailed = errors.New("periwinkle: schema failed semantic vetting")
)

// String names the diagnostic severity.
//
// Returns string which is "error", "warning" or "unknown".
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-COMPAT-VET
//rocq:ensures len(result) > 0 claim=P-COMPAT-VET
func (s Severity) String() string {
	switch s {
	case SeverityError:
		return "error"
	case SeverityWarning:
		return "warning"
	default:
		return "unknown"
	}
}

// Diagnostic describes a problem found while parsing, resolving or checking a schema.
type Diagnostic struct {
	// Code identifies the violated constraint.
	Code string

	// Message explains the finding.
	Message string

	// File names the source when a filename was supplied.
	File string

	// Line gives the one-based source line or zero when unknown.
	Line int

	// Column gives the one-based source column in Unicode code points, or zero when unknown.
	// A tab counts as one column.
	Column int

	// Severity distinguishes errors from warnings.
	Severity Severity
}

// String formats the diagnostic and includes a column only when the line is known.
//
// Returns string which includes the available source location, code and message.
func (d Diagnostic) String() string {
	var builder strings.Builder
	builder.WriteString(d.File)
	if d.Line > 0 {
		if d.File != "" {
			builder.WriteByte(':')
		}
		builder.WriteString(strconv.Itoa(d.Line))
		if d.Column > 0 {
			builder.WriteByte(':')
			builder.WriteString(strconv.Itoa(d.Column))
		}
	}
	if builder.Len() > 0 {
		builder.WriteString(": ")
	}
	builder.WriteByte('[')
	builder.WriteString(d.Code)
	builder.WriteString("] ")
	builder.WriteString(d.Message)
	return builder.String()
}

// CompatibilityError describes a change that breaks wire compatibility.
type CompatibilityError struct {
	// Code identifies the violated constraint.
	Code string

	// Message explains the finding.
	Message string

	// Subject names the affected schema item when known.
	Subject string
}

// String formats the compatibility error for display.
//
// Returns string which includes the code, optional subject and explanation.
func (e CompatibilityError) String() string {
	if e.Subject != "" {
		return fmt.Sprintf("[%s] %s: %s", e.Code, e.Subject, e.Message)
	}
	return fmt.Sprintf("[%s] %s", e.Code, e.Message)
}

// VetError lists the findings that prevented generation.
type VetError struct {
	// Diagnostics lists the errors and warnings from the failed validation.
	Diagnostics []Diagnostic
}

// Error formats the diagnostics in order.
//
// Returns string which separates findings with newlines or gives the ErrVetFailed message
// for a nil or empty report.
func (e *VetError) Error() string {
	if e == nil || len(e.Diagnostics) == 0 {
		return ErrVetFailed.Error()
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

// Unwrap identifies a failed schema check.
//
// Returns error which is ErrVetFailed, even for a nil receiver.
func (*VetError) Unwrap() error {
	return ErrVetFailed
}

// ParseError lists the findings that stopped Parse or Format. errors.Is matches it
// against ErrSchemaSyntax, ErrSchemaEncoding or ErrSchemaLimit.
type ParseError struct {
	// cause identifies the kind of failure.
	cause error

	// Diagnostics lists the errors in source order.
	Diagnostics []Diagnostic
}

// Error formats the diagnostics in order.
//
// Returns string which separates findings with newlines or gives the underlying error
// message when there are no findings.
func (e *ParseError) Error() string {
	if e == nil || len(e.Diagnostics) == 0 {
		return e.Unwrap().Error()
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

// Unwrap identifies the cause of the parse failure.
//
// Returns error which is ErrSchemaSyntax, ErrSchemaEncoding or ErrSchemaLimit. A nil
// receiver or missing cause yields ErrSchemaSyntax.
func (e *ParseError) Unwrap() error {
	if e == nil || e.cause == nil {
		return ErrSchemaSyntax
	}
	return e.cause
}

// failureCode selects the diagnostic code for a check that could not finish.
//
// Takes err (error) which comes from VetContext, VetLineageContext or
// CheckCompatibilityContext.
// Takes missingInputCode (string) which identifies a nil or empty input.
//
// Returns string which is missingInputCode for a missing input, or P000 for a check that
// stopped before it finished, such as on cancellation.
func failureCode(err error, missingInputCode string) string {
	if errors.Is(err, ErrNilSchema) || errors.Is(err, ErrNilLineage) || errors.Is(err, ErrEmptyLineage) {
		return missingInputCode
	}
	return schema.CodeLimit
}

// convertDiagnostics copies schema findings in reporting order.
//
// Takes input ([]schema.Diagnostic) which lists the findings in reporting order.
//
// Returns []Diagnostic which is nil when there are no findings.
func convertDiagnostics(input []schema.Diagnostic) []Diagnostic {
	if len(input) == 0 {
		return nil
	}
	result := make([]Diagnostic, len(input))
	for index := range input {
		severity := SeverityError
		if input[index].Severity == schema.SeverityWarning {
			severity = SeverityWarning
		}
		result[index] = Diagnostic{
			Code:     input[index].Code,
			Message:  input[index].Message,
			File:     input[index].Position.File,
			Line:     input[index].Position.Line,
			Column:   input[index].Position.Column,
			Severity: severity,
		}
	}
	return result
}

// hasErrorDiagnostic reports whether any diagnostic in diagnostics has SeverityError.
//
// Takes diagnostics ([]Diagnostic) which lists the findings to inspect.
//
// Returns bool which reports whether any error blocks generation.
func hasErrorDiagnostic(diagnostics []Diagnostic) bool {
	return slices.ContainsFunc(diagnostics, func(item Diagnostic) bool {
		return item.Severity == SeverityError
	})
}
