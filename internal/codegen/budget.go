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

package codegen

import (
	"bytes"
	"context"
	"fmt"
	"go/token"
	"math"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// DefaultMaxFileBytes limits a single generated file to 64 MiB by default.
	DefaultMaxFileBytes = 64 << 20

	// DefaultMaxTotalBytes limits a generation call to 256 MiB by default.
	DefaultMaxTotalBytes = 256 << 20

	// cancelCheckMask selects every 1,024th operation for a cancellation check.
	cancelCheckMask = 1023
)

// methodName identifies a method by its receiver type and name.
type methodName struct {
	// receiver names the receiver type without a pointer.
	receiver string

	// name names the method.
	name string
}

// packageOutput shares declarations and limits across the files of one Go package.
type packageOutput struct {
	// done closes when the caller cancels generation.
	done <-chan struct{}

	// names tracks package declarations.
	names map[string]token.Token

	// methods tracks the methods declared on each generated type.
	methods map[methodName]struct{}

	// generatorVersion holds the semantic version written into each file header.
	generatorVersion string

	// perFile caps the size of each output file in bytes.
	perFile int

	// remaining counts the bytes available across all unfinished files.
	remaining int
}

// checkSchema rejects a revision whose embedded bytes cannot fit in the remaining output.
//
// Takes definition (*schema.Schema) which supplies the canonical and lineage encodings.
//
// Returns error which wraps ErrOutputLimit when either byte budget would be exceeded.
func (b *packageOutput) checkSchema(definition *schema.Schema) error {
	if !fitsOutput(len(definition.CanonicalASTBytes), len(definition.LineageASTBytes), min(b.perFile, b.remaining)) {
		return fmt.Errorf("%w: the embedded schema needs %d and %d bytes, %d are left",
			ErrOutputLimit, len(definition.CanonicalASTBytes), len(definition.LineageASTBytes), min(b.perFile, b.remaining))
	}
	return nil
}

// sourceBuffer rejects writes that would pass the current file limit.
type sourceBuffer struct {
	// tree supplies the budget and records the first failed write.
	tree *syntax

	// content holds the accepted bytes in source order.
	content bytes.Buffer

	// writes counts checked writes so cancellation is polled periodically.
	writes uint
}

// Write appends a complete chunk of generated Go source.
//
// Takes data ([]byte) which contains the next bytes from the printer.
//
// Returns int which counts the bytes copied, or is zero on failure.
// Returns error which reports cancellation, a size limit or a previous generation
// failure.
func (b *sourceBuffer) Write(data []byte) (int, error) {
	if !b.reserve(len(data)) {
		return 0, b.tree.err
	}
	return b.content.Write(data)
}

// reserve checks the next write before the buffer can grow.
//
// Takes size (int) which counts the bytes to append.
//
// Returns bool which reports whether the entire write fits and generation may continue.
func (b *sourceBuffer) reserve(size int) bool {
	if b.writes&cancelCheckMask == 0 {
		if !b.tree.ready() {
			return false
		}
	} else if b.tree.err != nil {
		return false
	}
	b.writes++
	if !fitsOutput(b.content.Len(), size, b.tree.limit()) {
		b.tree.err = outputLimitError(neededBytes(b.content.Len(), size), b.tree.limit())
		return false
	}
	return true
}

// text appends a string and records any failure on the syntax tree.
//
// Takes value (string) which supplies the text to insert.
func (b *sourceBuffer) text(value string) {
	if b.reserve(len(value)) {
		b.content.WriteString(value)
	}
}

// interrupted checks whether the caller cancelled generation.
//
// Returns error which is context.Canceled after cancellation and nil otherwise.
func (s *syntax) interrupted() error {
	if s.output != nil {
		select {
		case <-s.output.done:
			return context.Canceled
		default:
		}
	}
	return nil
}

// limit finds the maximum number of bytes available for the current file.
//
// Returns int which gives the smaller of the file limit and the remaining total.
func (s *syntax) limit() int {
	if s.output == nil {
		return DefaultMaxFileBytes
	}
	return min(s.output.perFile, s.output.remaining)
}

// finish charges the formatted file to the shared budget only on success.
//
// Takes source (*sourceBuffer) which holds the printed syntax tree.
//
// Returns []byte which contains the complete formatted file or is nil on failure.
// Returns error which reports invalid Go, cancellation or an exhausted budget.
func (s *syntax) finish(source *sourceBuffer) ([]byte, error) {
	if err := s.interrupted(); err != nil {
		return nil, err
	}
	result := source.content.Bytes()
	if len(result) > s.limit() {
		return nil, outputLimitError(len(result), s.limit())
	}
	if s.output != nil {
		s.output.remaining -= len(result)
	}
	s.minimumBytes = 0
	s.declarations = nil
	s.blankAssignments = nil
	s.loopDirectives = nil
	s.branchTails = nil
	s.stack = nil
	return result, nil
}

// fitsOutput checks a proposed write without adding two potentially large sizes.
//
// Takes used (int) which counts the bytes already written.
// Takes extra (int) which counts the bytes to append.
// Takes limit (int) which sets the maximum size in bytes.
//
// Returns bool which reports whether both counts are non-negative and their sum fits.
//
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:allocates 0 claim=P-CODEGEN-DET
//rocq:ensures result ==> used >= 0 && extra >= 0 claim=P-CODEGEN-DET
//rocq:ensures result ==> used <= limit claim=P-CODEGEN-DET
//rocq:ensures result ==> extra <= limit - used claim=P-CODEGEN-DET
//rocq:ensures result ==> used + extra >= used claim=P-CODEGEN-DET
//rocq:ensures result ==> used + extra <= limit claim=P-CODEGEN-DET
func fitsOutput(used, extra, limit int) bool {
	return used >= 0 && used <= limit && extra >= 0 && extra <= limit-used
}

// outputFor starts a fresh package for one generation call.
//
// Takes options (Options) which selects the file and total byte limits.
//
// Returns *packageOutput which tracks names, cancellation and remaining bytes.
func outputFor(ctx context.Context, options Options) *packageOutput {
	return &packageOutput{
		done:             ctx.Done(),
		names:            make(map[string]token.Token),
		methods:          make(map[methodName]struct{}),
		generatorVersion: resolveGeneratorVersion(options.GeneratorVersion),
		perFile:          outputLimit(options.MaxFileBytes, DefaultMaxFileBytes),
		remaining:        outputLimit(options.MaxTotalBytes, DefaultMaxTotalBytes),
	}
}

// checkGeneration discards partial output and gives cancellation precedence.
//
// Takes files ([]GeneratedFile) which contains the files generated so far.
// Takes err (error) which reports any failure during generation.
//
// Returns []GeneratedFile which contains the complete set of files or is nil on failure.
// Returns error which gives the cancellation cause or the generation error.
func checkGeneration(ctx context.Context, files []GeneratedFile, err error) ([]GeneratedFile, error) {
	if cause := context.Cause(ctx); cause != nil {
		return nil, cause
	}
	if err != nil {
		return nil, err
	}
	return files, nil
}

// outputLimit selects the configured byte limit when positive.
//
// Takes requested (int) which supplies the caller's limit.
// Takes fallback (int) which supplies the positive default.
//
// Returns int which gives the effective byte limit.
//
//rocq:requires fallback > 0 claim=P-CODEGEN-DET
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures result > 0 claim=P-CODEGEN-DET
//rocq:ensures requested > 0 ==> result == requested claim=P-CODEGEN-DET
//rocq:ensures requested <= 0 ==> result == fallback claim=P-CODEGEN-DET
func outputLimit(requested, fallback int) int {
	if requested > 0 {
		return requested
	}
	return fallback
}

// outputLimitError reports a generated file that does not fit in the bytes left for it.
//
// Takes needed (int) which gives the bytes the file needs so far, which may be less than
// the size of the whole file.
// Takes limit (int) which gives the bytes the file may use.
//
// Returns error which wraps ErrOutputLimit.
func outputLimitError(needed, limit int) error {
	return fmt.Errorf("%w: the file needs at least %d bytes but only %d bytes are left for it", ErrOutputLimit, needed, limit)
}

// neededBytes adds the bytes already written to the bytes of the next write, and stops at
// the largest int instead of overflowing.
//
// Takes used (int) which counts the bytes already written.
// Takes extra (int) which counts the bytes to append.
//
// Returns int which is the sum, or math.MaxInt when the sum does not fit.
func neededBytes(used, extra int) int {
	if extra > 0 && used > math.MaxInt-extra {
		return math.MaxInt
	}
	return used + extra
}
