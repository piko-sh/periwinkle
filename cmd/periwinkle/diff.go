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
	"bufio"
	"bytes"
	"context"
	"fmt"
	"io"
	"math"
)

const (
	// devNull names the missing side of a diff in the form patch tools expect.
	devNull = "/dev/null"
)

// writeUnifiedDiff streams a single hunk without unchanged outer lines.
//
// A missing file appears as /dev/null so patch tools create the file.
//
// Takes writer (io.Writer) which receives the output.
// Takes name (string) which identifies the file.
// Takes existing ([]byte) which supplies the current file contents.
// Takes generated ([]byte) which supplies the expected contents.
// Takes exists (bool) which reports whether the file exists.
//
// Returns error which reports cancellation or output failure.
//
//rocq:requires ctx != nil && writer != nil claim=P-FS-CONFINED
func writeUnifiedDiff(ctx context.Context, writer io.Writer, name string, existing, generated []byte, exists bool) error {
	prefix, existing, generated := changedLines(ctx, existing, generated)
	if err := context.Cause(ctx); err != nil {
		return err
	}
	if len(existing) == 0 && len(generated) == 0 {
		return nil
	}
	output := bufio.NewWriter(writer)
	oldLine, oldCount := hunkRange(prefix, existing)
	newLine, newCount := hunkRange(prefix, generated)
	oldName := "a/" + name
	if !exists {
		oldName = devNull
	}
	if _, err := fmt.Fprintf(output, "--- %s\n+++ b/%s\n@@ -%d,%d +%d,%d @@\n", oldName, name, oldLine, oldCount, newLine, newCount); err != nil {
		return fmt.Errorf("write diff heading: %w", err)
	}
	if err := writeChangedLines(ctx, output, '-', existing); err != nil {
		return fmt.Errorf("write removed lines: %w", err)
	}
	if err := writeChangedLines(ctx, output, '+', generated); err != nil {
		return fmt.Errorf("write added lines: %w", err)
	}
	if err := output.Flush(); err != nil {
		return fmt.Errorf("flush diff: %w", err)
	}
	return context.Cause(ctx)
}

// contextCancelledPeriodically checks ctx for cancellation on every 256th iteration.
//
// Takes iteration (int) which counts from zero.
//
// Returns bool which is true when this iteration checks ctx and ctx is cancelled.
func contextCancelledPeriodically(ctx context.Context, iteration int) bool {
	const cancelCheckStride = 256
	return iteration&(cancelCheckStride-1) == 0 && context.Cause(ctx) != nil
}

// changedLines isolates the hunk and counts the unchanged prefix.
//
// Takes existing ([]byte) which supplies the current file contents.
// Takes generated ([]byte) which supplies the expected contents.
//
// Returns int which counts unchanged leading lines.
// Returns []byte which aliases the changed part of existing.
// Returns []byte which aliases the changed part of generated.
//
//rocq:requires ctx != nil claim=P-FS-CONFINED
//rocq:ensures 0 <= result.0 && result.0 <= len(existing) && result.0 <= len(generated) claim=P-FS-CONFINED
//rocq:ensures len(result.1) <= len(existing) - result.0 && len(result.2) <= len(generated) - result.0 claim=P-FS-CONFINED
//rocq:ensures len(existing) == 0 || len(generated) == 0 ==> result.0 == 0 && len(result.1) == len(existing) && len(result.2) == len(generated) claim=P-FS-CONFINED
func changedLines(ctx context.Context, existing, generated []byte) (prefix int, removed, added []byte) {
	if err := context.Cause(ctx); err != nil {
		return 0, nil, nil
	}
	for len(existing) > 0 && len(generated) > 0 {
		if contextCancelledPeriodically(ctx, prefix) {
			return 0, nil, nil
		}
		end := bytes.IndexByte(existing, '\n') + 1
		if end == 0 || end > len(generated) || !bytes.Equal(existing[:end], generated[:end]) {
			break
		}
		existing = existing[end:]
		generated = generated[end:]
		prefix++
	}
	for suffix := 0; len(existing) > 0 && len(generated) > 0; suffix++ {
		if contextCancelledPeriodically(ctx, suffix) {
			return 0, nil, nil
		}
		oldStart := lastLineStart(existing)
		newStart := lastLineStart(generated)
		if !bytes.Equal(existing[oldStart:], generated[newStart:]) {
			break
		}
		existing = existing[:oldStart]
		generated = generated[:newStart]
	}

	return prefix, existing, generated
}

// lastLineStart finds the last line including any final newline.
//
// Takes data ([]byte) which supplies the bytes to process.
//
// Returns int which indexes the first byte of the final line, or zero for empty input.
//
//rocq:nopanic claim=P-FS-CONFINED
//rocq:ensures result >= 0 && result <= len(data) claim=P-FS-CONFINED
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func lastLineStart(data []byte) int {
	return bytes.LastIndexByte(bytes.TrimSuffix(data, []byte{'\n'}), '\n') + 1
}

// hunkRange uses the preceding line number when a hunk has no lines on one side.
//
// The line number stops at math.MaxInt instead of wrapping.
//
// Takes prefix (int) which counts unchanged leading lines.
// Takes data ([]byte) which supplies the bytes to process.
//
// Returns int which gives the first line number in the hunk header.
// Returns int which counts lines on this side of the hunk.
//
//rocq:ensures len(data) == 0 ==> result.0 == prefix && result.1 == 0 claim=P-FS-CONFINED
//rocq:ensures len(data) != 0 ==> 1 <= result.1 && result.1 <= len(data) claim=P-FS-CONFINED
//rocq:ensures len(data) != 0 && prefix < math.MaxInt ==> result.0 == prefix + 1 claim=P-FS-CONFINED
//rocq:ensures prefix == math.MaxInt ==> result.0 == math.MaxInt claim=P-FS-CONFINED
func hunkRange(prefix int, data []byte) (start, count int) {
	if len(data) == 0 {
		return prefix, 0
	}
	lines := bytes.Count(data, []byte{'\n'})
	if data[len(data)-1] != '\n' {
		lines++
	}
	if prefix < math.MaxInt {
		prefix++
	}
	return prefix, lines
}

// writeChangedLines preserves line endings and marks an unterminated last line.
//
// Takes writer (*bufio.Writer) which receives the output.
// Takes marker (byte) which prefixes each changed line.
// Takes data ([]byte) which supplies the bytes to process.
//
// Returns error which reports cancellation or output failure.
//
//rocq:requires ctx != nil && writer != nil claim=P-FS-CONFINED
func writeChangedLines(ctx context.Context, writer *bufio.Writer, marker byte, data []byte) error {
	if err := context.Cause(ctx); err != nil {
		return err
	}
	lineIndex := 0
	for line := range bytes.Lines(data) {
		if contextCancelledPeriodically(ctx, lineIndex) {
			return context.Cause(ctx)
		}
		lineIndex++
		if err := writer.WriteByte(marker); err != nil {
			return err
		}
		if _, err := writer.Write(line); err != nil {
			return err
		}
		if !bytes.HasSuffix(line, []byte{'\n'}) {
			if _, err := writer.WriteString("\n\\ No newline at end of file\n"); err != nil {
				return err
			}
		}
	}
	return context.Cause(ctx)
}
