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

package asmarch

import (
	"context"
	"errors"
	"fmt"
	"strings"

	"piko.sh/asmgen"
	"piko.sh/asmgen/asmamd64"
)

var (
	// ErrDuplicateLabel reports a handler body defining the same label twice.
	ErrDuplicateLabel = errors.New("duplicate label in handler")

	// ErrMissingReturn reports a handler body with no RET instruction.
	ErrMissingReturn = errors.New("handler body has no RET instruction")

	// ErrMissingVZeroUpper reports a YMM/ZMM handler returning without VZEROUPPER.
	ErrMissingVZeroUpper = errors.New("handler uses wide AVX registers without VZEROUPPER before RET")

	_ asmgen.HandlerValidator = (*AMD64Base)(nil)

	_ asmgen.HandlerValidator = (*ARM64Base)(nil)
)

// handlerValidatorState tracks labels and wide-AVX cleanliness while scanning a handler.
type handlerValidatorState struct {
	// labels records every label seen in the handler body.
	labels map[string]struct{}

	// checkVZeroUpper enables amd64 VZEROUPPER enforcement.
	checkVZeroUpper bool

	// hasReturn records whether at least one RET instruction was seen.
	hasReturn bool

	// usesWideAVX records whether any instruction referenced a YMM or ZMM register.
	usesWideAVX bool

	// cleanUpper records whether VZEROUPPER ran since the last wide AVX instruction.
	cleanUpper bool
}

// checkLine validates one trimmed non-empty, non-comment assembly line.
//
// Takes name (string) which names the handler for diagnostics.
// Takes line (string) which is one trimmed assembly line.
//
// Returns error when the line violates a label or VZEROUPPER invariant.
func (s *handlerValidatorState) checkLine(name string, line string) error {
	if label, isLabel := strings.CutSuffix(line, ":"); isLabel {
		if _, duplicate := s.labels[label]; duplicate {
			return fmt.Errorf("%s: %w: %q", name, ErrDuplicateLabel, label)
		}
		s.labels[label] = struct{}{}
		return nil
	}
	fields := strings.Fields(line)
	switch fields[0] {
	case asmamd64.OperationReturn:
		s.hasReturn = true
		if s.checkVZeroUpper && s.usesWideAVX && !s.cleanUpper {
			return fmt.Errorf("%s: %w", name, ErrMissingVZeroUpper)
		}
	case asmamd64.OperationVexZeroUpper:
		if s.checkVZeroUpper {
			s.cleanUpper = true
		}
	default:
		if s.checkVZeroUpper && usesWideVectorRegister(line) {
			s.usesWideAVX = true
			s.cleanUpper = false
		}
	}
	return nil
}

// ValidateHandler checks label uniqueness, return presence and VZEROUPPER hygiene.
//
// Takes name (string) which names the handler being validated.
// Takes body (string) which holds the emitted handler assembly.
//
// Returns error when the handler violates an amd64 invariant.
func (*AMD64Base) ValidateHandler(ctx context.Context, name string, body string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	return ValidateHandlerBody(name, body, true)
}

// ValidateHandler checks label uniqueness and return presence on arm64.
//
// Takes name (string) which names the handler being validated.
// Takes body (string) which holds the emitted handler assembly.
//
// Returns error when the handler violates an arm64 invariant.
func (*ARM64Base) ValidateHandler(ctx context.Context, name string, body string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	return ValidateHandlerBody(name, body, false)
}

// ValidateHandlerBody verifies structural invariants shared across emitted handler
// bodies, plus VZEROUPPER hygiene when checkVZeroUpper is true.
//
// Takes name (string) which names the handler for diagnostics.
// Takes body (string) which contains the emitted assembly lines.
// Takes checkVZeroUpper (bool) which enables amd64 wide-vector exit checks.
//
// Returns error when a structural invariant fails.
func ValidateHandlerBody(name string, body string, checkVZeroUpper bool) error {
	state := handlerValidatorState{
		labels:          make(map[string]struct{}),
		checkVZeroUpper: checkVZeroUpper,
		hasReturn:       false,
		usesWideAVX:     false,
		cleanUpper:      false,
	}
	for raw := range strings.SplitSeq(body, "\n") {
		line := strings.TrimSpace(raw)
		if line == "" || strings.HasPrefix(line, "//") {
			continue
		}
		if err := state.checkLine(name, line); err != nil {
			return err
		}
	}
	if !state.hasReturn {
		return fmt.Errorf("%s: %w", name, ErrMissingReturn)
	}
	return nil
}

// usesWideVectorRegister reports whether an amd64 instruction references a YMM or ZMM
// register.
//
// Takes line (string) which is one trimmed assembly instruction line.
//
// Returns bool which is true when any operand token names a Y0..Y31 or Z0..Z31 register.
func usesWideVectorRegister(line string) bool {
	fields := strings.Fields(line)
	if len(fields) < 2 {
		return false
	}
	for _, token := range fields[1:] {
		cleaned := strings.Trim(token, ",()")
		if len(cleaned) < 2 {
			continue
		}
		prefix := cleaned[0]
		if (prefix == 'Y' || prefix == 'Z') && cleaned[1] >= '0' && cleaned[1] <= '9' {
			return true
		}
	}
	return false
}
