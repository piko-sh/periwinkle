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
	"fmt"

	"piko.sh/asmgen"
)

// MustSignature constructs an ABI0 signature at package initialisation and panics if the
// static parameter list is invalid.
//
// Takes arguments ([]asmgen.Parameter) which are the Go argument parameters.
// Takes results ([]asmgen.Parameter) which are the Go result parameters.
//
// Returns asmgen.Signature holding the laid-out frame.
func MustSignature(arguments []asmgen.Parameter, results []asmgen.Parameter) asmgen.Signature {
	signature, err := asmgen.NewSignature(arguments, results)
	if err != nil {
		panic(fmt.Sprintf("invalid ABI0 signature: %v", err))
	}
	return signature
}

// MustFrameSize computes the TEXT frame operand for locals and panics if invalid.
//
// Takes signature (asmgen.Signature) which holds the laid-out argument frame.
// Takes locals (int) which is the local stack frame size in bytes.
//
// Returns string holding the TEXT frame operand such as "$0-24".
func MustFrameSize(signature asmgen.Signature, locals int) string {
	frameSize, err := signature.FrameSize(locals)
	if err != nil {
		panic(fmt.Sprintf("invalid frame size: %v", err))
	}
	return frameSize
}

// SlotOperand resolves a named ABI0 slot to its FP-relative operand string, recording a
// failure on e if the slot name does not exist.
//
// Takes e (*asmgen.Emitter) which records any lookup failure.
// Takes signature (asmgen.Signature) which holds the laid-out ABI0 frame.
// Takes name (string) which names the slot, such as "data_base" or "ret".
//
// Returns string holding the operand text such as "data_base+0(FP)".
func SlotOperand(e *asmgen.Emitter, signature asmgen.Signature, name string) string {
	slot, err := signature.Slot(name)
	if err != nil {
		e.Fail("resolving ABI0 slot %q: %w", name, err)
		return ""
	}
	return slot.Operand()
}
