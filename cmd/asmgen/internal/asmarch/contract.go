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
	"strings"

	"piko.sh/asmgen"
)

const (
	// WritesNone declares a read-only assembly kernel in RocqHopper contracts.
	WritesNone = "none"

	// amd64PreservedRegisters lists the Go ABI0 registers preserved on amd64.
	amd64PreservedRegisters = "BP"

	// arm64PreservedRegisters lists the Go ABI0 registers preserved on arm64.
	arm64PreservedRegisters = "R28 R29"

	// baseContractDirectives counts the fixed directive lines outside premises.
	baseContractDirectives = 5
)

// RocqContract describes the Go ABI0 RocqHopper contract emitted above a TEXT block.
type RocqContract struct {
	// Writes gives the //rocq:writes footprint expression.
	Writes string

	// Alias gives an optional //rocq:alias predicate.
	Alias string

	// Premises lists the //rocq:premise bodies in emission order.
	Premises []string

	// Terminates controls whether //rocq:terminates is emitted.
	Terminates bool
}

var (
	// ReadOnlyContract states the read-only Go ABI0 contract without a loop bound.
	ReadOnlyContract = RocqContract{
		Premises:   nil,
		Writes:     WritesNone,
		Alias:      "",
		Terminates: false,
	}

	// ReadOnlyLoopContract states the terminating read-only Go ABI0 contract.
	ReadOnlyLoopContract = RocqContract{
		Premises:   nil,
		Writes:     WritesNone,
		Alias:      "",
		Terminates: true,
	}
)

// Render formats the contract lines for the given target architecture.
//
// Takes architecture (asmgen.Architecture) which selects the preserved ABI0 registers.
//
// Returns []string holding the //rocq: directive lines in canonical order.
func (c RocqContract) Render(architecture asmgen.Architecture) []string {
	preserved := amd64PreservedRegisters
	if architecture == asmgen.ArchitectureARM64 {
		preserved = arm64PreservedRegisters
	}
	lines := make([]string, 0, len(c.Premises)+baseContractDirectives)
	lines = append(lines, "//rocq:abi go")
	for _, premise := range c.Premises {
		lines = append(lines, "//rocq:premise "+premise)
	}
	lines = append(lines, "//rocq:preserves "+preserved, "//rocq:writes "+c.Writes)
	if c.Terminates {
		lines = append(lines, "//rocq:terminates")
	}
	if c.Alias != "" {
		lines = append(lines, "//rocq:alias "+c.Alias)
	}
	return lines
}

// KernelHandler constructs a NOSPLIT handler definition with its RocqHopper contract.
//
// Takes name (string) which is the Go assembly symbol name.
// Takes summary (string) which is the one-line comment above the contract.
// Takes frameSize (string) which is the TEXT frame operand.
// Takes targets ([]asmgen.Architecture) which restricts the target architectures.
// Takes contract (RocqContract) which specifies the handler's RocqHopper directives.
// Takes emit (func(*asmgen.Emitter, A)) which emits the body.
//
// Returns asmgen.HandlerDefinition[A] ready for a FileGroup.
func KernelHandler[A asmgen.ArchitecturePort](
	name string,
	summary string,
	frameSize string,
	targets []asmgen.Architecture,
	contract RocqContract,
	emit func(*asmgen.Emitter, A),
) asmgen.HandlerDefinition[A] {
	return WithRocqContract(asmgen.HandlerDefinition[A]{
		Name:          name,
		Comment:       summary,
		Flags:         NoSplit,
		FrameSize:     frameSize,
		Architectures: targets,
		Emit:          emit,
	}, contract)
}

// WithRocqContract attaches a rendered RocqHopper contract to a handler definition via
// asmgen's CommentFunction hook.
//
// Takes definition (asmgen.HandlerDefinition[A]) which is the handler to annotate.
// Takes contract (RocqContract) which specifies the handler's RocqHopper directives.
//
// Returns asmgen.HandlerDefinition[A] with CommentFunction set.
func WithRocqContract[A asmgen.ArchitecturePort](
	definition asmgen.HandlerDefinition[A],
	contract RocqContract,
) asmgen.HandlerDefinition[A] {
	summary := definition.Comment
	definition.Comment = ""
	definition.CommentFunction = func(architecture asmgen.Architecture) string {
		lines := strings.Join(contract.Render(architecture), "\n")
		if summary == "" {
			return lines
		}
		return summary + "\n\n" + lines
	}
	return definition
}
