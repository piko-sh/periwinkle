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

package wireasm

import (
	"piko.sh/asmgen"

	"piko.sh/periwinkle/cmd/asmgen/internal/asmarch"
)

const (
	// wireOutputDir names the wire package directory relative to the repository root.
	wireOutputDir = "wire"
)

var (
	// wordMasksSignature lays out func(table []byte, limit uint32) (within, zero uint32).
	wordMasksSignature = asmarch.MustSignature(
		[]asmgen.Parameter{
			{Name: "table", Kind: asmgen.ParameterSlice},
			{Name: "limit", Kind: asmgen.ParameterWord32},
		},
		[]asmgen.Parameter{
			{Name: "within", Kind: asmgen.ParameterWord32},
			{Name: "zero", Kind: asmgen.ParameterWord32},
		},
	)

	// blobOffsetsSignature lays out func(offsets []byte, maxEntryBytes uint32) (valid bool).
	blobOffsetsSignature = asmarch.MustSignature(
		[]asmgen.Parameter{
			{Name: "offsets", Kind: asmgen.ParameterSlice},
			{Name: "maxEntryBytes", Kind: asmgen.ParameterWord32},
		},
		[]asmgen.Parameter{
			{Name: "valid", Kind: asmgen.ParameterByte},
		},
	)

	// utf8ValidateSignature lays out func(data []byte) (valid, allASCII bool).
	utf8ValidateSignature = asmarch.MustSignature(
		[]asmgen.Parameter{
			{Name: "data", Kind: asmgen.ParameterSlice},
		},
		[]asmgen.Parameter{
			{Name: "valid", Kind: asmgen.ParameterByte},
			{Name: "allASCII", Kind: asmgen.ParameterByte},
		},
	)

	_ Port = (*amd64Adapter)(nil)

	_ Port = (*arm64Adapter)(nil)

	_ asmgen.HandlerValidator = (*amd64Adapter)(nil)

	_ asmgen.HandlerValidator = (*arm64Adapter)(nil)
)

// Port extends asmgen.ArchitecturePort with the kernel emitters for package wire.
type Port interface {
	asmgen.ArchitecturePort

	// EmitWordMasks emits the block-prefix word bounds and zero mask scan.
	//
	// Takes e (*asmgen.Emitter) which receives the instructions.
	// Takes lanes (int) which selects the vector lane count.
	EmitWordMasks(e *asmgen.Emitter, lanes int)

	// EmitCPUFeatures emits the CPUID and XGETBV capability query.
	//
	// Takes e (*asmgen.Emitter) which receives the instructions.
	EmitCPUFeatures(e *asmgen.Emitter)

	// EmitBlobOffsets emits the 32-bit blob offset monotonicity and length scan.
	//
	// Takes e (*asmgen.Emitter) which receives the instructions.
	// Takes lanes (int) which selects the vector lane count.
	EmitBlobOffsets(e *asmgen.Emitter, lanes int)

	// EmitBlobOffsets16 emits the 16-bit blob offset monotonicity and length scan.
	//
	// Takes e (*asmgen.Emitter) which receives the instructions.
	// Takes lanes (int) which selects the vector lane width.
	EmitBlobOffsets16(e *asmgen.Emitter, lanes int)

	// EmitUTF8Validate emits the ASCII fast path and Keiser-Lemire UTF-8 validator.
	//
	// Takes e (*asmgen.Emitter) which receives the instructions and lookup tables.
	// Takes lanes (int) which selects the vector lane width.
	EmitUTF8Validate(e *asmgen.Emitter, lanes int)
}

// amd64Adapter implements Port and asmgen.HandlerValidator for amd64 wire kernels.
type amd64Adapter struct {
	asmarch.AMD64Base
}

// EmitWordMasks emits the AVX2 or AVX-512 word mask scan.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes lanes (int) which is 8 for AVX2 or 16 for AVX-512.
func (a *amd64Adapter) EmitWordMasks(e *asmgen.Emitter, lanes int) {
	emitWordMasksAVX(e, a.AMD64Arch, lanes)
}

// EmitCPUFeatures emits the amd64 CPUID and XGETBV capability probe.
//
// Takes e (*asmgen.Emitter) which receives the query instructions.
func (a *amd64Adapter) EmitCPUFeatures(e *asmgen.Emitter) {
	asmarch.EmitCPUFeatures(e, a.AMD64Arch)
}

// EmitBlobOffsets emits the AVX2 or AVX-512 32-bit blob offset checker.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes lanes (int) which is 8 for AVX2 or 16 for AVX-512.
func (a *amd64Adapter) EmitBlobOffsets(e *asmgen.Emitter, lanes int) {
	emitBlobOffsetsAMD64(e, a.AMD64Arch, lanes)
}

// EmitBlobOffsets16 emits the AVX2 or AVX-512 16-bit blob offset checker.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes lanes (int) which is 8 for AVX2 or 16 for AVX-512.
func (a *amd64Adapter) EmitBlobOffsets16(e *asmgen.Emitter, lanes int) {
	emitBlobOffsets16AMD64(e, a.AMD64Arch, lanes)
}

// EmitUTF8Validate emits the AVX2 or AVX-512 UTF-8 validator and its lookup tables.
//
// Takes e (*asmgen.Emitter) which receives the instructions and tables.
// Takes lanes (int) which is 8 for AVX2 or 16 for AVX-512.
func (a *amd64Adapter) EmitUTF8Validate(e *asmgen.Emitter, lanes int) {
	if lanes == asmarch.AVX512Lanes {
		emitUTF8ValidateAVX512(e, a.AMD64Arch)
		return
	}
	emitUTF8ValidateAVX2(e, a.AMD64Arch)
}

// arm64Adapter implements Port and asmgen.HandlerValidator for arm64 wire kernels.
type arm64Adapter struct {
	asmarch.ARM64Base
}

// EmitWordMasks emits the NEON word mask scan.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes lanes (int) which must be asmarch.NEONLanes.
func (a *arm64Adapter) EmitWordMasks(e *asmgen.Emitter, lanes int) {
	if lanes != asmarch.NEONLanes {
		e.Fail("%w: arm64 word masks expects %d lanes, got %d", asmarch.ErrUnsupportedArchitecture, asmarch.NEONLanes, lanes)
		return
	}
	emitWordMasksNEON(e, a.ARM64Arch)
}

// EmitCPUFeatures records a failure because arm64 does not emit CPUID probes.
//
// Takes e (*asmgen.Emitter) which records the failure.
func (*arm64Adapter) EmitCPUFeatures(e *asmgen.Emitter) {
	e.Fail("%w: arm64 does not emit CPUID probes", asmarch.ErrUnsupportedArchitecture)
}

// EmitBlobOffsets emits the NEON 32-bit blob offset checker.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes lanes (int) which must be asmarch.NEONLanes.
func (a *arm64Adapter) EmitBlobOffsets(e *asmgen.Emitter, lanes int) {
	if lanes != asmarch.NEONLanes {
		e.Fail("%w: arm64 blob offsets expects %d lanes, got %d", asmarch.ErrUnsupportedArchitecture, asmarch.NEONLanes, lanes)
		return
	}
	emitBlobOffsetsNEON(e, a.ARM64Arch, asmarch.WordBytes, "S4")
}

// EmitBlobOffsets16 emits the NEON 16-bit blob offset checker.
//
// Takes e (*asmgen.Emitter) which receives the scan instructions.
// Takes lanes (int) which must be asmarch.NEONLanes.
func (a *arm64Adapter) EmitBlobOffsets16(e *asmgen.Emitter, lanes int) {
	if lanes != asmarch.NEONLanes {
		e.Fail("%w: arm64 16-bit blob offsets expects %d lanes, got %d", asmarch.ErrUnsupportedArchitecture, asmarch.NEONLanes, lanes)
		return
	}
	emitBlobOffsetsNEON(e, a.ARM64Arch, blobOffset16Bytes, "H8")
}

// EmitUTF8Validate emits the NEON UTF-8 validator and its lookup tables.
//
// Takes e (*asmgen.Emitter) which receives the instructions and tables.
// Takes lanes (int) which must be asmarch.NEONLanes.
func (a *arm64Adapter) EmitUTF8Validate(e *asmgen.Emitter, lanes int) {
	if lanes != asmarch.NEONLanes {
		e.Fail("%w: arm64 UTF-8 validator expects %d lanes, got %d", asmarch.ErrUnsupportedArchitecture, asmarch.NEONLanes, lanes)
		return
	}
	emitUTF8ValidateNEON(e, a.ARM64Arch)
}

// Architectures returns the target architecture adapters for wire assembly generation.
//
// Returns []Port containing the amd64 and arm64 wire adapters.
func Architectures() []Port {
	return []Port{
		&amd64Adapter{AMD64Base: asmarch.NewAMD64Base()},
		&arm64Adapter{ARM64Base: asmarch.NewARM64Base()},
	}
}

// FileGroups defines every assembly file generated for package wire.
//
// Returns []asmgen.FileGroup[Port] in deterministic output order.
func FileGroups() []asmgen.FileGroup[Port] {
	return []asmgen.FileGroup[Port]{
		featuresFileGroup(),
		wordMasksFileGroup(),
		blobOffsetsFileGroup(),
		utf8FileGroup(),
	}
}
