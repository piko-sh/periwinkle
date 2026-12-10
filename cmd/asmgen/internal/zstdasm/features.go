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

package zstdasm

import (
	"piko.sh/asmgen"

	"piko.sh/periwinkle/cmd/asmgen/internal/asmarch"
)

const (
	// featuresBaseName names the generated CPU feature assembly file.
	featuresBaseName = "asm_features"
)

var (
	// cpuFeaturesContract states the read-only terminating contract for CPUID dispatch.
	cpuFeaturesContract = asmarch.RocqContract{
		Premises:   nil,
		Writes:     asmarch.WritesNone,
		Alias:      "",
		Terminates: true,
	}
)

// featuresFileGroup defines zstd/asm_features_amd64.s.
//
// Returns asmgen.FileGroup[Port] holding the amd64 CPUID and XGETBV query.
func featuresFileGroup() asmgen.FileGroup[Port] {
	frameSize := asmarch.MustFrameSize(asmarch.CPUFeaturesSignature, 0)
	return asmgen.FileGroup[Port]{
		BaseName:        featuresBaseName,
		OutputDir:       zstdOutputDir,
		BuildConstraint: asmarch.NativeConstraint,
		Includes:        asmarch.StandardIncludes,
		Architectures:   asmarch.OnlyAMD64,
		Handlers: []asmgen.HandlerDefinition[Port]{
			asmarch.KernelHandler("transposeCPUFeatures", "transposeCPUFeatures reads CPU features and OS register state for AVX2 dispatch.", frameSize, asmarch.OnlyAMD64, cpuFeaturesContract,
				func(e *asmgen.Emitter, arch Port) { arch.EmitCPUFeatures(e) }),
		},
	}
}
