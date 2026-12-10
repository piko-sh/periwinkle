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

package wireasm_test

import (
	"testing"

	"github.com/stretchr/testify/require"
	"piko.sh/asmgen"

	"piko.sh/periwinkle/cmd/asmgen/internal/asmarch"
	"piko.sh/periwinkle/cmd/asmgen/internal/wireasm"
)

func TestArchitecturesTargetAMD64AndARM64(t *testing.T) {
	t.Parallel()

	ports := wireasm.Architectures()
	require.Len(t, ports, 2)
	require.Equal(t, asmgen.ArchitectureAMD64, ports[0].Arch())
	require.Equal(t, asmgen.ArchitectureARM64, ports[1].Arch())
	require.Len(t, wireasm.FileGroups(), 4)
}

func TestARM64AdapterRejectsUnsupportedKernels(t *testing.T) {
	t.Parallel()

	arm64 := wireasm.Architectures()[1]
	for name, emit := range map[string]func(*asmgen.Emitter){
		"cpu features":    arm64.EmitCPUFeatures,
		"word masks":      func(e *asmgen.Emitter) { arm64.EmitWordMasks(e, asmarch.AVX2Lanes) },
		"blob offsets":    func(e *asmgen.Emitter) { arm64.EmitBlobOffsets(e, asmarch.AVX2Lanes) },
		"blob offsets 16": func(e *asmgen.Emitter) { arm64.EmitBlobOffsets16(e, asmarch.AVX512Lanes) },
		"utf8 validation": func(e *asmgen.Emitter) { arm64.EmitUTF8Validate(e, asmarch.AVX2Lanes) },
	} {
		emitter := asmgen.NewEmitter()
		emit(emitter)
		require.ErrorIs(t, emitter.Err(), asmarch.ErrUnsupportedArchitecture, name)
	}
}

func TestAdaptersEmitValidHandlers(t *testing.T) {
	t.Parallel()

	ports := wireasm.Architectures()
	amd64, arm64 := ports[0], ports[1]
	for _, testCase := range []struct {
		port wireasm.Port
		emit func(wireasm.Port, *asmgen.Emitter)
		name string
	}{
		{name: "amd64 cpu", port: amd64, emit: func(p wireasm.Port, e *asmgen.Emitter) { p.EmitCPUFeatures(e) }},
		{name: "amd64 masks avx2", port: amd64, emit: func(p wireasm.Port, e *asmgen.Emitter) { p.EmitWordMasks(e, asmarch.AVX2Lanes) }},
		{name: "amd64 masks avx512", port: amd64, emit: func(p wireasm.Port, e *asmgen.Emitter) { p.EmitWordMasks(e, asmarch.AVX512Lanes) }},
		{name: "amd64 blobs avx2", port: amd64, emit: func(p wireasm.Port, e *asmgen.Emitter) { p.EmitBlobOffsets(e, asmarch.AVX2Lanes) }},
		{name: "amd64 blobs16 avx512", port: amd64, emit: func(p wireasm.Port, e *asmgen.Emitter) { p.EmitBlobOffsets16(e, asmarch.AVX512Lanes) }},
		{name: "amd64 utf8 avx2", port: amd64, emit: func(p wireasm.Port, e *asmgen.Emitter) { p.EmitUTF8Validate(e, asmarch.AVX2Lanes) }},
		{name: "amd64 utf8 avx512", port: amd64, emit: func(p wireasm.Port, e *asmgen.Emitter) { p.EmitUTF8Validate(e, asmarch.AVX512Lanes) }},
		{name: "arm64 masks", port: arm64, emit: func(p wireasm.Port, e *asmgen.Emitter) { p.EmitWordMasks(e, asmarch.NEONLanes) }},
		{name: "arm64 blobs", port: arm64, emit: func(p wireasm.Port, e *asmgen.Emitter) { p.EmitBlobOffsets(e, asmarch.NEONLanes) }},
		{name: "arm64 blobs16", port: arm64, emit: func(p wireasm.Port, e *asmgen.Emitter) { p.EmitBlobOffsets16(e, asmarch.NEONLanes) }},
		{name: "arm64 utf8", port: arm64, emit: func(p wireasm.Port, e *asmgen.Emitter) { p.EmitUTF8Validate(e, asmarch.NEONLanes) }},
	} {
		emitter := asmgen.NewEmitter()
		testCase.emit(testCase.port, emitter)
		require.NoError(t, emitter.Err(), testCase.name)
		validator, ok := testCase.port.(asmgen.HandlerValidator)
		require.True(t, ok, testCase.name)
		require.NoError(t, validator.ValidateHandler(t.Context(), testCase.name, emitter.String()), testCase.name)
	}
}
