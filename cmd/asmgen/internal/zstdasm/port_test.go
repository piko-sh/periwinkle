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

package zstdasm_test

import (
	"testing"

	"github.com/stretchr/testify/require"
	"piko.sh/asmgen"

	"piko.sh/periwinkle/cmd/asmgen/internal/asmarch"
	"piko.sh/periwinkle/cmd/asmgen/internal/zstdasm"
)

func TestArchitecturesTargetAMD64AndARM64(t *testing.T) {
	t.Parallel()

	ports := zstdasm.Architectures()
	require.Len(t, ports, 2)
	require.Equal(t, asmgen.ArchitectureAMD64, ports[0].Arch())
	require.Equal(t, asmgen.ArchitectureARM64, ports[1].Arch())
	require.Len(t, zstdasm.FileGroups(), 3)
}

func TestARM64AdapterRejectsUnsupportedKernels(t *testing.T) {
	t.Parallel()

	arm64 := zstdasm.Architectures()[1]
	for name, emit := range map[string]func(*asmgen.Emitter){
		"cpu features":           arm64.EmitCPUFeatures,
		"delta encode":           func(e *asmgen.Emitter) { arm64.EmitDeltaEncode(e, asmarch.AVX2Lanes) },
		"delta decode":           func(e *asmgen.Emitter) { arm64.EmitDeltaDecode(e, asmarch.AVX512Lanes) },
		"transpose 16x8":         arm64.EmitTranspose16x8,
		"transpose 8x16":         arm64.EmitTranspose8x16,
		"transpose 32x16 AVX512": arm64.EmitTranspose32x16AVX512,
		"transpose 16x32 AVX512": arm64.EmitTranspose16x32AVX512,
	} {
		emitter := asmgen.NewEmitter()
		emit(emitter)
		require.ErrorIs(t, emitter.Err(), asmarch.ErrUnsupportedArchitecture, name)
	}
}

func TestAdaptersEmitValidHandlers(t *testing.T) {
	t.Parallel()

	ports := zstdasm.Architectures()
	amd64, arm64 := ports[0], ports[1]
	for _, testCase := range []struct {
		port zstdasm.Port
		emit func(zstdasm.Port, *asmgen.Emitter)
		name string
	}{
		{name: "amd64 cpu", port: amd64, emit: func(p zstdasm.Port, e *asmgen.Emitter) { p.EmitCPUFeatures(e) }},
		{name: "amd64 encode avx2", port: amd64, emit: func(p zstdasm.Port, e *asmgen.Emitter) { p.EmitDeltaEncode(e, asmarch.AVX2Lanes) }},
		{name: "amd64 encode avx512", port: amd64, emit: func(p zstdasm.Port, e *asmgen.Emitter) { p.EmitDeltaEncode(e, asmarch.AVX512Lanes) }},
		{name: "amd64 decode avx2", port: amd64, emit: func(p zstdasm.Port, e *asmgen.Emitter) { p.EmitDeltaDecode(e, asmarch.AVX2Lanes) }},
		{name: "amd64 decode avx512", port: amd64, emit: func(p zstdasm.Port, e *asmgen.Emitter) { p.EmitDeltaDecode(e, asmarch.AVX512Lanes) }},
		{name: "amd64 16x16", port: amd64, emit: func(p zstdasm.Port, e *asmgen.Emitter) { p.EmitTranspose16x16(e) }},
		{name: "amd64 16x8", port: amd64, emit: func(p zstdasm.Port, e *asmgen.Emitter) { p.EmitTranspose16x8(e) }},
		{name: "amd64 8x16", port: amd64, emit: func(p zstdasm.Port, e *asmgen.Emitter) { p.EmitTranspose8x16(e) }},
		{name: "amd64 32x16", port: amd64, emit: func(p zstdasm.Port, e *asmgen.Emitter) { p.EmitTranspose32x16AVX512(e) }},
		{name: "amd64 16x32", port: amd64, emit: func(p zstdasm.Port, e *asmgen.Emitter) { p.EmitTranspose16x32AVX512(e) }},
		{name: "arm64 encode", port: arm64, emit: func(p zstdasm.Port, e *asmgen.Emitter) { p.EmitDeltaEncode(e, asmarch.NEONLanes) }},
		{name: "arm64 decode", port: arm64, emit: func(p zstdasm.Port, e *asmgen.Emitter) { p.EmitDeltaDecode(e, asmarch.NEONLanes) }},
		{name: "arm64 16x16", port: arm64, emit: func(p zstdasm.Port, e *asmgen.Emitter) { p.EmitTranspose16x16(e) }},
	} {
		emitter := asmgen.NewEmitter()
		testCase.emit(testCase.port, emitter)
		require.NoError(t, emitter.Err(), testCase.name)
		validator, ok := testCase.port.(asmgen.HandlerValidator)
		require.True(t, ok, testCase.name)
		require.NoError(t, validator.ValidateHandler(t.Context(), testCase.name, emitter.String()), testCase.name)
	}
}
