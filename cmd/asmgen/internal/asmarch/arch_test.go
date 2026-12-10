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

package asmarch_test

import (
	"context"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
	"piko.sh/asmgen"

	"piko.sh/periwinkle/cmd/asmgen/internal/asmarch"
)

func TestHandlerValidator(t *testing.T) {
	t.Parallel()

	amd64 := asmarch.NewAMD64Base()
	arm64 := asmarch.NewARM64Base()

	require.ErrorIs(t, amd64.ValidateHandler(t.Context(), "missingRet", "\tXORL AX, AX\n"), asmarch.ErrMissingReturn)
	require.ErrorIs(t, amd64.ValidateHandler(t.Context(), "dupLabel", "done:\ndone:\n\tRET\n"), asmarch.ErrDuplicateLabel)
	require.ErrorIs(t, amd64.ValidateHandler(t.Context(), "missingVZero", "\tVPXOR Y0, Y0, Y0\n\tRET\n"), asmarch.ErrMissingVZeroUpper)
	require.NoError(t, amd64.ValidateHandler(t.Context(), "cleanVZero", "\tVPXOR Y0, Y0, Y0\n\tVZEROUPPER\n\tMOVL AX, out+0(FP)\n\tRET\n"))
	require.ErrorIs(t, arm64.ValidateHandler(t.Context(), "armMissingRet", "\tMOVD R0, R1\n"), asmarch.ErrMissingReturn)
}

func TestHandlerValidatorStopsOnCancellation(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	amd64 := asmarch.NewAMD64Base()
	arm64 := asmarch.NewARM64Base()
	require.ErrorIs(t, amd64.ValidateHandler(ctx, "cancelled", "\tRET\n"), context.Canceled)
	require.ErrorIs(t, arm64.ValidateHandler(ctx, "cancelled", "\tRET\n"), context.Canceled)
}

func TestValidateHandlerBody(t *testing.T) {
	t.Parallel()

	for _, testCase := range []struct {
		want            error
		name            string
		body            string
		checkVZeroUpper bool
	}{
		{name: "comments and blank lines", body: "// note\n\n\tRET\n", checkVZeroUpper: true},
		{name: "zmm without vzeroupper", body: "\tVPXORD Z1, Z1, Z1\n\tRET\n", checkVZeroUpper: true, want: asmarch.ErrMissingVZeroUpper},
		{name: "wide register in memory operand", body: "\tVMOVDQU (SI), Y3\n\tRET\n", checkVZeroUpper: true, want: asmarch.ErrMissingVZeroUpper},
		{name: "wide use after vzeroupper", body: "\tVZEROUPPER\n\tVPXOR Y0, Y0, Y0\n\tRET\n", checkVZeroUpper: true, want: asmarch.ErrMissingVZeroUpper},
		{name: "xmm only", body: "\tVPXOR X0, X0, X0\n\tRET\n", checkVZeroUpper: true},
		{name: "single operand tokens", body: "\tJMP Y\n\tNOP\n\tRET\n", checkVZeroUpper: true},
		{name: "arm64 ignores wide names", body: "\tVPXOR Y0, Y0, Y0\n\tRET\n", checkVZeroUpper: false},
		{name: "arm64 ignores vzeroupper", body: "\tVZEROUPPER\n\tRET\n", checkVZeroUpper: false},
	} {
		err := asmarch.ValidateHandlerBody(testCase.name, testCase.body, testCase.checkVZeroUpper)
		if testCase.want == nil {
			require.NoError(t, err, testCase.name)
			continue
		}
		require.ErrorIs(t, err, testCase.want, testCase.name)
		require.ErrorContains(t, err, testCase.name)
	}
}

func TestRocqContractRender(t *testing.T) {
	t.Parallel()

	contract := asmarch.RocqContract{
		Writes:     "data",
		Alias:      "disjoint(a, b)",
		Premises:   []string{"len(a) > 0", "len(b) > 0"},
		Terminates: true,
	}
	require.Equal(t, []string{
		"//rocq:abi go",
		"//rocq:premise len(a) > 0",
		"//rocq:premise len(b) > 0",
		"//rocq:preserves BP",
		"//rocq:writes data",
		"//rocq:terminates",
		"//rocq:alias disjoint(a, b)",
	}, contract.Render(asmgen.ArchitectureAMD64))
	require.Equal(t, []string{
		"//rocq:abi go",
		"//rocq:preserves R28 R29",
		"//rocq:writes none",
	}, asmarch.ReadOnlyContract.Render(asmgen.ArchitectureARM64))
	require.Contains(t, asmarch.ReadOnlyLoopContract.Render(asmgen.ArchitectureARM64), "//rocq:terminates")
}

func TestKernelHandlerAttachesContract(t *testing.T) {
	t.Parallel()

	emit := func(*asmgen.Emitter, *asmarch.AMD64Base) {}
	targets := []asmgen.Architecture{asmgen.ArchitectureAMD64}
	handler := asmarch.KernelHandler("kernel", "kernel summary", "$0-8", targets, asmarch.ReadOnlyLoopContract, emit)
	require.Equal(t, "kernel", handler.Name)
	require.Equal(t, asmarch.NoSplit, handler.Flags)
	require.Equal(t, "$0-8", handler.FrameSize)
	require.Equal(t, targets, handler.Architectures)
	require.Empty(t, handler.Comment)
	require.NotNil(t, handler.Emit)
	comment := handler.CommentFunction(asmgen.ArchitectureAMD64)
	require.True(t, strings.HasPrefix(comment, "kernel summary\n\n//rocq:abi go\n"), comment)
	require.Contains(t, comment, "//rocq:terminates")

	bare := asmarch.WithRocqContract(asmgen.HandlerDefinition[*asmarch.AMD64Base]{Name: "bare"}, asmarch.ReadOnlyContract)
	require.Equal(t, "//rocq:abi go\n//rocq:preserves R28 R29\n//rocq:writes none", bare.CommentFunction(asmgen.ArchitectureARM64))
}

func TestSignatureHelpers(t *testing.T) {
	t.Parallel()

	signature := asmarch.MustSignature(
		[]asmgen.Parameter{{Name: "data", Kind: asmgen.ParameterSlice}},
		[]asmgen.Parameter{{Name: "valid", Kind: asmgen.ParameterByte}},
	)
	require.Equal(t, "$16-25", asmarch.MustFrameSize(signature, 16))
	require.Panics(t, func() { asmarch.MustFrameSize(signature, -1) })
	require.Panics(t, func() {
		asmarch.MustSignature([]asmgen.Parameter{
			{Name: "twice", Kind: asmgen.ParameterWord},
			{Name: "twice", Kind: asmgen.ParameterWord},
		}, nil)
	})

	emitter := asmgen.NewEmitter()
	require.Equal(t, "data_base+0(FP)", asmarch.SlotOperand(emitter, signature, "data_base"))
	require.NoError(t, emitter.Err())
	require.Empty(t, asmarch.SlotOperand(emitter, signature, "missing"))
	require.ErrorContains(t, emitter.Err(), "missing")
}

func TestEmitOpAlignsOperands(t *testing.T) {
	t.Parallel()

	emitter := asmgen.NewEmitter()
	asmarch.EmitOp(emitter, "MOVQ", "AX, BX")
	asmarch.EmitOp(emitter, "RET", "")
	require.NoError(t, emitter.Err())
	output := emitter.String()
	require.Contains(t, output, "\tMOVQ")
	require.Contains(t, output, "AX, BX")
	require.Contains(t, output, "RET")
}

func TestEmitCPUFeatures(t *testing.T) {
	t.Parallel()

	base := asmarch.NewAMD64Base()
	emitter := asmgen.NewEmitter()
	asmarch.EmitCPUFeatures(emitter, base.AMD64Arch)
	require.NoError(t, emitter.Err())
	output := emitter.String()
	for _, fragment := range []string{"CPUID", "XGETBV", "unavailable:", "store:", "features+0(FP)", "state+4(FP)", "RET"} {
		require.Contains(t, output, fragment)
	}
	require.NoError(t, base.ValidateHandler(t.Context(), "cpuFeatures", output))
}
