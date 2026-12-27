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

package periwinkleinstrument

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"go/parser"
	"go/token"
	"io"
	"math"
	"os/exec"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
	"piko.sh/periwinkle"
	"piko.sh/safedisk"
	"rocqhopper.sh/rocqhopper/kit/instrument"
)

const (
	compilerSource = `package sample
func (s *View) RecordBytesAt() {
 return
}
func pwkVerifyStruct_One() {
 return
}
func pwkVerifyRecordsSeenStringsWord_One() {
 return
}
func unrelated() {
 return
}
func pwkVerifyDAGCore_One() {
 return
}
`
	compilerDecisions = `sample/source.go:2:6: can inline (*View).RecordBytesAt with cost 14
sample/source.go:5:6: cannot inline pwkVerifyStruct_One: too complex
sample/source.go:8:6: cannot inline pwkVerifyRecordsSeenStringsWord_One: marked go:noinline
sample/source.go:9:4: Found IsSliceInBounds
sample/source.go:12:4: moved to heap: scratch
sample/source.go:14:6: cannot inline pwkVerifyDAGCore_One: too complex
other/source.go:5:4: Found IsSliceInBounds
`
)

func compilerRanges(t *testing.T) compilerChecks {
	t.Helper()
	positions := token.NewFileSet()
	parsed, err := parser.ParseFile(positions, "sample/source.go", compilerSource, parser.SkipObjectResolution)
	require.NoError(t, err)
	checks := make(compilerChecks)
	checks.add(positions, parsed, "sample/source.go")
	return checks
}

func TestCompilerDiagnosticsByRange(t *testing.T) {
	t.Parallel()
	stagedPackage := &StagedPackage{Name: "sample"}
	checks := compilerRanges(t)
	findings, err := checks.check(t.Context(), stagedPackage, "default", []byte(compilerDecisions))
	require.NoError(t, err)
	require.Empty(t, findings)
	decisions := strings.Replace(compilerDecisions, "can inline", "cannot inline", 1)
	decisions += "sample/source.go:6:3: Found IsInBounds\n"
	decisions += "sample/source.go:7:5: Found IsSliceInBounds\n"
	decisions += "sample/source.go:8:5: moved to heap: scratch\n"
	decisions += "sample/source.go:9:4: make([]byte, 1) escapes to heap\n"
	decisions += "sample/source.go:15:3: make([]uint32, n) escapes to heap\n"
	findings, err = checks.check(t.Context(), stagedPackage, "safe", []byte(decisions))
	require.NoError(t, err)
	require.Equal(t, map[string]int{codeInlineRegressed: 1, codeBCERegressed: 2, codeAllocationRegressed: 3}, countFindings(findings))
	for index := range findings {
		require.Equal(t, "sample/source.go", findings[index].File)
		require.Contains(t, findings[index].Message, "safe build")
	}
	findings, err = checks.check(t.Context(), stagedPackage, "default", []byte("sample/source.go:2:4: can inline wrongFunc\n"))
	require.NoError(t, err)
	require.Equal(t, 4, countFindings(findings)[codeCompileFailed])
	findings, err = compilerChecks{}.check(t.Context(), stagedPackage, "safe", nil)
	require.NoError(t, err)
	require.Equal(t, 1, countFindings(findings)[codeInlineRegressed])
}

func TestCompilerOutputValidation(t *testing.T) {
	t.Parallel()
	for _, line := range []string{"", "source.go:1", "source.go:x:4: Found IsInBounds", "source.go:1:0: found", "source.go:0:1: found", "source.go:1:4"} {
		_, _, _, ok := parseCompilerLine(line)
		require.False(t, ok)
	}
	var data bytes.Buffer
	output := &boundedOutput{destination: &data, remaining: 3}
	count, err := output.Write([]byte("one"))
	require.NoError(t, err)
	require.Equal(t, 3, count)
	count, err = output.Write([]byte("two"))
	require.ErrorIs(t, err, errCommandOutput)
	require.Zero(t, count)
	require.Equal(t, "one", data.String())
}

func TestCertifiedReportLimits(t *testing.T) {
	t.Parallel()
	for _, test := range []struct{ packages, mebibytes int }{
		{math.MinInt, 64}, {0, 64}, {1, 64}, {2, 128}, {3, 192}, {4, 256}, {5, 256}, {math.MaxInt, 256},
	} {
		command := exec.CommandContext(t.Context(), "sh", "-c", "printf json; printf note >&2")
		output, err := RunCertifiedReport(t.Context(), command, nil, test.packages)
		require.NoError(t, err)
		require.Equal(t, "json", string(output))
		stdout, ok := command.Stdout.(*boundedOutput)
		require.True(t, ok)
		stderr, ok := command.Stderr.(*boundedOutput)
		require.True(t, ok)
		require.Equal(t, (test.mebibytes<<20)-4, stdout.remaining)
		require.Equal(t, (64<<20)-4, stderr.remaining)
	}

	command := exec.CommandContext(t.Context(), "sh", "-c", "printf out; printf err >&2")
	output, err := RunCommand(t.Context(), command, nil)
	require.NoError(t, err)
	require.Equal(t, "outerr", string(output))
	require.Same(t, command.Stdout, command.Stderr)
	stream, ok := command.Stdout.(*boundedOutput)
	require.True(t, ok)
	require.Equal(t, (64<<20)-6, stream.remaining)
}

func TestCompilerCommandFailures(t *testing.T) {
	t.Parallel()
	inputs := &instrument.Inputs{Command: func(ctx context.Context, _ string, _ ...string) *exec.Cmd {
		return exec.CommandContext(ctx, "false")
	}}
	stagedPackage := &StagedPackage{Name: "sample", RelPattern: "./sample"}
	checks := compilerRanges(t)
	findings, err := auditAllStagedPackagesCompiler(t.Context(), inputs, t.TempDir(), []StagedPackage{*stagedPackage}, []compilerChecks{checks})
	require.NoError(t, err)
	require.Equal(t, map[string]int{codeCompileFailed: 1, codeSafeParityFailed: 1}, countFindings(findings))
	inputs.Command = func(context.Context, string, ...string) *exec.Cmd { return nil }
	_, err = runStageGoCommand(t.Context(), inputs, t.TempDir(), "./sample", "safe")
	require.ErrorContains(t, err, "unavailable")
	_, err = RunCommand(t.Context(), nil, io.Discard)
	require.ErrorIs(t, err, errCommandUnavailable)
	ctx, cancel := context.WithCancelCause(t.Context())
	reason := errors.New("stop checking")
	cancel(reason)
	_, err = auditAllStagedPackagesCompiler(ctx, inputs, t.TempDir(), []StagedPackage{*stagedPackage}, []compilerChecks{checks})
	require.ErrorIs(t, err, reason)
	_, err = checks.check(ctx, stagedPackage, "default", []byte(compilerDecisions))
	require.ErrorIs(t, err, reason)
}

func TestCompilerLineageStringChecks(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	root, err := OpenDirectory(directory, safedisk.ModeReadWrite)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })
	destination := &stageWriter{root: root, sourceLeft: maxTotalBytes, outputLeft: maxTotalBytes, filesLeft: maxSourceFiles}
	stagedPackage, err := stageLineageFixture(t.Context(), destination, false)
	require.NoError(t, err)
	checks := make(compilerChecks)
	findings, err := auditStagedPackageAST(t.Context(), directory, stagedPackage.Name, checks)
	require.NoError(t, err)
	require.Empty(t, findings)
	var actual []string
	for _, ranges := range checks {
		for _, check := range ranges {
			if check.inline || check.fixed {
				continue
			}
			actual = append(actual, check.name)
			require.Equal(t, codeAllocationRegressed, check.diagnose(check.first+1, "moved to heap: scratch"))
		}
	}
	var expected []string
	for revision := 1; revision <= oracleRevisionCount; revision++ {
		for _, tier := range []string{"SeenStringsWord", "SeenStringsSmall", "SeenStringsMedium"} {
			expected = append(expected, fmt.Sprintf("pwkEnvelopeV%d_VerifyRecords%s", revision, tier))
		}
	}
	require.ElementsMatch(t, expected, actual)
	for _, name := range []string{"pwkEnvelopeV1_VerifyRecordsSeenStringsHeap", "pwkEnvelope_VerifyRecordsSeenStringsMedium", "OtherV2_VerifyRecordsSeenStringsWord"} {
		require.False(t, isStackVerifier(name))
	}
}

func TestInterruptCommand(t *testing.T) {
	t.Parallel()

	require.NoError(t, interruptCommand(&exec.Cmd{})())

	finished := exec.CommandContext(t.Context(), "true")
	require.NoError(t, finished.Run())
	require.NoError(t, interruptCommand(finished)())

	running := exec.CommandContext(t.Context(), "sleep", "60")
	require.NoError(t, running.Start())
	require.NoError(t, interruptCommand(running)())
	require.Error(t, running.Wait())
}

func TestRunCommandUsesOwnProcessGroup(t *testing.T) {
	t.Parallel()

	command := exec.CommandContext(t.Context(), "sh", "-c", "echo grouped")
	output, err := RunCommand(t.Context(), command, io.Discard)
	require.NoError(t, err)
	require.Equal(t, "grouped\n", string(output))
	require.NotNil(t, command.Cancel)
	require.Equal(t, drainTimeout, command.WaitDelay)
}

func TestCompilerRatchetTracksTrustedDocumentGettersAndDigestHelpers(t *testing.T) {
	t.Parallel()
	const expandedSource = `package sample
func (s *View) RecordBytesAt() { return }
func OpenItemTrusted() int { return 1 }
func (d *pwkDocument) StringBytes() []byte { return nil }
func (v ItemView) ID() uint64 { return v.raw }
func (v ItemView) Name() string { return v.doc.pwkDecodeString() }
func pwkDigestStruct_Pair() {}
`
	positions := token.NewFileSet()
	parsed, err := parser.ParseFile(positions, "sample/source.go", expandedSource, parser.SkipObjectResolution)
	require.NoError(t, err)
	checks := make(compilerChecks)
	checks.add(positions, parsed, "sample/source.go")

	tracked := make(map[string]*compilerCheck)
	for _, check := range checks["sample/source.go"] {
		tracked[check.name] = check
	}
	require.Contains(t, tracked, "RecordBytesAt")
	require.True(t, tracked["RecordBytesAt"].inline)
	require.Contains(t, tracked, "OpenItemTrusted")
	require.True(t, tracked["OpenItemTrusted"].inline)
	require.Contains(t, tracked, "StringBytes")
	require.True(t, tracked["StringBytes"].inline)
	require.Contains(t, tracked, "ID")
	require.True(t, tracked["ID"].inline)
	require.True(t, tracked["ID"].fixed)
	require.NotContains(t, tracked, "Name")
	require.Contains(t, tracked, "pwkDigestStruct_Pair")
	require.True(t, tracked["pwkDigestStruct_Pair"].noEscape)
	require.Equal(t, codeAllocationRegressed, tracked["pwkDigestStruct_Pair"].diagnose(tracked["pwkDigestStruct_Pair"].first, "moved to heap: x"))
	require.Equal(t, codeBCERegressed, tracked["ID"].diagnose(tracked["ID"].first, "Found IsInBounds"))
}

func TestLineageAntiDowngradeASTRejection(t *testing.T) {
	t.Parallel()
	const missingDelegation = `package sample
func pwkEnvelope_MatchRevision(header *wire.Header, limits *wire.VerifyLimits, activeSalt []byte) EnvelopeRevision {
	if len(activeSalt) == 0 {
		if header.Flags&wire.FlagShortHeader == 0 {
			if header.SchemaFingerprint == ExpectedEnvelopeV2SchemaFingerprint {
				return EnvelopeRevisionV2
			}
		}
	}
	return EnvelopeRevisionUnknown
}
`
	findings := verifyMatchRevisionAST([]periwinkle.GeneratedFile{
		{Name: "envelope_lineage_pwk.go", Content: []byte(missingDelegation)},
	}, []uint32{2, 1})
	require.NotEmpty(t, findings)
	tierViolations := 0
	for _, finding := range findings {
		if finding.Code == codeDispatchTierViolation {
			tierViolations++
		}
	}
	require.GreaterOrEqual(t, tierViolations, 2)

	const ascendingOrderTables = `package sample
var (
	pwkEnvelope_RevisionOrder = [2]EnvelopeRevision{EnvelopeRevisionV1, EnvelopeRevisionV2}
	pwkEnvelope_FingerprintLo = []uint64{
		binary.LittleEndian.Uint64(ExpectedEnvelopeV1SchemaFingerprint[:8]),
		binary.LittleEndian.Uint64(ExpectedEnvelopeV2SchemaFingerprint[:8]),
	}
	pwkEnvelope_FingerprintHi = []uint64{
		binary.LittleEndian.Uint64(ExpectedEnvelopeV1SchemaFingerprint[8:]),
		binary.LittleEndian.Uint64(ExpectedEnvelopeV2SchemaFingerprint[8:]),
	}
	pwkEnvelope_CompatibilityIDs = []uint64{
		ExpectedEnvelopeV1SchemaCompatibilityID,
		ExpectedEnvelopeV2SchemaCompatibilityID,
	}
)
func pwkEnvelope_MatchRevision(header *wire.Header, limits *wire.VerifyLimits, activeSalt []byte) EnvelopeRevision {
	fullHeader := header.Flags&wire.FlagShortHeader == 0
	exactRequired := limits.Mode != wire.VerifyCompatible || limits.RequireFingerprint
	headerFPLo := binary.LittleEndian.Uint64(header.SchemaFingerprint[:8])
	headerFPHi := binary.LittleEndian.Uint64(header.SchemaFingerprint[8:])
	if len(activeSalt) == 0 {
		matched := wire.MatchLineageRevision(fullHeader, exactRequired, headerFPLo, headerFPHi, header.SchemaCompatibilityID, pwkEnvelope_FingerprintLo, pwkEnvelope_FingerprintHi, pwkEnvelope_CompatibilityIDs)
		if matched < 0 || matched >= len(pwkEnvelope_RevisionOrder) {
			return EnvelopeRevisionUnknown
		}
		return pwkEnvelope_RevisionOrder[matched]
	}
	return EnvelopeRevisionUnknown
}
`
	ascendingFindings := verifyMatchRevisionAST([]periwinkle.GeneratedFile{
		{Name: "envelope_lineage_pwk.go", Content: []byte(ascendingOrderTables)},
	}, []uint32{2, 1})
	require.NotEmpty(t, ascendingFindings)
	require.Equal(t, codeDispatchTierViolation, ascendingFindings[0].Code)
}
