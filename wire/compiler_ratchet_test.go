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

package wire

import (
	"os"
	"os/exec"
	"regexp"
	"runtime"
	"strconv"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestCompilerRatchetWirePackage(t *testing.T) {
	if testing.Short() || runtime.GOOS == "wasip1" || runtime.GOOS == "js" {
		t.Skip("compiler ratchet runs on native builds")
	}
	t.Parallel()

	symbols := []string{
		"Align8",
		"ResolveVerifyLimits",
		"OpenHeader",
		"OpenHeaderAndVerifyChecksum",
		"ParseHeader",
		"WriteFrameHeaderUnchecked",
		"decodeSectionDescriptor",
		"CanonicalF32Bits",
		"CanonicalF64Bits",
		"StringBytesAt",
		"StringBytesAt16",
		"BytesToStringPinned",
		"CompareBytesString",
		"SlabLength",
		"SlabLength16",
		"UseOffsets16",
		"(*StringTable).Intern",
		"(*StringTable).InternKey",
		"(*StringTable).SetSpillHint",
		"(*StringTable).Reset",
		"(*StringTable).SlabFlags",
		"(*BlobWriter).Append",
		"(*BlobWriter).Err",
		"DetachedStrings.Pinned",
		"DetachedStrings.Bytes",
	}

	testCases := []struct {
		name      string
		arguments []string
	}{
		{name: "default", arguments: nil},
		{name: "safe", arguments: []string{"-tags", "safe"}},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			output := compilerDecisions(t, testCase.arguments...)
			assertInlineCosts(t, output, symbols)
			assert.NotContains(t, output, "moved to heap: limits", "DefaultVerifyLimits must not escape limits to the heap:\n%s", output)
		})
	}
}

func compilerDecisions(t *testing.T, arguments ...string) string {
	t.Helper()
	command := exec.CommandContext(t.Context(), "go", append([]string{"build", "-gcflags=-m=2"}, append(arguments, ".")...)...)
	command.Env = append(os.Environ(), "GOWORK=off")
	output, err := command.CombinedOutput()
	require.NoError(t, err, "go build failed:\n%s", output)
	return string(output)
}

func assertInlineCosts(t *testing.T, output string, symbols []string) {
	t.Helper()
	inlineCostPattern := regexp.MustCompile(`can inline ([^\s]+) with cost (\d+)`)
	found := make(map[string]int)
	for _, match := range inlineCostPattern.FindAllStringSubmatch(output, -1) {
		cost, err := strconv.Atoi(match[2])
		require.NoError(t, err)
		found[match[1]] = cost
	}
	for _, symbol := range symbols {
		cost, ok := found[symbol]
		require.True(t, ok, "expected %s to be inlineable", symbol)
		assert.Less(t, cost, 80, "expected %s inline cost < 80, got %d", symbol, cost)
	}
}
