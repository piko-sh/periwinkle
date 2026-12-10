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

package codegen

import (
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestDigestTestNamesCapitaliseTheRoot(t *testing.T) {
	t.Parallel()
	files, err := generate(parseAndVetInline(t, adversarialNameSchemas["lowerroot"]), Options{EmitTests: true, EmitDigest: true})
	require.NoError(t, err)
	var digestTests string
	for _, file := range files {
		if strings.HasSuffix(file.Name, "_digest_pwk_test.go") {
			digestTests = string(file.Content)
		}
	}
	require.NotEmpty(t, digestTests)
	require.Contains(t, digestTests, "func FuzzRecordDigestPaths(f *testing.F)")
	require.Contains(t, digestTests, "func TestRecordDigestZeroAlloc(t *testing.T)")
	require.Contains(t, digestTests, "Openrecord(data, &limits)")
	require.NotContains(t, digestTests, "Fuzzrecord")
}
