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
	"testing"

	"github.com/stretchr/testify/assert"
)

func TestCleanModuleVersion(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name     string
		raw      string
		expected string
	}{
		{name: "release with prefix", raw: "v1.2.3", expected: "1.2.3"},
		{name: "release without prefix", raw: "0.2.0", expected: "0.2.0"},
		{name: "pre-release", raw: "v1.0.0-rc.1", expected: "1.0.0-rc.1"},
		{name: "pseudo version", raw: "v0.2.1-0.20261219120000-abcdef123456", expected: "0.2.1-0.20261219120000-abcdef123456"},
		{name: "dirty build metadata dropped", raw: "v0.2.1-0.20261219120000-abcdef123456+dirty", expected: "0.2.1-0.20261219120000-abcdef123456"},
		{name: "incompatible metadata dropped", raw: "v2.0.0+incompatible", expected: "2.0.0"},
		{name: "empty", raw: "", expected: ""},
		{name: "only metadata", raw: "+dirty", expected: ""},
		{name: "development build", raw: "(devel)", expected: ""},
		{name: "space", raw: "1.0 .0", expected: ""},
		{name: "newline", raw: "1.0.0\n// injected", expected: ""},
		{name: "delete control", raw: "1.0.0\x7f", expected: ""},
		{name: "non-ASCII bidi control", raw: "1.0.0\u202e", expected: ""},
		{name: "slash", raw: "1.0.0/evil", expected: ""},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			assert.Equal(t, testCase.expected, cleanModuleVersion(testCase.raw))
		})
	}
}

func TestResolveGeneratorVersion(t *testing.T) {
	t.Parallel()

	t.Run("override wins", func(t *testing.T) {
		t.Parallel()
		assert.Equal(t, "9.8.7", resolveGeneratorVersion("v9.8.7+dirty"))
	})

	t.Run("invalid override falls back to build information", func(t *testing.T) {
		t.Parallel()
		resolved := resolveGeneratorVersion("bad version")
		assert.Equal(t, ResolveModuleVersion(), resolved)
		assert.NotEmpty(t, resolved)
		assert.Equal(t, resolved, cleanModuleVersion(resolved))
	})
}
