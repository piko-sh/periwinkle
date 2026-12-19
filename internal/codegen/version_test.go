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
	"os"
	"path/filepath"
	"runtime/debug"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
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

func TestVersionFromBuildInfo(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		info     *debug.BuildInfo
		name     string
		expected string
	}{
		{name: "nil information", info: nil, expected: DevelopmentVersion},
		{
			name:     "development main module",
			info:     &debug.BuildInfo{Main: debug.Module{Path: modulePath, Version: "(devel)"}},
			expected: DevelopmentVersion,
		},
		{
			name:     "released main module",
			info:     &debug.BuildInfo{Main: debug.Module{Path: modulePath, Version: "v0.4.0"}},
			expected: "0.4.0",
		},
		{
			name: "released dependency",
			info: &debug.BuildInfo{
				Main: debug.Module{Path: "example.com/app", Version: "(devel)"},
				Deps: []*debug.Module{nil, {Path: "example.com/other", Version: "v9.9.9"}, {Path: modulePath, Version: "v0.4.1"}},
			},
			expected: "0.4.1",
		},
		{
			name: "dependency replaced by a local directory",
			info: &debug.BuildInfo{
				Main: debug.Module{Path: "example.com/app", Version: "(devel)"},
				Deps: []*debug.Module{{Path: modulePath, Version: "v0.0.0", Replace: &debug.Module{Path: "../periwinkle"}}},
			},
			expected: DevelopmentVersion,
		},
		{
			name: "dependency replaced by another version",
			info: &debug.BuildInfo{
				Main: debug.Module{Path: "example.com/app"},
				Deps: []*debug.Module{{Path: modulePath, Version: "v0.3.0", Replace: &debug.Module{Path: "example.com/fork", Version: "v0.3.1"}}},
			},
			expected: "0.3.1",
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			assert.Equal(t, testCase.expected, versionFromBuildInfo(testCase.info))
		})
	}
}

func TestDevelopmentVersionIsNotARelease(t *testing.T) {
	t.Parallel()

	assert.Equal(t, DevelopmentVersion, cleanModuleVersion(DevelopmentVersion))
	assert.Contains(t, DevelopmentVersion, "-devel")
	assert.Empty(t, stampedVersion, "only release builds set the stamped version")
	assert.Equal(t, DevelopmentVersion, ResolveModuleVersion(), "test binaries carry no release version")
}

func TestReleaseWorkflowStampsTheVersion(t *testing.T) {
	t.Parallel()

	workflow, err := os.ReadFile(filepath.Join("..", "..", ".github", "workflows", "release.yml"))
	if os.IsNotExist(err) {
		t.Skip("release workflow is not part of this module copy")
	}
	require.NoError(t, err)
	assert.Contains(t, string(workflow), "-X "+modulePath+"/internal/codegen.stampedVersion=")
}
