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

package periwinkle_test

import (
	"flag"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"
	"go.yaml.in/yaml/v3"

	"piko.sh/periwinkle/internal/archtest"
)

var (
	updateFacadeGolden = flag.Bool("update-facade", false, "regenerate facade_test.golden.yaml")
)

func TestExportedFacadeSurfaceGolden(t *testing.T) {
	t.Parallel()

	surface := archtest.Facade{
		Periwinkle: packageSurface(t, "."),
		Wire:       packageSurface(t, "wire"),
		WireDigest: packageSurface(t, filepath.Join("wire", "digest")),
	}
	encoded, err := yaml.Marshal(surface)
	require.NoError(t, err)

	const goldenPath = "facade_test.golden.yaml"
	if *updateFacadeGolden {
		require.NoError(t, os.WriteFile(goldenPath, encoded, 0o600))
		return
	}

	committed, err := os.ReadFile(goldenPath)
	require.NoError(t, err, "missing %s; run go test -update-facade", goldenPath)
	require.Equal(t, string(committed), string(encoded), "exported API drifted from %s", goldenPath)
}

func packageSurface(t *testing.T, directory string) archtest.Surface {
	t.Helper()
	surface, err := archtest.PackageSurface(t.Context(), directory)
	require.NoError(t, err)
	return surface
}
