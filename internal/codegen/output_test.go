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

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func TestValidOutputPath(t *testing.T) {
	t.Parallel()
	for _, name := range []string{"event", "nested/event", "évent", "event_pwk.go"} {
		require.True(t, ValidOutputPath(name), name)
	}
	for _, name := range []string{"", ".", "..", "../event", "/event", "a//b", "a/./b", "a\\b", "a\x00b", "a\nb", "a\rb", "\xff"} {
		require.False(t, ValidOutputPath(name), "%q", name)
	}
}

func TestResolveOutputNames(t *testing.T) {
	t.Parallel()
	definition := &schema.Schema{Name: "event", Package: "event_pwk"}
	packageName, prefix, err := resolveOutputNames(definition, Options{})
	require.NoError(t, err)
	require.Equal(t, "event_pwk", packageName)
	require.Equal(t, "event", prefix)

	packageName, prefix, err = resolveOutputNames(definition, Options{PackageOverride: "custom", FilePrefix: "nested/name"})
	require.NoError(t, err)
	require.Equal(t, "custom", packageName)
	require.Equal(t, "nested/name", prefix)

	for _, packageName := range []string{"_", "1bad", "two words"} {
		_, _, err = resolveOutputNames(definition, Options{PackageOverride: packageName})
		require.ErrorIs(t, err, ErrInvalidPackage, packageName)
	}
	for _, filePrefix := range []string{"../escape", "_hidden", "nested/.hidden"} {
		_, _, err = resolveOutputNames(definition, Options{FilePrefix: filePrefix})
		require.ErrorIs(t, err, ErrInvalidPrefix, filePrefix)
	}
}
