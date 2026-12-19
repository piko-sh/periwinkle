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
	"runtime/debug"
	"strings"
)

const (
	// DevelopmentVersion identifies builds with no usable release or module version.
	DevelopmentVersion = "0.0.0-devel"

	// modulePath identifies the Periwinkle Go module in runtime build metadata.
	modulePath = "piko.sh/periwinkle"
)

var (
	// stampedVersion holds the release version supplied by the linker, or is empty.
	stampedVersion string
)

// ResolveModuleVersion prefers the release stamp over the Periwinkle module version.
//
// Returns string which omits the leading "v" and build metadata, or DevelopmentVersion if
// neither source provides a usable version.
func ResolveModuleVersion() string {
	if cleaned := cleanModuleVersion(stampedVersion); cleaned != "" {
		return cleaned
	}
	info, ok := debug.ReadBuildInfo()
	if !ok {
		return DevelopmentVersion
	}
	return versionFromBuildInfo(info)
}

// versionFromBuildInfo finds Periwinkle as the main module or a dependency.
//
// A replacement supplies its own version. A local replacement has no version.
//
// Takes info (*debug.BuildInfo) which supplies the build information, or nil.
//
// Returns string which holds the normalised version or DevelopmentVersion if unknown.
func versionFromBuildInfo(info *debug.BuildInfo) string {
	if info == nil {
		return DevelopmentVersion
	}
	if info.Main.Path == modulePath {
		if cleaned := cleanModuleVersion(info.Main.Version); cleaned != "" {
			return cleaned
		}
	}
	for _, dependency := range info.Deps {
		if dependency == nil || dependency.Path != modulePath {
			continue
		}
		version := dependency.Version
		if dependency.Replace != nil {
			version = dependency.Replace.Version
		}
		if cleaned := cleanModuleVersion(version); cleaned != "" {
			return cleaned
		}
	}
	return DevelopmentVersion
}

// resolveGeneratorVersion chooses the header version from an override or build metadata.
//
// Takes override (string) which supplies an explicit version or is empty for automatic
// resolution.
//
// Returns string which contains a safe single-line version without a leading "v".
func resolveGeneratorVersion(override string) string {
	if cleaned := cleanModuleVersion(override); cleaned != "" {
		return cleaned
	}
	return ResolveModuleVersion()
}

// cleanModuleVersion validates and normalises a Go module or generator version string.
//
// Build metadata after "+" (such as "+dirty" or "+incompatible") is dropped so the header
// does not change with the state of the working tree.
//
// Takes raw (string) which supplies a candidate version string.
//
// Returns string which strips a leading "v" and any build metadata, or is empty when raw
// is missing, "(devel)" or holds a byte outside [0-9A-Za-z.-].
func cleanModuleVersion(raw string) string {
	trimmed := strings.TrimPrefix(raw, "v")
	if before, _, found := strings.Cut(trimmed, "+"); found {
		trimmed = before
	}
	if trimmed == "" {
		return ""
	}
	for index := range len(trimmed) {
		if !isVersionCharacter(trimmed[index]) {
			return ""
		}
	}
	return trimmed
}

// isVersionCharacter reports whether character may appear in a semantic version string,
// including its hyphen-separated suffix.
//
// Takes character (byte) which holds one byte of the version.
//
// Returns bool which is true for ASCII letters, digits, "." and "-".
func isVersionCharacter(character byte) bool {
	switch {
	case character >= '0' && character <= '9',
		character >= 'a' && character <= 'z',
		character >= 'A' && character <= 'Z',
		character == '.', character == '-':
		return true
	default:
		return false
	}
}
