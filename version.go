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

package periwinkle

import (
	"piko.sh/periwinkle/internal/codegen"
)

const (
	// Version identifies builds without a release stamp or module version.
	Version = codegen.DevelopmentVersion

	// WireFormatVersion identifies the Periwinkle binary wire format version.
	WireFormatVersion = "PWK1 v1"
)

// ModuleVersion reports the Periwinkle version used to build the program.
//
// The release version takes precedence over Go module information. If neither provides a
// usable version, ModuleVersion returns Version.
//
// Returns string which omits the leading "v" and build metadata.
func ModuleVersion() string {
	return codegen.ResolveModuleVersion()
}
