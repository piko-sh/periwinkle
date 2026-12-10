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

package schema

import (
	"strconv"
)

const (
	// DefaultMaxLineageRevisions caps revisions per lineage by default.
	DefaultMaxLineageRevisions = 64

	// revisionVersionBase selects decimal revision suffixes.
	revisionVersionBase = 10
)

// LineageRevision pairs a positive major revision number with its parsed Schema.
type LineageRevision struct {
	// Schema points to the schema for this revision.
	Schema *Schema

	// Version identifies the positive revision number.
	Version uint32
}

// RevisionSuffix returns the canonical Go type suffix for version, such as "V1".
//
// Takes version (uint32) which supplies the revision number.
//
// Returns string which contains V followed by the decimal version.
func RevisionSuffix(version uint32) string {
	return "V" + strconv.FormatUint(uint64(version), revisionVersionBase)
}
