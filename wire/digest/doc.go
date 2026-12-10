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

// Package digest computes logical value digests for Periwinkle.
//
// Generate bindings with periwinkle generate --emit-digest. Use the generated Digest
// method for an empty domain or DigestTo with a [Digester] for a custom domain. Use
// distinct domains when applications or roots need separate digests.
//
// [AlgorithmV1] hashes the PWKD1 encoding with SHA-256. It identifies fields by stable
// ID, union variants by tag and enum members by number. Fields at their absent value
// contribute nothing. The same logical content retains its digest across compatible
// schema revisions, field renames and wire layout changes. See the PWKD1 reference in
// docs/reference/pwkd1.md for the encoding and published vectors.
package digest
