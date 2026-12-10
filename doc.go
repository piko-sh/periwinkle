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

// Package periwinkle turns Periwinkle schemas into Go encoders, verifiers and views.
//
// Use the periwinkle command to generate a package from a .pwk file. The functions here
// let Go programs compile schemas in memory and choose where to write the files.
// Generated packages use [piko.sh/periwinkle/wire] to read and write frames.
//
// # Checking a schema
//
// [ParseNamedContext] uses the supplied filename in diagnostics and resolves the wire
// layout. A successful parse can still leave semantic errors. Check [VetContext] before
// using layout information from a [Schema].
//
// [CheckCompatibilityContext] compares a proposed layout with a published one. For
// incompatible revisions, use [NewLineage] and [GenerateLineageContext] to generate a
// single package that can read each revision.
//
// # Generating Go files
//
// [GenerateContext] validates the schema and returns the source of each file. Use
// errors.AsType[*VetError] to recover the [VetError] when validation fails.
//
// [WriteFilesContext] replaces each file atomically under a caller-owned [os.Root]. If a
// later write fails, earlier replacements remain in place.
package periwinkle
