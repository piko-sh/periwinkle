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

// Command periwinkle generates Go packages from Periwinkle schemas.
//
// Use fmt to format schemas, vet to check them and compatibility to compare revisions.
// The generate command preserves existing file permissions. Use generate --check to
// detect stale files without writing them. The inspect command checks frame structure
// without decoding records.
//
// The fmt --check command lists unformatted files on standard output, naming standard
// input <stdin>. Formatting continues after invalid input but stops on operational
// failures such as a failed write.
//
// Exit status 0 means success or a help request, 1 a failed check, a schema error or a
// rejected path, 2 invalid arguments, and 3 cancellation or an operational failure.
package main
