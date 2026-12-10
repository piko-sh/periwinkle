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

// Package wire reads, writes and validates Periwinkle v1 frames.
//
// [OpenHeader] checks the header and directory bounds. [OpenDirectory] also checks the
// configured checksum and all directory entries. [OpenSection] applies those same checks
// before borrowing a single section. Use the generated opener to validate section
// contents against a schema.
//
// # Buffer ownership
//
// Keep the frame unchanged while borrowed slices, views or pinned strings are in use.
// Keep memory-mapped frames mapped for the same lifetime. Views support concurrent reads.
// [CloneStringSlabWithFlags] copies a string table so it can outlive the frame.
//
// Generated decoders normally copy strings and blobs. [PinStrings] borrows them from the
// frame, although safe builds still copy the strings.
package wire

//go:generate go -C ../cmd/asmgen run .
