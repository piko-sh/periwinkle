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

// Package zstd compresses complete Periwinkle frames for storage or transport.
//
// [New] creates a [Codec] that stores each PWK1 frame as one Zstandard stream.
// [NewShuffled] also rearranges eligible record tables, fixed vectors and slabs into the
// PWS1 layout before compression. Use it only when both peers read PWS1. Either codec
// reads plain PWK1 streams.
//
// # Limits
//
// The [wire.VerifyLimits] passed to New bound the decoded frame, and
// [Codec.MaxCompressedSize] bounds the compressed input. Both directions check the frame
// header and checksum policy. Use the generated opener to verify the schema and record
// contents before reading.
//
// # Reuse and concurrency
//
// Reuse a codec across messages and call [Codec.Close] when done. A codec is not safe for
// concurrent use; give each goroutine its own. Returned slices belong to the caller and
// survive Close.
package zstd

//go:generate go -C ../cmd/asmgen run .
