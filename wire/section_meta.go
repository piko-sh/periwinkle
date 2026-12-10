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

package wire

// SectionMeta locates a verified section in a frame.
//
// The zero value represents an absent section.
type SectionMeta struct {
	// Offset is the byte offset of the section in the frame.
	Offset uint32

	// ByteLength is the section length in bytes.
	ByteLength uint32

	// Count is the record or slab entry count.
	Count uint32

	// Stride is the record stride in bytes, or zero for a slab.
	Stride uint32

	// Present reports whether the frame contains the section.
	Present bool

	// Flags records validated descriptor flags such as SectionFlagOffsets16.
	Flags uint8
}
