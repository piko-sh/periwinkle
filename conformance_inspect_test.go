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
	"encoding/binary"
	"errors"

	"piko.sh/periwinkle/wire"
)

func classifyInspectErr(err error) string {
	switch {
	case err == nil:
		return ""
	case errors.Is(err, ErrInspectSaltTooLong):
		return "ErrInspectSaltTooLong"
	case errors.Is(err, wire.ErrLimitExceeded):
		return "ErrLimitExceeded"
	case errors.Is(err, wire.ErrNonCanonical):
		return "ErrNonCanonical"
	case errors.Is(err, wire.ErrSchemaMismatch):
		return "ErrSchemaMismatch"
	default:
		return err.Error()
	}
}

func buildInspectConformFrame(s *Schema, rootCount uint32, sliceCount uint32) []byte {
	id, err := s.Identity(nil)
	if err != nil {
		return nil
	}
	sections := []wire.SectionDescriptor{
		{
			ID:           wire.SectionIDFirstSchema,
			Kind:         wire.SectionKindRecordTable,
			RecordCount:  rootCount,
			RecordStride: 8,
			ByteLength:   rootCount * 8,
		},
		{
			ID:           wire.SectionIDFirstSchema + 1,
			Kind:         wire.SectionKindFixedVector,
			RecordCount:  sliceCount,
			RecordStride: 4,
			ByteLength:   sliceCount * 4,
		},
	}
	var offsets [2]uint32
	size, err := wire.LayoutFrame(sections, []uint16{0, 1}, offsets[:], 0)
	if err != nil {
		return nil
	}
	frame := make([]byte, size)
	header := wire.Header{
		FormatVersion:         wire.FormatVersionV1,
		SectionCount:          uint16(len(sections)),
		RootSectionID:         wire.SectionIDFirstSchema,
		TotalByteLength:       uint32(size),
		SchemaCompatibilityID: id.CompatibilityID,
		SchemaFingerprint:     id.Fingerprint,
	}
	if err := wire.WriteFrameDirectory(frame, header, sections); err != nil {
		return nil
	}
	if rootCount > 0 {
		binary.LittleEndian.PutUint32(frame[offsets[0]:offsets[0]+4], 0)
		binary.LittleEndian.PutUint32(frame[offsets[0]+4:offsets[0]+8], sliceCount)
	}
	return frame
}

//rocq:conforms INSPECTJSON flow=inspectCheck draws=0
func conformInspectJSON(scenario string) (accepted bool, errClass string) {
	const src = "package p\nschema s\n@root\ntype R record {\n  Nums []uint32\n}\n"
	parsed, err := Parse([]byte(src))
	if err != nil || parsed == nil {
		return false, "parse"
	}
	switch scenario {
	case "valid":
		frame := buildInspectConformFrame(parsed, 1, 2)
		limits := wire.DefaultVerifyLimits()
		_, err := AppendInspectJSON(nil, parsed, frame, &limits, 1<<20)
		return err == nil, classifyInspectErr(err)

	case "salt-too-long":
		frame := buildInspectConformFrame(parsed, 1, 1)
		limits := wire.DefaultVerifyLimits()
		oversizedSalt := make([]byte, MaxInspectSaltBytes+1)
		_, err := AppendInspectJSON(nil, parsed, frame, &limits, 1<<20, WithInspectSalt(oversizedSalt))
		return err == nil, classifyInspectErr(err)

	case "slice-over-limit":
		frame := buildInspectConformFrame(parsed, 1, 4)
		limits := wire.DefaultVerifyLimits(wire.WithMaxSliceLength(2))
		_, err := AppendInspectJSON(nil, parsed, frame, &limits, 1<<20)
		return err == nil, classifyInspectErr(err)

	case "multi-record-root":
		frame := buildInspectConformFrame(parsed, 2, 0)
		limits := wire.DefaultVerifyLimits()
		_, err := AppendInspectJSON(nil, parsed, frame, &limits, 1<<20)
		return err == nil, classifyInspectErr(err)

	default:
		return false, "unknown"
	}
}
