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
	"piko.sh/periwinkle/internal/schema"
	"piko.sh/periwinkle/wire"
)

// verifyInspectValues checks every record table, slice vector and dynamic value section
// of an inspected frame without escaping the caller's stack-allocated sections.
//
// Takes definition (*schema.Schema) which supplies record epochs, padding, enums and
// dynamic value section slots.
// Takes jsonSchema (*wire.JSONSchema) which supplies the field layout.
// Takes buffer ([]byte) which supplies the raw PWK1 frame bytes.
// Takes frame (*wire.JSONFrame) which supplies the verified sections and slab counts.
// Takes vectors ([]inspectVectorTarget) which lists slice target sections.
// Takes activeLimits (*wire.VerifyLimits) which supplies normalised verification limits.
//
// Returns error which reports the first invalid value, reference, limit or padding error.
//
//rocq:requires definition != nil && jsonSchema != nil && frame != nil && activeLimits != nil claim=P-INSPECT-JSON
func verifyInspectValues(
	definition *schema.Schema,
	jsonSchema *wire.JSONSchema,
	buffer []byte,
	frame *wire.JSONFrame,
	vectors []inspectVectorTarget,
	activeLimits *wire.VerifyLimits,
) error {
	if definition.UsesValue {
		return verifyInspectValuesWithDynamic(definition, jsonSchema, buffer, frame, vectors, activeLimits)
	}
	checker := inspectValueChecker{
		definition:     definition,
		jsonSchema:     jsonSchema,
		frame:          *frame,
		verifier:       nil,
		maxSliceLength: activeLimits.MaxSliceLength,
		strict:         activeLimits.Mode == wire.VerifyStrictCanonical,
	}
	return checker.checkFrame(vectors)
}

// verifyInspectValuesWithDynamic validates the dynamic value sections using activeLimits
// up front (even when all record references are null), checks all records and vectors,
// and finishes unvisited value nodes.
//
// Takes definition (*schema.Schema) which supplies value slots and record layouts.
// Takes jsonSchema (*wire.JSONSchema) which supplies the field layout.
// Takes buffer ([]byte) which supplies the raw PWK1 frame bytes.
// Takes frame (*wire.JSONFrame) which supplies the verified sections and slab counts.
// Takes vectors ([]inspectVectorTarget) which lists slice target sections.
// Takes activeLimits (*wire.VerifyLimits) which supplies caller-configured limits.
//
// Returns error which reports any malformed value table, record, vector or limit error.
//
//rocq:requires definition != nil && jsonSchema != nil && frame != nil && activeLimits != nil claim=P-INSPECT-JSON
func verifyInspectValuesWithDynamic(
	definition *schema.Schema,
	jsonSchema *wire.JSONSchema,
	buffer []byte,
	frame *wire.JSONFrame,
	vectors []inspectVectorTarget,
	activeLimits *wire.VerifyLimits,
) error {
	nodes, nodeCount, err := inspectSectionSlice(buffer, frame.Sections, definition.ValueNodeSlot)
	if err != nil {
		return err
	}
	mapEntries, mapEntryCount, err := inspectSectionSlice(buffer, frame.Sections, definition.ValueMapSlot)
	if err != nil {
		return err
	}
	table := wire.ValueTable{
		Nodes:           nodes,
		MapEntries:      mapEntries,
		StringOffsets:   nil,
		StringData:      nil,
		BlobOffsets:     nil,
		BlobData:        nil,
		NodeCount:       nodeCount,
		MapEntryCount:   mapEntryCount,
		StringCount:     frame.StringCount,
		BlobCount:       frame.BlobCount,
		MaxDepth:        activeLimits.MaxDepth,
		StringOffsets16: frame.StringOffsets16,
		BlobOffsets16:   frame.BlobOffsets16,
	}
	valueLimits := *activeLimits
	valueLimits.Mode = wire.VerifyCompatible
	var verifier wire.ValueVerifier
	if err := verifier.Init(&table, &valueLimits, nil); err != nil {
		return err
	}
	checker := inspectValueChecker{
		definition:     definition,
		jsonSchema:     jsonSchema,
		frame:          *frame,
		verifier:       &verifier,
		maxSliceLength: activeLimits.MaxSliceLength,
		strict:         activeLimits.Mode == wire.VerifyStrictCanonical,
	}
	if err := checker.checkFrame(vectors); err != nil {
		return err
	}
	return verifier.Finish()
}

// checkDynamicValue checks ownership and depth for one referenced dynamic value tree.
//
// Takes reference (uint32) which is 0 for null or a 1-based node reference.
//
// Returns error which reports an invalid reference, cycle, blob order or depth error.
//
//rocq:requires self != nil claim=P-INSPECT-JSON
//rocq:ensures reference == 0 ==> result == nil claim=P-INSPECT-JSON
func (c *inspectValueChecker) checkDynamicValue(reference uint32) error {
	if reference == 0 {
		return nil
	}
	if c.verifier == nil {
		return wire.ErrBoundsViolation
	}
	_, err := c.verifier.VerifyRef(reference, 0)
	return err
}

// inspectSectionSlice borrows one section from buffer after checking bounds.
//
// Takes buffer ([]byte) which holds the raw PWK1 frame bytes.
// Takes sections ([]wire.SectionMeta) which holds the frame's verified directory metadata.
// Takes slot (uint16) which locates the section in sections.
//
// Returns []byte which aliases buffer, or nil for an absent or empty section.
// Returns uint32 which counts the elements, or zero for an absent or empty section.
// Returns error which is wire.ErrBoundsViolation when the section extends past buffer.
//
//rocq:inline callers=verifyInspectValuesWithDynamic claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows result.0 from=buffer claim=P-INSPECT-JSON
//rocq:ensures result.2 != nil ==> len(result.0) == 0 && result.1 == 0 claim=P-INSPECT-JSON
//rocq:ensures int(slot) >= len(sections) ==> len(result.0) == 0 && result.2 == nil claim=P-INSPECT-JSON
//rocq:ensures len(result.0) <= len(buffer) claim=P-INSPECT-JSON
func inspectSectionSlice(buffer []byte, sections []wire.SectionMeta, slot uint16) ([]byte, uint32, error) {
	if int(slot) >= len(sections) {
		return nil, 0, nil
	}
	meta := sections[slot]
	if !meta.Present || meta.ByteLength == 0 && meta.Count == 0 {
		return nil, 0, nil
	}
	end := uint64(meta.Offset) + uint64(meta.ByteLength)
	if end > uint64(len(buffer)) || meta.ByteLength == 0 {
		return nil, 0, wire.ErrBoundsViolation
	}
	return buffer[meta.Offset:end], meta.Count, nil
}
