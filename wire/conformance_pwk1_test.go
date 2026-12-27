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

import (
	"bytes"
	"encoding/binary"
	"errors"
)

func classifyWireErr(err error) string {
	switch {
	case err == nil:
		return ""
	case errors.Is(err, ErrUnsupportedFlags):
		return "ErrUnsupportedFlags"
	case errors.Is(err, ErrNonCanonical):
		return "ErrNonCanonical"
	case errors.Is(err, ErrInvalidDirectory):
		return "ErrInvalidDirectory"
	case errors.Is(err, ErrTruncated):
		return "ErrTruncated"
	case errors.Is(err, ErrInvalidMagic):
		return "ErrInvalidMagic"
	case errors.Is(err, ErrBoundsViolation):
		return "ErrBoundsViolation"
	case errors.Is(err, ErrLimitExceeded):
		return "ErrLimitExceeded"
	default:
		return err.Error()
	}
}

//rocq:conforms PWK1 flow=headerFlags draws=0
func conformPWK1HeaderFlags(flags byte, hasDir bool, hasCRC bool) (accepted bool, errClass string, headerSize int) {
	wireFlags := uint16(flags)
	hSize := HeaderSize
	if wireFlags&FlagShortHeader != 0 {
		hSize = ShortHeaderSize
	}
	dirCount := uint16(0)
	dirBytes := 0
	if hasDir {
		dirCount = 1
		dirBytes = SectionDescriptorSize
	}
	total := hSize + dirBytes + 8
	frame := make([]byte, total)
	copy(frame[0:4], "PWK1")
	binary.LittleEndian.PutUint16(frame[4:6], FormatVersionV1)
	binary.LittleEndian.PutUint16(frame[6:8], wireFlags)
	binary.LittleEndian.PutUint32(frame[8:12], uint32(total))
	binary.LittleEndian.PutUint16(frame[12:14], dirCount)
	binary.LittleEndian.PutUint16(frame[14:16], SectionIDFirstSchema)
	if hasDir {
		desc := SectionDescriptor{
			Kind:         SectionKindRecordTable,
			ID:           SectionIDFirstSchema,
			ByteOffset:   uint32(hSize + dirBytes),
			RecordCount:  1,
			RecordStride: 8,
			ByteLength:   8,
		}
		_ = writeSectionDescriptor(frame[hSize:hSize+SectionDescriptorSize], desc)
	}
	if hasCRC && wireFlags&FlagShortHeader == 0 && wireFlags&FlagHasChecksum != 0 {
		binary.LittleEndian.PutUint32(frame[24:28], ComputeCRC32C(frame))
	}
	limits := DefaultVerifyLimits()
	header, err := OpenHeader(frame, &limits)
	if err != nil {
		return false, classifyWireErr(err), hSize
	}
	return true, "", int(HeaderByteSize(header.Flags))
}

//rocq:conforms PWK1 flow=directoryShape draws=64
func conformPWK1DirectoryShape(sectionID int, flags byte, tailPad byte) (accepted bool, errClass string) {
	if sectionID < 0 || sectionID > 65535 {
		return false, "ErrInvalidDirectory"
	}
	total := HeaderSize + SectionDescriptorSize + 16
	frame := make([]byte, total)
	header := Header{
		FormatVersion:   FormatVersionV1,
		SectionCount:    1,
		RootSectionID:   SectionIDFirstSchema,
		TotalByteLength: uint32(total),
	}
	_ = WriteFrameHeader(frame, header)
	desc := SectionDescriptor{
		Kind:         SectionKindRecordTable,
		Flags:        flags,
		ID:           uint16(sectionID),
		ByteOffset:   HeaderSize + SectionDescriptorSize,
		RecordCount:  1,
		RecordStride: 8,
		ByteLength:   8,
	}
	_ = writeSectionDescriptor(frame[HeaderSize:HeaderSize+SectionDescriptorSize], desc)
	frame[total-1] = tailPad
	if tailPad == 0 {
		frame = frame[:HeaderSize+SectionDescriptorSize+8]
		header.TotalByteLength = uint32(len(frame))
		_ = WriteFrameHeader(frame, header)
	} else {
		desc.Kind = SectionKindFixedVector
		desc.RecordCount = 1
		desc.RecordStride = 4
		desc.ByteLength = 4
		frame = make([]byte, HeaderSize+SectionDescriptorSize+8)
		header.TotalByteLength = uint32(len(frame))
		_ = WriteFrameHeader(frame, header)
		_ = writeSectionDescriptor(frame[HeaderSize:HeaderSize+SectionDescriptorSize], desc)
		frame[len(frame)-1] = tailPad
	}
	limits := DefaultVerifyLimits()
	parsed, err := OpenHeader(frame, &limits)
	if err != nil {
		return false, classifyWireErr(err)
	}
	var out [1]SectionMeta
	err = VerifyDirectory(frame, parsed.SectionCount, &limits, nil, out[:], nil)
	if err != nil {
		return false, classifyWireErr(err)
	}
	return true, ""
}

//rocq:conforms PWK1 flow=trustedSlab draws=64
func conformPWK1TrustedSlab(count int, offsets16 bool) (ok bool, capEqLen bool, unchanged bool) {
	if count < 0 || count > 64 {
		return false, true, true
	}
	step := 4
	var flags uint8
	if offsets16 {
		step = 2
		flags = SectionFlagOffsets16
	}
	tableBytes := (count + 1) * step
	payloadBytes := count * 3
	totalSection := tableBytes + payloadBytes
	buf := make([]byte, 16+totalSection+16)
	for i := range buf {
		buf[i] = byte(i*17 + 5)
	}
	snapshot := append([]byte(nil), buf...)
	meta := SectionMeta{
		Offset:     16,
		ByteLength: uint32(totalSection),
		Count:      uint32(count),
		Flags:      flags,
		Present:    true,
	}
	offsets, data, gotOK := TrustedSlabSlices(buf, meta, offsets16)
	return gotOK, cap(offsets) == len(offsets) && cap(data) == len(data), bytes.Equal(buf, snapshot)
}
