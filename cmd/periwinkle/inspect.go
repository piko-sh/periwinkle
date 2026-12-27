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

//rocq:predicate directoryFits(size: Int, count: Int, width: Int) = size >= width + count * wire.SectionDescriptorSize
//rocq:predicate frameSlots(n: Int, count: Int, short: Bool) = count == 0 || directoryFits(n,count,wire.HeaderSize) || (short && directoryFits(n,count,wire.ShortHeaderSize))
//rocq:predicate inspectTable(kind: Int) = kind == wire.SectionKindRecordTable || kind == wire.SectionKindFixedVector
package main

import (
	"cmp"
	"context"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"flag"
	"fmt"
	"io"
	"math"
	"slices"

	"piko.sh/periwinkle"
	"piko.sh/periwinkle/wire"
)

const (
	// rawHeaderVersionOffset locates the version field in bytes.
	rawHeaderVersionOffset = 4

	// rawHeaderFlagsOffset locates the flags field in bytes.
	rawHeaderFlagsOffset = 6

	// rawHeaderTotalLengthOffset locates the total length field in bytes.
	rawHeaderTotalLengthOffset = 8

	// rawHeaderSectionCountOffset locates the section count field in bytes.
	rawHeaderSectionCountOffset = 12

	// rawHeaderRootSectionOffset locates the root section field in bytes.
	rawHeaderRootSectionOffset = 14

	// rawHeaderCompatibilityIDOffset locates the compatibility ID field in bytes.
	rawHeaderCompatibilityIDOffset = 16

	// rawHeaderChecksumOffset locates the checksum field in bytes.
	rawHeaderChecksumOffset = 24

	// rawHeaderReservedOffset locates the reserved field in bytes.
	rawHeaderReservedOffset = 28

	// rawHeaderFingerprintOffset locates the fingerprint field in bytes.
	rawHeaderFingerprintOffset = 32

	// rawHeaderFingerprintEnd marks the first byte after the header fingerprint.
	rawHeaderFingerprintEnd = 48

	// rawDescriptorKindOffset locates the kind field in bytes.
	rawDescriptorKindOffset = 0

	// rawDescriptorFlagsOffset locates the flags field in bytes.
	rawDescriptorFlagsOffset = 1

	// rawDescriptorIDOffset locates the section ID field in bytes.
	rawDescriptorIDOffset = 2

	// rawDescriptorByteOffsetOffset locates the payload offset field in bytes.
	rawDescriptorByteOffsetOffset = 4

	// rawDescriptorRecordCountOffset locates the record count field in bytes.
	rawDescriptorRecordCountOffset = 8

	// rawDescriptorLengthOrStrideOffset locates the stride or length field.
	rawDescriptorLengthOrStrideOffset = 12

	// alignMask isolates the low bits of an eight-byte aligned offset.
	alignMask uint64 = 7

	// fingerprintLength sets the number of bytes in a fingerprint.
	fingerprintLength = 16

	// magicLength sets the byte width of the file signature.
	magicLength = 4

	// paddingStatusOK labels valid padding.
	paddingStatusOK = "ok"

	// paddingStatusNonZero labels padding containing non-zero bytes.
	paddingStatusNonZero = "NON-ZERO"

	// paddingStatusMisaligned labels an incorrectly aligned section.
	paddingStatusMisaligned = "MISALIGNED"

	// paddingStatusTruncated labels a padding range outside the input.
	paddingStatusTruncated = "TRUNCATED"

	// structureOKLine reports successful structural checks without claiming that record
	// contents are valid.
	structureOKLine = "structure: OK (header, checksum, directory and slabs; records not decoded)"
)

var (
	// errSaltWithoutSchema reports a non-empty --salt without --schema.
	errSaltWithoutSchema = errors.New("--salt requires --schema")
)

// inspectFlags holds parsed flags for the inspect subcommand.
type inspectFlags struct {
	// rootDirectory confines file access when specified.
	rootDirectory string

	// schemaPath names the optional schema used for inspection.
	schemaPath string

	// saltHex holds the fingerprint salt as hexadecimal text, or is empty.
	saltHex string

	// salt holds the decoded fingerprint salt, or is empty.
	salt []byte

	// maxBytes limits the binary frame in bytes.
	maxBytes int64

	// maxSchemaBytes limits the optional schema in bytes.
	maxSchemaBytes int64

	// maxJSONBytes limits JSON inspection output bytes when --json is enabled.
	maxJSONBytes int

	// strict enables strict wire verification.
	strict bool

	// jsonOutput emits the JSON inspection envelope instead of the text summary.
	jsonOutput bool
}

// rawHeader retains the fields of a full or short PWK1 header for display even when the
// header is malformed.
type rawHeader struct {
	// compatibilityID identifies the schema lineage.
	compatibilityID uint64

	// totalByteLength stores the declared payload length including the header.
	totalByteLength uint32

	// payloadCRC32C stores the declared CRC-32C checksum.
	payloadCRC32C uint32

	// reserved retains the reserved bits for validation.
	reserved uint32

	// formatVersion identifies the wire format version.
	formatVersion uint16

	// flags records the header feature bits.
	flags uint16

	// sectionCount counts section descriptors.
	sectionCount uint16

	// rootSectionID identifies the root record section.
	rootSectionID uint16

	// fingerprint stores the declared schema fingerprint.
	fingerprint [fingerprintLength]byte

	// magic stores the leading file signature.
	magic [magicLength]byte
}

// rawSectionDescriptor holds all decoded fields of a 16-byte directory descriptor.
type rawSectionDescriptor struct {
	// byteLength stores the section size in 64 bits so the product of count and stride
	// cannot overflow.
	byteLength uint64

	// byteOffset locates the section in the payload.
	byteOffset uint32

	// recordCount stores the declared element count.
	recordCount uint32

	// recordStride stores the bytes between consecutive elements.
	recordStride uint32

	// id identifies the section.
	id uint16

	// kind identifies the wire section kind.
	kind uint8

	// flags records optional per-section flags such as SectionFlagOffsets16.
	flags uint8
}

// runInspect reports frame structure and applies any requested schema and strict checks.
//
// Text output covers framing and slabs. With --json, the command checks record and vector
// contents after the structural checks pass and renders the root payload.
//
// Takes arguments ([]string) which lists the command arguments.
// Takes stdout (io.Writer) which receives command output.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires ctx != nil && stdout != nil && stderr != nil claim=P-CLI-EXIT
//rocq:ensures exitSuccess <= result && result <= exitInternal claim=P-CLI-EXIT
func runInspect(ctx context.Context, arguments []string, stdout, stderr io.Writer) int {
	configuration, wirePath, code, proceed := parseInspectFlags(arguments, stderr)
	if !proceed {
		return code
	}

	var parsedSchema *periwinkle.Schema
	if configuration.schemaPath != "" {
		parsedSchema, code = loadAndVetSchema(ctx, "inspect", configuration.rootDirectory, configuration.schemaPath, configuration.maxSchemaBytes, nil, stderr)
		if code != exitSuccess {
			return code
		}
	}

	if ctx.Err() != nil {
		return exitInternal
	}
	buffer, err := readFileBounded(configuration.rootDirectory, wirePath, configuration.maxBytes)
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle inspect: read %s: %v\n", wirePath, err)
		return classifyReadError(err)
	}

	if diagnostic, ok := checkInspectHeaderLength(buffer); !ok {
		printVerifyDiagnostic(stderr, diagnostic, wire.ErrTruncated)
		return exitFailure
	}

	header := decodeRawHeader(buffer)
	schemaMap := buildSchemaSectionMap(parsedSchema)
	limits := buildInspectLimits(configuration, header)
	diagnostic, verifyErr := verifyWireForInspect(ctx, buffer, header, parsedSchema, configuration.salt, schemaMap, limits)
	if ctx.Err() != nil {
		return exitInternal
	}
	if configuration.jsonOutput {
		if verifyErr != nil {
			printVerifyDiagnostic(stderr, diagnostic, verifyErr)
			return exitFailure
		}
		return writeInspectJSON(parsedSchema, buffer, &limits, configuration, stdout, stderr)
	}
	dumpHeader(stdout, buffer, header, verifyErr == nil)
	dumpDirectory(ctx, stdout, buffer, header, schemaMap)
	if err := context.Cause(ctx); err != nil {
		fmt.Fprintf(stderr, "periwinkle inspect: %v\n", err)
		return exitInternal
	}
	if verifyErr != nil {
		printVerifyDiagnostic(stderr, diagnostic, verifyErr)
		return exitFailure
	}

	fmt.Fprintln(stdout, structureOKLine)
	return exitSuccess
}

// writeInspectJSON renders a structurally verified frame as a JSON envelope.
//
// Takes parsedSchema (*periwinkle.Schema) which describes the frame.
// Takes buffer ([]byte) which holds the frame.
// Takes limits (*wire.VerifyLimits) which selects the verification policy.
// Takes configuration (inspectFlags) which supplies the JSON output limit and salt.
// Takes stdout (io.Writer) which receives the JSON.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns int which gives the command exit status.
//
//rocq:requires stdout != nil && stderr != nil claim=P-CLI-INSPECT
func writeInspectJSON(
	parsedSchema *periwinkle.Schema,
	buffer []byte,
	limits *wire.VerifyLimits,
	configuration inspectFlags,
	stdout, stderr io.Writer,
) int {
	encoded, err := periwinkle.InspectJSON(parsedSchema, buffer, limits, configuration.maxJSONBytes, periwinkle.WithInspectSalt(configuration.salt))
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle inspect: %v\n", err)
		return exitFailure
	}
	if _, err := fmt.Fprintf(stdout, "%s\n", encoded); err != nil {
		fmt.Fprintf(stderr, "periwinkle inspect: write output: %v\n", err)
		return exitInternal
	}
	return exitSuccess
}

// checkInspectHeaderLength reports whether buffer holds a complete short or full header.
//
// Takes buffer ([]byte) which supplies the wire bytes.
//
// Returns wire.VerifyDiagnostic which describes any truncation failure.
// Returns bool which is true when buffer holds at least the declared header width.
//
//rocq:ensures len(buffer) < wire.ShortHeaderSize ==> !result.1 claim=P-CLI-INSPECT
//rocq:ensures len(buffer) >= wire.HeaderSize ==> result.1 claim=P-CLI-INSPECT
//rocq:ensures !result.1 ==> result.0.Phase == wire.PhaseHeader && result.0.ByteOffset == uint64(len(buffer)) claim=P-CLI-INSPECT
//rocq:ensures result.1 ==> result.0.Message == "" claim=P-CLI-INSPECT
func checkInspectHeaderLength(buffer []byte) (wire.VerifyDiagnostic, bool) {
	if len(buffer) < wire.ShortHeaderSize {
		return wire.VerifyDiagnostic{
			Message:     fmt.Sprintf("buffer length %d shorter than %d-byte short header", len(buffer), wire.ShortHeaderSize),
			ByteOffset:  uint64(len(buffer)),
			RecordIndex: 0,
			SectionID:   0,
			Phase:       wire.PhaseHeader,
		}, false
	}
	headerSize := wire.HeaderByteSize(binary.LittleEndian.Uint16(buffer[rawHeaderFlagsOffset:rawHeaderTotalLengthOffset]))
	if uint64(len(buffer)) < headerSize {
		return wire.VerifyDiagnostic{
			Message:     fmt.Sprintf("buffer length %d shorter than %d-byte header", len(buffer), headerSize),
			ByteOffset:  uint64(len(buffer)),
			RecordIndex: 0,
			SectionID:   0,
			Phase:       wire.PhaseHeader,
		}, false
	}
	return wire.VerifyDiagnostic{}, true
}

// parseInspectFlags parses CLI flags and validates arguments for inspect.
//
// Takes arguments ([]string) which lists the command arguments.
// Takes stderr (io.Writer) which receives diagnostics.
//
// Returns inspectFlags which holds the parsed inspection settings.
// Returns string which identifies the input wire file.
// Returns int which gives the exit status when the command stops.
// Returns bool which reports whether the command should run.
//
//rocq:requires stderr != nil claim=P-CLI-EXIT
//rocq:ensures result.2 == exitSuccess || result.2 == exitUsage claim=P-CLI-EXIT
//rocq:ensures result.3 ==> result.2 == exitSuccess claim=P-CLI-EXIT
//rocq:generator []string generateParsedOperands
func parseInspectFlags(arguments []string, stderr io.Writer) (inspectFlags, string, int, bool) {
	var configuration inspectFlags
	flagSet := flag.NewFlagSet("inspect", flag.ContinueOnError)
	flagSet.SetOutput(stderr)
	flagSet.StringVar(&configuration.rootDirectory, "root", "", flagRootDescription)
	flagSet.StringVar(&configuration.schemaPath, "schema", "", "optional .pwk schema for verification")
	flagSet.Int64Var(&configuration.maxBytes, "max-bytes", int64(wire.DefaultMaxBytes), "maximum bytes in the binary frame")
	flagSet.Int64Var(&configuration.maxSchemaBytes, "max-schema-bytes", defaultSchemaMaxBytes, "maximum bytes in the --schema file")
	flagSet.IntVar(&configuration.maxJSONBytes, "max-json-bytes", wire.DefaultMaxJSONBytes, "maximum bytes in --json output")
	flagSet.BoolVar(&configuration.strict, "strict", false, "enforce strict canonical verification")
	flagSet.BoolVar(&configuration.jsonOutput, "json", false, "emit the verified payload as JSON (requires --schema)")
	flagSet.StringVar(&configuration.saltHex, "salt", "", fmt.Sprintf(
		"fingerprint salt the frame was encoded with, as hexadecimal (requires --schema, at most %d bytes)",
		periwinkle.MaxInspectSaltBytes,
	))

	if code, proceed := parseCommandFlags(flagSet, arguments); !proceed {
		return configuration, "", code, false
	}
	if configuration.jsonOutput && configuration.schemaPath == "" {
		fmt.Fprintln(stderr, "periwinkle inspect: --json requires --schema")
		return configuration, "", exitUsage, false
	}
	if configuration.maxJSONBytes <= 0 {
		fmt.Fprintln(stderr, "periwinkle inspect: --max-json-bytes must be positive")
		return configuration, "", exitUsage, false
	}
	salt, err := parseInspectSalt(configuration.saltHex, configuration.schemaPath != "")
	if err != nil {
		fmt.Fprintf(stderr, "periwinkle inspect: %v\n", err)
		return configuration, "", exitUsage, false
	}
	configuration.salt = salt
	if configuration.maxBytes <= 0 || configuration.maxBytes > int64(wire.MaxWireBytesV1) {
		fmt.Fprintf(
			stderr,
			"periwinkle inspect: --max-bytes must be between 1 and %d\n",
			wire.MaxWireBytesV1,
		)
		return configuration, "", exitUsage, false
	}
	if configuration.maxSchemaBytes <= 0 || configuration.maxSchemaBytes >= math.MaxInt {
		fmt.Fprintf(stderr, "periwinkle inspect: --max-schema-bytes must be between 1 and %d\n", math.MaxInt-1)
		return configuration, "", exitUsage, false
	}
	paths := flagSet.Args()
	if len(paths) != 1 {
		fmt.Fprintln(stderr, "periwinkle inspect: expected <file.pwkbin>")
		return configuration, "", exitUsage, false
	}
	return configuration, paths[0], exitSuccess, true
}

// buildInspectLimits sets the frame size and checksum policy for inspection. Strict mode
// uses the header flags to select the expected header, root and checksum forms.
//
// Takes configuration (inspectFlags) which supplies the effective limits and settings.
// Takes header (rawHeader) which supplies the decoded header.
//
// Returns wire.VerifyLimits which bounds the inspection checks.
//
//rocq:ensures result.VerifyChecksum && result.MaxBytes > 0 && result.MaxBytes <= wire.MaxWireBytesV1 claim=P-CLI-INSPECT
//rocq:ensures configuration.maxBytes <= 0 ==> result.MaxBytes == wire.DefaultMaxBytes claim=P-CLI-INSPECT
//rocq:ensures configuration.strict == (result.Mode == wire.VerifyStrictCanonical) claim=P-CLI-INSPECT
//rocq:ensures result.StrictCompactRoot == (configuration.strict && header.flags & wire.FlagCompactRoot != 0) claim=P-CLI-INSPECT
//rocq:ensures result.StrictShortHeader == (configuration.strict && header.flags & wire.FlagShortHeader != 0) claim=P-CLI-INSPECT
//rocq:ensures result.RequireChecksum == (configuration.strict && header.flags & wire.FlagHasChecksum != 0) claim=P-CLI-INSPECT
func buildInspectLimits(configuration inspectFlags, header rawHeader) wire.VerifyLimits {
	maxBytes := wire.DefaultMaxBytes
	if configuration.maxBytes > 0 {
		maxBytes = uint64(configuration.maxBytes)
	}
	if !configuration.strict {
		return wire.DefaultVerifyLimits(wire.WithMaxBytes(maxBytes), wire.WithVerifyChecksum(true))
	}
	var compact, short wire.VerifyOption
	if header.flags&wire.FlagCompactRoot != 0 {
		compact = wire.WithStrictCompactRoot()
	}
	if header.flags&wire.FlagShortHeader != 0 {
		short = wire.WithStrictShortHeader()
	}
	return wire.DefaultVerifyLimits(
		wire.WithMaxBytes(maxBytes),
		wire.WithVerifyChecksum(true),
		wire.WithStrictCanonical(), compact, short,
		wire.WithRequireChecksum(header.flags&wire.FlagHasChecksum != 0),
	)
}

// buildSchemaSectionMap indexes schema sections by wire SectionID.
//
// Takes definition (*periwinkle.Schema) which supplies the optional inspection schema.
//
// Returns map[uint16]periwinkle.SectionInfo which indexes sections by their wire IDs.
func buildSchemaSectionMap(definition *periwinkle.Schema) map[uint16]periwinkle.SectionInfo {
	if definition == nil {
		return nil
	}
	sections := definition.Sections()
	bySectionID := make(map[uint16]periwinkle.SectionInfo, len(sections))
	for index := range sections {
		bySectionID[sections[index].ID] = sections[index]
	}
	return bySectionID
}

// decodeRawHeader reads the common 24-byte header prefix without validation.
//
// The checksum, reserved field and fingerprint stay zero for a short header or an
// incomplete full header.
//
// Takes buffer ([]byte) which supplies the wire bytes.
//
// Returns rawHeader which holds the decoded fields or is zero for fewer than 24 bytes.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows buffer claim=P-WIRE-HEADER
//rocq:ensures len(buffer) < wire.ShortHeaderSize ==> result.flags == 0 && result.totalByteLength == 0 && result.sectionCount == 0 && result.rootSectionID == 0 claim=P-WIRE-HEADER
//rocq:ensures len(buffer) < wire.HeaderSize || result.flags & wire.FlagShortHeader != 0 ==> result.reserved == 0 && result.payloadCRC32C == 0 claim=P-WIRE-HEADER
func decodeRawHeader(buffer []byte) rawHeader {
	if len(buffer) < wire.ShortHeaderSize {
		return rawHeader{}
	}
	prefix := (*[wire.ShortHeaderSize]byte)(buffer[:wire.ShortHeaderSize])
	var header rawHeader
	copy(header.magic[:], prefix[:magicLength])
	header.formatVersion = binary.LittleEndian.Uint16(prefix[rawHeaderVersionOffset:rawHeaderFlagsOffset])
	header.flags = binary.LittleEndian.Uint16(prefix[rawHeaderFlagsOffset:rawHeaderTotalLengthOffset])
	header.totalByteLength = binary.LittleEndian.Uint32(prefix[rawHeaderTotalLengthOffset:rawHeaderSectionCountOffset])
	header.sectionCount = binary.LittleEndian.Uint16(prefix[rawHeaderSectionCountOffset:rawHeaderRootSectionOffset])
	header.rootSectionID = binary.LittleEndian.Uint16(prefix[rawHeaderRootSectionOffset:rawHeaderCompatibilityIDOffset])
	header.compatibilityID = binary.LittleEndian.Uint64(prefix[rawHeaderCompatibilityIDOffset:wire.ShortHeaderSize])
	if header.flags&wire.FlagShortHeader != 0 || len(buffer) < wire.HeaderSize {
		return header
	}
	headerBytes := (*[wire.HeaderSize]byte)(buffer[:wire.HeaderSize])
	header.payloadCRC32C = binary.LittleEndian.Uint32(headerBytes[rawHeaderChecksumOffset:rawHeaderReservedOffset])
	header.reserved = binary.LittleEndian.Uint32(headerBytes[rawHeaderReservedOffset:rawHeaderFingerprintOffset])
	copy(header.fingerprint[:], headerBytes[rawHeaderFingerprintOffset:rawHeaderFingerprintEnd])
	return header
}

// decodeRawSectionDescriptor reads a 16-byte descriptor and derives the byte length of
// tables and fixed vectors from their count and stride.
//
// Takes sectionBytes ([]byte) which supplies the descriptor bytes.
//
// Returns rawSectionDescriptor which holds the fields or zeroes for short input.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows sectionBytes claim=P-WIRE-DIR
//rocq:ensures len(sectionBytes) < wire.SectionDescriptorSize ==> result.byteLength == 0 && result.byteOffset == 0 && result.recordStride == 0 && result.recordCount == 0 claim=P-WIRE-DIR
//rocq:ensures inspectTable(int(result.kind)) ==> result.byteLength == uint64(result.recordStride) * uint64(result.recordCount) claim=P-WIRE-DIR
//rocq:ensures result.kind != wire.SectionKindRecordTable && result.kind != wire.SectionKindFixedVector ==> result.recordStride == 0 claim=P-WIRE-DIR
func decodeRawSectionDescriptor(sectionBytes []byte) rawSectionDescriptor {
	if len(sectionBytes) < wire.SectionDescriptorSize {
		return rawSectionDescriptor{}
	}
	bytesArray := (*[wire.SectionDescriptorSize]byte)(sectionBytes[:wire.SectionDescriptorSize])
	kind := bytesArray[rawDescriptorKindOffset]
	recordCount := binary.LittleEndian.Uint32(bytesArray[rawDescriptorRecordCountOffset:rawDescriptorLengthOrStrideOffset])
	lengthOrStride := binary.LittleEndian.Uint32(bytesArray[rawDescriptorLengthOrStrideOffset:wire.SectionDescriptorSize])
	var byteLength uint64
	var recordStride uint32
	if kind == wire.SectionKindRecordTable || kind == wire.SectionKindFixedVector {
		recordStride = lengthOrStride
		byteLength = uint64(recordCount) * uint64(recordStride)
	} else {
		byteLength = uint64(lengthOrStride)
	}
	return rawSectionDescriptor{
		byteLength:   byteLength,
		byteOffset:   binary.LittleEndian.Uint32(bytesArray[rawDescriptorByteOffsetOffset:rawDescriptorRecordCountOffset]),
		recordCount:  recordCount,
		recordStride: recordStride,
		id:           binary.LittleEndian.Uint16(bytesArray[rawDescriptorIDOffset:rawDescriptorByteOffsetOffset]),
		kind:         kind,
		flags:        bytesArray[rawDescriptorFlagsOffset],
	}
}

// dumpHeader prints the PWK1 header and includes CRC32C status for full headers.
//
// Takes writer (io.Writer) which receives the output.
// Takes buffer ([]byte) which supplies the wire bytes.
// Takes header (rawHeader) which supplies the decoded header.
// Takes verified (bool) which reports whether the whole frame passed verification.
//
//rocq:requires writer != nil claim=P-CLI-INSPECT
func dumpHeader(writer io.Writer, buffer []byte, header rawHeader, verified bool) {
	if header.flags&wire.FlagShortHeader != 0 {
		fmt.Fprintln(writer, "Header (24 bytes, short):")
		fmt.Fprintf(writer, "  magic:             %q (%x)\n", string(header.magic[:]), header.magic[:])
		fmt.Fprintf(writer, "  formatVersion:     %d\n", header.formatVersion)
		fmt.Fprintf(writer, "  flags:             0x%04x\n", header.flags)
		fmt.Fprintf(writer, "  totalByteLength:   %d (file %d)\n", header.totalByteLength, len(buffer))
		fmt.Fprintf(writer, "  sectionCount:      %d\n", header.sectionCount)
		fmt.Fprintf(writer, "  rootSectionID:     %d\n", header.rootSectionID)
		fmt.Fprintf(writer, "  schemaCompatibilityID: 0x%016x\n", header.compatibilityID)
		return
	}

	crcStatus := "absent"
	if header.flags&wire.FlagHasChecksum != 0 {
		crcStatus = "PASS"
		if !verified {
			if computed := wire.ComputeCRC32C(buffer); computed != header.payloadCRC32C {
				crcStatus = fmt.Sprintf("FAIL (computed 0x%08x)", computed)
			}
		}
	} else if header.payloadCRC32C != 0 {
		crcStatus = "NON-ZERO WITHOUT FLAG"
	}

	fmt.Fprintln(writer, "Header (48 bytes):")
	fmt.Fprintf(writer, "  magic:             %q (%x)\n", string(header.magic[:]), header.magic[:])
	fmt.Fprintf(writer, "  formatVersion:     %d\n", header.formatVersion)
	fmt.Fprintf(writer, "  flags:             0x%04x\n", header.flags)
	fmt.Fprintf(writer, "  totalByteLength:   %d (file %d)\n", header.totalByteLength, len(buffer))
	fmt.Fprintf(writer, "  sectionCount:      %d\n", header.sectionCount)
	fmt.Fprintf(writer, "  rootSectionID:     %d\n", header.rootSectionID)
	fmt.Fprintf(writer, "  schemaCompatibilityID: 0x%016x\n", header.compatibilityID)
	fmt.Fprintf(writer, "  payloadCRC32C:     0x%08x (%s)\n", header.payloadCRC32C, crcStatus)
	fmt.Fprintf(writer, "  reserved:          0x%08x\n", header.reserved)
	fmt.Fprintf(writer, "  schemaFingerprint:     %x\n", header.fingerprint[:])
}

// decodeCompactRoot describes the implicit record table of a compact frame.
//
// Takes buffer ([]byte) which supplies the header and root record.
// Takes header (rawHeader) which supplies the compact frame's root ID and section count.
//
// Returns rawSectionDescriptor which locates the implicit root record.
// Returns bool which reports whether the frame has a valid compact directory shape.
//
//rocq:ensures result.1 ==> header.sectionCount == 0 && result.0.id == header.rootSectionID && result.0.kind == wire.SectionKindRecordTable && result.0.recordCount == 1 claim=P-CLI-INSPECT
//rocq:ensures result.1 ==> result.0.byteLength == uint64(result.0.recordStride) && result.0.byteLength + uint64(result.0.byteOffset) == uint64(len(buffer)) claim=P-CLI-INSPECT
//rocq:ensures !result.1 ==> result.0.recordCount == 0 && result.0.byteLength == 0 claim=P-CLI-INSPECT
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func decodeCompactRoot(buffer []byte, header rawHeader) (rawSectionDescriptor, bool) {
	headerSize := uint32(wire.HeaderSize)
	if header.flags&wire.FlagShortHeader != 0 {
		headerSize = wire.ShortHeaderSize
	}
	totalLength := uint64(len(buffer))
	if header.sectionCount != 0 || totalLength <= uint64(headerSize) ||
		totalLength > wire.MaxWireBytesV1 || totalLength&alignMask != 0 {
		return rawSectionDescriptor{}, false
	}
	stride := uint32(totalLength - uint64(headerSize))
	return rawSectionDescriptor{
		byteLength:   uint64(stride),
		byteOffset:   headerSize,
		recordCount:  1,
		recordStride: stride,
		id:           header.rootSectionID,
		kind:         wire.SectionKindRecordTable,
		flags:        0,
	}, true
}

// dumpCompactDirectory prints the implicit root without a directory descriptor.
//
// Takes writer (io.Writer) which receives the output.
// Takes buffer ([]byte) which supplies the header and root record.
// Takes header (rawHeader) which supplies the root ID.
// Takes schemaMap (map[uint16]periwinkle.SectionInfo) which supplies section names.
//
//rocq:requires writer != nil claim=P-CLI-INSPECT
func dumpCompactDirectory(
	writer io.Writer,
	buffer []byte,
	header rawHeader,
	schemaMap map[uint16]periwinkle.SectionInfo,
) {
	fmt.Fprintln(writer, "Directory (0 sections):")
	descriptor, ok := decodeCompactRoot(buffer, header)
	if !ok {
		fmt.Fprintln(writer, "  implicit root: INVALID LENGTH")
		return
	}
	nameSuffix := ""
	if section := schemaMap[descriptor.id]; section.Name != "" {
		nameSuffix = " name=" + section.Name
	}
	fmt.Fprintf(
		writer,
		"  implicit root id=%d kind=%s%s offset=%d len=%d count=%d stride=%d\n",
		descriptor.id,
		sectionKindName(descriptor.kind),
		nameSuffix,
		descriptor.byteOffset,
		descriptor.byteLength,
		descriptor.recordCount,
		descriptor.recordStride,
	)
}

// dumpDirectory prints the section directory or implicit root of a compact frame.
//
// Takes writer (io.Writer) which receives the output.
// Takes buffer ([]byte) which supplies the wire bytes.
// Takes header (rawHeader) which supplies the decoded header.
// Takes schemaMap (map[uint16]periwinkle.SectionInfo) which indexes schema metadata by
// section ID.
//
//rocq:requires ctx != nil && writer != nil claim=P-CLI-INSPECT
func dumpDirectory(
	ctx context.Context,
	writer io.Writer,
	buffer []byte,
	header rawHeader,
	schemaMap map[uint16]periwinkle.SectionInfo,
) {
	if header.flags&wire.FlagCompactRoot != 0 && header.sectionCount == 0 {
		dumpCompactDirectory(writer, buffer, header, schemaMap)
		return
	}

	headerSize := wire.HeaderByteSize(header.flags)
	totalLength := uint64(len(buffer))
	directoryEnd := headerSize + uint64(header.sectionCount)*uint64(wire.SectionDescriptorSize)

	fmt.Fprintf(writer, "Directory (%d sections):\n", header.sectionCount)

	cursor := directoryEnd
	for index := range header.sectionCount {
		if ctx.Err() != nil {
			return
		}
		entryOffset := headerSize + uint64(index)*uint64(wire.SectionDescriptorSize)
		if entryOffset+uint64(wire.SectionDescriptorSize) > totalLength {
			fmt.Fprintf(writer, "  [%d] TRUNCATED at offset %d\n", index, entryOffset)
			return
		}
		descriptor := decodeRawSectionDescriptor(buffer[entryOffset : entryOffset+uint64(wire.SectionDescriptorSize)])
		paddingStatus := describeInterSectionPadding(buffer, cursor, uint64(descriptor.byteOffset))
		nameSuffix := ""
		if schemaSection, ok := schemaMap[descriptor.id]; ok && schemaSection.Name != "" {
			nameSuffix = " name=" + schemaSection.Name
		}
		fmt.Fprintf(
			writer,
			"  [%d] id=%d kind=%s%s offset=%d len=%d count=%d stride=%d flags=%s pad=%s\n",
			index,
			descriptor.id,
			sectionKindName(descriptor.kind),
			nameSuffix,
			descriptor.byteOffset,
			descriptor.byteLength,
			descriptor.recordCount,
			descriptor.recordStride,
			formatSectionFlags(descriptor.flags),
			paddingStatus,
		)
		if descriptor.byteLength <= totalLength && uint64(descriptor.byteOffset) <= totalLength-descriptor.byteLength {
			cursor = uint64(descriptor.byteOffset) + descriptor.byteLength
		}
	}

	tailStatus := paddingStatusMisaligned
	if cursor <= totalLength && wire.Align8(cursor) == totalLength {
		tailStatus = describePaddingSpan(buffer, cursor, totalLength)
	}
	fmt.Fprintf(writer, "  tailPad:           %s\n", tailStatus)
}

// describePaddingSpan checks whether buffer[start:end] is in bounds and all zero bytes.
//
// Takes buffer ([]byte) which supplies the wire bytes.
// Takes start (uint64) which indexes the first padding byte.
// Takes end (uint64) which marks the exclusive end of the padding.
//
// Returns string which describes missing, non-zero or valid padding.
//
//rocq:ensures (start > end || end > uint64(len(buffer))) == (result == paddingStatusTruncated) claim=P-CLI-INSPECT
//rocq:ensures start == end && end <= uint64(len(buffer)) ==> result == paddingStatusOK claim=P-CLI-INSPECT
func describePaddingSpan(buffer []byte, start, end uint64) string {
	totalLength := uint64(len(buffer))
	if start > end || end > totalLength {
		return paddingStatusTruncated
	}
	if wire.AllZero(buffer[start:end]) {
		return paddingStatusOK
	}
	return paddingStatusNonZero
}

// describeInterSectionPadding validates alignment and zero bytes between sections.
//
// Takes buffer ([]byte) which supplies the wire bytes.
// Takes cursor (uint64) which marks the end of the previous section.
// Takes targetOffset (uint64) which locates the following section.
//
// Returns string which describes the alignment and contents of the padding.
//
//rocq:ensures targetOffset & 7 != 0 ==> result == paddingStatusMisaligned claim=P-CLI-INSPECT
//rocq:ensures result == paddingStatusOK ==> cursor <= targetOffset && targetOffset <= uint64(len(buffer)) && targetOffset - cursor <= 7 claim=P-CLI-INSPECT
func describeInterSectionPadding(buffer []byte, cursor, targetOffset uint64) string {
	expected := wire.Align8(cursor)
	if targetOffset != expected {
		return paddingStatusMisaligned
	}
	return describePaddingSpan(buffer, cursor, targetOffset)
}

// formatSectionFlags formats section flags in hexadecimal.
//
// Takes flags (uint8) which holds the section descriptor flags.
//
// Returns string which labels the exact flag byte 0x01 as offsets16.
//
//rocq:ensures (flags == wire.SectionFlagOffsets16) == (result == "0x01(offsets16)") claim=P-CLI-INSPECT
//rocq:ensures flags != wire.SectionFlagOffsets16 ==> len(result) == 4 && rocq.has_prefix(result,"0x") claim=P-CLI-INSPECT
func formatSectionFlags(flags uint8) string {
	if flags == wire.SectionFlagOffsets16 {
		return "0x01(offsets16)"
	}
	return fmt.Sprintf("0x%02x", flags)
}

// sectionKindName returns the human-readable name of a v1 section kind byte.
//
// Takes kind (uint8) which identifies the wire section kind.
//
// Returns string which names the section kind for display.
//
//rocq:ensures (kind == wire.SectionKindRecordTable) == (result == "RecordTable") claim=P-CLI-INSPECT
//rocq:ensures (kind == wire.SectionKindStringSlab) == (result == "StringSlab") claim=P-CLI-INSPECT
//rocq:ensures (kind == wire.SectionKindBlobSlab) == (result == "BlobSlab") claim=P-CLI-INSPECT
//rocq:ensures (kind == wire.SectionKindFixedVector) == (result == "FixedVector") claim=P-CLI-INSPECT
func sectionKindName(kind uint8) string {
	switch kind {
	case wire.SectionKindRecordTable:
		return "RecordTable"
	case wire.SectionKindStringSlab:
		return "StringSlab"
	case wire.SectionKindBlobSlab:
		return "BlobSlab"
	case wire.SectionKindFixedVector:
		return "FixedVector"
	default:
		return fmt.Sprintf("Unknown(%d)", kind)
	}
}

// verifyWireForInspect checks the header, checksum, directory, root count and slabs in
// order.
//
// The string slab precedes the blob slab. Record contents, including presence bits and
// references, remain unchecked.
//
// Takes buffer ([]byte) which supplies the wire bytes.
// Takes header (rawHeader) which supplies the decoded header.
// Takes parsedSchema (*periwinkle.Schema) which supplies the optional schema.
// Takes salt ([]byte) which selects the salted schema identity when non-empty.
// Takes schemaMap (map[uint16]periwinkle.SectionInfo) which indexes schema metadata by
// section ID.
// Takes limits (wire.VerifyLimits) which bounds wire verification.
//
// Returns wire.VerifyDiagnostic which locates the first failed check, if any.
// Returns error which reports the first failed check or cancellation.
//
//rocq:requires ctx != nil claim=P-CLI-INSPECT
func verifyWireForInspect(
	ctx context.Context,
	buffer []byte,
	header rawHeader,
	parsedSchema *periwinkle.Schema,
	salt []byte,
	schemaMap map[uint16]periwinkle.SectionInfo,
	limits wire.VerifyLimits,
) (wire.VerifyDiagnostic, error) {
	if parsedSchema == nil {
		schemaMap = nil
	} else if schemaMap == nil {
		schemaMap = buildSchemaSectionMap(parsedSchema)
	}
	parsedHeader, diagnostic, err := verifyInspectHeader(buffer, header, parsedSchema, schemaMap, salt, limits)
	if err != nil {
		return diagnostic, err
	}
	if err := wire.VerifyChecksum(buffer, parsedHeader, &limits); err != nil {
		return wire.VerifyDiagnostic{
			Message:     "checksum verification failed",
			ByteOffset:  rawHeaderChecksumOffset,
			RecordIndex: 0,
			SectionID:   0,
			Phase:       wire.PhaseChecksum,
		}, err
	}
	if err := context.Cause(ctx); err != nil {
		return wire.VerifyDiagnostic{}, err
	}
	specs := inspectSectionSpecs(buffer, header, schemaMap)
	sections := make([]wire.SectionMeta, len(specs))
	if err := wire.VerifyDirectory(buffer, header.sectionCount, &limits, specs, sections, &diagnostic); err != nil {
		return diagnostic, err
	}
	if diagnostic, err := verifyInspectRoot(buffer, header, parsedSchema != nil, schemaMap); err != nil {
		return diagnostic, err
	}
	return verifyInspectSlabs(buffer, sections, &limits)
}

// inspectSectionSpecs lists the sections to check with wire.VerifyDirectory.
//
// The first two slots describe the string and blob slabs. Without a schema, strict mode
// uses the strides declared by the frame's tables and vectors.
//
// Takes buffer ([]byte) which holds the frame with a verified header.
// Takes header (rawHeader) which supplies the section count and root ID.
// Takes schemaMap (map[uint16]periwinkle.SectionInfo) which indexes schema sections.
//
// Returns []wire.SectionSpec which lists one slot per section ID in ascending order.
func inspectSectionSpecs(buffer []byte, header rawHeader, schemaMap map[uint16]periwinkle.SectionInfo) []wire.SectionSpec {
	const slabSlots = 2
	specs := make([]wire.SectionSpec, slabSlots, slabSlots+len(schemaMap))
	specs[0] = wire.SectionSpec{Strides: nil, Stride: 0, ID: wire.SectionIDStringSlab, Kind: wire.SectionKindStringSlab}
	specs[1] = wire.SectionSpec{Strides: nil, Stride: 0, ID: wire.SectionIDBlobSlab, Kind: wire.SectionKindBlobSlab}
	if schemaMap != nil {
		for _, section := range schemaMap {
			if section.ID >= wire.SectionIDFirstSchema {
				specs = append(specs, wire.SectionSpec{Strides: section.EpochStrides, Stride: section.Stride, ID: section.ID, Kind: section.Kind})
			}
		}
	} else {
		specs = appendFrameSectionSpecs(specs, buffer, header)
	}
	slices.SortStableFunc(specs, func(left, right wire.SectionSpec) int { return cmp.Compare(left.ID, right.ID) })
	return slices.CompactFunc(specs, func(left, right wire.SectionSpec) bool { return left.ID == right.ID })
}

// inspectDirectoryBytes returns the complete descriptor directory of a frame.
//
// Bytes past the length of buffer do not count, even when its capacity is larger.
//
// Takes buffer ([]byte) which holds the visible frame.
// Takes header (rawHeader) which gives the header width and descriptor count.
//
// Returns []byte which borrows the directory or is nil on truncation.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures len(result) <= len(buffer) claim=P-CLI-INSPECT
//rocq:ensures frameSlots(len(buffer), int(header.sectionCount), header.flags & wire.FlagShortHeader != 0) ==> len(result) == int(header.sectionCount) * wire.SectionDescriptorSize claim=P-CLI-INSPECT
//rocq:ensures !frameSlots(len(buffer), int(header.sectionCount), header.flags & wire.FlagShortHeader != 0) ==> len(result) == 0 claim=P-CLI-INSPECT
//rocq:borrows result from=buffer claim=P-CLI-INSPECT
func inspectDirectoryBytes(buffer []byte, header rawHeader) []byte {
	start := wire.HeaderSize
	if header.flags&wire.FlagShortHeader != 0 {
		start = wire.ShortHeaderSize
	}
	if start > len(buffer) {
		return nil
	}
	body := buffer[start:]
	size := int(header.sectionCount) * wire.SectionDescriptorSize
	if len(body) < size {
		return nil
	}
	return body[:size:size]
}

// appendFrameSectionSpecs adds a slot for each table section the frame declares.
//
// Takes specs ([]wire.SectionSpec) which receives the slots.
// Takes buffer ([]byte) which holds the frame with a verified header.
// Takes header (rawHeader) which supplies the section count and root ID.
//
// Returns []wire.SectionSpec which holds specs followed by the frame's table slots.
func appendFrameSectionSpecs(specs []wire.SectionSpec, buffer []byte, header rawHeader) []wire.SectionSpec {
	initial := len(specs)
	if header.flags&wire.FlagCompactRoot != 0 {
		if descriptor, ok := decodeCompactRoot(buffer, header); ok {
			specs = appendFrameSectionSpec(specs, descriptor, initial+1)
		}
	} else {
		directory := inspectDirectoryBytes(buffer, header)
		capacity := initial + int(min(header.sectionCount, wire.DefaultMaxSections))
		for len(directory) >= wire.SectionDescriptorSize {
			specs = appendFrameSectionSpec(specs, decodeRawSectionDescriptor(directory), capacity)
			directory = directory[wire.SectionDescriptorSize:]
		}
	}
	if len(specs) <= initial {
		return specs
	}
	added := specs[initial:]
	strides := make([]uint32, len(added))
	for index := range added {
		strides[index] = added[index].Stride
		added[index].Strides = strides[index : index+1 : index+1]
	}
	return specs
}

// appendFrameSectionSpec adds a slot for a record table or fixed vector with a schema
// section ID and a nonzero stride.
//
// The caller fills the stride lists together. Other sections stay unknown so that
// wire.VerifyDirectory checks them by kind.
//
// Takes specs ([]wire.SectionSpec) which receives the slot.
// Takes descriptor (rawSectionDescriptor) which describes the section.
// Takes capacity (int) which bounds the reservation on the first accepted table.
//
// Returns []wire.SectionSpec which holds specs and any new slot.
//
//rocq:requires capacity <= len(specs) + int(wire.DefaultMaxSections) claim=P-CLI-INSPECT
func appendFrameSectionSpec(specs []wire.SectionSpec, descriptor rawSectionDescriptor, capacity int) []wire.SectionSpec {
	tableKind := descriptor.kind == wire.SectionKindRecordTable || descriptor.kind == wire.SectionKindFixedVector
	if !tableKind || descriptor.id < wire.SectionIDFirstSchema || descriptor.id == wire.SectionIDReservedMax || descriptor.recordStride == 0 {
		return specs
	}
	if len(specs) == cap(specs) && capacity > len(specs) {
		reserved := make([]wire.SectionSpec, len(specs), capacity)
		copy(reserved, specs)
		specs = reserved
	}
	return append(specs, wire.SectionSpec{
		Strides: nil,
		Stride:  descriptor.recordStride,
		ID:      descriptor.id,
		Kind:    descriptor.kind,
	})
}

// verifyInspectRoot requires a non-empty root record table after a valid directory.
//
// With a schema, a root that is not recursive must hold exactly one record.
//
// Takes buffer ([]byte) which holds a frame whose directory wire accepted.
// Takes header (rawHeader) which supplies the root ID.
// Takes hasSchema (bool) which enables the schema's root count check.
// Takes schemaMap (map[uint16]periwinkle.SectionInfo) which indexes schema sections.
//
// Returns wire.VerifyDiagnostic which locates a missing or miscounted root.
// Returns error which is wire.ErrInvalidDirectory for a missing or empty root and
// wire.ErrNonCanonical for a miscounted root.
//
//rocq:ensures result.1 != nil ==> result.0.Phase == wire.PhaseDirectory && result.0.SectionID == header.rootSectionID claim=P-CLI-INSPECT
func verifyInspectRoot(
	buffer []byte,
	header rawHeader,
	hasSchema bool,
	schemaMap map[uint16]periwinkle.SectionInfo,
) (wire.VerifyDiagnostic, error) {
	rootCount := inspectRootCount(buffer, header)
	if rootCount == 0 {
		return directoryDiagnostic(header.rootSectionID, 0, "missing or empty root record table"), wire.ErrInvalidDirectory
	}
	if !hasSchema {
		return wire.VerifyDiagnostic{}, nil
	}
	if rootSection, ok := schemaMap[header.rootSectionID]; ok && !rootSection.IsRecursiveRoot && rootCount != 1 {
		message := fmt.Sprintf("non-recursive root section has %d records (expected 1)", rootCount)
		return directoryDiagnostic(header.rootSectionID, 0, message), wire.ErrNonCanonical
	}
	return wire.VerifyDiagnostic{}, nil
}

// inspectRootCount counts the records in the root record table.
//
// Takes buffer ([]byte) which holds a frame whose directory wire accepted.
// Takes header (rawHeader) which supplies the root ID.
//
// Returns uint32 which counts the root records, or zero when the frame has no root record
// table.
//
//rocq:ensures header.flags & wire.FlagCompactRoot != 0 ==> result == 1 claim=P-CLI-INSPECT
//rocq:ensures header.flags & wire.FlagCompactRoot == 0 && header.sectionCount == 0 ==> result == 0 claim=P-CLI-INSPECT
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures header.flags & wire.FlagCompactRoot == 0 && !frameSlots(len(buffer), int(header.sectionCount), header.flags & wire.FlagShortHeader != 0) ==> result == 0 claim=P-CLI-INSPECT
func inspectRootCount(buffer []byte, header rawHeader) uint32 {
	if header.flags&wire.FlagCompactRoot != 0 {
		return 1
	}
	directory := inspectDirectoryBytes(buffer, header)
	for len(directory) >= wire.SectionDescriptorSize {
		descriptor := decodeRawSectionDescriptor(directory)
		if descriptor.id == header.rootSectionID && descriptor.kind == wire.SectionKindRecordTable {
			return descriptor.recordCount
		}
		directory = directory[wire.SectionDescriptorSize:]
	}
	return 0
}

// verifyInspectSlabs verifies the string slab before the blob slab.
//
// Takes buffer ([]byte) which holds a frame whose directory wire accepted.
// Takes sections ([]wire.SectionMeta) which holds the slab slots first, as listed by
// inspectSectionSpecs.
// Takes limits (*wire.VerifyLimits) which bounds slab verification.
//
// Returns wire.VerifyDiagnostic which locates the first failed check, if any.
// Returns error which reports the first verification failure or nil on success.
//
//rocq:requires len(sections) > int(wire.SectionIDBlobSlab) claim=P-CLI-INSPECT
func verifyInspectSlabs(buffer []byte, sections []wire.SectionMeta, limits *wire.VerifyLimits) (wire.VerifyDiagnostic, error) {
	if meta := sections[wire.SectionIDStringSlab]; meta.Present {
		if err := wire.VerifyStringSlab(sectionBytes(buffer, meta), meta.Count, meta.Flags, limits); err != nil {
			return slabDiagnostic(wire.SectionIDStringSlab, "string slab verification failed"), err
		}
	}
	if meta := sections[wire.SectionIDBlobSlab]; meta.Present {
		if err := wire.VerifyBlobSlab(sectionBytes(buffer, meta), meta.Count, meta.Flags, limits); err != nil {
			return slabDiagnostic(wire.SectionIDBlobSlab, "blob slab verification failed"), err
		}
	}
	return wire.VerifyDiagnostic{}, nil
}

// sectionBytes borrows a section whose bounds wire.VerifyDirectory checked.
//
// Takes buffer ([]byte) which holds the frame.
// Takes meta (wire.SectionMeta) which locates the section.
//
// Returns []byte which borrows the section bytes.
//
//rocq:requires uint64(meta.Offset) + uint64(meta.ByteLength) <= uint64(len(buffer)) claim=P-CLI-INSPECT
//rocq:ensures uint64(len(result)) == uint64(meta.ByteLength) claim=P-CLI-INSPECT
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func sectionBytes(buffer []byte, meta wire.SectionMeta) []byte {
	start := uint64(meta.Offset)
	return buffer[start : start+uint64(meta.ByteLength)]
}

// slabDiagnostic builds a PhaseSlabs VerifyDiagnostic for a slab section.
//
// Takes sectionID (uint16) which identifies the slab.
// Takes message (string) which describes the failure.
//
// Returns wire.VerifyDiagnostic which identifies a failure in a slab.
//
//rocq:ensures result.SectionID == sectionID && result.Message == message && result.Phase == wire.PhaseSlabs claim=P-CLI-INSPECT
//rocq:ensures result.ByteOffset == 0 && result.RecordIndex == 0 claim=P-CLI-INSPECT
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func slabDiagnostic(sectionID uint16, message string) wire.VerifyDiagnostic {
	return wire.VerifyDiagnostic{
		Message:     message,
		ByteOffset:  0,
		RecordIndex: 0,
		SectionID:   sectionID,
		Phase:       wire.PhaseSlabs,
	}
}

// directoryDiagnostic builds a PhaseDirectory VerifyDiagnostic for sectionID.
//
// Takes sectionID (uint16) which identifies the section.
// Takes offset (uint64) which locates the failure in bytes.
// Takes message (string) which describes the failure.
//
// Returns wire.VerifyDiagnostic which identifies a failure in the wire directory.
//
//rocq:ensures result.SectionID == sectionID && result.Message == message && result.Phase == wire.PhaseDirectory claim=P-CLI-INSPECT
//rocq:ensures result.ByteOffset == offset && result.RecordIndex == 0 claim=P-CLI-INSPECT
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func directoryDiagnostic(sectionID uint16, offset uint64, message string) wire.VerifyDiagnostic {
	return wire.VerifyDiagnostic{
		Message:     message,
		ByteOffset:  offset,
		RecordIndex: 0,
		SectionID:   sectionID,
		Phase:       wire.PhaseDirectory,
	}
}

// verifyInspectHeader checks the frame header, global limits and schema identity.
//
// When a schema is supplied, the root section must match a declared root and the
// compatibility ID must match. Strict mode also checks the fingerprint of a full header.
//
// Takes buffer ([]byte) which supplies the wire bytes.
// Takes header (rawHeader) which supplies the decoded header.
// Takes parsedSchema (*periwinkle.Schema) which supplies the optional schema.
// Takes schemaMap (map[uint16]periwinkle.SectionInfo) which indexes its sections.
// Takes salt ([]byte) which selects the salted schema identity when non-empty.
// Takes limits (wire.VerifyLimits) which bounds wire verification.
//
// Returns wire.Header which contains the verified header on success.
// Returns wire.VerifyDiagnostic which locates the first failed check, if any.
// Returns error which reports the first verification failure or nil on success.
//
//rocq:ensures len(buffer) < wire.ShortHeaderSize ==> result.2 != nil claim=P-CLI-INSPECT
func verifyInspectHeader(
	buffer []byte,
	header rawHeader,
	parsedSchema *periwinkle.Schema,
	schemaMap map[uint16]periwinkle.SectionInfo,
	salt []byte,
	limits wire.VerifyLimits,
) (wire.Header, wire.VerifyDiagnostic, error) {
	parsedHeader, err := wire.OpenHeader(buffer, &limits)
	if err != nil {
		return wire.Header{}, headerOpenDiagnostic(header, err), err
	}
	if parsedSchema == nil {
		return parsedHeader, wire.VerifyDiagnostic{}, nil
	}
	identity, err := parsedSchema.Identity(salt)
	if err != nil {
		return wire.Header{}, wire.VerifyDiagnostic{
			Message:     "cannot compute the schema identity for the salt",
			ByteOffset:  rawHeaderCompatibilityIDOffset,
			RecordIndex: 0,
			SectionID:   0,
			Phase:       wire.PhaseHeader,
		}, err
	}
	if !isSchemaRootSection(schemaMap, header.rootSectionID) {
		return wire.Header{}, wire.VerifyDiagnostic{
			Message: fmt.Sprintf(
				"rootSectionID %d does not match a schema root section; the primary root section is %d",
				header.rootSectionID,
				parsedSchema.RootSectionID(),
			),
			ByteOffset:  rawHeaderRootSectionOffset,
			RecordIndex: 0,
			SectionID:   header.rootSectionID,
			Phase:       wire.PhaseHeader,
		}, wire.ErrSchemaMismatch
	}
	if header.compatibilityID != identity.CompatibilityID {
		return wire.Header{}, wire.VerifyDiagnostic{
			Message:     "schemaCompatibilityID does not match schema",
			ByteOffset:  rawHeaderCompatibilityIDOffset,
			RecordIndex: 0,
			SectionID:   0,
			Phase:       wire.PhaseHeader,
		}, wire.ErrSchemaMismatch
	}
	if limits.Mode == wire.VerifyStrictCanonical && header.flags&wire.FlagShortHeader == 0 {
		if header.fingerprint != identity.Fingerprint {
			return wire.Header{}, wire.VerifyDiagnostic{
				Message:     "schemaFingerprint does not match schema",
				ByteOffset:  rawHeaderFingerprintOffset,
				RecordIndex: 0,
				SectionID:   0,
				Phase:       wire.PhaseHeader,
			}, wire.ErrSchemaMismatch
		}
	}
	return parsedHeader, wire.VerifyDiagnostic{}, nil
}

// headerOpenDiagnostic identifies invalid short-header and compact-root flag combinations
// in header errors.
//
// Takes header (rawHeader) which supplies the raw header fields.
// Takes err (error) which is the error returned by wire.OpenHeader.
//
// Returns wire.VerifyDiagnostic which describes the header verification failure.
//
//rocq:ensures result.Phase == wire.PhaseHeader && len(result.Message) != 0 && result.SectionID == 0 && result.RecordIndex == 0 claim=P-CLI-INSPECT
func headerOpenDiagnostic(header rawHeader, err error) wire.VerifyDiagnostic {
	message := "header verification failed"
	var offset uint64
	if errors.Is(err, wire.ErrUnsupportedFlags) &&
		header.flags&^(wire.FlagHasChecksum|wire.FlagCompactRoot|wire.FlagShortHeader) == 0 {
		switch {
		case header.flags&(wire.FlagShortHeader|wire.FlagHasChecksum) == wire.FlagShortHeader|wire.FlagHasChecksum:
			message = "short header cannot carry a checksum"
			offset = rawHeaderFlagsOffset
		case header.flags&wire.FlagCompactRoot != 0 && header.sectionCount != 0:
			message = "compact root frame must have zero section descriptors"
			offset = rawHeaderSectionCountOffset
		}
	}
	return wire.VerifyDiagnostic{
		Message:     message,
		ByteOffset:  offset,
		RecordIndex: 0,
		SectionID:   0,
		Phase:       wire.PhaseHeader,
	}
}

// isSchemaRootSection reports whether sectionID is the record table of any schema root.
//
// A schema may declare several roots, and a frame names the one it holds in its header.
//
// Takes schemaMap (map[uint16]periwinkle.SectionInfo) which indexes the schema sections.
// Takes sectionID (uint16) which is the root section ID from the frame header.
//
// Returns bool which is true when a root record table has that section ID.
//
//rocq:ensures len(schemaMap) == 0 ==> !result claim=P-CLI-INSPECT
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
func isSchemaRootSection(schemaMap map[uint16]periwinkle.SectionInfo, sectionID uint16) bool {
	return schemaMap[sectionID].IsRoot
}

// printVerifyDiagnostic formats diagnostic and err consistently to writer.
//
// Takes writer (io.Writer) which receives the output.
// Takes diagnostic (wire.VerifyDiagnostic) which supplies the diagnostic to report.
// Takes err (error) which supplies the error to classify.
//
//rocq:requires writer != nil claim=P-CLI-INSPECT
func printVerifyDiagnostic(writer io.Writer, diagnostic wire.VerifyDiagnostic, err error) {
	fmt.Fprintf(
		writer,
		"verify failed: phase=%s section=%d offset=%d record=%d: %s (%v)\n",
		diagnostic.Phase.String(),
		diagnostic.SectionID,
		diagnostic.ByteOffset,
		diagnostic.RecordIndex,
		diagnostic.Message,
		err,
	)
}

// parseInspectSalt decodes the hexadecimal fingerprint salt for inspect.
//
// An empty flag needs no schema. For a non-empty flag, a missing schema takes precedence
// over the length limit, which is checked before decoding.
//
// Takes saltHex (string) which holds the --salt text.
// Takes hasSchema (bool) which reports whether --schema was given.
//
// Returns []byte which holds the decoded salt, or nil for an empty flag or on error.
// Returns error which reports a missing schema, an oversized salt or invalid hexadecimal.
//
//rocq:ensures len(saltHex) == 0 ==> result.1 == nil && len(result.0) == 0 claim=P-CLI-INSPECT
//rocq:ensures !hasSchema && len(saltHex) != 0 ==> result.1 != nil claim=P-CLI-INSPECT
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-CLI-INSPECT
//rocq:ensures result.1 == nil ==> 2 * len(result.0) == len(saltHex) && len(result.0) <= periwinkle.MaxInspectSaltBytes claim=P-CLI-INSPECT
func parseInspectSalt(saltHex string, hasSchema bool) ([]byte, error) {
	if saltHex == "" {
		return nil, nil
	}
	if !hasSchema {
		return nil, errSaltWithoutSchema
	}
	if len(saltHex) > hex.EncodedLen(periwinkle.MaxInspectSaltBytes) {
		return nil, fmt.Errorf("--salt: %w: limit %d bytes", periwinkle.ErrInspectSaltTooLong, periwinkle.MaxInspectSaltBytes)
	}
	salt, err := hex.DecodeString(saltHex)
	if err != nil {
		return nil, fmt.Errorf("--salt must be hexadecimal: %w", err)
	}
	return salt, nil
}
