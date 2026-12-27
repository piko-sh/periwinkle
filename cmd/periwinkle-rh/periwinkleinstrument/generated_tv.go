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

package periwinkleinstrument

import (
	"bytes"
	"cmp"
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"unicode"

	"piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
	"piko.sh/safedisk"

	"rocqhopper.sh/rocqhopper/kit/instrument"
)

const (
	// tvRocqModuleSuffix appends to each Pascal-cased schema name for TV modules.
	tvRocqModuleSuffix = "TV"

	// tvSpecDirectory locates the formal .pwk specification theories relative to root.
	tvSpecDirectory = "rocq/proofs/spec"

	// tvNoSlot encodes an absent slab or target slot in Rocq specs.
	tvNoSlot int64 = -1

	// tvFieldKindU8 is the default single-byte scalar constructor in PwkSchema.
	tvFieldKindU8 = "FKU8"

	// tvRocqEmptyList is the empty Rocq list literal.
	tvRocqEmptyList = "[]"

	// tvRocqInlineSep separates elements in an inline Rocq list literal.
	tvRocqInlineSep = "; "

	// tvRocqTableSep separates elements in a multi-line Rocq table list.
	tvRocqTableSep = ";\n     "

	// tvRocqTableNext closes one multi-line Rocq table list and opens the next.
	tvRocqTableNext = "]\n    ["

	// tvRocqCloseList closes a Rocq list literal.
	tvRocqCloseList = "]"

	// tvRocqProofHeader starts a Rocq proof block.
	tvRocqProofHeader = "Proof.\n"

	// tvRocqVMCompute runs Rocq's bytecode reduction tactic.
	tvRocqVMCompute = "  vm_compute.\n"

	// tvRocqReflexivity closes a definitional equality goal.
	tvRocqReflexivity = "  reflexivity.\n"

	// tvRocqQed closes a verified Rocq theorem.
	tvRocqQed = "Qed.\n"

	// tvRocqHeader is the Apache 2.0 and anti-fascism header for generated .v files.
	tvRocqHeader = `(*
Copyright 2026 PolitePixels Limited

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This project stands against fascism, authoritarianism, and all forms of
oppression. We built this to empower people, not to enable those who would
strip others of their rights and dignity.
*)
`
)

// tvSchemaPad holds one record padding span for Rocq emission.
type tvSchemaPad struct {
	// offset gives the starting byte offset of the pad.
	offset int64

	// length gives the byte width of the pad.
	length int64
}

// tvSchemaField holds one placed record field for Rocq emission.
type tvSchemaField struct {
	// name holds the schema field identifier.
	name string

	// kind names the Proofs.spec.PwkSchema.pwk_field_kind constructor.
	kind string

	// offset gives the wire byte offset within the record.
	offset int64

	// size gives the wire byte width of the field.
	size int64

	// align gives the required wire alignment in bytes.
	align int64

	// epoch gives the introducing epoch index.
	epoch int64

	// epochEnd gives the aligned end stride of the field's epoch.
	epochEnd int64

	// bitmaskOffset gives the presence bitmask byte offset or zero.
	bitmaskOffset int64

	// bitmaskSize gives the presence bitmask byte width or zero.
	bitmaskSize int64

	// bitmaskBit gives the presence bit index or zero.
	bitmaskBit int64

	// targetSlot gives the referenced section slot or -1.
	targetSlot int64

	// hasBitmask reports whether an explicit presence bit guards the field.
	hasBitmask bool

	// deprecated reports whether the field is marked @deprecated.
	deprecated bool
}

// tvSchemaEpoch holds one record evolution epoch for Rocq emission.
type tvSchemaEpoch struct {
	// pads lists zero-padding spans belonging to this epoch.
	pads []tvSchemaPad

	// index gives the zero-based epoch number.
	index int64

	// start gives the inclusive starting byte offset.
	start int64

	// end gives the exclusive aligned end stride.
	end int64

	// bitmaskOffset gives the presence bitmask byte offset.
	bitmaskOffset int64

	// bitmaskSize gives the presence bitmask width in bytes.
	bitmaskSize int64

	// bitmaskBits counts fields represented in this epoch's bitmask.
	bitmaskBits int64
}

// tvSchemaRecord holds one record table specification for Rocq emission.
type tvSchemaRecord struct {
	// name holds the schema record identifier.
	name string

	// graphKind names the Proofs.spec.PwkSchema.pwk_graph_kind constructor.
	graphKind string

	// epochs lists evolution epochs in ascending order.
	epochs []tvSchemaEpoch

	// fields lists placed record fields in declaration order.
	fields []tvSchemaField

	// slot locates the record section slot.
	slot int64

	// sectionID identifies the record wire section.
	sectionID int64

	// epoch0Stride gives the aligned epoch-0 record stride.
	epoch0Stride int64

	// latestStride gives the aligned latest-epoch record stride.
	latestStride int64

	// isRoot reports whether the record is a schema root.
	isRoot bool
}

// tvSchemaSection holds one section directory entry for Rocq emission.
type tvSchemaSection struct {
	// strides lists epoch end offsets for record table sections.
	strides []int64

	// slot gives the zero-based slot index.
	slot int64

	// id gives the wire section identifier.
	id int64

	// kind gives the wire section kind code.
	kind int64

	// stride gives the latest record stride, vector element width or zero.
	stride int64
}

// tvSchemaSpec holds the complete formal .pwk schema term for Rocq emission.
type tvSchemaSpec struct {
	// name holds the schema name.
	name string

	// sections lists section descriptors in ascending ID order.
	sections []tvSchemaSection

	// records lists user and synthetic record specifications.
	records []tvSchemaRecord

	// slotCount gives the total number of section slots.
	slotCount int64

	// stringSlot locates the StringSlab slot or -1.
	stringSlot int64

	// blobSlot locates the BlobSlab slot or -1.
	blobSlot int64
}

// BuildGeneratedTVModule independently parses a .pwk schema and its generated Go files in
// stageDirectory/packageName and emits a Rocq translation-validation certificate module
// importing Proofs.spec.{PwkSchema,WireFrame,DescriptorTables}.
//
// Takes pwkPath (string) which locates the source .pwk schema file.
// Takes stageDirectory (string) which locates the directory holding packageName.
// Takes packageName (string) which names the generated Go package directory.
//
// Returns instrument.RocqModule which contains the generated Rocq module.
// Returns error which reports cancellation, parse failure or AST extraction errors.
func BuildGeneratedTVModule(
	ctx context.Context,
	pwkPath string,
	stageDirectory string,
	packageName string,
) (instrument.RocqModule, error) {
	if err := context.Cause(ctx); err != nil {
		return instrument.RocqModule{}, err
	}
	raw, err := readPWKFile(pwkPath)
	if err != nil {
		return instrument.RocqModule{}, err
	}
	spec, err := buildSchemaSpecFromPWK(ctx, filepath.Base(pwkPath), raw)
	if err != nil {
		return instrument.RocqModule{}, err
	}
	tables, surfaces, err := extractPackageTV(ctx, stageDirectory, packageName)
	if err != nil {
		return instrument.RocqModule{}, err
	}
	moduleName := tvRocqModuleName(packageName)
	source := renderTVRocqModule(spec, tables, surfaces)
	return instrument.RocqModule{
		Name:       moduleName,
		Source:     source,
		Parameters: nil,
	}, nil
}

// buildGeneratedTVModules emits one certified translation-validation Rocq module per
// .pwk-backed staged package in deterministic order.
//
// Takes layout (*treeLayout) which locates the Periwinkle repository root.
// Takes staged (*StagedCorpus) which lists the staged generated packages.
//
// Returns []instrument.RocqModule which holds the generated TV certificates.
// Returns []instrument.InputFile which records the formal spec theory inputs.
// Returns error which reports cancellation or extraction failures.
func buildGeneratedTVModules(
	ctx context.Context,
	layout *treeLayout,
	staged *StagedCorpus,
) ([]instrument.RocqModule, []instrument.InputFile, error) {
	modules := make([]instrument.RocqModule, 0, len(staged.Packages))
	for index := range staged.Packages {
		if err := context.Cause(ctx); err != nil {
			return nil, nil, err
		}
		stagedPackage := &staged.Packages[index]
		if !strings.HasSuffix(stagedPackage.SourceFixture, ".pwk") {
			continue
		}
		pwkPath := filepath.Join(layout.Root, filepath.FromSlash(stagedPackage.SourceFixture))
		module, err := BuildGeneratedTVModule(ctx, pwkPath, staged.Dir, stagedPackage.Name)
		if err != nil {
			return nil, nil, fmt.Errorf("build TV module for %s: %w", stagedPackage.Name, err)
		}
		modules = append(modules, module)
	}
	slices.SortFunc(modules, func(left, right instrument.RocqModule) int {
		return cmp.Compare(left.Name, right.Name)
	})
	specInputs, err := collectTVSpecInputs(ctx, layout)
	if err != nil {
		return nil, nil, err
	}
	return modules, specInputs, nil
}

// collectTVSpecInputs records rocq/proofs/spec/*.v files so premise receipts invalidate
// when any formal specification theory changes.
//
// Takes layout (*treeLayout) which locates the Periwinkle source tree.
//
// Returns []instrument.InputFile which lists existing spec theory files.
// Returns error which reports cancellation or a directory scan failure.
func collectTVSpecInputs(ctx context.Context, layout *treeLayout) (inputs []instrument.InputFile, err error) {
	sandbox, err := OpenDirectory(layout.Root, safedisk.ModeReadOnly)
	if err != nil {
		return nil, err
	}
	defer func() { err = errors.Join(err, sandbox.Close()) }()

	entries, err := listDirectory(ctx, sandbox, filepath.FromSlash(tvSpecDirectory), maxSourceFiles)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return nil, nil
		}
		return nil, err
	}
	specRoot := filepath.Join(layout.Root, filepath.FromSlash(tvSpecDirectory))
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".v") {
			continue
		}
		inputs = append(inputs, instrument.InputFile{
			Path: filepath.Join(specRoot, name),
			Role: tvSpecDirectory + "/" + name,
		})
	}
	return inputs, nil
}

// readPWKFile reads a .pwk source file through a read-only safedisk sandbox.
//
// Takes pwkPath (string) which locates the schema file.
//
// Returns []byte which holds the schema source bytes.
// Returns error which reports an unreadable or oversized file.
func readPWKFile(pwkPath string) (raw []byte, err error) {
	directory, err := OpenDirectory(filepath.Dir(pwkPath), safedisk.ModeReadOnly)
	if err != nil {
		return nil, fmt.Errorf("open schema dir for %s: %w", pwkPath, err)
	}
	defer func() { err = errors.Join(err, directory.Close()) }()
	return ReadRegular(directory, filepath.Base(pwkPath), maxSourceBytes)
}

// buildSchemaSpecFromPWK parses and resolves a .pwk schema into a formal Rocq pwk_schema
// representation.
//
// Takes filename (string) which names the source file for parser diagnostics.
// Takes raw ([]byte) which supplies the .pwk source text.
//
// Returns *tvSchemaSpec which holds the structured schema specification.
// Returns error which reports cancellation, syntax errors or resolution errors.
func buildSchemaSpecFromPWK(ctx context.Context, filename string, raw []byte) (*tvSchemaSpec, error) {
	parsed, err := parser.ParseContext(ctx, filename, raw, parser.ParseOptions{})
	if err != nil {
		return nil, fmt.Errorf("parse %s: %w", filename, err)
	}
	diagnostics, err := schema.ResolveContext(ctx, parsed)
	if err != nil {
		return nil, fmt.Errorf("resolve %s: %w", filename, err)
	}
	if len(diagnostics) > 0 {
		return nil, fmt.Errorf("resolve %s: %s", filename, diagnostics[0].Message)
	}
	return convertResolvedSchema(parsed), nil
}

// convertResolvedSchema translates a resolved *schema.Schema into tvSchemaSpec.
//
// Takes resolved (*schema.Schema) which supplies resolved sections and records.
//
// Returns *tvSchemaSpec which holds the Rocq-ready schema specification.
func convertResolvedSchema(resolved *schema.Schema) *tvSchemaSpec {
	slotBySectionID := make(map[uint16]int64, len(resolved.Sections))
	spec := &tvSchemaSpec{
		name:       resolved.Name,
		sections:   make([]tvSchemaSection, 0, len(resolved.Sections)),
		records:    make([]tvSchemaRecord, 0, len(resolved.Records)),
		slotCount:  int64(len(resolved.Sections)),
		stringSlot: tvNoSlot,
		blobSlot:   tvNoSlot,
	}
	for index := range resolved.Sections {
		section := &resolved.Sections[index]
		slot := int64(section.Slot)
		slotBySectionID[section.SectionID] = slot
		if section.Kind == schema.SectionKindStringSlab {
			spec.stringSlot = slot
		}
		if section.Kind == schema.SectionKindBlobSlab {
			spec.blobSlot = slot
		}
		var strides []int64
		if section.Kind == schema.SectionKindRecordTable && section.RecordIndex >= 0 && section.RecordIndex < len(resolved.Records) {
			record := &resolved.Records[section.RecordIndex]
			strides = make([]int64, len(record.Epochs))
			for epochIndex := range record.Epochs {
				strides[epochIndex] = int64(record.Epochs[epochIndex].EndOffset)
			}
		}
		spec.sections = append(spec.sections, tvSchemaSection{
			strides: strides,
			slot:    slot,
			id:      int64(section.SectionID),
			kind:    int64(section.Kind),
			stride:  int64(section.Stride),
		})
	}
	for index := range resolved.Records {
		spec.records = append(spec.records, convertResolvedRecord(resolved, &resolved.Records[index], slotBySectionID))
	}
	return spec
}

// convertResolvedRecord translates one schema.RecordDeclaration into tvSchemaRecord.
//
// Takes resolved (*schema.Schema) which resolves named field kinds.
// Takes record (*schema.RecordDeclaration) which supplies the record layout.
// Takes slotBySectionID (map[uint16]int64) which maps section IDs to slots.
//
// Returns tvSchemaRecord which holds the Rocq-ready record specification.
func convertResolvedRecord(
	resolved *schema.Schema,
	record *schema.RecordDeclaration,
	slotBySectionID map[uint16]int64,
) tvSchemaRecord {
	epochs := make([]tvSchemaEpoch, 0, len(record.Epochs))
	for index := range record.Epochs {
		epoch := &record.Epochs[index]
		pads := make([]tvSchemaPad, len(epoch.Pads))
		for padIndex := range epoch.Pads {
			pads[padIndex] = tvSchemaPad{
				offset: int64(epoch.Pads[padIndex].Offset),
				length: int64(epoch.Pads[padIndex].Length),
			}
		}
		epochs = append(epochs, tvSchemaEpoch{
			pads:          pads,
			index:         int64(epoch.Epoch),
			start:         int64(epoch.StartOffset),
			end:           int64(epoch.EndOffset),
			bitmaskOffset: int64(epoch.BitmaskOffset),
			bitmaskSize:   int64(epoch.BitmaskSize),
			bitmaskBits:   int64(epoch.BitmaskFieldCount),
		})
	}
	fields := make([]tvSchemaField, 0, len(record.Fields))
	for index := range record.Fields {
		fields = append(fields, convertResolvedField(resolved, record, &record.Fields[index], slotBySectionID))
	}
	return tvSchemaRecord{
		name:         record.Name,
		graphKind:    rocqGraphKind(record.Graph),
		epochs:       epochs,
		fields:       fields,
		slot:         int64(record.Slot),
		sectionID:    int64(record.SectionID),
		epoch0Stride: int64(record.Epoch0Stride),
		latestStride: int64(record.KnownStride),
		isRoot:       record.IsRoot,
	}
}

// convertResolvedField translates one schema.FieldDeclaration into tvSchemaField.
//
// Takes resolved (*schema.Schema) which classifies named types.
// Takes record (*schema.RecordDeclaration) which supplies epoch layouts.
// Takes field (*schema.FieldDeclaration) which supplies field placement.
// Takes slotBySectionID (map[uint16]int64) which maps target section IDs to slots.
//
// Returns tvSchemaField which holds the Rocq-ready field specification.
func convertResolvedField(
	resolved *schema.Schema,
	record *schema.RecordDeclaration,
	field *schema.FieldDeclaration,
	slotBySectionID map[uint16]int64,
) tvSchemaField {
	epochEnd := int64(record.Epoch0Stride)
	bitmaskOffset := int64(0)
	bitmaskSize := int64(0)
	for index := range record.Epochs {
		if record.Epochs[index].Epoch == field.Layout.Epoch {
			epochEnd = int64(record.Epochs[index].EndOffset)
			if field.Layout.HasBitmask {
				bitmaskOffset = int64(record.Epochs[index].BitmaskOffset)
				bitmaskSize = int64(record.Epochs[index].BitmaskSize)
			}
			break
		}
	}
	targetSlot := tvNoSlot
	if field.HasTargetSection {
		if slot, ok := slotBySectionID[field.TargetSectionID]; ok {
			targetSlot = slot
		}
	}
	return tvSchemaField{
		name:          field.Name,
		kind:          rocqFieldKind(resolved, &field.Type),
		offset:        int64(field.Layout.Offset),
		size:          int64(field.Layout.Size),
		align:         int64(field.Layout.Alignment),
		epoch:         int64(field.Layout.Epoch),
		epochEnd:      epochEnd,
		bitmaskOffset: bitmaskOffset,
		bitmaskSize:   bitmaskSize,
		bitmaskBit:    int64(field.Layout.BitmaskBit),
		targetSlot:    targetSlot,
		hasBitmask:    field.Layout.HasBitmask,
		deprecated:    field.Deprecated,
	}
}

// rocqGraphKind maps schema.GraphKind to its Proofs.spec.PwkSchema constructor.
//
// Takes kind (schema.GraphKind) which classifies record ownership.
//
// Returns string which names the Rocq constructor.
func rocqGraphKind(kind schema.GraphKind) string {
	switch kind {
	case schema.GraphTree:
		return "GKTree"
	case schema.GraphDAG:
		return "GKDAG"
	case schema.GraphShared:
		return "GKShared"
	case schema.GraphOwned:
		return "GKOwned"
	}
	return "GKOwned"
}

// rocqFieldKind maps schema.TypeExpression to its Proofs.spec.PwkSchema constructor.
//
// Takes resolved (*schema.Schema) which distinguishes enum/struct/union/record.
// Takes expression (*schema.TypeExpression) which describes the field type.
//
// Returns string which names the Rocq pwk_field_kind constructor.
func rocqFieldKind(resolved *schema.Schema, expression *schema.TypeExpression) string {
	switch expression.Kind {
	case schema.TypeScalar:
		return rocqScalarFieldKind(expression.Scalar)
	case schema.TypeString:
		return "FKString"
	case schema.TypeBytes:
		return "FKBytes"
	case schema.TypeValue:
		return "FKValue"
	case schema.TypeArray:
		return "FKArray"
	case schema.TypeSlice:
		return "FKSlice"
	case schema.TypeMap:
		return "FKMap"
	case schema.TypeNamed:
		if _, ok := resolved.EnumByName(expression.Name); ok {
			return "FKEnum"
		}
		if _, ok := resolved.StructByName(expression.Name); ok {
			return "FKStruct"
		}
		if _, ok := resolved.UnionByName(expression.Name); ok {
			return "FKUnion"
		}
		return "FKRecord"
	default:
		return tvFieldKindU8
	}
}

// rocqScalarFieldKind maps schema.ScalarKind to its pwk_field_kind constructor.
//
// Takes scalar (schema.ScalarKind) which selects the scalar width and sign.
//
// Returns string which names the Rocq constructor.
func rocqScalarFieldKind(scalar schema.ScalarKind) string {
	switch scalar {
	case schema.ScalarBool:
		return "FKBool"
	case schema.ScalarI8:
		return "FKI8"
	case schema.ScalarU16:
		return "FKU16"
	case schema.ScalarI16:
		return "FKI16"
	case schema.ScalarU32:
		return "FKU32"
	case schema.ScalarI32:
		return "FKI32"
	case schema.ScalarU64:
		return "FKU64"
	case schema.ScalarI64:
		return "FKI64"
	case schema.ScalarF32:
		return "FKF32"
	case schema.ScalarF64:
		return "FKF64"
	case schema.ScalarU8, schema.ScalarNone:
		return tvFieldKindU8
	}
	return tvFieldKindU8
}

// tvRocqModuleName converts a snake_case package name to <PascalCase>TV.
//
// Takes packageName (string) which names the staged Go package.
//
// Returns string which is a valid Rocq module identifier ending in TV.
func tvRocqModuleName(packageName string) string {
	var builder strings.Builder
	upperNext := true
	for _, r := range packageName {
		if !unicode.IsLetter(r) && !unicode.IsDigit(r) {
			upperNext = true
			continue
		}
		if upperNext {
			builder.WriteString(string(unicode.ToUpper(r)))
			upperNext = false
		} else {
			builder.WriteString(string(r))
		}
	}
	if builder.Len() == 0 {
		builder.WriteString("Schema")
	}
	builder.WriteString(tvRocqModuleSuffix)
	return builder.String()
}

// renderTVRocqModule renders a complete zero-axiom translation-validation Rocq file.
//
// Takes spec (*tvSchemaSpec) which holds the formal .pwk schema term.
// Takes tables (*tvExtractedTables) which holds all AST-extracted descriptor tables.
// Takes surfaces ([]tvSurfaceAccess) which holds all AST-extracted surface accesses.
//
// Returns []byte which holds the complete Rocq source file.
func renderTVRocqModule(
	spec *tvSchemaSpec,
	tables *tvExtractedTables,
	surfaces []tvSurfaceAccess,
) []byte {
	var out bytes.Buffer
	out.WriteString(tvRocqHeader)
	out.WriteString("\nFrom Stdlib Require Import ZArith String List Bool.\n")
	out.WriteString("From Proofs.spec Require Import PwkSchema WireFrame DescriptorTables.\n")
	out.WriteString("Import ListNotations.\n")
	out.WriteString("Open Scope string_scope.\n")
	out.WriteString("Open Scope Z_scope.\n\n")

	out.WriteString("(** [schema_spec] formalises the resolved .pwk schema ")
	out.WriteString(spec.name)
	out.WriteString(". *)\n")
	out.WriteString("Definition schema_spec : pwk_schema :=\n")
	writeSchemaSpecRocq(&out, spec)
	out.WriteString(".\n\n")

	out.WriteString("(** [emitted_tables] records the AST-extracted Go descriptor tables. *)\n")
	out.WriteString("Definition emitted_tables : generated_tables :=\n")
	writeTablesRocq(&out, tables)
	out.WriteString(".\n\n")

	out.WriteString("(** [emitted_surfaces] records the AST-extracted field accesses. *)\n")
	out.WriteString("Definition emitted_surfaces : list surface_access :=\n")
	writeSurfaceListRocq(&out, surfaces)
	out.WriteString(".\n\n")

	writeTVTheorem(
		&out,
		"(** [schema_wf] certifies layout invariants for [schema_spec]. *)",
		"Theorem schema_wf : schema_layout_invariant schema_spec.",
		"wf_schema_sound",
	)
	out.WriteByte('\n')

	writeTVTheorem(
		&out,
		"(** [tables_wf] certifies structural bounds for [emitted_tables]. *)",
		"Theorem tables_wf : all_tables_valid schema_spec emitted_tables.",
		"wf_all_tables_sound",
	)
	out.WriteByte('\n')

	writeTVTheorem(
		&out,
		"(** [tables_match_schema] certifies [emitted_tables] against [schema_spec]. *)",
		"Theorem tables_match_schema : tables_match_schema_prop schema_spec emitted_tables.",
		"tables_agree_with_schema_sound",
	)
	out.WriteByte('\n')

	writeTVTheorem(
		&out,
		"(** [cross_surface_agreement] certifies all Go surfaces agree with [schema_spec]. *)",
		"Theorem cross_surface_agreement :\n  cross_surface_agreement_prop schema_spec emitted_surfaces.",
		"surfaces_agree_sound",
	)
	return out.Bytes()
}

// writeTVTheorem appends one vm_compute reflection theorem to out.
//
// Takes out (*bytes.Buffer) which receives the Rocq source.
// Takes docComment (string) which documents the theorem.
// Takes statement (string) which holds the Theorem signature line.
// Takes soundnessLemma (string) which names the soundness lemma to apply.
func writeTVTheorem(out *bytes.Buffer, docComment, statement, soundnessLemma string) {
	out.WriteString(docComment)
	out.WriteByte('\n')
	out.WriteString(statement)
	out.WriteByte('\n')
	out.WriteString(tvRocqProofHeader)
	out.WriteString("  apply ")
	out.WriteString(soundnessLemma)
	out.WriteString(".\n")
	out.WriteString(tvRocqVMCompute)
	out.WriteString(tvRocqReflexivity)
	out.WriteString(tvRocqQed)
}

// writeSchemaSpecRocq renders a pwk_schema term into out.
//
// Takes out (*bytes.Buffer) which receives the Rocq source.
// Takes spec (*tvSchemaSpec) which holds the schema specification.
func writeSchemaSpecRocq(out *bytes.Buffer, spec *tvSchemaSpec) {
	fmt.Fprintf(out, "  mk_pwk_schema %s %s %s %s\n",
		rocqString(spec.name),
		rocqZ(spec.slotCount),
		rocqZ(spec.stringSlot),
		rocqZ(spec.blobSlot),
	)
	out.WriteString("    [")
	for index := range spec.sections {
		if index > 0 {
			out.WriteString(tvRocqTableSep)
		}
		sec := &spec.sections[index]
		fmt.Fprintf(out, "mk_pwk_section %s %s %s %s %s",
			rocqZ(sec.slot), rocqZ(sec.id), rocqZ(sec.kind), rocqZ(sec.stride), rocqZList(sec.strides))
	}
	out.WriteString(tvRocqTableNext)
	for index := range spec.records {
		if index > 0 {
			out.WriteString(tvRocqTableSep)
		}
		writeRecordSpecRocq(out, &spec.records[index])
	}
	out.WriteString(tvRocqCloseList)
}

// writeRecordSpecRocq renders one pwk_record term into out.
//
// Takes out (*bytes.Buffer) which receives the Rocq source.
// Takes record (*tvSchemaRecord) which holds the record specification.
func writeRecordSpecRocq(out *bytes.Buffer, record *tvSchemaRecord) {
	fmt.Fprintf(out, "mk_pwk_record %s %s %s %s %s %s %s\n       [",
		rocqString(record.name),
		rocqZ(record.slot),
		rocqZ(record.sectionID),
		record.graphKind,
		rocqBool(record.isRoot),
		rocqZ(record.epoch0Stride),
		rocqZ(record.latestStride),
	)
	for index := range record.epochs {
		if index > 0 {
			out.WriteString(tvRocqInlineSep)
		}
		epoch := &record.epochs[index]
		fmt.Fprintf(out, "mk_pwk_epoch %s %s %s %s %s %s %s",
			rocqZ(epoch.index), rocqZ(epoch.start), rocqZ(epoch.end),
			rocqZ(epoch.bitmaskOffset), rocqZ(epoch.bitmaskSize), rocqZ(epoch.bitmaskBits),
			rocqPadList(epoch.pads))
	}
	out.WriteString("]\n       [")
	for index := range record.fields {
		if index > 0 {
			out.WriteString(";\n        ")
		}
		field := &record.fields[index]
		fmt.Fprintf(out, "mk_pwk_field %s %s %s %s %s %s %s %s %s %s %s %s %s",
			rocqString(field.name), field.kind,
			rocqZ(field.offset), rocqZ(field.size), rocqZ(field.align),
			rocqZ(field.epoch), rocqZ(field.epochEnd),
			rocqBool(field.hasBitmask), rocqZ(field.bitmaskOffset),
			rocqZ(field.bitmaskSize), rocqZ(field.bitmaskBit),
			rocqZ(field.targetSlot), rocqBool(field.deprecated))
	}
	out.WriteString(tvRocqCloseList)
}

// writeTablesRocq renders a generated_tables term into out.
//
// Takes out (*bytes.Buffer) which receives the Rocq source.
// Takes tables (*tvExtractedTables) which holds all extracted tables.
func writeTablesRocq(out *bytes.Buffer, tables *tvExtractedTables) {
	out.WriteString("  mk_generated_tables\n    [")
	writeSectionSpecsRocq(out, tables.sectionSpecs)
	out.WriteString(tvRocqTableNext)
	writeDAGSpecsRocq(out, tables.dagSpecs)
	out.WriteString(tvRocqTableNext)
	writeTreeSpecsRocq(out, tables.treeSpecs)
	out.WriteString(tvRocqTableNext)
	writeStringSpecsRocq(out, tables.stringSpecs)
	out.WriteString("]\n    ")
	if tables.jsonSchema == nil {
		out.WriteString("None")
	} else {
		out.WriteString("(Some (\n      ")
		writeJSONSchemaRocq(out, tables.jsonSchema)
		out.WriteString("))")
	}
	out.WriteString("\n    [")
	writePartialConfigsRocq(out, tables.partialConfigs)
	out.WriteString(tvRocqCloseList)
}

// writeSectionSpecsRocq renders tbl_section_spec list items into out.
//
// Takes out (*bytes.Buffer) which receives the Rocq source.
// Takes specs ([]tvSectionSpec) which holds extracted section descriptors.
func writeSectionSpecsRocq(out *bytes.Buffer, specs []tvSectionSpec) {
	for index := range specs {
		if index > 0 {
			out.WriteString(tvRocqTableSep)
		}
		sec := &specs[index]
		fmt.Fprintf(out, "mk_tbl_section_spec %s %s %s %s",
			rocqZ(sec.id), rocqZ(sec.kind), rocqZ(sec.stride), rocqZList(sec.strides))
	}
}

// writeDAGSpecsRocq renders tbl_dag_spec list items into out.
//
// Takes out (*bytes.Buffer) which receives the Rocq source.
// Takes specs ([]tvDAGSpec) which holds extracted DAG descriptors.
func writeDAGSpecsRocq(out *bytes.Buffer, specs []tvDAGSpec) {
	for index := range specs {
		if index > 0 {
			out.WriteString(tvRocqTableSep)
		}
		writeDAGSpecRocq(out, &specs[index])
	}
}

// writeTreeSpecsRocq renders tbl_tree_spec list items into out.
//
// Takes out (*bytes.Buffer) which receives the Rocq source.
// Takes specs ([]tvTreeSpec) which holds extracted tree descriptors.
func writeTreeSpecsRocq(out *bytes.Buffer, specs []tvTreeSpec) {
	for index := range specs {
		if index > 0 {
			out.WriteString(tvRocqTableSep)
		}
		writeTreeSpecRocq(out, &specs[index])
	}
}

// writeStringSpecsRocq renders wire_string_record_spec list items into out.
//
// Takes out (*bytes.Buffer) which receives the Rocq source.
// Takes specs ([]tvStringRecordSpec) which holds extracted string record specs.
func writeStringSpecsRocq(out *bytes.Buffer, specs []tvStringRecordSpec) {
	for index := range specs {
		if index > 0 {
			out.WriteString(tvRocqTableSep)
		}
		spec := &specs[index]
		fmt.Fprintf(out, "mk_wire_string_record_spec %s %s %s %s %s %s %s",
			rocqZ(spec.sectionID), rocqZ(spec.stride),
			rocqZList(spec.strOffsets), rocqZList(spec.padOffsets), rocqZList(spec.padLengths),
			rocqZ(spec.boundedMask), rocqZ(spec.paddingMask))
	}
}

// writePartialConfigsRocq renders tbl_partial_config list items into out.
//
// Takes out (*bytes.Buffer) which receives the Rocq source.
// Takes configs ([]tvPartialConfig) which holds extracted partial open configs.
func writePartialConfigsRocq(out *bytes.Buffer, configs []tvPartialConfig) {
	for index := range configs {
		if index > 0 {
			out.WriteString(tvRocqTableSep)
		}
		pc := &configs[index]
		fmt.Fprintf(out, "mk_tbl_partial_config %s %s %s %s %s %s",
			rocqZList(pc.unreachableSlots), rocqZ(pc.rootSectionID), rocqZ(pc.rootSlot),
			rocqZ(pc.stringSlot), rocqZ(pc.blobSlot), rocqBool(pc.requireSingleRoot))
	}
}

// writeDAGSpecRocq renders one tbl_dag_spec term into out.
//
// Takes out (*bytes.Buffer) which receives the Rocq source.
// Takes dag (*tvDAGSpec) which holds the extracted DAG descriptor.
func writeDAGSpecRocq(out *bytes.Buffer, dag *tvDAGSpec) {
	fmt.Fprintf(out, "mk_tbl_dag_spec %s %s %s %s %s %s %s",
		rocqDAGNodeList(dag.vertices),
		rocqDAGNodeList(dag.intermediates),
		rocqDAGNodeList(dag.externalSources),
		rocqDAGEdgeList(dag.edges),
		rocqDAGUnionArmList(dag.unionArms),
		rocqZ(dag.anchorSectionID),
		rocqBool(dag.anchorIsRoot),
	)
}

// writeTreeSpecRocq renders one tbl_tree_spec term into out.
//
// Takes out (*bytes.Buffer) which receives the Rocq source.
// Takes tree (*tvTreeSpec) which holds the extracted tree descriptor.
func writeTreeSpecRocq(out *bytes.Buffer, tree *tvTreeSpec) {
	fmt.Fprintf(out, "mk_tbl_tree_spec %s %s %s %s %s %s %s %s %s %s %s",
		rocqDAGNodeList(tree.intermediates),
		rocqZList(tree.intermediateSectionIDs),
		rocqDAGEdgeList(tree.edges),
		rocqDAGUnionArmList(tree.unionArms),
		rocqZ(tree.anchorSortKeyOffset),
		rocqZ(tree.anchorSortKeySize),
		rocqZ(tree.anchorSlot),
		rocqZ(tree.anchorSectionID),
		rocqZ(tree.anchorEdgeStart),
		rocqZ(tree.anchorEdgeCount),
		rocqZ(tree.anchorSortKeyKind),
	)
}

// writeJSONSchemaRocq renders a tbl_json_schema term into out.
//
// Takes out (*bytes.Buffer) which receives the Rocq source.
// Takes js (*tvJSONSchema) which holds the extracted JSON schema descriptor.
func writeJSONSchemaRocq(out *bytes.Buffer, js *tvJSONSchema) {
	out.WriteString("mk_tbl_json_schema\n        [")
	for index := range js.records {
		if index > 0 {
			out.WriteString(";\n         ")
		}
		rec := &js.records[index]
		fmt.Fprintf(out, "mk_tbl_json_record %s %s %s %s",
			rocqJSONFieldList(rec.fields), rocqZ(rec.slot), rocqZ(rec.cycle), rocqBool(rec.isDepthNode))
	}
	out.WriteString("]\n        [")
	for index := range js.structs {
		if index > 0 {
			out.WriteString(";\n         ")
		}
		st := &js.structs[index]
		fmt.Fprintf(out, "mk_tbl_json_struct %s %s", rocqJSONFieldList(st.fields), rocqZ(st.size))
	}
	out.WriteString("]\n        [")
	for index := range js.unions {
		if index > 0 {
			out.WriteString(";\n         ")
		}
		u := &js.unions[index]
		fmt.Fprintf(out, "mk_tbl_json_union %s %s", rocqJSONVariantList(u.variants), rocqZ(u.cycle))
	}
	fmt.Fprintf(out, "]\n        %s\n        [", rocqZ(js.enumCount))
	for index := range js.types {
		if index > 0 {
			out.WriteString(tvRocqInlineSep)
		}
		out.WriteString(rocqJSONType(&js.types[index]))
	}
	out.WriteString(tvRocqCloseList)
}

// writeSurfaceListRocq renders the list of extracted surface_access tuples.
//
// Takes out (*bytes.Buffer) which receives the Rocq source.
// Takes surfaces ([]tvSurfaceAccess) which holds sorted surface accesses.
func writeSurfaceListRocq(out *bytes.Buffer, surfaces []tvSurfaceAccess) {
	out.WriteString("  [")
	for index := range surfaces {
		if index > 0 {
			out.WriteString(";\n   ")
		}
		access := &surfaces[index]
		fmt.Fprintf(out, "mk_surface_access %s %s %s %s %s %s %s %s %s",
			rocqString(access.record), rocqString(access.field), access.surface,
			rocqZ(access.offset), rocqZ(access.width), rocqZ(access.epochEnd),
			rocqBool(access.hasBitmask), rocqZ(access.bitmaskOffset), rocqZ(access.bitmaskBit))
	}
	out.WriteString(tvRocqCloseList)
}

// rocqZ formats an int64 as a Rocq Z literal (wrapping negatives in parentheses).
//
// Takes value (int64) which is the integer to format.
//
// Returns string which is a valid Rocq Z term in Z_scope.
func rocqZ(value int64) string {
	if value < 0 {
		return "(" + strconv.FormatInt(value, 10) + ")"
	}
	return strconv.FormatInt(value, 10)
}

// rocqBool formats a bool as a Rocq boolean literal.
//
// Takes value (bool) which is the boolean to format.
//
// Returns string which is "true" or "false".
func rocqBool(value bool) string {
	if value {
		return "true"
	}
	return "false"
}

// rocqString formats an ASCII Go string as a Rocq string literal.
//
// Takes value (string) which is the string to quote.
//
// Returns string which is a double-quoted Rocq string literal.
func rocqString(value string) string {
	return `"` + strings.ReplaceAll(value, `"`, `""`) + `"`
}

// rocqZList formats a slice of int64 values as a Rocq list literal.
//
// Takes values ([]int64) which holds the elements.
//
// Returns string which is a Rocq list literal.
func rocqZList(values []int64) string {
	if len(values) == 0 {
		return tvRocqEmptyList
	}
	var builder strings.Builder
	builder.WriteByte('[')
	for index, value := range values {
		if index > 0 {
			builder.WriteString(tvRocqInlineSep)
		}
		builder.WriteString(rocqZ(value))
	}
	builder.WriteByte(']')
	return builder.String()
}

// rocqPadList formats a slice of tvSchemaPad values as a Rocq list literal.
//
// Takes pads ([]tvSchemaPad) which holds the padding spans.
//
// Returns string which is a Rocq list literal.
func rocqPadList(pads []tvSchemaPad) string {
	if len(pads) == 0 {
		return tvRocqEmptyList
	}
	var builder strings.Builder
	builder.WriteByte('[')
	for index := range pads {
		if index > 0 {
			builder.WriteString(tvRocqInlineSep)
		}
		fmt.Fprintf(&builder, "mk_pwk_pad %s %s", rocqZ(pads[index].offset), rocqZ(pads[index].length))
	}
	builder.WriteByte(']')
	return builder.String()
}

// rocqDAGNodeList formats a slice of tvDAGNode values as a Rocq list literal.
//
// Takes nodes ([]tvDAGNode) which holds the node descriptors.
//
// Returns string which is a Rocq list literal.
func rocqDAGNodeList(nodes []tvDAGNode) string {
	if len(nodes) == 0 {
		return tvRocqEmptyList
	}
	var builder strings.Builder
	builder.WriteByte('[')
	for index := range nodes {
		if index > 0 {
			builder.WriteString(tvRocqInlineSep)
		}
		fmt.Fprintf(&builder, "mk_tbl_dag_node %s %s %s",
			rocqZ(nodes[index].slot), rocqZ(nodes[index].edgeStart), rocqZ(nodes[index].edgeCount))
	}
	builder.WriteByte(']')
	return builder.String()
}

// rocqDAGEdgeList formats a slice of tvDAGEdge values as a Rocq list literal.
//
// Takes edges ([]tvDAGEdge) which holds the edge descriptors.
//
// Returns string which is a Rocq list literal.
func rocqDAGEdgeList(edges []tvDAGEdge) string {
	if len(edges) == 0 {
		return tvRocqEmptyList
	}
	var builder strings.Builder
	builder.WriteByte('[')
	for index := range edges {
		if index > 0 {
			builder.WriteString(tvRocqInlineSep)
		}
		edge := &edges[index]
		fmt.Fprintf(&builder, "mk_tbl_dag_edge %s %s %s %s %s %s %s %s",
			rocqZ(edge.fieldOffset), rocqZ(edge.minStride), rocqZ(edge.targetSlot),
			rocqZ(edge.armStart), rocqZ(edge.armCount),
			rocqZ(edge.targetVertex), rocqZ(edge.targetNode), rocqZ(edge.kind))
	}
	builder.WriteByte(']')
	return builder.String()
}

// rocqDAGUnionArmList formats a slice of tvDAGUnionArm values as a Rocq list literal.
//
// Takes arms ([]tvDAGUnionArm) which holds the union arm descriptors.
//
// Returns string which is a Rocq list literal.
func rocqDAGUnionArmList(arms []tvDAGUnionArm) string {
	if len(arms) == 0 {
		return tvRocqEmptyList
	}
	var builder strings.Builder
	builder.WriteByte('[')
	for index := range arms {
		if index > 0 {
			builder.WriteString(tvRocqInlineSep)
		}
		arm := &arms[index]
		fmt.Fprintf(&builder, "mk_tbl_dag_union_arm %s %s %s",
			rocqZ(arm.targetVertex), rocqZ(arm.targetNode), rocqZ(arm.tag))
	}
	builder.WriteByte(']')
	return builder.String()
}

// rocqJSONType formats one tvJSONType as a Rocq tbl_json_type term.
//
// Takes ty (*tvJSONType) which holds the type descriptor.
//
// Returns string which is a parenthesised Rocq constructor call.
func rocqJSONType(ty *tvJSONType) string {
	return fmt.Sprintf("(mk_tbl_json_type %s %s %s %s %s %s %s)",
		rocqZ(ty.kind), rocqZ(ty.elemStride), rocqZ(ty.arrayLen),
		rocqZ(ty.targetIndex), rocqZ(ty.targetSlot),
		rocqBool(ty.optional), rocqBool(ty.isRefVector))
}

// rocqJSONFieldList formats a slice of tvJSONField values as a Rocq list literal.
//
// Takes fields ([]tvJSONField) which holds the JSON field descriptors.
//
// Returns string which is a Rocq list literal.
func rocqJSONFieldList(fields []tvJSONField) string {
	if len(fields) == 0 {
		return tvRocqEmptyList
	}
	var builder strings.Builder
	builder.WriteByte('[')
	for index := range fields {
		if index > 0 {
			builder.WriteString(tvRocqInlineSep)
		}
		field := &fields[index]
		fmt.Fprintf(&builder, "mk_tbl_json_field %s %s %s %s %s %s %s %s",
			rocqString(field.name), rocqJSONType(&field.fieldType),
			rocqZ(field.offset), rocqZ(field.epochEnd),
			rocqZ(field.bitmaskOffset), rocqZ(field.bitmaskSize),
			rocqZ(field.bitmaskBit), rocqBool(field.hasBitmask))
	}
	builder.WriteByte(']')
	return builder.String()
}

// rocqJSONVariantList formats a slice of tvJSONUnionVariant values as a Rocq list.
//
// Takes variants ([]tvJSONUnionVariant) which holds the union variant descriptors.
//
// Returns string which is a Rocq list literal.
func rocqJSONVariantList(variants []tvJSONUnionVariant) string {
	if len(variants) == 0 {
		return tvRocqEmptyList
	}
	var builder strings.Builder
	builder.WriteByte('[')
	for index := range variants {
		if index > 0 {
			builder.WriteString(tvRocqInlineSep)
		}
		fmt.Fprintf(&builder, "mk_tbl_json_union_variant %s %s",
			rocqZ(variants[index].tag), rocqJSONType(&variants[index].payload))
	}
	builder.WriteByte(']')
	return builder.String()
}
