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
	"context"
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"path/filepath"
	"strconv"
	"strings"

	"piko.sh/safedisk"
)

const (
	// tvSurfaceView identifies full view getter field accesses.
	tvSurfaceView = "SurfView"

	// tvSurfacePartialView identifies partial view getter field accesses.
	tvSurfacePartialView = "SurfPartialView"

	// tvSurfaceEncode identifies encoder record writer field accesses.
	tvSurfaceEncode = "SurfEncode"

	// tvSurfaceJSON identifies JSON schema table field accesses.
	tvSurfaceJSON = "SurfJSON"

	// tvPrefixSlot prefixes generated slot index constants.
	tvPrefixSlot = "pwkSlot_"

	// tvPrefixDAGSpec prefixes generated DAG verification descriptors.
	tvPrefixDAGSpec = "pwkDAGSpec_"

	// tvPrefixTreeSpec prefixes generated tree verification descriptors.
	tvPrefixTreeSpec = "pwkTreeSpec_"

	// tvPrefixPartialConfig prefixes generated partial open configs.
	tvPrefixPartialConfig = "pwkPartialConfig_"

	// tvPrefixWriteRecord prefixes generated record encoder methods.
	tvPrefixWriteRecord = "pwkWriteRecord_"

	// tvPrefixVerifyString prefixes grouped string record verifier helpers.
	tvPrefixVerifyString = "VerifyStringRecords"

	// tvPrefixPresenceMask prefixes local epoch presence mask variables.
	tvPrefixPresenceMask = "presenceMaskEpoch"

	// tvVarSectionSpecs names the generated section specification array.
	tvVarSectionSpecs = "pwkSectionSpecs"

	// tvVarJSONSchema names the generated JSON schema table variable.
	tvVarJSONSchema = "pwkJSONSchema"

	// tvWirePackage names the imported wire runtime package identifier.
	tvWirePackage = "wire"

	// tvBinaryPackage names the imported encoding/binary package identifier.
	tvBinaryPackage = "binary"

	// tvLittleEndian names the LittleEndian selector on encoding/binary.
	tvLittleEndian = "LittleEndian"

	// tvWidthByte is the byte width of a 1-byte scalar.
	tvWidthByte int64 = 1

	// tvWidthUint16 is the byte width of a 2-byte scalar.
	tvWidthUint16 int64 = 2

	// tvWidthUint32 is the byte width of a 4-byte scalar or reference.
	tvWidthUint32 int64 = 4

	// tvWidthUint64 is the byte width of an 8-byte scalar, union or slice.
	tvWidthUint64 int64 = 8

	// tvJSONKindBool identifies wire.JSONKindBool.
	tvJSONKindBool int64 = 1

	// tvJSONKindU8 identifies wire.JSONKindU8.
	tvJSONKindU8 int64 = 2

	// tvJSONKindI8 identifies wire.JSONKindI8.
	tvJSONKindI8 int64 = 3

	// tvJSONKindU16 identifies wire.JSONKindU16.
	tvJSONKindU16 int64 = 4

	// tvJSONKindI16 identifies wire.JSONKindI16.
	tvJSONKindI16 int64 = 5

	// tvJSONKindU32 identifies wire.JSONKindU32.
	tvJSONKindU32 int64 = 6

	// tvJSONKindI32 identifies wire.JSONKindI32.
	tvJSONKindI32 int64 = 7

	// tvJSONKindU64 identifies wire.JSONKindU64.
	tvJSONKindU64 int64 = 8

	// tvJSONKindI64 identifies wire.JSONKindI64.
	tvJSONKindI64 int64 = 9

	// tvJSONKindF32 identifies wire.JSONKindF32.
	tvJSONKindF32 int64 = 10

	// tvJSONKindF64 identifies wire.JSONKindF64.
	tvJSONKindF64 int64 = 11

	// tvJSONKindString identifies wire.JSONKindString.
	tvJSONKindString int64 = 12

	// tvJSONKindBytes identifies wire.JSONKindBytes.
	tvJSONKindBytes int64 = 13

	// tvJSONKindEnum identifies wire.JSONKindEnum.
	tvJSONKindEnum int64 = 14

	// tvJSONKindStruct identifies wire.JSONKindStruct.
	tvJSONKindStruct int64 = 15

	// tvJSONKindUnion identifies wire.JSONKindUnion.
	tvJSONKindUnion int64 = 16

	// tvJSONKindRecord identifies wire.JSONKindRecord.
	tvJSONKindRecord int64 = 17

	// tvJSONKindArray identifies wire.JSONKindArray.
	tvJSONKindArray int64 = 18

	// tvJSONKindSlice identifies wire.JSONKindSlice.
	tvJSONKindSlice int64 = 19

	// tvJSONKindMap identifies wire.JSONKindMap.
	tvJSONKindMap int64 = 20

	// tvMinVerifyStringArgs is the minimum argument count of VerifyStringRecordsN.
	tvMinVerifyStringArgs = 3

	// tvVerifyStringSpecArg indexes the StringRecordSpec argument.
	tvVerifyStringSpecArg = 2

	// tvMinEncodeStructArgs is the minimum argument count of pwkEncodeStruct_*.
	tvMinEncodeStructArgs = 2

	// tvMaxVerifyStringArity is the highest supported VerifyStringRecordsN arity.
	tvMaxVerifyStringArity = 4

	// tvGetterKindNormal identifies ordinary field getter methods.
	tvGetterKindNormal = "normal"

	// tvGetterKindSliceLen identifies *Len slice-length getter methods.
	tvGetterKindSliceLen = "slice-len"

	// tvGetterKindSliceRange identifies *Range partial slice getter methods.
	tvGetterKindSliceRange = "slice-range"

	// tvDAGEdgeRef identifies wire.DAGEdgeRef.
	tvDAGEdgeRef int64 = 0

	// tvDAGEdgeRecordSlice identifies wire.DAGEdgeRecordSlice.
	tvDAGEdgeRecordSlice int64 = 1

	// tvDAGEdgeRefVectorSlice identifies wire.DAGEdgeRefVectorSlice.
	tvDAGEdgeRefVectorSlice int64 = 2

	// tvDAGEdgeUnion identifies wire.DAGEdgeUnion.
	tvDAGEdgeUnion int64 = 3

	// tvDAGEdgeUnionSlice identifies wire.DAGEdgeUnionSlice.
	tvDAGEdgeUnionSlice int64 = 4

	// tvSortKeyNone identifies wire.SortKeyNone.
	tvSortKeyNone int64 = 0

	// tvSortKeyString identifies wire.SortKeyString.
	tvSortKeyString int64 = 1

	// tvSortKeyBool identifies wire.SortKeyBool.
	tvSortKeyBool int64 = 2

	// tvSortKeyU8 identifies wire.SortKeyU8.
	tvSortKeyU8 int64 = 3

	// tvSortKeyI8 identifies wire.SortKeyI8.
	tvSortKeyI8 int64 = 4

	// tvSortKeyU16 identifies wire.SortKeyU16.
	tvSortKeyU16 int64 = 5

	// tvSortKeyI16 identifies wire.SortKeyI16.
	tvSortKeyI16 int64 = 6

	// tvSortKeyU32 identifies wire.SortKeyU32.
	tvSortKeyU32 int64 = 7

	// tvSortKeyI32 identifies wire.SortKeyI32.
	tvSortKeyI32 int64 = 8

	// tvSortKeyU64 identifies wire.SortKeyU64.
	tvSortKeyU64 int64 = 9

	// tvSortKeyI64 identifies wire.SortKeyI64.
	tvSortKeyI64 int64 = 10

	// tvSortKeyF32 identifies wire.SortKeyF32.
	tvSortKeyF32 int64 = 11

	// tvSortKeyF64 identifies wire.SortKeyF64.
	tvSortKeyF64 int64 = 12
)

// tvSectionSpec holds one extracted wire.SectionSpec entry.
type tvSectionSpec struct {
	// strides lists the epoch end offsets for record tables.
	strides []int64

	// id is the wire section identifier.
	id int64

	// kind is the wire section kind code.
	kind int64

	// stride is the latest record stride or vector element width.
	stride int64
}

// tvDAGUnionArm holds one extracted wire.DAGUnionArm entry.
type tvDAGUnionArm struct {
	// targetVertex selects a vertex index or -1.
	targetVertex int64

	// targetNode selects an intermediate index or -1.
	targetNode int64

	// tag holds the union discriminant byte.
	tag int64
}

// tvDAGEdge holds one extracted wire.DAGEdgeSpec entry.
type tvDAGEdge struct {
	// fieldOffset locates the edge field within its containing record.
	fieldOffset int64

	// minStride holds the epoch end offset or zero.
	minStride int64

	// targetSlot locates the target section slot.
	targetSlot int64

	// armStart gives the first union arm index.
	armStart int64

	// armCount gives the number of union arms.
	armCount int64

	// targetVertex selects a vertex index or -1.
	targetVertex int64

	// targetNode selects an intermediate index or -1.
	targetNode int64

	// kind selects the DAGEdgeKind code.
	kind int64
}

// tvDAGNode holds one extracted wire.DAGNodeSpec entry.
type tvDAGNode struct {
	// slot locates the record section slot.
	slot int64

	// edgeStart gives the starting index in edges.
	edgeStart int64

	// edgeCount gives the count of consecutive edges.
	edgeCount int64
}

// tvDAGSpec holds one extracted pwkDAGSpec_* descriptor.
type tvDAGSpec struct {
	// name holds the Go variable name for deterministic sorting.
	name string

	// vertices lists vertex node specs.
	vertices []tvDAGNode

	// intermediates lists intermediate node specs.
	intermediates []tvDAGNode

	// externalSources lists external source node specs.
	externalSources []tvDAGNode

	// edges lists flat edge specs.
	edges []tvDAGEdge

	// unionArms lists flat union arm specs.
	unionArms []tvDAGUnionArm

	// anchorSectionID identifies the anchor section.
	anchorSectionID int64

	// anchorIsRoot reports whether the anchor is a root record.
	anchorIsRoot bool
}

// tvTreeSpec holds one extracted pwkTreeSpec_* descriptor.
type tvTreeSpec struct {
	// name holds the Go variable name for deterministic sorting.
	name string

	// intermediates lists intermediate node specs.
	intermediates []tvDAGNode

	// intermediateSectionIDs lists matching intermediate section IDs.
	intermediateSectionIDs []int64

	// edges lists flat edge specs.
	edges []tvDAGEdge

	// unionArms lists flat union arm specs.
	unionArms []tvDAGUnionArm

	// anchorSortKeyOffset gives the sort key field offset.
	anchorSortKeyOffset int64

	// anchorSortKeySize gives the sort key byte width.
	anchorSortKeySize int64

	// anchorSlot locates the anchor record section slot.
	anchorSlot int64

	// anchorSectionID identifies the anchor section.
	anchorSectionID int64

	// anchorEdgeStart gives the starting anchor edge index.
	anchorEdgeStart int64

	// anchorEdgeCount gives the anchor edge count.
	anchorEdgeCount int64

	// anchorSortKeyKind gives the SortKeyKind code.
	anchorSortKeyKind int64
}

// tvStringRecordSpec holds one extracted wire.StringRecordSpec descriptor.
type tvStringRecordSpec struct {
	// strOffsets lists active string field byte offsets.
	strOffsets []int64

	// padOffsets lists active padding span offsets.
	padOffsets []int64

	// padLengths lists active padding span byte lengths.
	padLengths []int64

	// sectionID identifies the record section.
	sectionID int64

	// stride gives the epoch-0 record stride.
	stride int64

	// boundedMask holds the 24-bit SIMD string reference word mask.
	boundedMask int64

	// paddingMask holds the 24-bit SIMD padding word mask.
	paddingMask int64
}

// tvJSONType holds one extracted wire.JSONTypeSpec descriptor.
type tvJSONType struct {
	// kind holds the JSONKind code.
	kind int64

	// elemStride holds the array or fixed-vector element width.
	elemStride int64

	// arrayLen holds the fixed array length.
	arrayLen int64

	// targetIndex indexes Records, Structs, Unions, Enums or Types.
	targetIndex int64

	// targetSlot locates the section slot for slices and maps.
	targetSlot int64

	// optional reports whether a zero record reference encodes as null.
	optional bool

	// isRefVector reports whether a slice stores 4-byte references.
	isRefVector bool
}

// tvJSONField holds one extracted wire.JSONFieldSpec descriptor.
type tvJSONField struct {
	// name holds the JSON key and schema field name.
	name string

	// fieldType describes the field's wire decoding rule.
	fieldType tvJSONType

	// offset locates the field within its record or struct.
	offset int64

	// epochEnd gives the required stride for epoch > 0 fields, or zero.
	epochEnd int64

	// bitmaskOffset locates the presence bitmask in bytes.
	bitmaskOffset int64

	// bitmaskSize gives the presence bitmask width in bytes.
	bitmaskSize int64

	// bitmaskBit gives the presence bit index.
	bitmaskBit int64

	// hasBitmask reports whether an explicit presence bit guards the field.
	hasBitmask bool
}

// tvJSONRecord holds one extracted wire.JSONRecordSpec descriptor.
type tvJSONRecord struct {
	// fields lists non-deprecated field descriptors.
	fields []tvJSONField

	// slot locates the record section slot.
	slot int64

	// cycle holds the cyclic SCC index or -1.
	cycle int64

	// isDepthNode reports whether entering the record increments depth.
	isDepthNode bool
}

// tvJSONStruct holds one extracted wire.JSONStructSpec descriptor.
type tvJSONStruct struct {
	// fields lists struct field descriptors.
	fields []tvJSONField

	// size gives the inline struct byte width.
	size int64
}

// tvJSONUnionVariant holds one extracted wire.JSONUnionVariantSpec descriptor.
type tvJSONUnionVariant struct {
	// payload describes the 4-byte payload encoding.
	payload tvJSONType

	// tag holds the discriminant byte.
	tag int64
}

// tvJSONUnion holds one extracted wire.JSONUnionSpec descriptor.
type tvJSONUnion struct {
	// variants lists declared union variants.
	variants []tvJSONUnionVariant

	// cycle holds the cyclic SCC index or -1.
	cycle int64
}

// tvJSONSchema holds the extracted pwkJSONSchema descriptor.
type tvJSONSchema struct {
	// enumWidths stores the underlying wire byte width of each JSONEnumSpec.
	enumWidths []int64

	// records holds every JSONRecordSpec.
	records []tvJSONRecord

	// structs holds every JSONStructSpec.
	structs []tvJSONStruct

	// unions holds every JSONUnionSpec.
	unions []tvJSONUnion

	// types holds nested element descriptors.
	types []tvJSONType

	// enumCount counts declared JSONEnumSpec entries.
	enumCount int64
}

// tvPartialConfig holds one extracted pwkPartialConfig_* descriptor.
type tvPartialConfig struct {
	// name holds the Go variable name for deterministic sorting.
	name string

	// unreachableSlots lists slots rejected in strict mode.
	unreachableSlots []int64

	// rootSectionID identifies the root section.
	rootSectionID int64

	// rootSlot locates the root section slot.
	rootSlot int64

	// stringSlot locates the string slab slot or -1.
	stringSlot int64

	// blobSlot locates the blob slab slot or -1.
	blobSlot int64

	// requireSingleRoot reports whether root record count must equal one.
	requireSingleRoot bool
}

// tvExtractedTables bundles all descriptor tables extracted from generated Go.
type tvExtractedTables struct {
	// jsonSchema holds pwkJSONSchema when *_json_pwk.go is present.
	jsonSchema *tvJSONSchema

	// sectionSpecs holds pwkSectionSpecs in slot order.
	sectionSpecs []tvSectionSpec

	// dagSpecs holds all pwkDAGSpec_* descriptors.
	dagSpecs []tvDAGSpec

	// treeSpecs holds all pwkTreeSpec_* descriptors.
	treeSpecs []tvTreeSpec

	// stringSpecs holds all wire.StringRecordSpec descriptors.
	stringSpecs []tvStringRecordSpec

	// partialConfigs holds all pwkPartialConfig_* descriptors.
	partialConfigs []tvPartialConfig
}

// tvSurfaceAccess records one field access extracted from generated Go ASTs.
type tvSurfaceAccess struct {
	// record names the schema record.
	record string

	// field names the schema field.
	field string

	// surface identifies the generated surface constructor name.
	surface string

	// offset gives the wire byte offset.
	offset int64

	// width gives the wire byte width.
	width int64

	// epochEnd gives the epoch stride guard or zero for epoch 0.
	epochEnd int64

	// bitmaskOffset gives the presence bitmask byte offset when guarded.
	bitmaskOffset int64

	// bitmaskBit gives the presence bit index when guarded.
	bitmaskBit int64

	// hasBitmask reports whether an explicit presence bit guards the field.
	hasBitmask bool
}

// tvASTExtractor holds constant tables and parsed files for one generated package.
type tvASTExtractor struct {
	// constants maps generated Go constant names and wire.* symbols to int64.
	constants map[string]int64

	// slotToRecord maps section slot indices to record names from pwkSlot_*.
	slotToRecord map[int64]string

	// recordNames records every known record name from pwkSlot_* declarations.
	recordNames map[string]bool

	// files holds parsed Go ASTs for the package in sorted filename order.
	files []*ast.File

	// tables accumulates extracted static descriptor tables.
	tables tvExtractedTables

	// surfaces accumulates extracted cross-surface field accesses.
	surfaces []tvSurfaceAccess
}

// newTVASTExtractor initialises an extractor preloaded with known wire.* constants.
//
// Returns *tvASTExtractor which holds the initialised symbol tables.
func newTVASTExtractor() *tvASTExtractor {
	constants := map[string]int64{
		"wire.SectionKindRecordTable": int64(defaultKindRecordTable),
		"wire.SectionKindStringSlab":  int64(defaultKindStringSlab),
		"wire.SectionKindBlobSlab":    int64(defaultKindBlobSlab),
		"wire.SectionKindFixedVector": int64(defaultKindFixedVector),
		"wire.DAGEdgeRef":             tvDAGEdgeRef,
		"wire.DAGEdgeRecordSlice":     tvDAGEdgeRecordSlice,
		"wire.DAGEdgeRefVectorSlice":  tvDAGEdgeRefVectorSlice,
		"wire.DAGEdgeUnion":           tvDAGEdgeUnion,
		"wire.DAGEdgeUnionSlice":      tvDAGEdgeUnionSlice,
		"wire.SortKeyNone":            tvSortKeyNone,
		"wire.SortKeyString":          tvSortKeyString,
		"wire.SortKeyBool":            tvSortKeyBool,
		"wire.SortKeyU8":              tvSortKeyU8,
		"wire.SortKeyI8":              tvSortKeyI8,
		"wire.SortKeyU16":             tvSortKeyU16,
		"wire.SortKeyI16":             tvSortKeyI16,
		"wire.SortKeyU32":             tvSortKeyU32,
		"wire.SortKeyI32":             tvSortKeyI32,
		"wire.SortKeyU64":             tvSortKeyU64,
		"wire.SortKeyI64":             tvSortKeyI64,
		"wire.SortKeyF32":             tvSortKeyF32,
		"wire.SortKeyF64":             tvSortKeyF64,
		"wire.JSONKindUnit":           0,
		"wire.JSONKindBool":           tvJSONKindBool,
		"wire.JSONKindU8":             tvJSONKindU8,
		"wire.JSONKindI8":             tvJSONKindI8,
		"wire.JSONKindU16":            tvJSONKindU16,
		"wire.JSONKindI16":            tvJSONKindI16,
		"wire.JSONKindU32":            tvJSONKindU32,
		"wire.JSONKindI32":            tvJSONKindI32,
		"wire.JSONKindU64":            tvJSONKindU64,
		"wire.JSONKindI64":            tvJSONKindI64,
		"wire.JSONKindF32":            tvJSONKindF32,
		"wire.JSONKindF64":            tvJSONKindF64,
		"wire.JSONKindString":         tvJSONKindString,
		"wire.JSONKindBytes":          tvJSONKindBytes,
		"wire.JSONKindEnum":           tvJSONKindEnum,
		"wire.JSONKindStruct":         tvJSONKindStruct,
		"wire.JSONKindUnion":          tvJSONKindUnion,
		"wire.JSONKindRecord":         tvJSONKindRecord,
		"wire.JSONKindArray":          tvJSONKindArray,
		"wire.JSONKindSlice":          tvJSONKindSlice,
		"wire.JSONKindMap":            tvJSONKindMap,
	}
	return &tvASTExtractor{
		constants:    constants,
		slotToRecord: make(map[int64]string),
		recordNames:  make(map[string]bool),
		files:        nil,
		tables: tvExtractedTables{
			jsonSchema:     nil,
			sectionSpecs:   nil,
			dagSpecs:       nil,
			treeSpecs:      nil,
			stringSpecs:    nil,
			partialConfigs: nil,
		},
		surfaces: nil,
	}
}

// collectConstants evaluates integer constants in file and populates slot maps.
//
// Takes file (*ast.File) which supplies generated Go declarations.
func (e *tvASTExtractor) collectConstants(file *ast.File) {
	evaluated := make(map[string]constant.Value)
	for _, declaration := range file.Decls {
		general, ok := declaration.(*ast.GenDecl)
		if !ok || general.Tok != token.CONST {
			continue
		}
		e.collectConstBlock(general.Specs, evaluated)
	}
}

// collectConstBlock evaluates one const block and records integer constants.
//
// Takes specifications ([]ast.Spec) which lists the const block entries.
// Takes evaluated (map[string]constant.Value) which caches values for iota/refs.
func (e *tvASTExtractor) collectConstBlock(
	specifications []ast.Spec,
	evaluated map[string]constant.Value,
) {
	var (
		iotaValue      int64
		previousValues []ast.Expr
	)
	for _, specification := range specifications {
		valueSpecification, ok := specification.(*ast.ValueSpec)
		if !ok {
			continue
		}
		if len(valueSpecification.Values) > 0 {
			previousValues = valueSpecification.Values
		}
		e.evaluateConstSpec(valueSpecification.Names, previousValues, iotaValue, evaluated)
		iotaValue++
	}
}

// evaluateConstSpec evaluates one ValueSpec inside a const block.
//
// Takes names ([]*ast.Ident) which lists declared constant identifiers.
// Takes values ([]ast.Expr) which holds explicit or inherited expressions.
// Takes iotaValue (int64) which supplies the current iota index.
// Takes evaluated (map[string]constant.Value) which stores evaluated constants.
func (e *tvASTExtractor) evaluateConstSpec(
	names []*ast.Ident,
	values []ast.Expr,
	iotaValue int64,
	evaluated map[string]constant.Value,
) {
	for index, identifier := range names {
		if index >= len(values) || identifier.Name == "_" {
			continue
		}
		value, ok := evalConstantExpression(values[index], iotaValue, evaluated)
		if !ok || value.Kind() != constant.Int {
			continue
		}
		evaluated[identifier.Name] = value
		parsed, exact := constant.Int64Val(value)
		if !exact {
			continue
		}
		e.constants[identifier.Name] = parsed
		e.recordSlotConstant(identifier.Name, parsed)
	}
}

// recordSlotConstant maps pwkSlot_<Record> constants to record names.
//
// Takes name (string) which names the constant identifier.
// Takes slot (int64) which gives the slot index.
func (e *tvASTExtractor) recordSlotConstant(name string, slot int64) {
	recordName, ok := strings.CutPrefix(name, tvPrefixSlot)
	if !ok {
		return
	}
	if recordName == "StringSlab" || recordName == "BlobSlab" || strings.HasPrefix(recordName, "_Vector_") {
		return
	}
	e.slotToRecord[slot] = recordName
	e.recordNames[recordName] = true
}

// evalInt evaluates an AST expression to an int64 using extracted constants.
//
// Takes expression (ast.Expr) which supplies the integer expression.
//
// Returns int64 which holds the evaluated integer.
// Returns bool which reports whether evaluation succeeded.
func (e *tvASTExtractor) evalInt(expression ast.Expr) (int64, bool) {
	switch typed := expression.(type) {
	case *ast.ParenExpr:
		return e.evalInt(typed.X)
	case *ast.BasicLit:
		return evalBasicInt(typed)
	case *ast.Ident:
		value, ok := e.constants[typed.Name]
		return value, ok
	case *ast.SelectorExpr:
		packageIdent, ok := typed.X.(*ast.Ident)
		if !ok {
			return 0, false
		}
		value, found := e.constants[packageIdent.Name+"."+typed.Sel.Name]
		return value, found
	case *ast.UnaryExpr:
		return e.evalUnaryInt(typed)
	case *ast.BinaryExpr:
		return e.evalBinaryInt(typed)
	case *ast.CallExpr:
		if len(typed.Args) == 1 && isIntegerConversion(typed.Fun) {
			return e.evalInt(typed.Args[0])
		}
		return 0, false
	default:
		return 0, false
	}
}

// evalUnaryInt evaluates unary + and - integer expressions.
//
// Takes expression (*ast.UnaryExpr) which holds the unary operation.
//
// Returns int64 which holds the evaluated integer.
// Returns bool which reports whether evaluation succeeded.
func (e *tvASTExtractor) evalUnaryInt(expression *ast.UnaryExpr) (int64, bool) {
	operand, ok := e.evalInt(expression.X)
	if !ok {
		return 0, false
	}
	switch expression.Op {
	case token.ADD:
		return operand, true
	case token.SUB:
		return -operand, true
	default:
		return 0, false
	}
}

// evalBinaryInt evaluates +, -, *, << integer expressions.
//
// Takes expression (*ast.BinaryExpr) which holds the binary operation.
//
// Returns int64 which holds the evaluated integer.
// Returns bool which reports whether evaluation succeeded.
func (e *tvASTExtractor) evalBinaryInt(expression *ast.BinaryExpr) (int64, bool) {
	left, leftOK := e.evalInt(expression.X)
	right, rightOK := e.evalInt(expression.Y)
	if !leftOK || !rightOK {
		return 0, false
	}
	switch expression.Op {
	case token.ADD:
		return left + right, true
	case token.SUB:
		return left - right, true
	case token.MUL:
		return left * right, true
	case token.SHL:
		if right < 0 || right >= int64(maxConstantShift) {
			return 0, false
		}
		return left << uint(right), true
	default:
		return 0, false
	}
}

// parseIntSlice parses a Go slice or array literal of integer expressions.
//
// Takes expression (ast.Expr) which holds the slice or array literal.
// Takes label (string) which names the field in error messages.
//
// Returns []int64 which holds the evaluated elements in source order.
// Returns error which reports a non-composite or non-integer element.
func (e *tvASTExtractor) parseIntSlice(expression ast.Expr, label string) ([]int64, error) {
	composite, ok := expression.(*ast.CompositeLit)
	if !ok {
		return nil, fmt.Errorf("%s: expected composite literal", label)
	}
	values := make([]int64, 0, len(composite.Elts))
	for _, element := range composite.Elts {
		parsed, err := e.requireInt(element, label)
		if err != nil {
			return nil, err
		}
		values = append(values, parsed)
	}
	return values, nil
}

// requireInt evaluates an expression to int64 or returns a labelled error.
//
// Takes expression (ast.Expr) which holds the integer expression.
// Takes label (string) which identifies the field in error messages.
//
// Returns int64 which holds the evaluated integer.
// Returns error which reports an unevaluable expression.
func (e *tvASTExtractor) requireInt(expression ast.Expr, label string) (int64, error) {
	value, ok := e.evalInt(expression)
	if !ok {
		return 0, fmt.Errorf("%s: cannot evaluate integer expression", label)
	}
	return value, nil
}

// tvBitmaskCheck holds one extracted presence-bitmask test or set coordinate.
type tvBitmaskCheck struct {
	// offset gives the bitmask byte offset within the record.
	offset int64

	// bit gives the presence bit index.
	bit int64

	// found reports whether a bitmask expression was matched.
	found bool
}

// tvOffsetRead holds one extracted byte-slice read offset and width.
type tvOffsetRead struct {
	// offset gives the byte offset relative to the base buffer.
	offset int64

	// width gives the read width in bytes.
	width int64

	// found reports whether a slice read was matched.
	found bool
}

// tvExtensionWindow holds the start and end offsets of an epoch extension slice.
type tvExtensionWindow struct {
	// start gives the inclusive extension start byte offset.
	start int64

	// end gives the exclusive extension end byte offset (epoch stride).
	end int64

	// found reports whether an extension binding was matched.
	found bool
}

// extractPackageTV parses all Go files of a staged package and extracts descriptor tables
// and cross-surface field accesses.
//
// Takes stageDirectory (string) which locates the staged Go module.
// Takes packageName (string) which names the staged package subdirectory.
//
// Returns *tvExtractedTables which holds all extracted static descriptor tables.
// Returns []tvSurfaceAccess which holds all extracted cross-surface field accesses.
// Returns error which reports cancellation, unreadable files or malformed ASTs.
func extractPackageTV(
	ctx context.Context,
	stageDirectory string,
	packageName string,
) (tables *tvExtractedTables, surfaces []tvSurfaceAccess, err error) {
	sandbox, err := OpenDirectory(stageDirectory, safedisk.ModeReadOnly)
	if err != nil {
		return nil, nil, fmt.Errorf("open staged module %s: %w", stageDirectory, err)
	}
	defer func() { err = errors.Join(err, sandbox.Close()) }()

	entries, err := listDirectory(ctx, sandbox, packageName, maxSourceFiles)
	if err != nil {
		return nil, nil, fmt.Errorf("read staged package %s: %w", packageName, err)
	}

	extractor := newTVASTExtractor()
	fileSet := token.NewFileSet()
	for _, entry := range entries {
		if entry.IsDir() || !strings.HasSuffix(entry.Name(), ".go") {
			continue
		}
		relative := filepath.Join(packageName, entry.Name())
		parsed, parseErr := parseSourceFromSandbox(fileSet, sandbox, stageDirectory, relative, 0)
		if parseErr != nil {
			return nil, nil, fmt.Errorf("parse %s: %w", relative, parseErr)
		}
		extractor.files = append(extractor.files, parsed)
		extractor.collectConstants(parsed)
	}
	if err := extractor.extractTables(); err != nil {
		return nil, nil, fmt.Errorf("extract tables for %s: %w", packageName, err)
	}
	extractor.extractSurfaces()
	return &extractor.tables, extractor.surfaces, nil
}

// keyedField extracts key name and value from a *ast.KeyValueExpr.
//
// Takes node (ast.Node) which may be a keyed composite element.
//
// Returns string which names the key identifier.
// Returns ast.Expr which holds the value expression.
// Returns bool which reports whether node was a keyed identifier field.
func keyedField(node ast.Node) (string, ast.Expr, bool) {
	keyValue, ok := node.(*ast.KeyValueExpr)
	if !ok {
		return "", nil, false
	}
	ident, ok := keyValue.Key.(*ast.Ident)
	if !ok {
		return "", nil, false
	}
	return ident.Name, keyValue.Value, true
}

// evalBasicInt parses a Go integer literal into int64.
//
// Takes literal (*ast.BasicLit) which holds the basic literal.
//
// Returns int64 which holds the parsed integer.
// Returns bool which reports whether the literal was an integer.
func evalBasicInt(literal *ast.BasicLit) (int64, bool) {
	if literal.Kind != token.INT {
		return 0, false
	}
	value := constant.MakeFromLiteral(literal.Value, token.INT, 0)
	if value.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(value)
}

// evalBool evaluates a Go true/false identifier expression.
//
// Takes expression (ast.Expr) which holds a boolean literal.
//
// Returns bool which is true only for the identifier "true".
func evalBool(expression ast.Expr) bool {
	ident, ok := expression.(*ast.Ident)
	return ok && ident.Name == "true"
}

// evalString evaluates a Go string literal expression.
//
// Takes expression (ast.Expr) which holds a string literal.
//
// Returns string which holds the unquoted string.
// Returns bool which reports whether unquoting succeeded.
func evalString(expression ast.Expr) (string, bool) {
	literal, ok := expression.(*ast.BasicLit)
	if !ok || literal.Kind != token.STRING {
		return "", false
	}
	unquoted, err := strconv.Unquote(literal.Value)
	return unquoted, err == nil
}

// isIntegerConversion reports whether expression names a built-in integer cast.
//
// Takes expression (ast.Expr) which is the callee of a single-argument call.
//
// Returns bool which is true for Go integer type conversions.
func isIntegerConversion(expression ast.Expr) bool {
	ident, ok := expression.(*ast.Ident)
	if !ok {
		return false
	}
	switch ident.Name {
	case "int", "int8", "int16", "int32", "int64",
		"uint", "uint8", "uint16", "uint32", "uint64":
		return true
	default:
		return false
	}
}

// verifyStringRecordsArity returns N when expression is wire.VerifyStringRecordsN.
//
// Takes expression (ast.Expr) which is the call target expression.
//
// Returns int which gives N in 1..4.
// Returns bool which reports whether the call matched.
func verifyStringRecordsArity(expression ast.Expr) (int, bool) {
	selector, ok := expression.(*ast.SelectorExpr)
	if !ok {
		return 0, false
	}
	packageIdent, ok := selector.X.(*ast.Ident)
	if !ok || packageIdent.Name != tvWirePackage {
		return 0, false
	}
	suffix, ok := strings.CutPrefix(selector.Sel.Name, tvPrefixVerifyString)
	if !ok || len(suffix) != 1 {
		return 0, false
	}
	arity, err := strconv.Atoi(suffix)
	return arity, err == nil && arity >= 1 && arity <= tvMaxVerifyStringArity
}

// parseCompositeSlice parses a slice composite literal whose elements are composites.
//
// Takes expression (ast.Expr) which holds the slice composite literal.
// Takes label (string) which identifies the element type in error messages.
// Takes parseItem (func(*ast.CompositeLit) (T, error)) which parses one element.
//
// Returns []T which holds the parsed elements.
// Returns error which reports non-composite syntax or item parse errors.
func parseCompositeSlice[T any](
	expression ast.Expr,
	label string,
	parseItem func(*ast.CompositeLit) (T, error),
) ([]T, error) {
	composite, ok := expression.(*ast.CompositeLit)
	if !ok {
		return nil, fmt.Errorf("expected %s slice literal", label)
	}
	items := make([]T, 0, len(composite.Elts))
	for _, element := range composite.Elts {
		item, ok := element.(*ast.CompositeLit)
		if !ok {
			return nil, fmt.Errorf("expected %s element", label)
		}
		parsed, err := parseItem(item)
		if err != nil {
			return nil, err
		}
		items = append(items, parsed)
	}
	return items, nil
}

// unwrapParens strips surrounding parentheses from an expression.
//
// Takes expression (ast.Expr) which may be wrapped in parentheses.
//
// Returns ast.Expr which is the unwrapped inner expression.
func unwrapParens(expression ast.Expr) ast.Expr {
	for {
		paren, ok := expression.(*ast.ParenExpr)
		if !ok {
			return expression
		}
		expression = paren.X
	}
}
