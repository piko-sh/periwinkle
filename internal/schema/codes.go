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

package schema

const (
	// CodeLimit reports that a parser, layout, work or diagnostic limit was exceeded.
	CodeLimit = "P000"

	// CodeMissingRoot reports a schema without a @root record.
	CodeMissingRoot = "P001"

	// CodeNilSchema reports a nil schema where a parsed schema is needed.
	CodeNilSchema = "P002"

	// CodeDuplicateDeclaration reports a duplicate top-level type name.
	CodeDuplicateDeclaration = "P003"

	// CodeUnknownType reports an unresolved type reference.
	CodeUnknownType = "P004"

	// CodeDuplicateField reports a duplicate field or variant name.
	CodeDuplicateField = "P005"

	// CodeDuplicateEnum reports a duplicate enum member name or integer value.
	CodeDuplicateEnum = "P006"

	// CodeEnumOutOfRange reports an enum value outside its underlying type range.
	CodeEnumOutOfRange = "P007"

	// CodeEmptyDeclaration reports an empty enum, union, or struct declaration.
	CodeEmptyDeclaration = "P008"

	// CodeInvalidSectionID reports an explicit @id outside 2..65534 or exhaustion.
	CodeInvalidSectionID = "P009"

	// CodeDuplicateSectionID reports two records claiming the same @id.
	CodeDuplicateSectionID = "P010"

	// CodeInvalidIdentifier reports an invalid Go package name or schema identifier.
	CodeInvalidIdentifier = "P011"

	// CodeReservedPrefix reports a collision with the _Map_ or _Vector_ prefix, or a
	// generated Go name that starts with the pwk prefix of generated declarations.
	CodeReservedPrefix = "P012"

	// CodeNameCollision reports a Go keyword or generated method-name collision.
	CodeNameCollision = "P013"

	// CodeDuplicateAttribute reports a duplicate attribute on a declaration.
	CodeDuplicateAttribute = "P014"

	// CodeSyntax reports schema text that does not follow the grammar.
	CodeSyntax = "P015"

	// CodeInvalidUTF8 reports schema text that is not valid UTF-8.
	CodeInvalidUTF8 = "P016"

	// CodeInvalidNumericLiteral reports a leading zero in a decimal integer, an integer
	// outside the 64-bit range or a float outside the float64 range.
	CodeInvalidNumericLiteral = "P017"

	// CodeTooManyBitmaskFields reports more than 64 bitmask fields in one epoch.
	CodeTooManyBitmaskFields = "P020"

	// CodeInvalidRawIEEE754 reports @raw_ieee754 applied to a non-float type.
	CodeInvalidRawIEEE754 = "P021"

	// CodeInvalidNullable reports @nullable applied to a type other than ?string.
	CodeInvalidNullable = "P022"

	// CodeInvalidDefault reports an incompatible or out-of-range default literal.
	CodeInvalidDefault = "P023"

	// CodeDefaultOnOptional reports a default literal on an optional field.
	CodeDefaultOnOptional = "P024"

	// CodeNonContiguousSince reports missing or invalid @since epoch numbers.
	CodeNonContiguousSince = "P025"

	// CodeInvalidStructField reports a non-inlineable field inside a struct.
	CodeInvalidStructField = "P026"

	// CodeCyclicStruct reports recursive value containment among structs.
	CodeCyclicStruct = "P027"

	// CodeInvalidArray reports an invalid fixed-length [N]T array.
	CodeInvalidArray = "P028"

	// CodeInvalidUnionTag reports a union variant with tag 0 or a duplicate tag.
	CodeInvalidUnionTag = "P029"

	// CodeInvalidUnionPayload reports a union payload forbidden in v1.
	CodeInvalidUnionPayload = "P030"

	// CodeAmbiguousUnionOwner reports two variants owning the same record table.
	CodeAmbiguousUnionOwner = "P031"

	// CodeInvalidSortedBy reports an invalid @sorted_by field reference or type.
	CodeInvalidSortedBy = "P032"

	// CodeInvalidMap reports a non-string map key, optional map, or nested map.
	CodeInvalidMap = "P033"

	// CodeInvalidSlice reports a nested [][]T slice or optional ?[]T slice.
	CodeInvalidSlice = "P034"

	// CodeDeprecatedSortedBy reports a deprecated field used as a @sorted_by key.
	CodeDeprecatedSortedBy = "P035"

	// CodeInvalidEnumType reports a non-integer enum underlying type.
	CodeInvalidEnumType = "P036"

	// CodeInvalidRootAttribute reports @shared or @sorted_by on a root record.
	CodeInvalidRootAttribute = "P037"

	// CodeRootReferenced reports a reference to a root in a schema with multiple roots.
	CodeRootReferenced = "P038"

	// CodeInvalidRootSince reports a record-level @since outside a secondary root or above
	// MaxEpoch.
	CodeInvalidRootSince = "P039"

	// CodeSharedInTreeSCC reports a @shared record closing a @tree cycle.
	CodeSharedInTreeSCC = "P040"

	// CodeUnannotatedCycle reports a recursive cycle lacking @tree or @dag.
	CodeUnannotatedCycle = "P041"

	// CodeMultipleAnchors reports a cyclic SCC with more than one anchor.
	CodeMultipleAnchors = "P042"

	// CodeExternalSCCBypass reports a reference bypassing a cyclic SCC anchor.
	CodeExternalSCCBypass = "P043"

	// CodeConflictingGraphAttributes reports mutually exclusive graph annotations.
	CodeConflictingGraphAttributes = "P044"

	// CodeNonRecursiveGraphAttribute reports @tree or @dag on a non-recursive record.
	CodeNonRecursiveGraphAttribute = "P045"

	// CodeTreeSliceToSharedOrDAG reports a @tree slice to @dag/@shared in its SCC.
	CodeTreeSliceToSharedOrDAG = "P046"

	// CodeUninhabitedRecord reports a record whose required references prevent any finite
	// value.
	CodeUninhabitedRecord = "P047"

	// CodeStructPadding advises that reordering struct fields removes wire padding.
	CodeStructPadding = "P050"

	// CodeLineageInvalid reports a nil, empty, invalid-version, or oversized lineage.
	CodeLineageInvalid = "P060"

	// CodeLineageRevisionOrder reports repeated, unordered or skipped revisions.
	CodeLineageRevisionOrder = "P061"

	// CodeLineageIdentityMismatch reports mismatched schema, package, or root names.
	CodeLineageIdentityMismatch = "P062"

	// CodeLineageCompatibilityIDCollision reports repeated wire identities.
	CodeLineageCompatibilityIDCollision = "P063"

	// CodeLineageRedundantRevision flags a revision that could use @since.
	CodeLineageRedundantRevision = "P064"

	// CodeLineageSymbolCollision reports Go name collisions across lineage files.
	CodeLineageSymbolCollision = "P065"

	// CodeLineageRootsAdded warns that a lineage moves from one root to several, which
	// renames the generated lineage API.
	CodeLineageRootsAdded = "P067"

	// CodeImportCycle reports a cyclic schema import graph.
	CodeImportCycle = "P070"

	// CodeInvalidImportPath reports an invalid or escaped import path, or a missing import
	// loader.
	CodeInvalidImportPath = "P071"

	// CodeUnresolvedImport reports a missing imported schema file, an unknown qualified type
	// or a bare type name that no visible schema declares.
	CodeUnresolvedImport = "P072"

	// CodeImportNameCollision reports a colliding imported symbol name or alias, or a bare
	// type name that more than one imported schema declares at the same distance.
	CodeImportNameCollision = "P073"

	// CodeImportedEmitBlock reports an emit block inside an imported schema. Only the entry
	// schema may configure generation.
	CodeImportedEmitBlock = "P074"

	// CodeIdentityChanged reports a changed package name or root record name.
	CodeIdentityChanged = "P080"

	// CodeCompatibilityIDChanged reports a change to the epoch-zero compatibility ID.
	CodeCompatibilityIDChanged = "P081"

	// CodeStructChanged reports a removed or modified inline struct layout.
	CodeStructChanged = "P082"

	// CodeEnumChanged reports an incompatible change to an existing enum.
	CodeEnumChanged = "P083"

	// CodeUnionChanged reports a removed, added, or modified union variant.
	CodeUnionChanged = "P084"

	// CodeRecordSectionChanged reports a removed record or shifted SectionID.
	CodeRecordSectionChanged = "P085"

	// CodeRecordPolicyChanged reports a changed GraphKind or @sorted_by key.
	CodeRecordPolicyChanged = "P086"

	// CodeFieldDeleted reports a field deleted instead of marked deprecated.
	CodeFieldDeleted = "P087"

	// CodeFieldChanged reports an existing field changing wire layout or semantics.
	CodeFieldChanged = "P088"

	// CodePublishedEpochAdded reports a field added to a published epoch.
	CodePublishedEpochAdded = "P089"

	// CodeEpochStrideChanged reports a changed EndOffset for an existing epoch.
	CodeEpochStrideChanged = "P090"

	// CodeRootSetChanged reports a removed root, a change in root status or a new root
	// without a record-level @since.
	CodeRootSetChanged = "P091"

	// CodeFieldZeroUnreadable reports when another revision would reject the zero bytes of a
	// deprecated field or a new required record reference.
	CodeFieldZeroUnreadable = "P092"

	// CodeClaimOrderChanged reports when a revision reorders owned record claims.
	CodeClaimOrderChanged = "P093"

	// CodeDigestIdentity reports a duplicate, changed or incompatibly reused logical digest
	// field ID.
	CodeDigestIdentity = "P095"

	// CodeDigestDeprecatedDefault reports a nonzero default on a deprecated field when
	// generating logical digests.
	CodeDigestDeprecatedDefault = "P096"
)
