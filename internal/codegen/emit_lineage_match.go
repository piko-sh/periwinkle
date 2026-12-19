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

package codegen

import (
	"go/ast"
	"go/token"
)

// emitRevisionMatcher emits the static descending identity tables and the MatchRevision
// wrapper delegating two-tier anti-downgrade dispatch to wire.MatchLineageRevision.
func (l *lineageEmitter) emitRevisionMatcher() {
	l.emitRevisionMatcherTables()

	fullHeaderID := identifier("fullHeader")
	exactRequiredID := identifier("exactRequired")
	headerFPLoID := identifier("headerFPLo")
	headerFPHiID := identifier("headerFPHi")

	l.beginFunction(
		l.sharedSymbol("MatchRevision"), nil,
		signature(
			parameters(parameterHeader(), parameterLimitsPointer(), parameter(byteSliceType(), activeSaltID.Name)),
			parameters(parameter(identifier(l.revisionType()))),
		),
	)
	l.add(set(
		fullHeaderID, token.DEFINE,
		binaryExpression(binaryExpression(selector(headerID, "Flags"), token.AND, wireFlagShortHeader), token.EQL, integer(0)),
	))
	l.add(set(exactRequiredID, token.DEFINE, exactSchemaRequired()))
	l.add(set(headerFPLoID, token.DEFINE, fingerprintLowWord(selector(headerID, symbolSchemaFingerprint))))
	l.add(set(headerFPHiID, token.DEFINE, fingerprintHighWord(selector(headerID, symbolSchemaFingerprint))))

	l.begin(when(binaryExpression(lengthOf(activeSaltID), token.EQL, integer(0))))
	l.emitRevisionLookupReturn(
		fullHeaderID, exactRequiredID, headerFPLoID, headerFPHiID,
		identifier(l.sharedSymbol("FingerprintLo")),
		identifier(l.sharedSymbol("FingerprintHi")),
		identifier(l.sharedSymbol("CompatibilityIDs")),
	)
	l.end()

	l.emitSaltedRevisionMatch(fullHeaderID, exactRequiredID, headerFPLoID, headerFPHiID)
	l.end()
}

// emitRevisionMatcherTables emits static descending revision and identity tables for
// unsalted dispatch.
func (l *lineageEmitter) emitRevisionMatcherTables() {
	count := len(l.revisions)
	revisions := make([]ast.Expr, count)
	fpLo := make([]ast.Expr, count)
	fpHi := make([]ast.Expr, count)
	compatIDs := make([]ast.Expr, count)

	for slot := range count {
		revisionIndex := count - 1 - slot
		suffix := l.revisionSuffix(revisionIndex)
		identityRoot := l.revisionIdentityRoot(revisionIndex)
		fingerprint := identifier(expectedFingerprintVariable(identityRoot + suffix))
		revisions[slot] = identifier(l.revisionConstant(suffix))
		fpLo[slot] = fingerprintLowWord(fingerprint)
		fpHi[slot] = fingerprintHighWord(fingerprint)
		compatIDs[slot] = identifier(expectedCompatibilityConstant(identityRoot + suffix))
	}

	l.group(token.VAR)
	l.valueSpecification(l.sharedSymbol("RevisionOrder"), nil, composite(arrayOf(integer(count), identifier(l.revisionType())), revisions...))
	l.valueSpecification(l.sharedSymbol("FingerprintLo"), nil, composite(uint64SliceType(), fpLo...))
	l.valueSpecification(l.sharedSymbol("FingerprintHi"), nil, composite(uint64SliceType(), fpHi...))
	l.valueSpecification(l.sharedSymbol("CompatibilityIDs"), nil, composite(uint64SliceType(), compatIDs...))
	l.end()
}

// emitSaltedRevisionMatch populates stack-allocated descending arrays with salted
// identities and delegates to wire.MatchLineageRevision.
//
// Takes fullHeaderID (*ast.Ident) which reports whether the header carries a fingerprint.
// Takes exactRequiredID (*ast.Ident) which rejects unknown fingerprints when true.
// Takes headerFPLoID (*ast.Ident) which holds the low 64 bits of the header fingerprint.
// Takes headerFPHiID (*ast.Ident) which holds the high 64 bits of the header fingerprint.
func (l *lineageEmitter) emitSaltedRevisionMatch(
	fullHeaderID, exactRequiredID, headerFPLoID, headerFPHiID *ast.Ident,
) {
	count := len(l.revisions)
	fpLoID := identifier("fpLo")
	fpHiID := identifier("fpHi")
	compatIDsID := identifier("compatIDs")
	fpID := identifier("fp")

	l.add(local(token.VAR, fpLoID.Name, arrayOf(integer(count), uint64ID)))
	l.add(local(token.VAR, fpHiID.Name, arrayOf(integer(count), uint64ID)))
	l.add(local(token.VAR, compatIDsID.Name, arrayOf(integer(count), uint64ID)))

	l.begin(when(fullHeaderID))
	for slot := range count {
		revisionIndex := count - 1 - slot
		prefix := l.revisionInternalPrefix(revisionIndex)
		assignOp := token.ASSIGN
		if slot == 0 {
			assignOp = token.DEFINE
		}
		l.add(set(fpID, assignOp, invoke(selector(wireID, "SaltedFingerprint"), identifier(prefix+"CanonicalAST"), activeSaltID)))
		l.add(set(indexed(fpLoID, integer(slot)), token.ASSIGN, fingerprintLowWord(fpID)))
		l.add(set(indexed(fpHiID, integer(slot)), token.ASSIGN, fingerprintHighWord(fpID)))
	}
	l.end()

	for slot := range count {
		revisionIndex := count - 1 - slot
		prefix := l.revisionInternalPrefix(revisionIndex)
		l.add(set(
			indexed(compatIDsID, integer(slot)), token.ASSIGN,
			invoke(selector(wireID, "SaltedCompatibilityID"), identifier(prefix+"LineageAST"), activeSaltID),
		))
	}

	l.emitRevisionLookupReturn(
		fullHeaderID, exactRequiredID, headerFPLoID, headerFPHiID,
		sliceOf(fpLoID, nil, nil),
		sliceOf(fpHiID, nil, nil),
		sliceOf(compatIDsID, nil, nil),
	)
}

// emitRevisionLookupReturn calls wire.MatchLineageRevision and maps the matched index to
// the generated revision constant.
//
// Takes fullHeaderID (*ast.Ident) which reports whether the header carries a fingerprint.
// Takes exactRequiredID (*ast.Ident) which rejects unknown fingerprints when true.
// Takes headerFPLoID (*ast.Ident) which holds the low 64 bits of the header fingerprint.
// Takes headerFPHiID (*ast.Ident) which holds the high 64 bits of the header fingerprint.
// Takes fpLo (ast.Expr) which supplies the descending low fingerprint slice.
// Takes fpHi (ast.Expr) which supplies the descending high fingerprint slice.
// Takes compatIDs (ast.Expr) which supplies the descending compatibility ID slice.
func (l *lineageEmitter) emitRevisionLookupReturn(
	fullHeaderID, exactRequiredID, headerFPLoID, headerFPHiID *ast.Ident,
	fpLo, fpHi, compatIDs ast.Expr,
) {
	matchedID := identifier("matched")
	revisionOrderID := identifier(l.sharedSymbol("RevisionOrder"))
	l.add(set(
		matchedID, token.DEFINE,
		invoke(
			selector(wireID, "MatchLineageRevision"),
			fullHeaderID, exactRequiredID, headerFPLoID, headerFPHiID,
			selector(headerID, symbolSchemaCompatibilityID),
			fpLo, fpHi, compatIDs,
		),
	))
	l.begin(when(binaryExpression(
		binaryExpression(matchedID, token.LSS, integer(0)),
		token.LOR,
		binaryExpression(matchedID, token.GEQ, lengthOf(revisionOrderID)),
	)))
	l.add(giveBack(identifier(l.unknownRevision())))
	l.end()
	l.add(giveBack(indexed(revisionOrderID, matchedID)))
}

// fingerprintLowWord reads the low 64 bits of a 16-byte fingerprint in little-endian
// order.
//
// Takes fingerprint (ast.Expr) which evaluates to a 16-byte array.
//
// Returns ast.Expr which decodes bytes [0:8] as uint64.
func fingerprintLowWord(fingerprint ast.Expr) ast.Expr {
	return invoke(selector(littleEndian, "Uint64"), sliceOf(fingerprint, nil, integer(size8)))
}

// fingerprintHighWord reads the high 64 bits of a 16-byte fingerprint in little-endian
// order.
//
// Takes fingerprint (ast.Expr) which evaluates to a 16-byte array.
//
// Returns ast.Expr which decodes bytes [8:16] as uint64.
func fingerprintHighWord(fingerprint ast.Expr) ast.Expr {
	return invoke(selector(littleEndian, "Uint64"), sliceOf(fingerprint, integer(size8), nil))
}
