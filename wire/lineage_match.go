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

// MatchLineageRevision finds the newest revision that matches the header.
//
// For full headers, the first matching fingerprint decides the result. A different
// compatibility ID at that index rejects the header immediately. If no fingerprint
// matches, exactRequired prevents a fallback to the compatibility ID.
//
// Short headers have no fingerprint and ignore exactRequired. A compatibility ID lookup
// selects the first match.
//
// Takes fullHeader (bool) which reports whether the header carries a full schema
// fingerprint.
// Takes exactRequired (bool) which requires a known fingerprint for full headers.
// Takes headerFPLo (uint64) which holds the low 64 bits of the header fingerprint.
// Takes headerFPHi (uint64) which holds the high 64 bits of the header fingerprint.
// Takes headerCompatID (uint64) which holds the header compatibility identifier.
// Takes fpLo ([]uint64) which lists expected low fingerprint halves from newest to
// oldest.
// Takes fpHi ([]uint64) which lists expected high fingerprint halves from newest to
// oldest.
// Takes compatIDs ([]uint64) which lists expected compatibility identifiers from newest
// to oldest.
//
// Returns int which gives the zero-based index of the matched revision, or -1 for unequal
// slice lengths or no match.
//
//nolint:revive // argument-limit: flat scalar and slice signature for rh-slices/1 proof
//rocq:allocates 0 claim=P-LINEAGE-DISPATCH
//rocq:no-narrowing claim=P-LINEAGE-DISPATCH
//rocq:nopanic claim=P-LINEAGE-DISPATCH
//rocq:terminates claim=P-LINEAGE-DISPATCH
//rocq:requires len(fpLo) == len(fpHi) && len(fpLo) == len(compatIDs) claim=P-LINEAGE-DISPATCH
//rocq:ensures result >= -1 && result < len(compatIDs) claim=P-LINEAGE-DISPATCH
//rocq:proof rocq/proofs/wire/matchLineageRevision.v#MatchLineageRevision_contract
//rocq:theorem rocq/proofs/wire/matchLineageRevisionAntiDowngrade.v#MatchLineageRevision_anti_downgrade claim=P-LINEAGE-DISPATCH
//rocq:theorem rocq/proofs/wire/matchLineageRevisionStrictGate.v#MatchLineageRevision_strict_gate claim=P-LINEAGE-DISPATCH
func MatchLineageRevision(
	fullHeader bool,
	exactRequired bool,
	headerFPLo uint64,
	headerFPHi uint64,
	headerCompatID uint64,
	fpLo []uint64,
	fpHi []uint64,
	compatIDs []uint64,
) int {
	if len(fpLo) != len(fpHi) || len(fpLo) != len(compatIDs) {
		return -1
	}
	if fullHeader {
		//rocq:invariant 0 <= index && index <= len(fpLo)
		//rocq:decreases len(fpLo) - index
		for index := range fpLo {
			if headerFPLo == fpLo[index] && headerFPHi == fpHi[index] {
				if headerCompatID == compatIDs[index] {
					return index
				}
				return -1
			}
		}
		if exactRequired {
			return -1
		}
	}
	//rocq:invariant 0 <= index && index <= len(compatIDs)
	//rocq:decreases len(compatIDs) - index
	for index := range compatIDs {
		if headerCompatID == compatIDs[index] {
			return index
		}
	}
	return -1
}
