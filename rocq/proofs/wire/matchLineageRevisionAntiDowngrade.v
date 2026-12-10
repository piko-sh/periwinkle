(*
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

From Stdlib Require Import ZArith String Bool List Lia.
From RocqHopper.RH Require Import ApiV2Slices.
From RH.Subjects.proofs.wire.matchLineageRevisionAntiDowngrade Require Import
  MatchLineageRevision_anti_downgrade_subject.
From Proofs.proofs.wire Require matchLineageRevision.
Import ListNotations. Open Scope string_scope. Open Scope Z_scope.

(**
  [MatchLineageRevision_anti_downgrade] proves that when a full header matches the
  earliest lineage revision at index [i], [MatchLineageRevision] returns [i] if and only
  if [hcid] matches that revision's compatibility identifier, and [-1] otherwise.

  Takes [a] ([GoEffects.args]) which is the entry argument environment.
  Takes [h] ([Memory.heap]) which is the entry heap.
  Takes [r] ([GoEffects.result]) which is the return value.
  Takes [h'] ([Memory.heap]) which is the exit heap.
  Takes [fh] ([bool]) which indicates a full wire header.
  Takes [ex] ([bool]) which indicates whether an exact match is required.
  Takes [hlo] and [hhi] ([Z]) which are the low and high fingerprint words from the
  header.
  Takes [hcid] ([Z]) which is the compatibility identifier from the header.
  Takes [i] ([Z]) which is the earliest matching revision index.
*)
Theorem MatchLineageRevision_anti_downgrade :
  forall a h r h' fh ex hlo hhi hcid i,
    subject_pre (a, h) ->
    subject_returns (a, h) (r, h') ->
    H.lookup "fullHeader" a = Some (Memory.Leaf (Core.VBool fh)) ->
    H.lookup "exactRequired" a = Some (Memory.Leaf (Core.VBool ex)) ->
    H.lookup "headerFPLo" a = Some (Memory.WordValue (Words.Word Words.Uint64 hlo)) ->
    H.lookup "headerFPHi" a = Some (Memory.WordValue (Words.Word Words.Uint64 hhi)) ->
    H.lookup "headerCompatID" a = Some (Memory.WordValue (Words.Word Words.Uint64 hcid)) ->
    fh = true ->
    0 <= i < RSE.length
      (Sem.vword h a "compatIDs" (Memory.zero (Memory.Word Words.Uint64))) ->
    hlo = RSE.index (Sem.vword h a "fpLo" (Memory.zero (Memory.Word Words.Uint64))) i ->
    hhi = RSE.index (Sem.vword h a "fpHi" (Memory.zero (Memory.Word Words.Uint64))) i ->
    (forall j, 0 <= j < i ->
      ~ (hlo = RSE.index
           (Sem.vword h a "fpLo" (Memory.zero (Memory.Word Words.Uint64))) j /\
         hhi = RSE.index
           (Sem.vword h a "fpHi" (Memory.zero (Memory.Word Words.Uint64))) j)) ->
    (hcid = RSE.index
       (Sem.vword h a "compatIDs" (Memory.zero (Memory.Word Words.Uint64))) i ->
      Sem.result_int r = i) /\
    (hcid <> RSE.index
       (Sem.vword h a "compatIDs" (Memory.zero (Memory.Word Words.Uint64))) i ->
      Sem.result_int r = -1).
Proof.
  intros args heap results final_heap full_header exact_required header_lo header_hi
    header_cid idx Hpre Hret Hfh Hex Hhlo Hhhi Hhcid Hft Hi Hli Hhi Hmin.
  destruct (proj1 matchLineageRevision.mlr_both args heap results final_heap Hpre Hret)
    as [_ [_ Hlaw]].
  exact (proj1 (Hlaw full_header exact_required header_lo header_hi header_cid
                  Hfh Hex Hhlo Hhhi Hhcid)
           Hft idx Hi Hli Hhi Hmin).
Qed.

(**
  [MatchLineageRevision_anti_downgrade_nonvacuous] exhibits a concrete terminating run
  that satisfies the precondition of [MatchLineageRevision_anti_downgrade].
*)
Theorem MatchLineageRevision_anti_downgrade_nonvacuous : subject_nonvacuous.
Proof.
  exists
    ([("fullHeader", Memory.Leaf (Core.VBool false));
      ("exactRequired", Memory.Leaf (Core.VBool false));
      ("headerFPLo", matchLineageRevision.z64);
      ("headerFPHi", matchLineageRevision.z64);
      ("headerCompatID", matchLineageRevision.z64);
      ("fpLo", Memory.InterfaceValue None);
      ("fpHi", Memory.InterfaceValue None);
      ("compatIDs", Memory.InterfaceValue None)], []),
    ([Memory.Leaf (Core.VInt (-1))], []).
  split; [repeat split | apply (subject_run_sound 100); vm_compute; reflexivity].
Qed.

(**
  [MatchLineageRevision_anti_downgrade_nostuck] proves progress and panic-freedom for
  [MatchLineageRevision] under the anti-downgrade subject precondition.
*)
Theorem MatchLineageRevision_anti_downgrade_nostuck : subject_safe.
Proof. exact matchLineageRevision.MatchLineageRevision_contract_nostuck. Qed.
