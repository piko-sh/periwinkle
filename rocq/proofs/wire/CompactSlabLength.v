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

From Stdlib Require Import ZArith String Bool Lia.
From RocqHopper.RH Require Import ApiV2Slices.
From Proofs.proofs.lib Require Import EntryHeapAll.
From RH.Subjects.proofs.wire.CompactSlabLength Require Import
  CompactSlabLength_contract_subject.
Open Scope string_scope. Open Scope Z_scope.

(**
  [compact_specs] supplies the callee contracts for [UseOffsets16], [SlabLength16], and
  [SlabLength] used to discharge [CompactSlabLength].
*)
Local Definition compact_specs : string -> Sem.spec := fun callee_name =>
  if String.eqb callee_name "UseOffsets16" then
    Sem.Spec (fun _ => True)
      (fun args results =>
        Sem.result_bool results = true <-> Sem.int args "dataLength" <= 65535)
  else if String.eqb callee_name "SlabLength16" then
    Sem.Spec (fun _ => True) (fun args results =>
      Sem.int args "count" < 9223372036854775807 /\
      Sem.int args "dataLength" <=
        18446744073709551615 - (Sem.int args "count" + 1) * 2 ->
      Sem.result_int results =
        (Sem.int args "count" + 1) * 2 + Sem.int args "dataLength")
  else if String.eqb callee_name "SlabLength" then
    Sem.Spec (fun _ => True) (fun args results =>
      Sem.int args "count" < 4611686018427387903 /\
      Sem.int args "dataLength" <=
        18446744073709551615 - (Sem.int args "count" + 1) * 4 ->
      Sem.result_int results =
        (Sem.int args "count" + 1) * 4 + Sem.int args "dataLength")
  else Sem.no_spec.

(**
  [compact_all] discharges offset-width selection, byte-length computation,
  panic-freedom, and progress for [CompactSlabLength] in a single pass.
*)
Local Lemma compact_all :
  (goal_0 /\ goal_1 /\ goal_2 /\ goal_3) /\ goal_4 /\ nostuck_goal.
Proof.
  assert (Hboth :
    Triple.holds GoEffectsExt.returns_x3 body (fun _ => True)
      (fun args results =>
        (Sem.int args "dataLength" <= 65535 -> Sem.result_int_at 1 results = 1) /\
        (Sem.int args "dataLength" > 65535 -> Sem.result_int_at 1 results = 0) /\
        ((Sem.int args "dataLength" <= 65535 /\
          Sem.int args "count" < 9223372036854775807) /\
          Sem.int args "dataLength" <=
            18446744073709551615 - (Sem.int args "count" + 1) * 2 ->
          Sem.result_int_at 0 results =
            (Sem.int args "count" + 1) * 2 + Sem.int args "dataLength") /\
        ((Sem.int args "dataLength" > 65535 /\
          Sem.int args "count" < 4611686018427387903) /\
          Sem.int args "dataLength" <=
            18446744073709551615 - (Sem.int args "count" + 1) * 4 ->
          Sem.result_int_at 0 results =
            (Sem.int args "count" + 1) * 4 + Sem.int args "dataLength")) /\
    GoEffectsExt.never_panics_x3 body (fun _ => True) /\
    GoEffectsExt.never_stuck_x3 body (fun _ => True)).
  - apply (x3_all_of_vc body _ _ compact_specs rh_invariants);
      [vm_compute; reflexivity |].
    cbn -[GoEffectsExt.wp Core.normalize64 Words.normalize
          Z.shiftl Z.shiftr Z.land Z.lor Z.lxor Z.ldiff Z.lnot];
      rh_fx_unfold_vc;
      autounfold with rh_unfold in *;
      rh_fx_reduce_vc;
      repeat (rh_fx_step_lean_with rh_fx_strings3);
      rh_subject_vc_clean.
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [| split; [exact Hnopanic | exact Hnostuck]].
    rh_project_from_combined Hcontract.
Qed.

(**
  [CompactSlabLength_contract] proves the compact-slab length selection and
  panic-freedom contract for [CompactSlabLength].
*)
Theorem CompactSlabLength_contract : subject_goal.
Proof.
  destruct compact_all as
    ((Hflag16 & Hflag32 & Hlen16 & Hlen32) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [CompactSlabLength_contract_nostuck] proves progress for [CompactSlabLength] on all
  inputs.
*)
Theorem CompactSlabLength_contract_nostuck : nostuck_goal.
Proof. exact (proj2 (proj2 compact_all)). Qed.
