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
From RH.Subjects.proofs.wire.checkSlabDataCovered Require Import
  checkSlabDataCovered_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [slab_data_covered_all] discharges exact slab coverage checking, panic-freedom, and
  progress for [checkSlabDataCovered].
*)
Local Lemma slab_data_covered_all : goal_0 /\ goal_1 /\ nostuck_goal.
Proof.
  assert (Hboth :
    Triple.holds Sem.returns body
      (fun _ => True)
      (fun args res =>
        Sem.result_int res = 0 <-> Sem.int args "end" = Sem.int args "dataLength") /\
    GoEffects.never_panics body (fun _ => True) /\
    GoEffects.never_stuck body (fun _ => True)).
  - apply (fx0_all_of_vc body _ _ rh_specs rh_invariants).
    + vm_compute.
      reflexivity.
    + rh_slices_vc_step.
      all: split; intro.
      all: try congruence.
      all: try lia.
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [exact Hcontract | split; [exact Hnopanic | exact Hnostuck]].
Qed.

(**
  [checkSlabDataCovered_contract] proves that [checkSlabDataCovered] returns [nil] if
  and only if the final offset equals [dataLength].
*)
Theorem checkSlabDataCovered_contract : subject_goal.
Proof.
  destruct slab_data_covered_all as (Hcoverage_exact & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [checkSlabDataCovered_contract_nostuck] proves progress for [checkSlabDataCovered] on
  all inputs.
*)
Theorem checkSlabDataCovered_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 slab_data_covered_all)).
Qed.
