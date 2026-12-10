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
From RH.Subjects.proofs.wire.validateSharedRef Require Import
  validateSharedRef_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [validate_shared_ref_all] discharges optionality, bounds checking, panic-freedom, and
  progress for [validateSharedRef].
*)
Local Lemma validate_shared_ref_all :
  (goal_0 /\ goal_1 /\ goal_2) /\ goal_3 /\ nostuck_goal.
Proof.
  assert (Hboth :
    Triple.holds Sem.returns body
      (fun _ => True)
      (fun args res =>
        (Sem.int args "reference" = 0 /\ Sem.bool args "optional" = true ->
          ~ Sem.result_bool_at 0 res = true /\ Sem.result_int_at 1 res = 0) /\
        (Sem.int args "reference" = 0 /\ ~ Sem.bool args "optional" = true ->
          ~ Sem.result_bool_at 0 res = true /\ Sem.result_int_at 1 res <> 0) /\
        (Sem.int args "reference" > Sem.int args "targetCount" ->
          ~ Sem.result_bool_at 0 res = true /\ Sem.result_int_at 1 res <> 0)) /\
    GoEffects.never_panics body (fun _ => True) /\
    GoEffects.never_stuck body (fun _ => True)).
  - apply (fx0_all_of_vc body _ _ rh_specs rh_invariants).
    + vm_compute.
      reflexivity.
    + rh_slices_vc_step.
      all: repeat match goal with
      | |- _ /\ _ => split
      | |- _ -> _ => intro
      | H : _ /\ _ |- _ => destruct H
      | H : ?flag = true |- _ => is_var flag; subst flag
      | H : ?flag = false |- _ => is_var flag; subst flag
      end.
      all: try congruence.
      all: try lia.
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [| split; [exact Hnopanic | exact Hnostuck]].
    rh_project_from_combined Hcontract.
Qed.

(**
  [validateSharedRef_contract] proves that [validateSharedRef] handles zero
  optional/required references and out-of-bounds references without cursor advancement
  or panics.
*)
Theorem validateSharedRef_contract : subject_goal.
Proof.
  destruct validate_shared_ref_all as
    ((Hoptional_zero & Hrequired_zero & Hout_of_bounds) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [validateSharedRef_contract_nostuck] proves progress for [validateSharedRef] on all
  inputs.
*)
Theorem validateSharedRef_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 validate_shared_ref_all)).
Qed.
