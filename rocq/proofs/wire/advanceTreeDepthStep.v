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
From Proofs.proofs.lib Require Import EntryHeapAll GraphVerify.
From RH.Subjects.proofs.wire.advanceTreeDepthStep Require Import
  advanceTreeDepthStep_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [advance_tree_depth_all] discharges compatible empty-level preservation, overflow-free
  BFS depth advancement connected to [GraphVerify.bfs_depth_step_sound], panic-freedom,
  and progress for [advanceTreeDepthStep].
*)
Local Lemma advance_tree_depth_all :
  (goal_0 /\ goal_1) /\ goal_2 /\ nostuck_goal.
Proof.
  assert (Hboth :
    Triple.holds Sem.returns body
      (fun args => True /\ Sem.int args "depth" <= Sem.int args "maxDepth")
      (fun args res =>
        (~ Sem.bool args "strict" = true /\
         Sem.int args "internalCursor" <= Sem.int args "nodeIndex" ->
          Sem.result_int_at 0 res = Sem.int args "depth" /\
          Sem.result_int_at 1 res = 0) /\
        (Sem.result_int_at 1 res = 0 ->
          Sem.result_int_at 0 res <= Sem.int args "maxDepth" /\
          Sem.result_int_at 0 res >= Sem.int args "depth")) /\
    GoEffects.never_panics body
      (fun args => True /\ Sem.int args "depth" <= Sem.int args "maxDepth") /\
    GoEffects.never_stuck body
      (fun args => True /\ Sem.int args "depth" <= Sem.int args "maxDepth")).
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
  [advanceTreeDepthStep_contract] proves that [advanceTreeDepthStep] keeps depth
  unchanged on compatible gaps, enforces [maxDepth] without overflow, and never panics.
*)
Theorem advanceTreeDepthStep_contract : subject_goal.
Proof.
  destruct advance_tree_depth_all as ((Hgap_unchanged & Hdepth_bound) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [advanceTreeDepthStep_contract_nostuck] proves progress for [advanceTreeDepthStep] on
  all inputs with [depth <= maxDepth].
*)
Theorem advanceTreeDepthStep_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 advance_tree_depth_all)).
Qed.
