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
From RH.Subjects.proofs.wire.treeNodeIndex32 Require Import
  treeNodeIndex32_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [tree_node_index32_all] discharges saturating 32-bit narrowing, panic-freedom, and
  progress for [treeNodeIndex32].
*)
Local Lemma tree_node_index32_all : (goal_0 /\ goal_1) /\ goal_2 /\ nostuck_goal.
Proof.
  assert (Hboth :
    Triple.holds Sem.returns body
      (fun _ => True)
      (fun args res =>
        (Sem.int args "nodeIndex" <= 4294967295 ->
          RSE.wrap_u 64 (Sem.result_int res) = Sem.int args "nodeIndex") /\
        (Sem.int args "nodeIndex" > 4294967295 ->
          Sem.result_int res = 4294967295)) /\
    GoEffects.never_panics body (fun _ => True) /\
    GoEffects.never_stuck body (fun _ => True)).
  - apply (fx0_all_of_vc body _ _ rh_specs rh_invariants).
    + vm_compute.
      reflexivity.
    + rh_slices_vc_step.
      all: unfold RSE.wrap_u, RSE.modulus in *.
      all: change (2 ^ 64) with 18446744073709551616 in *.
      all: repeat match goal with
      | |- _ /\ _ => split
      | |- _ -> _ => intro
      | |- context [?value mod 18446744073709551616] =>
          rewrite (Z.mod_small value 18446744073709551616) by lia
      end.
      all: try lia.
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [| split; [exact Hnopanic | exact Hnostuck]].
    rh_project_from_combined Hcontract.
Qed.

(**
  [treeNodeIndex32_contract] proves that [treeNodeIndex32] preserves node indices up to
  [math.MaxUint32] and saturates above it without panicking.
*)
Theorem treeNodeIndex32_contract : subject_goal.
Proof.
  destruct tree_node_index32_all as ((Hpreserves & Hsaturates) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [treeNodeIndex32_contract_nostuck] proves progress for [treeNodeIndex32] on all
  inputs.
*)
Theorem treeNodeIndex32_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 tree_node_index32_all)).
Qed.
