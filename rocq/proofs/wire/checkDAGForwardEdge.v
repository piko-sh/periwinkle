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
From RH.Subjects.proofs.wire.checkDAGForwardEdge Require Import
  checkDAGForwardEdge_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [forward_edge_all] discharges strict forward ordering, cycle rejection, panic-freedom,
  and progress for [checkDAGForwardEdge].
*)
Local Lemma forward_edge_all : (goal_0 /\ goal_1) /\ goal_2 /\ nostuck_goal.
Proof.
  match goal with
  | |- ?clauses /\ _ /\ _ =>
      rh_triple_of_term clauses ltac:(fun ret func pre post =>
        assert (Hboth :
          Triple.holds ret func pre post /\
          GoEffects.never_panics func pre /\
          GoEffects.never_stuck func pre))
  end.
  - apply (fx0_all_of_vc body _ _ rh_specs rh_invariants).
    + vm_compute.
      reflexivity.
    + rh_slices_vc_step.
      all: repeat match goal with
      | |- _ /\ _ => split
      | |- _ <-> _ => split; intro
      | |- _ -> _ => intro
      end.
      all: try congruence.
      all: try lia.
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [| split; [exact Hnopanic | exact Hnostuck]].
    rh_project_from_combined Hcontract.
Qed.

(**
  [checkDAGForwardEdge_contract] proves that [checkDAGForwardEdge] accepts an edge if
  and only if [target > currentNode], rejecting cycles with [ErrCycleOrDAGBomb] and
  never panicking.
*)
Theorem checkDAGForwardEdge_contract : subject_goal.
Proof.
  destruct forward_edge_all as ((Hforward_accepted & Hcycle_rejected) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [checkDAGForwardEdge_contract_nostuck] proves progress for [checkDAGForwardEdge] on
  all inputs.
*)
Theorem checkDAGForwardEdge_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 forward_edge_all)).
Qed.

(**
  [checkDAGForwardEdge_implies_acyclic] bridges the runtime forward-edge check to
  [GraphVerify.forward_only_acyclic]: any [nodeCount]-vertex graph where every edge
  satisfies [target > currentNode] is acyclic.

  Takes [nodeCount] ([nat]) which is the number of DAG vertices.
  Takes [adjacency] ([nat -> list nat]) which lists outgoing edges per vertex.
*)
Theorem checkDAGForwardEdge_implies_acyclic :
  forall (nodeCount : nat) (adjacency : nat -> list nat),
    (forall source target,
      (source < nodeCount)%nat ->
      edge adjacency source target ->
      Z.of_nat target > Z.of_nat source) ->
    acyclic nodeCount adjacency.
Proof.
  intros nodeCount adjacency Hfwd.
  apply forward_only_acyclic.
  intros source target Hsrc Hedge.
  specialize (Hfwd source target Hsrc Hedge).
  lia.
Qed.
