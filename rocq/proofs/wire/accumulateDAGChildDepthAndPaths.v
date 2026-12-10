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
From RH.Subjects.proofs.wire.accumulateDAGChildDepthAndPaths Require Import
  accumulateDAGChildDepthAndPaths_contract_subject.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [accumulate_dag_child_all] discharges child depth maximisation, overflow-free path
  accumulation via [GraphVerify.dag_paths_accumulate_no_overflow], panic-freedom, and
  progress for [accumulateDAGChildDepthAndPaths].
*)
Local Lemma accumulate_dag_child_all :
  (goal_0 /\ goal_1) /\ goal_2 /\ nostuck_goal.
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
      | |- _ -> _ => intro
      | Hsum_bound : ?sum <= ?cap, Hfit : ?child <= ?cap - ?sum |- _ =>
          pose proof
            (dag_paths_accumulate_no_overflow sum child cap
               ltac:(lia) ltac:(lia) Hfit);
          clear Hfit
      end.
      all: try congruence.
      all: try lia.
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [| split; [exact Hnopanic | exact Hnostuck]].
    rh_project_from_combined Hcontract.
Qed.

(**
  [accumulateDAGChildDepthAndPaths_contract] proves that
  [accumulateDAGChildDepthAndPaths] rejects path bombs with [ErrCycleOrDAGBomb],
  computes exact max child depth and bounded path sums without overflow, and never
  panics.
*)
Theorem accumulateDAGChildDepthAndPaths_contract : subject_goal.
Proof.
  destruct accumulate_dag_child_all as ((Hpath_bomb & Hdepth_paths) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [accumulateDAGChildDepthAndPaths_contract_nostuck] proves progress for
  [accumulateDAGChildDepthAndPaths] on all inputs with [sumPaths <= maxPaths].
*)
Theorem accumulateDAGChildDepthAndPaths_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 accumulate_dag_child_all)).
Qed.
