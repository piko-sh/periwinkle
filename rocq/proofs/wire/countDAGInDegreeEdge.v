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

From Stdlib Require Import ZArith String List Bool Lia.
From RocqHopper.Spec Require Import Triple RSE Tactics.
From RocqHopper.RH Require Import ApiV2Slices.
From Proofs.proofs.lib Require Import EntryHeapAll WireStep GraphVerify.
From RH.Subjects.proofs.wire.countDAGInDegreeEdge Require Import
  countDAGInDegreeEdge_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [count_in_degree_all] discharges contract correctness, panic-freedom, and progress for
  [countDAGInDegreeEdge] in a single [EntryHeap] pass.
*)
Local Lemma count_in_degree_all :
  (goal_0 /\ goal_1) /\ goal_2 /\ nostuck_goal.
Proof.
  match goal with
  | |- ?clauses /\ _ /\ _ =>
      rh_entry_holds_of_term clauses ltac:(fun func pre post =>
        assert (Hboth :
          EntryHeap.holds func pre post /\
          EntryHeap.never_panics func pre /\
          EntryHeap.never_stuck func pre))
  end.
  - eapply (entry_all_of_vc body _ _ rh_specs rh_invariants).
    + exact body_wf.
    + unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
      cbn [GoEffects.program exported_program E.functions].
      split; [| exact I].
      rh_open_entry_fn body exported_entry.
      cbn [GoEffects.spec_pre GoEffects.Spec GoSlices.HSpec
           EntryHeap.with_entry GoEffects.with_entry] in *.
      repeat match goal with
      | Hpair : _ /\ _ |- _ => destruct Hpair
      end.
      rh_unfold_sem.
      rh_prepare_owned_slice.
      all: try (exfalso;
                rewrite ?hseq_length_nil in *;
                rewrite !rh_wrap_u64_id in * by lia;
                lia).
      repeat match goal with
      | Hhdr : SliceOps.hdr_opt ?val = Some (?base, ?off, ?len, ?cap) |- _ =>
          rewrite (hseq_length_hdr h val base off len cap Hhdr ltac:(lia) ltac:(lia)) in *
      end.
      rewrite !rh_wrap_u64_id in * by lia.
      rh_note_owned_header.
      all: repeat first [rh_step_slice_entry | rh_step_one | rh_step_alloc].
      all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
                EntryHeap.with_entry].
      all: split; [rh_values_match_close |].
      all: rh_unfold_sem.
      all: rh_bool_full.
      all: split.
      all: try (intros [[? ?] ?]; lia).
      all: first [left; lia | right; split; [reflexivity |]].
      all: first [left; left; lia | left; right; split; lia | right; repeat split; lia].
  - destruct Hboth as (Hcontract & Hnopanic & Hnostuck).
    split; [| split; [exact Hnopanic | exact Hnostuck]].
    rh_project_entry_combined Hcontract.
Qed.

(**
  [countDAGInDegreeEdge_forward_acyclic] connects the same-section edge discipline
  enforced by [countDAGInDegreeEdge] to [GraphVerify.forward_only_acyclic]: any
  same-section graph whose edges satisfy [source < target] is acyclic.

  Takes [node_count] ([nat]) which is the number of nodes in the section.
  Takes [edges] ([nat -> list nat]) which is the accepted adjacency list.
*)
Lemma countDAGInDegreeEdge_forward_acyclic
    (node_count : nat)
    (edges : nat -> list nat) :
  (forall (source target : nat), In target (edges source) -> (source < target)%nat) ->
  acyclic node_count edges.
Proof.
  intros Hforward.
  apply (forward_only_acyclic node_count edges).
  intros source target _ Hin.
  exact (Hforward source target Hin).
Qed.

(**
  [countDAGInDegreeEdge_contract] establishes the full contract for
  [wire.countDAGInDegreeEdge], including panic-freedom.
*)
Theorem countDAGInDegreeEdge_contract : subject_goal.
Proof.
  destruct count_in_degree_all as ((Hcycle_rejected & Hforward_accepted) & Hnopanic & _).
  unfold subject_goal.
  tauto.
Qed.

(**
  [countDAGInDegreeEdge_contract_nostuck] establishes progress for
  [wire.countDAGInDegreeEdge].
*)
Theorem countDAGInDegreeEdge_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 count_in_degree_all)).
Qed.
