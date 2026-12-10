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
From Proofs.proofs.lib Require Import EntryHeapAll WireStep.
From RH.Subjects.proofs.wire.sectionSliceBytes Require Import
  sectionSliceBytes_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [sectionSlice_pre] captures the frame byte-slice registration and section flag bounds
  required by [sectionSliceBytes].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the frame byte slice.
*)
Local Definition sectionSlice_pre (args : E.env) (heap : Memory.heap) : Prop :=
  True /\
  (0 <= Sem.int args "meta.Flags" < 256)%Z /\
  Sem.slice_reg heap args "buffer" /\
  RecordValues.slice_register heap args "buffer" /\
  Sem.slice_in heap args "buffer" 0 256.

(**
  [sectionSlice_post] states that [sectionSliceBytes] returns an empty slice on failure
  and a slice of length [meta.ByteLength] on success.

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds the section slice and success
  flag.
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition sectionSlice_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  (~ Sem.result_bool_at 1 results = true ->
   (RSE.length (Sem.result_seq_at 0 results) = 0)%Z) /\
  (Sem.result_bool_at 1 results = true ->
   (RSE.wrap_u 64%Z (RSE.length (Sem.result_seq_at 0 results))%Z =
    RSE.wrap_u 64%Z (Sem.int args "meta.ByteLength"))%Z).

(**
  [sectionSlice_all] discharges contract correctness, panic-freedom, and progress for
  [sectionSliceBytes] in a single [EntryHeap] pass.
*)
Local Lemma sectionSlice_all :
  EntryHeap.holds body sectionSlice_pre sectionSlice_post /\
  EntryHeap.never_panics body sectionSlice_pre /\
  EntryHeap.never_stuck body sectionSlice_pre.
Proof.
  eapply (entry_all_of_vc body sectionSlice_pre sectionSlice_post
            rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn body exported_entry.
    rh_unpack_pre sectionSlice_pre.
    rh_split_slice_reg.
    all: repeat first [rh_step_one | rh_step_alloc].
    all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
              EntryHeap.with_entry];
      split; [rh_values_match_close |];
      unfold sectionSlice_post;
      rh_unfold_sem;
      rh_bool_full;
      rewrite ?length_frozen, ?length_nil_seq;
      repeat match goal with
      | |- context [SliceOps.contents (_ ++ [_])%list (Some _)] =>
          rewrite contents_app_non_array by reflexivity
      end;
      rewrite ?SliceOps.length_segment by lia;
      split;
      intros Hgoal;
      try contradiction;
      try discriminate Hgoal;
      try reflexivity;
      try (rewrite !rh_wrap_u64_id by lia);
      lia.
Qed.

(**
  [sectionSliceBytes_contract] establishes the full contract for
  [wire.sectionSliceBytes], including panic-freedom.
*)
Theorem sectionSliceBytes_contract : subject_goal.
Proof.
  destruct sectionSlice_all as (Hholds & Hnopanic & _).
  split; [| split].
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (Hholds args heap results finalHeap Hpre Hrun)).
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj2 (Hholds args heap results finalHeap Hpre Hrun)).
  - exact Hnopanic.
Qed.

(**
  [sectionSliceBytes_contract_nostuck] establishes progress for
  [wire.sectionSliceBytes].
*)
Theorem sectionSliceBytes_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 sectionSlice_all)).
Qed.
