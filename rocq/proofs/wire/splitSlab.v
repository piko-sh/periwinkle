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
From RH.Subjects.proofs.wire.splitSlab Require Import
  splitSlab_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [splitSlab_pre] captures the slab byte-slice registration required by [splitSlab].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the section byte slice.
*)
Local Definition splitSlab_pre (args : E.env) (heap : Memory.heap) : Prop :=
  True /\
  Sem.slice_reg heap args "section" /\
  RecordValues.slice_register heap args "section" /\
  Sem.slice_in heap args "section" 0 256.

(**
  [splitSlab_post] states that [splitSlab] rejects sections shorter than [(count + 1) *
  4] bytes and on success partitions the section into [count * 4] offset bytes plus the
  remaining payload bytes after the leading 4-byte zero sentinel.

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds [offsets], [data], and [err].
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition splitSlab_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  ((RSE.length (Sem.hseq heap args "section") < (Sem.int args "count" + 1) * 4)%Z ->
   Sem.result_int_at 2 results <> 0%Z) /\
  (Sem.result_int_at 2 results = 0%Z ->
   (RSE.wrap_u 64%Z (RSE.length (Sem.result_seq_at 0 results))%Z =
    RSE.wrap_u 64%Z (Sem.int args "count") * 4)%Z) /\
  (Sem.result_int_at 2 results = 0%Z ->
   (RSE.wrap_u 64%Z (RSE.length (Sem.result_seq_at 0 results))%Z +
    RSE.wrap_u 64%Z (RSE.length (Sem.result_seq_at 1 results))%Z + 4 =
    RSE.wrap_u 64%Z (RSE.length (Sem.hseq heap args "section"))%Z)%Z).

(**
  [splitSlab_all] discharges contract correctness, panic-freedom, and progress for
  [splitSlab] in a single [EntryHeap] pass.
*)
Local Lemma splitSlab_all :
  EntryHeap.holds body splitSlab_pre splitSlab_post /\
  EntryHeap.never_panics body splitSlab_pre /\
  EntryHeap.never_stuck body splitSlab_pre.
Proof.
  eapply (entry_all_of_vc body splitSlab_pre splitSlab_post
            rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn body exported_entry.
    rh_unpack_pre splitSlab_pre.
    rh_prepare_owned_slice.
    all: rh_note_owned_header.
    all: repeat first [rh_step_slice_entry | rh_step_one | rh_step_alloc].
    all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
              EntryHeap.with_entry];
      split; [rh_values_match_close |];
      unfold splitSlab_post;
      rh_unfold_sem;
      rh_bool_full;
      repeat match goal with
      | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c) |- _ =>
          rewrite (hseq_length_hdr h v b o l c H ltac:(lia) ltac:(lia)) in *
      end;
      rewrite ?hseq_length_nil in *;
      rewrite ?length_frozen, ?length_nil_seq;
      rewrite ?SliceOps.length_segment by lia;
      repeat split;
      intros Hgoal;
      try discriminate Hgoal;
      try lia;
      rewrite !rh_wrap_u64_id by lia;
      lia.
Qed.

(**
  [splitSlab_contract] establishes the full contract for [wire.splitSlab], including
  panic-freedom.
*)
Theorem splitSlab_contract : subject_goal.
Proof.
  destruct splitSlab_all as (Hholds & Hnopanic & _).
  split; [| split; [| split]].
  - intros args heap results finalHeap Hpre Hrun.
    apply rh_decided_guard; [apply Z_lt_dec |].
    exact (proj1 (Hholds args heap results finalHeap Hpre Hrun)).
  - intros args heap results finalHeap Hpre Hrun.
    apply rh_decided_guard; [apply Z.eq_dec |].
    exact (proj1 (proj2 (Hholds args heap results finalHeap Hpre Hrun))).
  - intros args heap results finalHeap Hpre Hrun.
    apply rh_decided_guard; [apply Z.eq_dec |].
    exact (proj2 (proj2 (Hholds args heap results finalHeap Hpre Hrun))).
  - exact Hnopanic.
Qed.

(**
  [splitSlab_contract_nostuck] establishes progress for [wire.splitSlab].
*)
Theorem splitSlab_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 splitSlab_all)).
Qed.
