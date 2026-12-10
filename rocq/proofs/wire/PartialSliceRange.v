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
From RH.Subjects.proofs.wire.PartialSliceRange Require Import
  PartialSliceRange_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [partialSliceRange_pre] captures the byte-slice registration and section flag bounds
  required by [PartialSliceRange].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the 8-byte slice header bytes.
*)
Local Definition partialSliceRange_pre (args : E.env) (heap : Memory.heap) : Prop :=
  True /\
  (0 <= Sem.int args "targetMeta.Flags" < 256)%Z /\
  Sem.slice_reg heap args "raw8" /\
  RecordValues.slice_register heap args "raw8" /\
  Sem.slice_in heap args "raw8" 0 256.

(**
  [partialSliceRange_post] combines the truncation, zero-on-failure, canonical-empty,
  and in-bounds range clauses of [PartialSliceRange].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds [start], [count], and [ok].
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition partialSliceRange_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  ((RSE.length (Sem.hseq heap args "raw8") < 8)%Z ->
   ~ Sem.result_bool_at 2 results = true) /\
  (~ Sem.result_bool_at 2 results = true ->
   (Sem.result_int_at 0 results = 0)%Z /\ (Sem.result_int_at 1 results = 0)%Z) /\
  (Sem.result_bool_at 2 results = true /\ (Sem.result_int_at 1 results = 0)%Z ->
   (Sem.result_int_at 0 results = 0)%Z) /\
  (Sem.result_bool_at 2 results = true /\ (Sem.result_int_at 1 results > 0)%Z ->
   Sem.bool args "targetMeta.Present" = true /\
   (RSE.wrap_u 64%Z (Sem.result_int_at 0 results) +
    RSE.wrap_u 64%Z (Sem.result_int_at 1 results) <=
    RSE.wrap_u 64%Z (Sem.int args "targetMeta.Count"))%Z).

(**
  [partialSliceRange_all] discharges contract correctness, panic-freedom, and progress
  for [PartialSliceRange] in a single [EntryHeap] pass.
*)
Local Lemma partialSliceRange_all :
  EntryHeap.holds body partialSliceRange_pre partialSliceRange_post /\
  EntryHeap.never_panics body partialSliceRange_pre /\
  EntryHeap.never_stuck body partialSliceRange_pre.
Proof.
  eapply (entry_all_of_vc body partialSliceRange_pre partialSliceRange_post
            rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn body exported_entry.
    rh_unpack_pre partialSliceRange_pre.
    rh_split_slice_reg.
    all: repeat first [rh_step_one | rh_step_alloc].
    all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
              EntryHeap.with_entry];
      split; [rh_values_match_close |];
      unfold partialSliceRange_post;
      rh_unfold_sem;
      rh_bool_full;
      unfold Words.of_Z, SliceOps.elements in *;
      cbn [Words.value_integer SliceOps.blk SliceOps.off
           SliceOps.len SliceOps.cap Z.to_nat] in *;
      repeat match goal with
      | |- context [SliceOps.contents (_ ++ [_])%list (Some _)] =>
          rewrite contents_app_non_array by reflexivity
      | H : context [SliceOps.contents (_ ++ [_])%list (Some _)] |- _ =>
          rewrite contents_app_non_array in H by reflexivity
      end;
      rh_step_bounds;
      rewrite ?rh_normalize_uint32_id in * by lia;
      rewrite ?rh_normalize_uint64_id in * by lia;
      repeat match goal with
      | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c) |- _ =>
          rewrite (hseq_length_hdr h v b o l c H ltac:(lia) ltac:(lia)) in *
      end;
      rewrite ?hseq_length_nil in *;
      split;
      [ intros Hshort Htrue; discriminate Htrue || lia
      | split;
        [ intros HnotOk;
          split;
          try (exfalso; apply HnotOk; reflexivity);
          lia
        | split;
          [ intros [Hok Hc0];
            try discriminate Hok;
            lia
          | intros [Hok Hpos];
            first
            [ discriminate Hok
            | lia
            | split;
              [ assumption
              | rewrite !rh_wrap_u64_id by lia;
                lia ] ] ] ] ].
Qed.

(**
  [PartialSliceRange_contract] establishes the full contract for
  [wire.PartialSliceRange], including panic-freedom.
*)
Theorem PartialSliceRange_contract : subject_goal.
Proof.
  destruct partialSliceRange_all as (Hholds & Hnopanic & _).
  split; [| split; [| split; [| split]]].
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (Hholds args heap results finalHeap Hpre Hrun)).
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (proj2 (Hholds args heap results finalHeap Hpre Hrun))).
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (proj2 (proj2 (Hholds args heap results finalHeap Hpre Hrun)))).
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj2 (proj2 (proj2 (Hholds args heap results finalHeap Hpre Hrun)))).
  - exact Hnopanic.
Qed.

(**
  [PartialSliceRange_contract_nostuck] establishes progress for
  [wire.PartialSliceRange].
*)
Theorem PartialSliceRange_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 partialSliceRange_all)).
Qed.
