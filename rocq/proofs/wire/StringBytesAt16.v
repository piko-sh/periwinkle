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
From RH.Subjects.proofs.wire.StringBytesAt16 Require Import
  StringBytesAt16_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [stringBytesAt16_pre] captures the slab byte-slice registration required by
  [StringBytesAt16].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the 16-bit string slab bytes.
*)
Local Definition stringBytesAt16_pre (args : E.env) (heap : Memory.heap) : Prop :=
  True /\
  Sem.slice_reg heap args "section" /\
  RecordValues.slice_register heap args "section" /\
  Sem.slice_in heap args "section" 0 256.

(**
  [stringBytesAt16_post] states that [StringBytesAt16] always returns a capacity-clamped
  slice, accepts zero as an empty string, and rejects out-of-range references.

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds the returned slice and validity
  flag.
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition stringBytesAt16_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  (RSE.capacity (Sem.result_seq_at 0 results) =
   RSE.length (Sem.result_seq_at 0 results))%Z /\
  ((Sem.int args "reference" = 0)%Z ->
   (RSE.length (Sem.result_seq_at 0 results) = 0)%Z /\
   Sem.result_bool_at 1 results = true) /\
  ((Sem.int args "reference" > Sem.int args "count")%Z ->
   (RSE.length (Sem.result_seq_at 0 results) = 0)%Z /\
   ~ Sem.result_bool_at 1 results = true).

(**
  [stringBytesAt16_all] discharges contract correctness, panic-freedom, and progress for
  [StringBytesAt16] in a single [EntryHeap] pass.
*)
Local Lemma stringBytesAt16_all :
  EntryHeap.holds body stringBytesAt16_pre stringBytesAt16_post /\
  EntryHeap.never_panics body stringBytesAt16_pre /\
  EntryHeap.never_stuck body stringBytesAt16_pre.
Proof.
  eapply (entry_all_of_vc body stringBytesAt16_pre stringBytesAt16_post
            rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn body exported_entry.
    rh_unpack_pre stringBytesAt16_pre.
    rh_split_slice_reg.
    all: repeat (rh_step_one;
                 try match goal with
                 | H : context [Words.normalize Words.Uint32 (?x - 1)] |- _ =>
                     rewrite (norm_u32_sub1 x ltac:(lia)) in *;
                     destruct (Z.eqb_spec x 0);
                     try rh_step_prune
                 end).
    all: try (exfalso;
              repeat match goal with
              | H : context [Words.normalize Words.Uint32 (?x - 1)] |- _ =>
                  rewrite (norm_u32_sub1 x ltac:(lia)) in H;
                  destruct (Z.eqb_spec x 0)
              end;
              rh_bool_full;
              rh_step_bounds;
              lia).
    all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
              EntryHeap.with_entry];
      split; [rh_values_match_close |];
      unfold stringBytesAt16_post;
      rh_unfold_sem;
      rh_bool_full;
      repeat match goal with
      | H : context [Words.normalize Words.Uint32 (?x - 1)] |- _ =>
          rewrite (norm_u32_sub1 x ltac:(lia)) in H;
          destruct (Z.eqb_spec x 0)
      end;
      try lia;
      rewrite ?length_frozen, ?capacity_frozen, ?length_nil_seq, ?capacity_nil_seq;
      rewrite ?SliceOps.length_segment by lia;
      repeat split;
      try (intros Hgoal;
           rh_bool_full;
           try discriminate;
           repeat split;
           try reflexivity;
           lia);
      lia.
Qed.

(**
  [StringBytesAt16_contract] establishes the full contract for [wire.StringBytesAt16],
  including panic-freedom.
*)
Theorem StringBytesAt16_contract : subject_goal.
Proof.
  destruct stringBytesAt16_all as (Hholds & Hnopanic & _).
  split; [| split; [| split]].
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (Hholds args heap results finalHeap Hpre Hrun)).
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (proj2 (Hholds args heap results finalHeap Hpre Hrun))).
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj2 (proj2 (Hholds args heap results finalHeap Hpre Hrun))).
  - exact Hnopanic.
Qed.

(**
  [StringBytesAt16_contract_nostuck] establishes progress for [wire.StringBytesAt16].
*)
Theorem StringBytesAt16_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 stringBytesAt16_all)).
Qed.
