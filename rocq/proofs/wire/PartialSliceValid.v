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
From RH.Subjects.proofs.wire.PartialSliceValid Require Import
  PartialSliceValid_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [partialSliceValid_pre] captures the [SectionMeta] slice registration and slot bounds
  required by [PartialSliceValid].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the section metadata slice.
*)
Local Definition partialSliceValid_pre (args : E.env) (heap : Memory.heap) : Prop :=
  True /\
  (0 <= Sem.int args "slot" < 65536)%Z /\
  Sem.vslice_reg heap args "sections" /\
  EntryHeap.value_slice heap args "sections"
    (Memory.zero
       (Memory.Struct
          [("Offset", Memory.Word Words.Uint32);
           ("ByteLength", Memory.Word Words.Uint32);
           ("Count", Memory.Word Words.Uint32);
           ("Stride", Memory.Word Words.Uint32);
           ("Present", Memory.Scalar Core.TBool);
           ("Flags", Memory.Scalar Core.TInt)])).

(**
  [partialSliceValid_post] combines the canonical-empty, missing-slot rejection, and
  non-overflowing range clauses of [PartialSliceValid].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds the boolean result.
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition partialSliceValid_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  ((Sem.int args "count" = 0)%Z ->
   Sem.result_bool results = true <-> (Sem.int args "start" = 0)%Z) /\
  ((Sem.int args "count" > 0)%Z /\ ~ Sem.bool args "slotOK" = true ->
   ~ Sem.result_bool results = true) /\
  (Sem.result_bool results = true /\ (Sem.int args "count" > 0)%Z ->
   ((Sem.bool args "slotOK" = true /\
     (RSE.wrap_s 64%Z (Sem.int args "slot") <
      RSE.length (Sem.vseq args "sections"))%Z) /\
    Z.eqb
      (RSE.index
         (Sem.vfield heap args "sections" "Present" (Memory.zero (Memory.Scalar Core.TBool)))
         (Sem.int args "slot"))
      1%Z = true) /\
   (RSE.wrap_u 64%Z (Sem.int args "start") + RSE.wrap_u 64%Z (Sem.int args "count") <=
    RSE.wrap_u 64%Z
      (RSE.index
         (Sem.vfield heap args "sections" "Count" (Memory.zero (Memory.Word Words.Uint32)))
         (Sem.int args "slot"))%Z)%Z).

(**
  [partialSliceValid_all] discharges contract correctness, panic-freedom, and progress
  for [PartialSliceValid] in a single [EntryHeap] pass.
*)
Local Lemma partialSliceValid_all :
  EntryHeap.holds body partialSliceValid_pre partialSliceValid_post /\
  EntryHeap.never_panics body partialSliceValid_pre /\
  EntryHeap.never_stuck body partialSliceValid_pre.
Proof.
  eapply (entry_all_of_vc body partialSliceValid_pre partialSliceValid_post
            rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn body exported_entry.
    rh_unpack_pre partialSliceValid_pre.
    rh_split_vslice_reg.
    all: repeat first [rh_step_one | rh_step_alloc].
    all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
              EntryHeap.with_entry];
      split; [rh_values_match_close |];
      unfold partialSliceValid_post;
      rh_unfold_sem;
      rh_bool_full;
      split; [| split].
    all: try (intros Hc0;
              split;
              intros Hgoal;
              rh_bool_full;
              try discriminate Hgoal;
              lia).
    all: try (intros [Hpos Hbad] Hret;
              try discriminate Hret;
              try contradiction;
              lia).
    all: intros [Hret Hpos];
      try discriminate Hret;
      rh_bool_full;
      try lia.
    all: repeat match goal with
      | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c) |- _ =>
          rewrite (vseq_length_hdr v b o l c H);
          rewrite (vfield_index_hdr h v b o l c "Present" _ _ H) by lia;
          rewrite (vfield_index_hdr h v b o l c "Count" _ _ H) by lia
      end;
      rewrite ?rh_wrap_s64_id by lia;
      cbn [SliceOps.conform SliceOps.num_of Memory.zero];
      rewrite ?SliceOps.conform_bool_eq, ?SliceOps.conform_word_eq;
      cbn [SliceOps.num_of Words.value_integer];
      unfold Words.of_Z;
      assert (Hz0 : Words.normalize Words.Uint32 0 = 0) by reflexivity;
      rewrite ?Hz0;
      clear Hz0;
      repeat match goal with
      | H : SliceOps.cbool _ ?x = true |- context [SliceOps.cbool _ ?x] => rewrite H
      end;
      try match goal with
      | |- context [SliceOps.cword (Words.Word Words.Uint32 0) ?x] =>
          destruct (cword_u32_bounds x) as (_ & _ & HcwordBounds)
      end;
      try (rewrite rh_normalize_uint64_id in Hret by lia);
      rewrite ?rh_wrap_u64_id by lia;
      repeat split;
      try assumption;
      try reflexivity;
      lia.
Qed.

(**
  [PartialSliceValid_contract] establishes the full contract for
  [wire.PartialSliceValid], including panic-freedom.
*)
Theorem PartialSliceValid_contract : subject_goal.
Proof.
  destruct partialSliceValid_all as (Hholds & Hnopanic & _).
  split; [| split; [| split]].
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (Hholds args heap results finalHeap Hpre Hrun)).
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (proj2 (Hholds args heap results finalHeap Hpre Hrun))).
  - intros args heap results finalHeap Hpre Hrun.
    intros Hret.
    pose proof ((proj2 (proj2 (Hholds args heap results finalHeap Hpre Hrun))) Hret) as Hvalid.
    pose proof (proj1 (proj2 Hpre)) as Hslot.
    assert (Hlength : forall name zero,
      RSE.length (Sem.vfield heap args "sections" name zero) =
      RSE.length (Sem.vseq args "sections")).
    { intros name zero.
      unfold Sem.vfield, Sem.vseq, Sem.vfield_of, Sem.vseq_of, RSE.length.
      destruct (H.lookup "sections" args); [| reflexivity].
      cbn [RSE.elems]. rewrite SliceOps.length_vfield_elems, repeat_length.
      reflexivity. }
    rewrite !Hlength.
    rewrite rh_wrap_s64_id in Hvalid |- * by lia.
    destruct Hvalid as [[[Hok Hindex] Hpresent] Hcount].
    repeat split; assumption || lia.
  - exact Hnopanic.
Qed.

(**
  [PartialSliceValid_contract_nostuck] establishes progress for
  [wire.PartialSliceValid].
*)
Theorem PartialSliceValid_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 partialSliceValid_all)).
Qed.
