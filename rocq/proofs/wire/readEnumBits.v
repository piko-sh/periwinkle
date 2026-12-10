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
From RH.Subjects.proofs.wire.readEnumBits Require Import
  readEnumBits_contract_subject.
Import ListNotations.
Open Scope Z_scope.

(**
  [readEnum_pre] captures the byte-slice registration, sufficient length, and valid
  width ({1, 2, 4, 8}) required by [readEnumBits].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the encoded enum bytes.
*)
Local Definition readEnum_pre (args : E.env) (heap : Memory.heap) : Prop :=
  True /\
  ((RSE.length (Sem.hseq heap args "data") >= Sem.int args "width")%Z /\
   ((((Sem.int args "width" = 1)%Z \/ (Sem.int args "width" = 2)%Z) \/
     (Sem.int args "width" = 4)%Z) \/
    (Sem.int args "width" = 8)%Z)) /\
  Sem.slice_reg heap args "data" /\
  RecordValues.slice_register heap args "data" /\
  Sem.slice_in heap args "data" 0 256.

(**
  [readEnum_post] states exact little-endian decoding for every enum width in [{1, 2, 4,
  8}].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds the decoded word.
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition readEnum_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  ((Sem.int args "width" = 1)%Z ->
   (Sem.result_int results = RSE.index (Sem.hseq heap args "data") 0%Z)%Z) /\
  ((Sem.int args "width" = 2)%Z ->
   (Sem.result_int results =
    RSE.index (Sem.hseq heap args "data") 0%Z +
    256 * RSE.index (Sem.hseq heap args "data") 1%Z)%Z) /\
  ((Sem.int args "width" = 4)%Z ->
   (Sem.result_int results =
    RSE.index (Sem.hseq heap args "data") 0%Z +
    256 * RSE.index (Sem.hseq heap args "data") 1%Z +
    65536 * RSE.index (Sem.hseq heap args "data") 2%Z +
    16777216 * RSE.index (Sem.hseq heap args "data") 3%Z)%Z) /\
  ((Sem.int args "width" = 8)%Z ->
   (Sem.result_int results =
    RSE.index (Sem.hseq heap args "data") 0%Z +
    256 * RSE.index (Sem.hseq heap args "data") 1%Z +
    65536 * RSE.index (Sem.hseq heap args "data") 2%Z +
    16777216 * RSE.index (Sem.hseq heap args "data") 3%Z +
    4294967296 *
      (RSE.index (Sem.hseq heap args "data") 4%Z +
       256 * RSE.index (Sem.hseq heap args "data") 5%Z +
       65536 * RSE.index (Sem.hseq heap args "data") 6%Z +
       16777216 * RSE.index (Sem.hseq heap args "data") 7%Z))%Z).

(**
  [readEnum_all] discharges contract correctness, panic-freedom, and progress for
  [readEnumBits] in a single [EntryHeap] pass.
*)
Local Lemma readEnum_all :
  EntryHeap.holds body readEnum_pre readEnum_post /\
  EntryHeap.never_panics body readEnum_pre /\
  EntryHeap.never_stuck body readEnum_pre.
Proof.
  eapply (entry_all_of_vc body readEnum_pre readEnum_post
            rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn body exported_entry.
    rh_unpack_pre readEnum_pre.
    rh_split_slice_reg.
    all: try (exfalso;
              rewrite ?hseq_length_nil in *;
              lia).
    repeat match goal with
    | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c) |- _ =>
        rewrite (hseq_length_hdr h v b o l c H ltac:(lia) ltac:(lia)) in *
    end.
    repeat first [rh_step_one | rh_step_alloc].
    all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
              EntryHeap.with_entry];
      split; [rh_values_match_close |];
      unfold readEnum_post;
      rh_unfold_sem;
      rh_bool_full;
      repeat split;
      intros Hwidth;
      try lia;
      repeat match goal with
      | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c) |- _ =>
          rewrite !(hseq_index_hdr h v b o l c _ H ltac:(lia) ltac:(lia)) by lia
      end;
      cbn [Z.to_nat];
      unfold SliceOps.take_bytes, SliceOps.elements;
      cbn [SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap];
      try rewrite firstn_segment_eq by lia;
      try rewrite firstn_skipn_2 by lia;
      try rewrite firstn_skipn_4 by lia;
      try rewrite firstn_skipn_8 by lia;
      unfold SliceOps.decode_endian, SliceOps.decode_le, Words.of_Z;
      cbn [rev Words.value_integer];
      change (Pos.to_nat 1) with 1%nat in *;
      change (Pos.to_nat 2) with 2%nat in *;
      change (Pos.to_nat 3) with 3%nat in *;
      change (Pos.to_nat 4) with 4%nat in *;
      change (Pos.to_nat 5) with 5%nat in *;
      change (Pos.to_nat 6) with 6%nat in *;
      change (Pos.to_nat 7) with 7%nat in *;
      rewrite ?Nat.add_0_r;
      rh_step_bounds;
      rewrite ?Z.mod_small by lia;
      rewrite ?rh_normalize_uint64_id by lia;
      lia.
Qed.

(**
  [readEnumBits_contract] establishes the full contract for [wire.readEnumBits],
  including panic-freedom.
*)
Theorem readEnumBits_contract : subject_goal.
Proof.
  destruct readEnum_all as (Hholds & Hnopanic & _).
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
  [readEnumBits_contract_nostuck] establishes progress for [wire.readEnumBits].
*)
Theorem readEnumBits_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 readEnum_all)).
Qed.
