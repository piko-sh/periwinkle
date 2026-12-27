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

From Stdlib Require Import ZArith String Bool List Lia.
From RocqHopper.Spec Require Import Triple RSE Tactics.
From RocqHopper.RH Require Import ApiV2Slices.
From Proofs.proofs.lib Require Import EntryHeapAll WireStep.
From RH.Subjects.proofs.wire.packedEqualKeyAscending Require Import
  packedEqualKeyAscending_contract_subject.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [packed_pre] captures the ordered entry boundaries and payload byte-slice
  registration required by [packedEqualKeyAscending].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the string slab payload bytes.
*)
Local Definition packed_pre (args : E.env) (heap : Memory.heap) : Prop :=
  True /\
  (((Sem.int args "previousStart" <= Sem.int args "previousEnd")%Z /\
    (Sem.int args "previousEnd" <= Sem.int args "currentEnd")%Z) /\
   (Sem.int args "currentEnd" <=
    RSE.wrap_u 64%Z (RSE.length (Sem.hseq heap args "data"))%Z)%Z) /\
  Sem.slice_reg heap args "data" /\
  RecordValues.slice_register heap args "data" /\
  Sem.slice_in heap args "data" 0 256.

(**
  [packed_post] states that [packedEqualKeyAscending] compares entry lengths
  when either entry has at most eight bytes, and otherwise orders by the
  first byte past the equal eight-byte prefix whenever those bytes differ.
  Both ninth bytes are in bounds whenever that comparison is reached.

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds the returned boolean.
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition packed_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  ((Sem.int args "previousEnd" - Sem.int args "previousStart" <= 8)%Z \/
   (Sem.int args "currentEnd" - Sem.int args "previousEnd" <= 8)%Z ->
   Sem.result_bool results = true <->
   (Sem.int args "previousEnd" - Sem.int args "previousStart" <
    Sem.int args "currentEnd" - Sem.int args "previousEnd")%Z) /\
  (((Sem.int args "previousEnd" - Sem.int args "previousStart" > 8)%Z /\
    (Sem.int args "currentEnd" - Sem.int args "previousEnd" > 8)%Z) ->
   (0 <= Sem.int args "previousStart" + 8 < RSE.length (Sem.hseq heap args "data"))%Z /\
   (0 <= Sem.int args "previousEnd" + 8 < RSE.length (Sem.hseq heap args "data"))%Z) /\
  (((Sem.int args "previousEnd" - Sem.int args "previousStart" > 8)%Z /\
    (Sem.int args "currentEnd" - Sem.int args "previousEnd" > 8)%Z) /\
   (RSE.index (Sem.hseq heap args "data") (Sem.int args "previousStart" + 8)%Z <
    RSE.index (Sem.hseq heap args "data") (Sem.int args "previousEnd" + 8)%Z)%Z ->
   Sem.result_bool results = true) /\
  (((Sem.int args "previousEnd" - Sem.int args "previousStart" > 8)%Z /\
    (Sem.int args "currentEnd" - Sem.int args "previousEnd" > 8)%Z) /\
   (RSE.index (Sem.hseq heap args "data") (Sem.int args "previousStart" + 8)%Z >
    RSE.index (Sem.hseq heap args "data") (Sem.int args "previousEnd" + 8)%Z)%Z ->
   ~ Sem.result_bool results = true).

(**
  [packed_all] discharges contract correctness, panic-freedom, and progress
  for [packedEqualKeyAscending] in a single [EntryHeap] pass.
*)
Local Lemma packed_all :
  EntryHeap.holds body packed_pre packed_post /\
  EntryHeap.never_panics body packed_pre /\
  EntryHeap.never_stuck body packed_pre.
Proof.
  eapply (entry_all_of_vc body packed_pre packed_post rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn body exported_entry.
    rh_unpack_pre packed_pre.
    rh_split_slice_reg.
    all: repeat match goal with
         | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c) |- _ =>
             rewrite (hseq_length_hdr h v b o l c H ltac:(lia) ltac:(lia)) in *
         end;
         rewrite ?hseq_length_nil in *;
         repeat match goal with
         | H : context [RSE.wrap_u 64 ?x] |- _ =>
             rewrite rh_wrap_u64_id in H by (unfold Core.int64_half in *; lia)
         end.
    all: repeat (first
           [ rh_step_one
           | match goal with
             | |- context [SliceOps.lex_compare ?xs ?ys] =>
                 match goal with
                 | _ : -1 <= SliceOps.lex_compare xs ys <= 1 |- _ => fail 1
                 | _ => pose proof (SliceOps.lex_compare_bounds xs ys)
                 end;
                 erewrite assign_results_one by rh_step_assign_local;
                 cbn [GoEffects.on_normal]
             end ]).
    all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
              EntryHeap.with_entry];
      split; [rh_values_match_close |];
      unfold packed_post;
      rh_unfold_sem;
      rh_slice_bounds;
      rh_bool_full;
      rh_step_bounds;
      rewrite ?Nat.add_0_r in *;
      repeat split;
      unfold not in *;
      intros;
      repeat match goal with
      | H : _ /\ _ |- _ => destruct H
      | H : _ \/ _ |- _ => destruct H
      end;
      repeat match goal with
      | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c),
        H' : context [RSE.index (GoSlices.hseq_of ?h (Some ?v)) ?i] |- _ =>
          rewrite (hseq_index_hdr h v b o l c i H ltac:(lia) ltac:(lia) ltac:(lia)) in H'
      end;
      rh_slice_bounds;
      rh_bool_full;
      try congruence;
      try lia;
      try tauto.
Qed.

(**
  [packedEqualKeyAscending_contract] establishes the full contract for
  [wire.packedEqualKeyAscending], including panic-freedom.

  Only entries longer than eight bytes evaluate the ninth-byte comparison.
*)
Theorem packedEqualKeyAscending_contract : subject_goal.
Proof.
  destruct packed_all as (Hholds & Hnopanic & _).
  split; [| split; [| split]].
  4: exact Hnopanic.
  all: intros args heap results finalHeap Hpre Hrun;
    destruct (Hholds args heap results finalHeap Hpre Hrun)
      as (Hshort & Hbounds & Hascending & Hdescending).
  1: exact Hshort.
  all: destruct (Z_lt_dec 8 (Sem.int args "previousEnd" - Sem.int args "previousStart"))
      as [Hprev | Hprev]; [| left; left; lia];
    destruct (Z_lt_dec 8 (Sem.int args "currentEnd" - Sem.int args "previousEnd"))
      as [Hcurr | Hcurr]; [| left; left; lia];
    specialize (Hbounds ltac:(split; lia));
    set (previous := RSE.index (Sem.hseq heap args "data")
                      (Sem.int args "previousStart" + 8)) in *;
    set (current := RSE.index (Sem.hseq heap args "data")
                     (Sem.int args "previousEnd" + 8)) in *.
  - destruct (Z_lt_dec previous current) as [Hlt | Hlt].
    + right; split; [lia | apply Hascending; lia].
    + left; right; lia.
  - destruct (Z_lt_dec current previous) as [Hgt | Hgt].
    + right; split; [lia | apply Hdescending; lia].
    + left; right; lia.
Qed.

(**
  [packedEqualKeyAscending_contract_nostuck] establishes progress for
  [wire.packedEqualKeyAscending].
*)
Theorem packedEqualKeyAscending_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 packed_all)).
Qed.
