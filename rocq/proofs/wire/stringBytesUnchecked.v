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
From RH.Subjects.proofs.wire.stringBytesUnchecked Require Import
  stringBytesUnchecked_contract_subject.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [sbu_pre] captures the [slabEntryFits] precondition and slab byte-slice
  registration required by [stringBytesUnchecked].

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which holds the string slab bytes.
*)
Local Definition sbu_pre (args : E.env) (heap : Memory.heap) : Prop :=
  True /\
  (RSE.seq_eq (Sem.hseq heap args "section") (Sem.hseq heap args "section") /\
   (Sem.int args "count" = Sem.int args "count")%Z /\
   (Sem.int args "reference" = Sem.int args "reference")%Z /\
   ((Sem.int args "reference" = 0)%Z \/
    ~ (Sem.int args "reference" = 0)%Z /\
    ((((0 < Sem.int args "reference")%Z /\
       (Sem.int args "reference" <= Sem.int args "count")%Z) /\
      (4 * (Sem.int args "count" + 1) <=
       RSE.length (Sem.hseq heap args "section"))%Z) /\
     RSE.seq_eq (Sem.hseq heap args "section") (Sem.hseq heap args "section") /\
     (4 * Sem.int args "reference" = 4 * Sem.int args "reference")%Z /\
     ((((((0 <= 4 * Sem.int args "reference" - 4)%Z /\
           (4 * Sem.int args "reference" - 4 <
            RSE.length (Sem.hseq heap args "section"))%Z) /\
          (0 <= 4 * Sem.int args "reference" - 3)%Z /\
          (4 * Sem.int args "reference" - 3 <
           RSE.length (Sem.hseq heap args "section"))%Z) /\
         (0 <= 4 * Sem.int args "reference" - 2)%Z /\
         (4 * Sem.int args "reference" - 2 <
          RSE.length (Sem.hseq heap args "section"))%Z) /\
        (0 <= 4 * Sem.int args "reference" - 1)%Z /\
        (4 * Sem.int args "reference" - 1 <
         RSE.length (Sem.hseq heap args "section"))%Z) /\
       ((((0 <= 4 * Sem.int args "reference")%Z /\
          (4 * Sem.int args "reference" <
           RSE.length (Sem.hseq heap args "section"))%Z) /\
         (0 <= 4 * Sem.int args "reference" + 1)%Z /\
         (4 * Sem.int args "reference" + 1 <
          RSE.length (Sem.hseq heap args "section"))%Z) /\
        (0 <= 4 * Sem.int args "reference" + 2)%Z /\
        (4 * Sem.int args "reference" + 2 <
         RSE.length (Sem.hseq heap args "section"))%Z) /\
       (0 <= 4 * Sem.int args "reference" + 3)%Z /\
       (4 * Sem.int args "reference" + 3 <
        RSE.length (Sem.hseq heap args "section"))%Z) /\
      (RSE.index (Sem.hseq heap args "section") (4 * Sem.int args "reference" - 4)%Z +
       256 * RSE.index (Sem.hseq heap args "section") (4 * Sem.int args "reference" - 3)%Z +
       65536 * RSE.index (Sem.hseq heap args "section") (4 * Sem.int args "reference" - 2)%Z +
       16777216 *
         RSE.index (Sem.hseq heap args "section") (4 * Sem.int args "reference" - 1)%Z <=
       RSE.index (Sem.hseq heap args "section") (4 * Sem.int args "reference")%Z +
       256 * RSE.index (Sem.hseq heap args "section") (4 * Sem.int args "reference" + 1)%Z +
       65536 * RSE.index (Sem.hseq heap args "section") (4 * Sem.int args "reference" + 2)%Z +
       16777216 *
         RSE.index (Sem.hseq heap args "section") (4 * Sem.int args "reference" + 3)%Z)%Z) /\
     RSE.seq_eq (Sem.hseq heap args "section") (Sem.hseq heap args "section") /\
     (4 * Sem.int args "reference" = 4 * Sem.int args "reference")%Z /\
     (RSE.length (Sem.hseq heap args "section") - 4 * (Sem.int args "count" + 1) =
      RSE.length (Sem.hseq heap args "section") - 4 * (Sem.int args "count" + 1))%Z /\
     (((((0 <= 4 * Sem.int args "reference")%Z /\
         (4 * Sem.int args "reference" <
          RSE.length (Sem.hseq heap args "section"))%Z) /\
        (0 <= 4 * Sem.int args "reference" + 1)%Z /\
        (4 * Sem.int args "reference" + 1 <
         RSE.length (Sem.hseq heap args "section"))%Z) /\
       (0 <= 4 * Sem.int args "reference" + 2)%Z /\
       (4 * Sem.int args "reference" + 2 <
        RSE.length (Sem.hseq heap args "section"))%Z) /\
      (0 <= 4 * Sem.int args "reference" + 3)%Z /\
      (4 * Sem.int args "reference" + 3 <
       RSE.length (Sem.hseq heap args "section"))%Z) /\
     (RSE.index (Sem.hseq heap args "section") (4 * Sem.int args "reference")%Z +
      256 * RSE.index (Sem.hseq heap args "section") (4 * Sem.int args "reference" + 1)%Z +
      65536 * RSE.index (Sem.hseq heap args "section") (4 * Sem.int args "reference" + 2)%Z +
      16777216 *
        RSE.index (Sem.hseq heap args "section") (4 * Sem.int args "reference" + 3)%Z <=
      RSE.length (Sem.hseq heap args "section") - 4 * (Sem.int args "count" + 1))%Z)) /\
   Sem.slice_reg heap args "section" /\
   RecordValues.slice_register heap args "section" /\
   Sem.slice_in heap args "section" 0 256.

(**
  [sbu_post] states that [stringBytesUnchecked] returns a capacity-clamped
  slice and an empty slice for reference zero.

  Takes [args] ([E.env]) which maps parameter names to argument values.
  Takes [heap] ([Memory.heap]) which is the entry memory heap.
  Takes [results] ([list Memory.mem_value]) which holds the returned slice.
  Takes [finalHeap] ([Memory.heap]) which is the exit memory heap.
*)
Local Definition sbu_post
    (args : E.env)
    (heap : Memory.heap)
    (results : list Memory.mem_value)
    (finalHeap : Memory.heap) : Prop :=
  (RSE.capacity (Sem.result_seq results) =
   RSE.length (Sem.result_seq results))%Z /\
  ((Sem.int args "reference" = 0)%Z ->
   (RSE.length (Sem.result_seq results) = 0)%Z).

(**
  [sbu_all] discharges contract correctness, panic-freedom, and progress for
  [stringBytesUnchecked] in a single [EntryHeap] pass.
*)
Local Lemma sbu_all :
  EntryHeap.holds body sbu_pre sbu_post /\
  EntryHeap.never_panics body sbu_pre /\
  EntryHeap.never_stuck body sbu_pre.
Proof.
  eapply (entry_all_of_vc body sbu_pre sbu_post rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn body exported_entry.
    rh_unpack_pre sbu_pre.
    rh_split_slice_reg.
    all: repeat match goal with
         | H : _ \/ _ |- _ =>
             destruct H;
             repeat match goal with
             | H' : _ /\ _ |- _ => destruct H'
             end
         end;
         repeat match goal with
         | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c) |- _ =>
             rewrite (hseq_length_hdr h v b o l c H ltac:(lia) ltac:(lia)) in *
         end;
         rewrite ?hseq_length_nil in *;
         rh_slice_bounds;
         try (exfalso; lia).
    all: repeat match goal with
         | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c),
           H' : context [RSE.index (GoSlices.hseq_of ?h (Some ?v)) ?i] |- _ =>
             rewrite (hseq_index_hdr h v b o l c i H ltac:(lia) ltac:(lia) ltac:(lia)) in H'
         end;
         repeat (rh_step_one;
                 try match goal with
                 | H : context [Words.normalize Words.Uint32 (?x - 1)] |- _ =>
                     rewrite (norm_u32_sub1 x ltac:(lia)) in *;
                     destruct (Z.eqb_spec x 0);
                     try rh_step_prune
                 end).
    all: try match goal with
         | |- False =>
             exfalso;
             unfold SliceOps.in_range, SliceOps.decode_endian, SliceOps.elements in *;
             cbn [rev SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap] in *;
             rewrite ?Nat2Z.id in *;
             rh_slice_bounds;
             rh_bool_full;
             repeat match goal with
             | H : context [Words.normalize Words.Uint32 (?x - 1)] |- _ =>
                 rewrite (norm_u32_sub1 x ltac:(lia)) in *;
                 destruct (Z.eqb_spec x 0)
             end;
             try lia;
             repeat match goal with
             | H : context [SliceOps.take_bytes 8 (SliceOps.segment ?o' ?n' ?xs)] |- _ =>
                 rewrite (firstn_segment_eq 8 o' n' xs) in H by lia
             | H : context [firstn 8 (skipn ?o' ?xs)] |- _ =>
                 rewrite (firstn_skipn_8 o' xs) in H by lia
             | H : context [Z.land (SliceOps.decode_le SliceOps.EW64
                                      [?b0; ?b1; ?b2;
                                       ?b3; ?b4; ?b5;
                                       ?b6; ?b7]) 4294967295] |- _ =>
                 rewrite (land_low32_decode64 b0 b1 b2 b3 b4 b5 b6 b7) in H
                   by (apply SliceOps.elems_in_nth; [lia | assumption])
             | H : context [Z.shiftr (SliceOps.decode_le SliceOps.EW64
                                        [?b0; ?b1; ?b2;
                                         ?b3; ?b4; ?b5;
                                         ?b6; ?b7]) 32] |- _ =>
                 rewrite (shiftr_high32_decode64 b0 b1 b2 b3 b4 b5 b6 b7) in H
                   by (apply SliceOps.elems_in_nth; [lia | assumption])
             end;
             rh_slice_bounds;
             rh_bool_full;
             rh_step_bounds;
             rewrite ?rh_normalize_uint32_id in * by lia;
             rewrite ?rh_normalize_uint64_id in * by lia;
             unfold Core.int64_half, Words.uint32_modulus, Words.uint64_modulus in *;
             match goal with
             | _ : context [nth (?o0 + Z.to_nat ((?w0 - 1) * 4)) _ 0] |- _ =>
                 replace (o0 + Z.to_nat (4 * w0 - 4))%nat
                   with (o0 + Z.to_nat ((w0 - 1) * 4))%nat in * by lia;
                 replace (o0 + Z.to_nat (4 * w0 - 3))%nat
                   with (o0 + Z.to_nat ((w0 - 1) * 4) + 1)%nat in * by lia;
                 replace (o0 + Z.to_nat (4 * w0 - 2))%nat
                   with (o0 + Z.to_nat ((w0 - 1) * 4) + 2)%nat in * by lia;
                 replace (o0 + Z.to_nat (4 * w0 - 1))%nat
                   with (o0 + Z.to_nat ((w0 - 1) * 4) + 3)%nat in * by lia;
                 replace (o0 + Z.to_nat (4 * w0))%nat
                   with (o0 + Z.to_nat ((w0 - 1) * 4) + 4)%nat in * by lia;
                 replace (o0 + Z.to_nat (4 * w0 + 1))%nat
                   with (o0 + Z.to_nat ((w0 - 1) * 4) + 5)%nat in * by lia;
                 replace (o0 + Z.to_nat (4 * w0 + 2))%nat
                   with (o0 + Z.to_nat ((w0 - 1) * 4) + 6)%nat in * by lia;
                 replace (o0 + Z.to_nat (4 * w0 + 3))%nat
                   with (o0 + Z.to_nat ((w0 - 1) * 4) + 7)%nat in * by lia
             end;
             lia
         end.
    all: cbn [GoEffects.ret_post GoEffects.arity GoEffects.spec_post
              EntryHeap.with_entry];
      split; [rh_values_match_close |];
      unfold sbu_post;
      rh_unfold_sem;
      rewrite ?length_frozen, ?capacity_frozen, ?length_nil_seq, ?capacity_nil_seq;
      rewrite ?Nat.sub_diag;
      unfold SliceOps.segment;
      cbn [firstn List.length];
      rh_slice_bounds;
      repeat split;
      unfold not in *;
      intros;
      try lia;
      try tauto;
      try (exfalso; auto).
Qed.

(**
  [stringBytesUnchecked_contract] establishes the full contract for
  [wire.stringBytesUnchecked], including panic-freedom.
*)
Theorem stringBytesUnchecked_contract : subject_goal.
Proof.
  destruct sbu_all as (Hholds & Hnopanic & _).
  split; [| split].
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj1 (Hholds args heap results finalHeap Hpre Hrun)).
  - intros args heap results finalHeap Hpre Hrun.
    exact (proj2 (Hholds args heap results finalHeap Hpre Hrun)).
  - exact Hnopanic.
Qed.

(**
  [stringBytesUnchecked_contract_nostuck] establishes progress for
  [wire.stringBytesUnchecked].
*)
Theorem stringBytesUnchecked_contract_nostuck : nostuck_goal.
Proof.
  exact (proj2 (proj2 sbu_all)).
Qed.
