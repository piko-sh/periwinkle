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
From RH.Subjects.proofs.wire.SlabLookup Require Import
  stringBytesAt_eq_unchecked_subject.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(**
  [slab_u32_at] decodes an unsigned 32-bit little-endian integer starting at
  byte offset [off] in sequence [s].

  Takes [s] ([RSE.seq]) which holds the slab bytes.
  Takes [off] ([Z]) which is the byte offset of the 4-byte offset entry.
*)
Definition slab_u32_at (s : RSE.seq) (off : Z) : Z :=
  RSE.index s off + 256 * RSE.index s (off + 1) +
  65536 * RSE.index s (off + 2) + 16777216 * RSE.index s (off + 3).

(**
  [slab_entry_fits] states that either [reference] is zero or the selected
  32-bit slab offset pair lies within the section and is ordered.

  Takes [a] ([Sem.args]) which maps parameter names to argument values.
  Takes [h] ([Memory.heap]) which holds the string slab bytes.
*)
Definition slab_entry_fits (a : Sem.args) (h : Memory.heap) : Prop :=
  let sec := Sem.hseq h a "section" in
  let cnt := Sem.int a "count" in
  let ref := Sem.int a "reference" in
  let off_end := 4 * (cnt + 1) in
  ref = 0 \/
  (0 < ref <= cnt /\ off_end <= RSE.length sec /\
   slab_u32_at sec (4 * (ref - 1)) <= slab_u32_at sec (4 * ref) /\
   slab_u32_at sec (4 * ref) <= RSE.length sec - off_end).

(**
  [unchecked_window] computes the byte list selected by [stringBytesUnchecked]
  for a given section, entry count, and one-based reference.

  Takes [a] ([Sem.args]) which maps parameter names to argument values.
  Takes [h] ([Memory.heap]) which holds the string slab bytes.
*)
Definition unchecked_window (a : Sem.args) (h : Memory.heap) : list Z :=
  let sec := Sem.hseq h a "section" in
  let cnt := Sem.int a "count" in
  let ref := Sem.int a "reference" in
  if Z.eqb ref 0 then []
  else
    let off_end := 4 * (cnt + 1) in
    let lo := slab_u32_at sec (4 * (ref - 1)) in
    let hi := slab_u32_at sec (4 * ref) in
    SliceOps.segment (Z.to_nat (off_end + lo)) (Z.to_nat (hi - lo)) (RSE.elems sec).

(**
  [seq_elems_frozen] extracts the element list of a frozen byte slice.

  Takes [elems] ([list Z]) which are the visible slice elements.
  Takes [tail] ([list Z]) which are the spare capacity elements.
*)
Local Lemma seq_elems_frozen (elems tail : list Z) :
  RSE.elems (GoSlices.seq_of (Some (SliceOps.frozen elems tail))) =
  map Core.normalize64 elems.
Proof.
  unfold GoSlices.seq_of, SliceOps.frozen.
  cbn [RSE.elems].
  rewrite SliceOps.view_inline_norm by reflexivity.
  reflexivity.
Qed.

(**
  [map_norm64_bytes] proves that [Core.normalize64] is the identity on a list
  of unsigned bytes in [[0, 256)].

  Takes [xs] ([list Z]) which is the byte list.
*)
Local Lemma map_norm64_bytes (xs : list Z) :
  SliceOps.elems_in 0 256 xs ->
  map Core.normalize64 xs = xs.
Proof.
  intros Hin.
  induction xs as [| b bs IH]; [reflexivity |].
  unfold SliceOps.elems_in in Hin.
  cbn [forallb] in Hin.
  apply Bool.andb_true_iff in Hin as [Hb Hbs].
  apply SliceOps.in_bounds_range in Hb.
  cbn [map].
  f_equal.
  - apply Core.normalize64_identity.
    unfold Core.signed64, Core.int64_half.
    lia.
  - exact (IH Hbs).
Qed.

(**
  [elems_in_segment] preserves element bounds when taking a sub-segment of a
  backing list.

  Takes [lo] ([Z]) which is the inclusive lower bound.
  Takes [hi] ([Z]) which is the exclusive upper bound.
  Takes [offset] ([nat]) which is the segment start offset.
  Takes [count] ([nat]) which is the segment length.
  Takes [xs] ([list Z]) which is the backing list.
*)
Local Lemma elems_in_segment (lo hi : Z) (offset count : nat) (xs : list Z) :
  SliceOps.elems_in lo hi xs ->
  SliceOps.elems_in lo hi (SliceOps.segment offset count xs).
Proof.
  intros Hin.
  unfold SliceOps.elems_in, SliceOps.segment in *.
  rewrite forallb_forall in Hin |- *.
  intros z Hz.
  apply Hin.
  rewrite <- (firstn_skipn offset xs).
  apply in_or_app.
  right.
  rewrite <- (firstn_skipn count (skipn offset xs)).
  apply in_or_app.
  left.
  exact Hz.
Qed.

(**
  [segment_hseq_hdr] identifies a backing-block segment with the corresponding
  sub-segment of [RSE.elems (GoSlices.hseq_of heap (Some val))].

  Takes [heap] ([Memory.heap]) which is the memory heap.
  Takes [val] ([Memory.mem_value]) which is the slice header value.
  Takes [backing] ([nat]) which is the backing block identifier.
  Takes [offset] ([nat]) which is the slice start offset.
  Takes [length] ([nat]) which is the slice length.
  Takes [capacity] ([nat]) which is the slice capacity.
  Takes [lo] ([nat]) which is the relative start index within the slice.
  Takes [len] ([nat]) which is the segment length.
*)
Local Lemma segment_hseq_hdr
    (heap : Memory.heap)
    (val : Memory.mem_value)
    (backing offset length capacity lo len : nat) :
  SliceOps.hdr_opt val = Some (backing, offset, length, capacity) ->
  (offset + capacity <= List.length (SliceOps.contents heap (Some backing)))%nat ->
  (length <= capacity)%nat ->
  (lo + len <= length)%nat ->
  SliceOps.segment (offset + lo) len (SliceOps.contents heap (Some backing)) =
  SliceOps.segment lo len (RSE.elems (GoSlices.hseq_of heap (Some val))).
Proof.
  intros Hhdr Hcap Hle Hsub.
  apply (nth_ext _ _ 0 0).
  - unfold SliceOps.segment.
    rewrite !length_firstn, !length_skipn.
    replace (List.length (RSE.elems (GoSlices.hseq_of heap (Some val)))) with length
      by (pose proof (hseq_length_hdr heap val backing offset length capacity Hhdr Hcap Hle);
          unfold RSE.length in *; lia).
    lia.
  - intros k Hk.
    unfold SliceOps.segment in Hk |- *.
    rewrite length_firstn, length_skipn in Hk.
    rewrite !nth_firstn.
    destruct (Nat.ltb_spec k len); [| lia].
    rewrite !nth_skipn.
    pose proof (hseq_index_hdr heap val backing offset length capacity
                  (Z.of_nat (lo + k)) Hhdr Hcap Hle ltac:(lia)) as Hidx.
    unfold RSE.index, RSE.length in Hidx.
    replace (List.length (RSE.elems (GoSlices.hseq_of heap (Some val)))) with length in Hidx
      by (pose proof (hseq_length_hdr heap val backing offset length capacity Hhdr Hcap Hle);
          unfold RSE.length in *; lia).
    destruct (Z.leb_spec 0 (Z.of_nat (lo + k))); [| lia].
    destruct (Z.ltb_spec (Z.of_nat (lo + k)) (Z.of_nat length)); [| lia].
    cbn [andb] in Hidx.
    rewrite Nat2Z.id in Hidx.
    rewrite Hidx.
    f_equal.
    lia.
Qed.

(**
  [sba_eq_vc] proves that [StringBytesAt] returns [true], matches
  [unchecked_window], and clamps capacity whenever [slab_entry_fits] holds,
  and is panic-free and progress-safe on all inputs satisfying [subject_pre].
*)
Local Lemma sba_eq_vc :
  EntryHeap.holds body (fun a h => subject_pre (a, h))
    (fun a h r _ =>
      slab_entry_fits a h ->
      Sem.result_bool_at 1 r = true /\
      RSE.elems (Sem.result_seq_at 0 r) = unchecked_window a h /\
      RSE.capacity (Sem.result_seq_at 0 r) = RSE.length (Sem.result_seq_at 0 r)) /\
  EntryHeap.never_panics body (fun a h => subject_pre (a, h)) /\
  EntryHeap.never_stuck body (fun a h => subject_pre (a, h)).
Proof.
  eapply (entry_all_of_vc body (fun a h => subject_pre (a, h))
            (fun a h r _ =>
              slab_entry_fits a h ->
              Sem.result_bool_at 1 r = true /\
              RSE.elems (Sem.result_seq_at 0 r) = unchecked_window a h /\
              RSE.capacity (Sem.result_seq_at 0 r) = RSE.length (Sem.result_seq_at 0 r))
            rh_specs rh_invariants).
  - exact body_wf.
  - unfold GoEffectsExt.program_vc_h, body, GoSlices.mk_func.
    cbn [GoEffects.program exported_program E.functions].
    split; [| exact I].
    rh_open_entry_fn body exported_entry.
    unfold subject_pre in *.
    cbn [fst snd] in *.
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    end.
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
      intro Hfits;
      unfold slab_entry_fits, unchecked_window, slab_u32_at in *;
      rh_unfold_sem;
      unfold SliceOps.decode_endian, SliceOps.elements in *;
      cbn [rev SliceOps.blk SliceOps.off SliceOps.len SliceOps.cap] in *;
      rewrite ?Nat2Z.id in *;
      repeat match goal with
      | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c) |- _ =>
          rewrite (hseq_length_hdr h v b o l c H ltac:(lia) ltac:(lia)) in *
      end;
      rewrite ?hseq_length_nil in *;
      rh_bool_full;
      repeat match goal with
      | H : context [Words.normalize Words.Uint32 (?x - 1)] |- _ =>
          rewrite (norm_u32_sub1 x ltac:(lia)) in H;
          destruct (Z.eqb_spec x 0)
      end;
      rh_bool_full;
      rh_step_bounds;
      destruct Hfits as [Hfits | Hfits];
      repeat match goal with
      | H : _ /\ _ |- _ => destruct H
      end;
      try (exfalso; lia);
      repeat match goal with
      | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c),
        H' : context [RSE.index (GoSlices.hseq_of ?h (Some ?v)) ?i] |- _ =>
          rewrite (hseq_index_hdr h v b o l c i H ltac:(lia) ltac:(lia) ltac:(lia)) in H'
      | H : SliceOps.hdr_opt ?v = Some (?b, ?o, ?l, ?c)
        |- context [RSE.index (GoSlices.hseq_of ?h (Some ?v)) ?i] =>
          rewrite (hseq_index_hdr h v b o l c i H ltac:(lia) ltac:(lia) ltac:(lia))
      end;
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
      | |- context [SliceOps.take_bytes 8 (SliceOps.segment ?o' ?n' ?xs)] =>
          rewrite (firstn_segment_eq 8 o' n' xs) by lia
      | |- context [firstn 8 (skipn ?o' ?xs)] =>
          rewrite (firstn_skipn_8 o' xs) by lia
      | |- context [Z.land (SliceOps.decode_le SliceOps.EW64
                              [?b0; ?b1; ?b2;
                               ?b3; ?b4; ?b5;
                               ?b6; ?b7]) 4294967295] =>
          rewrite (land_low32_decode64 b0 b1 b2 b3 b4 b5 b6 b7)
            by (apply SliceOps.elems_in_nth; [lia | assumption])
      | |- context [Z.shiftr (SliceOps.decode_le SliceOps.EW64
                                [?b0; ?b1; ?b2;
                                 ?b3; ?b4; ?b5;
                                 ?b6; ?b7]) 32] =>
          rewrite (shiftr_high32_decode64 b0 b1 b2 b3 b4 b5 b6 b7)
            by (apply SliceOps.elems_in_nth; [lia | assumption])
      end;
      rh_slice_bounds;
      rh_bool_full;
      rh_step_bounds;
      rewrite ?rh_normalize_uint32_id in * by lia;
      rewrite ?rh_normalize_uint64_id in * by lia;
      unfold Core.int64_half, Words.uint32_modulus, Words.uint64_modulus in *;
      try match goal with
      | _ : context [nth (?o0 + Z.to_nat ((?w0 - 1) * 4)) _ 0] |- _ =>
          replace (o0 + Z.to_nat (4 * (w0 - 1)))%nat
            with (o0 + Z.to_nat ((w0 - 1) * 4))%nat in * by lia;
          replace (o0 + Z.to_nat (4 * (w0 - 1) + 1))%nat
            with (o0 + Z.to_nat ((w0 - 1) * 4) + 1)%nat in * by lia;
          replace (o0 + Z.to_nat (4 * (w0 - 1) + 2))%nat
            with (o0 + Z.to_nat ((w0 - 1) * 4) + 2)%nat in * by lia;
          replace (o0 + Z.to_nat (4 * (w0 - 1) + 3))%nat
            with (o0 + Z.to_nat ((w0 - 1) * 4) + 3)%nat in * by lia;
          replace (o0 + Z.to_nat (4 * w0))%nat
            with (o0 + Z.to_nat ((w0 - 1) * 4) + 4)%nat in * by lia;
          replace (o0 + Z.to_nat (4 * w0 + 1))%nat
            with (o0 + Z.to_nat ((w0 - 1) * 4) + 5)%nat in * by lia;
          replace (o0 + Z.to_nat (4 * w0 + 2))%nat
            with (o0 + Z.to_nat ((w0 - 1) * 4) + 6)%nat in * by lia;
          replace (o0 + Z.to_nat (4 * w0 + 3))%nat
            with (o0 + Z.to_nat ((w0 - 1) * 4) + 7)%nat in * by lia
      | |- context [nth (?o0 + Z.to_nat ((?w0 - 1) * 4)) _ 0] =>
          replace (o0 + Z.to_nat (4 * (w0 - 1)))%nat
            with (o0 + Z.to_nat ((w0 - 1) * 4))%nat in * by lia;
          replace (o0 + Z.to_nat (4 * (w0 - 1) + 1))%nat
            with (o0 + Z.to_nat ((w0 - 1) * 4) + 1)%nat in * by lia;
          replace (o0 + Z.to_nat (4 * (w0 - 1) + 2))%nat
            with (o0 + Z.to_nat ((w0 - 1) * 4) + 2)%nat in * by lia;
          replace (o0 + Z.to_nat (4 * (w0 - 1) + 3))%nat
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
      try (exfalso; lia);
      repeat match goal with
      | |- context [Z.eqb ?x 0] => destruct (Z.eqb_spec x 0)
      end;
      try (exfalso; lia);
      try rewrite seq_elems_frozen;
      rewrite ?length_frozen, ?capacity_frozen, ?length_nil_seq, ?capacity_nil_seq;
      repeat split;
      try reflexivity;
      try (rewrite ?Nat.sub_diag;
           unfold SliceOps.segment;
           cbn [firstn List.length];
           lia);
      rewrite map_norm64_bytes by (apply elems_in_segment; assumption);
      erewrite segment_hseq_hdr by (try eassumption; lia);
      f_equal;
      lia.
Qed.

(**
  [stringBytesAt_eq_unchecked] proves that [wire.StringBytesAt] agrees with
  [unchecked_window] and clamps capacity on every input satisfying
  [slab_entry_fits].

  Takes [input] ([Sem.args * Memory.heap]) which is the entry arguments and
  heap.
  Takes [output] ([list Memory.mem_value * Memory.heap]) which is the returned
  results and exit heap.
*)
Theorem stringBytesAt_eq_unchecked :
  forall input output,
    subject_pre input ->
    slab_entry_fits (fst input) (snd input) ->
    subject_returns input output ->
    Sem.result_bool_at 1 (fst output) = true /\
    RSE.elems (Sem.result_seq_at 0 (fst output)) = unchecked_window (fst input) (snd input) /\
    RSE.capacity (Sem.result_seq_at 0 (fst output)) =
      RSE.length (Sem.result_seq_at 0 (fst output)).
Proof.
  intros [a h] [r h'] Hpre Hfits Hret.
  exact (proj1 sba_eq_vc a h r h' Hpre Hret Hfits).
Qed.

(**
  [stringBytesAt_eq_unchecked_nonvacuous] witnesses a concrete terminating run
  satisfying [subject_pre] for [wire.StringBytesAt].
*)
Theorem stringBytesAt_eq_unchecked_nonvacuous : subject_nonvacuous.
Proof.
  set (a := [("section", Memory.InterfaceValue None);
             ("count", Memory.WordValue (Words.Word Words.Uint32 0));
             ("reference", Memory.WordValue (Words.Word Words.Uint32 0))]%list).
  destruct (subject_run 200 (a, [])) as [out |] eqn:Hrun;
    [| vm_compute in Hrun; discriminate].
  exists (a, []), out.
  split.
  - unfold subject_pre, a.
    cbn.
    repeat split; try reflexivity; try exact I.
  - exact (subject_run_sound 200 (a, []) out Hrun).
Qed.

(**
  [stringBytesAt_eq_unchecked_nostuck] establishes progress for
  [wire.StringBytesAt] under [subject_pre].
*)
Theorem stringBytesAt_eq_unchecked_nostuck : subject_safe.
Proof.
  exact (proj2 (proj2 sba_eq_vc)).
Qed.
