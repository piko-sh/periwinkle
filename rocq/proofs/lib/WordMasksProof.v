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

From Stdlib Require Import ZArith Lia List Bool.
From RocqHopper.RIR Require Import SimdLanes.
Import ListNotations.
Local Open Scope Z_scope.

(**
  [word_block_wf] states that every block in [blocks] has length [width] and contains
  non-negative unsigned 32-bit word values.

  Takes [width] ([nat]) which is the block width in words.
  Takes [blocks] ([list (list Z)]) which holds the blocks.
*)
Definition word_block_wf (width : nat) (blocks : list (list Z)) : Prop :=
  Forall (fun block => length block = width /\
                       Forall (fun word => 0 <= word) block) blocks.

(**
  [scalar_within_spec] states that word [position] is at most [limit] in every block.

  Takes [limit] ([Z]) which is the inclusive upper bound.
  Takes [blocks] ([list (list Z)]) which holds the 24-word blocks.
  Takes [position] ([nat]) which selects a word position in [0..23].
*)
Definition scalar_within_spec
  (limit : Z) (blocks : list (list Z)) (position : nat) : Prop :=
  Forall (fun block => nth position block 0 <= limit) blocks.

(**
  [scalar_zero_spec] states that word [position] is zero in every block.

  Takes [blocks] ([list (list Z)]) which holds the 24-word blocks.
  Takes [position] ([nat]) which selects a word position in [0..23].
*)
Definition scalar_zero_spec (blocks : list (list Z)) (position : nat) : Prop :=
  Forall (fun block => nth position block 0 = 0) blocks.

(**
  [blocks_max] reduces [blocks] lane-wise with [fold_lane_umax] from zero.

  Takes [width] ([nat]) which is the block width in words.
  Takes [blocks] ([list (list Z)]) which holds the blocks.
*)
Definition blocks_max (width : nat) (blocks : list (list Z)) : list Z :=
  fold_lane_umax (repeat 0 width) blocks.

(**
  [blocks_max_length] proves [blocks_max] preserves block width.

  Takes [width] ([nat]) which is the block width in words.
  Takes [blocks] ([list (list Z)]) which holds the blocks.
*)
Lemma blocks_max_length : forall width blocks,
  word_block_wf width blocks ->
  length (blocks_max width blocks) = width.
Proof.
  intros width blocks Hwell_formed.
  unfold blocks_max.
  apply fold_lane_umax_length.
  - apply repeat_length.
  - eapply Forall_impl; [| exact Hwell_formed].
    intros block [Hlength _].
    exact Hlength.
Qed.

(**
  [nth_repeat_zero] proves every lane of [repeat 0 count] is zero.

  Takes [count] ([nat]) which is the repetition count.
  Takes [position] ([nat]) which is the lane index.
*)
Lemma nth_repeat_zero : forall count position,
  nth position (repeat 0 count) 0 = 0.
Proof.
  induction count as [|count IH]; intros [|position]; cbn;
    [reflexivity | reflexivity | reflexivity | apply IH].
Qed.

(**
  [blocks_max_le_iff] relates [nth position (blocks_max width blocks) 0 <= limit] to
  [scalar_within_spec].

  Takes [width] ([nat]) which is the block width in words.
  Takes [limit] ([Z]) which is the non-negative upper bound.
  Takes [blocks] ([list (list Z)]) which holds the blocks.
  Takes [position] ([nat]) which selects a lane below [width].
*)
Theorem blocks_max_le_iff : forall width limit blocks position,
  0 <= limit ->
  (position < width)%nat ->
  word_block_wf width blocks ->
  (nth position (blocks_max width blocks) 0 <= limit <->
   scalar_within_spec limit blocks position).
Proof.
  intros width limit blocks position Hlim Hpos Hwell_formed.
  unfold blocks_max, scalar_within_spec.
  rewrite (fold_lane_umax_le_iff blocks (repeat 0 width) width position limit).
  - rewrite nth_repeat_zero.
    split.
    + intros [_ Hfa].
      exact Hfa.
    + intro Hfa.
      split; assumption.
  - exact Hpos.
  - apply repeat_length.
  - eapply Forall_impl; [| exact Hwell_formed].
    intros block [Hlength _].
    exact Hlength.
Qed.

(**
  [blocks_max_eq_zero_iff] relates [nth position (blocks_max width blocks) 0 = 0] to
  [scalar_zero_spec].

  Takes [width] ([nat]) which is the block width in words.
  Takes [blocks] ([list (list Z)]) which holds the blocks.
  Takes [position] ([nat]) which selects a lane below [width].
*)
Theorem blocks_max_eq_zero_iff : forall width blocks position,
  (position < width)%nat ->
  word_block_wf width blocks ->
  (nth position (blocks_max width blocks) 0 = 0 <->
   scalar_zero_spec blocks position).
Proof.
  intros width blocks position Hpos Hwell_formed.
  unfold blocks_max, scalar_zero_spec.
  rewrite (fold_lane_umax_eq_zero_iff blocks (repeat 0 width) width position).
  - rewrite nth_repeat_zero.
    split.
    + intros [_ Hfa].
      exact Hfa.
    + intro Hfa.
      split; [reflexivity | exact Hfa].
  - exact Hpos.
  - apply repeat_length.
  - apply Forall_forall.
    intros word Hword.
    apply repeat_spec in Hword.
    lia.
  - exact Hwell_formed.
Qed.

(**
  [avx2_within_lane] models [VPMINUD Y_i, Y3, Y5; VPCMPEQD Y_i, Y5, Y5].

  Takes [limit] ([Z]) which is broadcast in [Y3].
  Takes [lane_max] ([Z]) which is the accumulated lane maximum.
*)
Definition avx2_within_lane (limit lane_max : Z) : bool :=
  Z.eqb (Z.min limit lane_max) lane_max.

(**
  [avx2_zero_lane] models [VPCMPEQD Y_i, Y4, Y6] against zero [Y4].

  Takes [lane_max] ([Z]) which is the accumulated lane maximum.
*)
Definition avx2_zero_lane (lane_max : Z) : bool :=
  Z.eqb lane_max 0.

(**
  [pack3_groups] models shifting and OR-ing three [lane_width]-bit masks as emitted by
  [emitComparisons].

  Takes [lane_width] ([nat]) which is the lanes per vector (8 or 16).
  Takes [mask0] ([Z]) which is the low vector mask.
  Takes [mask1] ([Z]) which is the middle vector mask.
  Takes [mask2] ([Z]) which is the high vector mask.
*)
Definition pack3_groups (lane_width : nat) (mask0 mask1 mask2 : Z) : Z :=
  Z.lor
    (Z.shiftl (Z.lor (Z.shiftl mask2 (Z.of_nat lane_width)) mask1)
              (Z.of_nat lane_width))
    mask0.

(**
  [pack3_groups_eq_app] proves [pack3_groups] equals [pack_pred_mask] over the
  concatenation [group0 ++ group1 ++ group2].

  Takes [lane_width] ([nat]) which is the lanes per vector.
  Takes [group0] ([list bool]) which holds the low group flags.
  Takes [group1] ([list bool]) which holds the middle group flags.
  Takes [group2] ([list bool]) which holds the high group flags.
*)
Lemma pack3_groups_eq_app : forall lane_width group0 group1 group2,
  length group0 = lane_width ->
  length group1 = lane_width ->
  pack3_groups lane_width
    (pack_pred_mask group0) (pack_pred_mask group1) (pack_pred_mask group2) =
  pack_pred_mask (group0 ++ group1 ++ group2).
Proof.
  intros lane_width group0 group1 group2 H0 H1.
  unfold pack3_groups.
  rewrite !pack_pred_mask_app.
  rewrite H0, H1.
  rewrite Z.lor_comm.
  f_equal.
  rewrite Z.lor_comm.
  reflexivity.
Qed.

(**
  [split3_pack] splits a [3 * lane_width]-element list into three chunks and maps
  [lane_pred] over each before packing with [pack3_groups].

  Takes [lane_width] ([nat]) which is the lanes per vector.
  Takes [lane_pred] ([Z -> bool]) which is the lane comparison.
  Takes [maxima] ([list Z]) which holds the lane maxima.
*)
Definition split3_pack
  (lane_width : nat) (lane_pred : Z -> bool) (maxima : list Z) : Z :=
  let mask0 := pack_pred_mask (map lane_pred (firstn lane_width maxima)) in
  let mask1 :=
    pack_pred_mask (map lane_pred (firstn lane_width (skipn lane_width maxima))) in
  let mask2 := pack_pred_mask (map lane_pred (skipn (2 * lane_width) maxima)) in
  pack3_groups lane_width mask0 mask1 mask2.

(**
  [split3_app] reconstructs [values] from its three slices of width [lane_width].

  Takes [lane_width] ([nat]) which is the slice width.
  Takes [values] ([list Z]) which is the list.
*)
Lemma split3_app : forall lane_width (values : list Z),
  firstn lane_width values ++
  firstn lane_width (skipn lane_width values) ++
  skipn (2 * lane_width) values = values.
Proof.
  intros lane_width values.
  replace (2 * lane_width)%nat with (lane_width + lane_width)%nat by lia.
  rewrite <- skipn_skipn.
  rewrite firstn_skipn.
  rewrite firstn_skipn.
  reflexivity.
Qed.

(**
  [split3_pack_eq] simplifies [split3_pack] into a single [pack_pred_mask].

  Takes [lane_width] ([nat]) which is the lanes per vector.
  Takes [lane_pred] ([Z -> bool]) which is the lane comparison.
  Takes [maxima] ([list Z]) which holds [3 * lane_width] lane maxima.
*)
Lemma split3_pack_eq : forall lane_width lane_pred maxima,
  length maxima = (3 * lane_width)%nat ->
  split3_pack lane_width lane_pred maxima =
  pack_pred_mask (map lane_pred maxima).
Proof.
  intros lane_width lane_pred maxima Hlength.
  unfold split3_pack.
  rewrite pack3_groups_eq_app.
  - rewrite <- !map_app.
    rewrite split3_app.
    reflexivity.
  - rewrite length_map, length_firstn.
    lia.
  - rewrite length_map, length_firstn, length_skipn.
    lia.
Qed.

(**
  [word_masks_avx2] models the complete [wordMasksAVX2] kernel output [(within, zero)]
  on 24-word blocks.

  Takes [limit] ([Z]) which is the inclusive bound.
  Takes [blocks] ([list (list Z)]) which holds the 24-word blocks.
*)
Definition word_masks_avx2 (limit : Z) (blocks : list (list Z)) : Z * Z :=
  let maxima := blocks_max 24 blocks in
  (split3_pack 8 (avx2_within_lane limit) maxima,
   split3_pack 8 avx2_zero_lane maxima).

(**
  [wordMasksAVX2_within_equiv] proves bit [position] of [wordMasksAVX2]'s [within] mask
  holds iff word [position] is at most [limit] in every block.

  Takes [limit] ([Z]) which is the non-negative bound.
  Takes [blocks] ([list (list Z)]) which holds the 24-word blocks.
  Takes [position] ([nat]) which selects a word position in [0..23].
*)
Theorem wordMasksAVX2_within_equiv : forall limit blocks position,
  0 <= limit ->
  (position < 24)%nat ->
  word_block_wf 24 blocks ->
  (Z.testbit (fst (word_masks_avx2 limit blocks)) (Z.of_nat position) = true <->
   scalar_within_spec limit blocks position).
Proof.
  intros limit blocks position Hlim Hpos Hwell_formed.
  unfold word_masks_avx2.
  cbn [fst].
  assert (Hmlen : length (blocks_max 24 blocks) = 24%nat)
    by (apply blocks_max_length; exact Hwell_formed).
  rewrite split3_pack_eq by lia.
  rewrite pack_pred_mask_testbit.
  rewrite nth_indep with (d' := avx2_within_lane limit 0)
    by (rewrite length_map; lia).
  rewrite map_nth.
  unfold avx2_within_lane.
  rewrite Z.eqb_eq.
  rewrite umin_eq_right_iff.
  apply blocks_max_le_iff; assumption.
Qed.

(**
  [wordMasksAVX2_zero_equiv] proves bit [position] of [wordMasksAVX2]'s [zero] mask
  holds iff word [position] is zero in every 24-word block.

  Takes [limit] ([Z]) which is the inclusive bound.
  Takes [blocks] ([list (list Z)]) which holds the 24-word blocks.
  Takes [position] ([nat]) which selects a word position in [0..23].
*)
Theorem wordMasksAVX2_zero_equiv : forall limit blocks position,
  (position < 24)%nat ->
  word_block_wf 24 blocks ->
  (Z.testbit (snd (word_masks_avx2 limit blocks)) (Z.of_nat position) = true <->
   scalar_zero_spec blocks position).
Proof.
  intros limit blocks position Hpos Hwell_formed.
  unfold word_masks_avx2.
  cbn [snd].
  assert (Hmlen : length (blocks_max 24 blocks) = 24%nat)
    by (apply blocks_max_length; exact Hwell_formed).
  rewrite split3_pack_eq by lia.
  rewrite pack_pred_mask_testbit.
  rewrite nth_indep with (d' := avx2_zero_lane 0)
    by (rewrite length_map; lia).
  rewrite map_nth.
  unfold avx2_zero_lane.
  rewrite Z.eqb_eq.
  apply blocks_max_eq_zero_iff; assumption.
Qed.

(**
  [pair_blocks_48] groups pairs of consecutive 24-word blocks into 48-word AVX-512
  blocks.

  Takes [blocks] ([list (list Z)]) which holds an even number of 24-word blocks.
*)
Fixpoint pair_blocks_48 (blocks : list (list Z)) : list (list Z) :=
  match blocks with
  | first_block :: second_block :: rest =>
      (first_block ++ second_block) :: pair_blocks_48 rest
  | _ => []
  end.

(**
  [avx512_within_lane] models [VPCMPUD $2, Z3, Z_i, K1] ([lane_max <= limit]).

  Takes [limit] ([Z]) which is broadcast in [Z3].
  Takes [lane_max] ([Z]) which is the accumulated lane maximum.
*)
Definition avx512_within_lane (limit lane_max : Z) : bool :=
  Z.leb lane_max limit.

(**
  [avx512_zero_lane] models [VPCMPUD $0, Z4, Z_i, K2] ([lane_max = 0]).

  Takes [lane_max] ([Z]) which is the accumulated lane maximum.
*)
Definition avx512_zero_lane (lane_max : Z) : bool :=
  Z.eqb lane_max 0.

(**
  [word_masks_avx512] models [wordMasksAVX512]: 48-lane [VPMAXUD], [VPCMPUD] comparisons
  packed via [split3_pack 16], and [avx512_fold48_to_24].

  Takes [limit] ([Z]) which is the inclusive bound.
  Takes [blocks48] ([list (list Z)]) which holds the 48-word blocks.
*)
Definition word_masks_avx512 (limit : Z) (blocks48 : list (list Z)) : Z * Z :=
  let maxima := blocks_max 48 blocks48 in
  let within48 := split3_pack 16 (avx512_within_lane limit) maxima in
  let zero48 := split3_pack 16 avx512_zero_lane maxima in
  (avx512_fold48_to_24 within48, avx512_fold48_to_24 zero48).

(**
  [pair_blocks_48_wf] proves pairing well-formed 24-word blocks yields well-formed
  48-word blocks.

  Takes [blocks] ([list (list Z)]) which holds 24-word blocks.
*)
Lemma pair_blocks_48_wf : forall blocks,
  word_block_wf 24 blocks ->
  word_block_wf 48 (pair_blocks_48 blocks).
Proof.
  fix IH 1.
  intros [|first_block [|second_block rest]] Hwell_formed.
  - constructor.
  - constructor.
  - inversion Hwell_formed as [|? ? [Hlen1 Hnn1] Hwf1]; subst.
    inversion Hwf1 as [|? ? [Hlen2 Hnn2] Hwf2]; subst.
    cbn [pair_blocks_48].
    constructor.
    + split.
      * rewrite length_app.
        lia.
      * apply Forall_app.
        split; assumption.
    + apply IH.
      exact Hwf2.
Qed.

(**
  [forall_pair_blocks_iff] proves checking both lane [position] and lane [position + 24]
  across [pair_blocks_48 blocks] is equivalent to checking lane [position] across every
  individual 24-word block when [length blocks] is even.

  Takes [word_prop] ([Z -> Prop]) which is the lane property.
  Takes [position] ([nat]) which selects a lane below 24.
  Takes [blocks] ([list (list Z)]) which holds an even number of blocks.
*)
Lemma forall_pair_blocks_iff : forall (word_prop : Z -> Prop) position blocks,
  (position < 24)%nat ->
  Nat.Even (length blocks) ->
  word_block_wf 24 blocks ->
  (Forall (fun block => word_prop (nth position block 0))
          (pair_blocks_48 blocks) /\
   Forall (fun block => word_prop (nth (position + 24) block 0))
          (pair_blocks_48 blocks) <->
   Forall (fun block => word_prop (nth position block 0)) blocks).
Proof.
  intros word_prop position blocks Hpos [pairs Hpairs].
  revert blocks Hpairs.
  induction pairs as [|pairs IH]; intros blocks Hpairs Hwell_formed.
  - destruct blocks; [| cbn in Hpairs; lia].
    cbn.
    split.
    + intro.
      constructor.
    + intro.
      split; constructor.
  - destruct blocks as [|first_block [|second_block rest]];
      cbn in Hpairs; try lia.
    inversion Hwell_formed as [|? ? [Hlen1 Hnn1] Hwf1]; subst.
    inversion Hwf1 as [|? ? [Hlen2 Hnn2] Hwf2]; subst.
    cbn [pair_blocks_48].
    assert (Hlo : nth position (first_block ++ second_block) 0 =
                  nth position first_block 0)
      by (apply app_nth1; lia).
    assert (Hhi : nth (position + 24) (first_block ++ second_block) 0 =
                  nth position second_block 0).
    { rewrite app_nth2 by lia.
      replace (position + 24 - length first_block)%nat with position by lia.
      reflexivity. }
    split.
    + intros [Hf1 Hf2].
      inversion Hf1; subst.
      inversion Hf2; subst.
      rewrite Hlo in *.
      rewrite Hhi in *.
      constructor; [assumption |].
      constructor; [assumption |].
      apply IH; [lia | exact Hwf2 | split; assumption].
    + intro Hfa.
      inversion Hfa as [|? ? Hp1 Hfa1]; subst.
      inversion Hfa1 as [|? ? Hp2 Hfa2]; subst.
      destruct (proj2 (IH rest ltac:(lia) Hwf2) Hfa2) as [Hr1 Hr2].
      split; constructor; try assumption.
      * rewrite Hlo.
        exact Hp1.
      * rewrite Hhi.
        exact Hp2.
Qed.

(**
  [wordMasksAVX512_within_equiv] proves bit [position] of [wordMasksAVX512]'s folded
  24-bit [within] mask holds iff word [position] is at most [limit] in every 24-word
  block.

  Takes [limit] ([Z]) which is the non-negative bound.
  Takes [blocks] ([list (list Z)]) which holds an even number of 24-word blocks.
  Takes [position] ([nat]) which selects a word position in [0..23].
*)
Theorem wordMasksAVX512_within_equiv : forall limit blocks position,
  0 <= limit ->
  (position < 24)%nat ->
  Nat.Even (length blocks) ->
  word_block_wf 24 blocks ->
  (Z.testbit (fst (word_masks_avx512 limit (pair_blocks_48 blocks)))
             (Z.of_nat position) = true <->
   scalar_within_spec limit blocks position).
Proof.
  intros limit blocks position Hlim Hpos Heven Hwell_formed.
  assert (Hwf48 : word_block_wf 48 (pair_blocks_48 blocks))
    by (apply pair_blocks_48_wf; exact Hwell_formed).
  assert (Hmlen : length (blocks_max 48 (pair_blocks_48 blocks)) = 48%nat)
    by (apply blocks_max_length; exact Hwf48).
  unfold word_masks_avx512.
  cbn [fst].
  rewrite avx512_fold48_to_24_testbit by lia.
  replace (Z.ltb (Z.of_nat position) 24) with true
    by (symmetry; apply Z.ltb_lt; lia).
  rewrite split3_pack_eq by lia.
  rewrite andb_true_iff.
  rewrite pack_pred_mask_testbit.
  replace (Z.of_nat position + 24) with (Z.of_nat (position + 24)) by lia.
  rewrite pack_pred_mask_testbit.
  rewrite nth_indep with (n := position) (d' := avx512_within_lane limit 0)
    by (rewrite length_map; lia).
  rewrite nth_indep with (n := (position + 24)%nat)
                         (d' := avx512_within_lane limit 0)
    by (rewrite length_map; lia).
  rewrite !map_nth.
  unfold avx512_within_lane.
  rewrite !Z.leb_le.
  rewrite (blocks_max_le_iff 48 limit (pair_blocks_48 blocks) position)
    by (try lia; assumption).
  rewrite (blocks_max_le_iff 48 limit (pair_blocks_48 blocks) (position + 24))
    by (try lia; assumption).
  apply (forall_pair_blocks_iff (fun word => word <= limit)); assumption.
Qed.

(**
  [wordMasksAVX512_zero_equiv] proves bit [position] of [wordMasksAVX512]'s folded
  24-bit [zero] mask holds iff word [position] is zero in every 24-word block.

  Takes [limit] ([Z]) which is the inclusive bound.
  Takes [blocks] ([list (list Z)]) which holds an even number of 24-word blocks.
  Takes [position] ([nat]) which selects a word position in [0..23].
*)
Theorem wordMasksAVX512_zero_equiv : forall limit blocks position,
  (position < 24)%nat ->
  Nat.Even (length blocks) ->
  word_block_wf 24 blocks ->
  (Z.testbit (snd (word_masks_avx512 limit (pair_blocks_48 blocks)))
             (Z.of_nat position) = true <->
   scalar_zero_spec blocks position).
Proof.
  intros limit blocks position Hpos Heven Hwell_formed.
  assert (Hwf48 : word_block_wf 48 (pair_blocks_48 blocks))
    by (apply pair_blocks_48_wf; exact Hwell_formed).
  assert (Hmlen : length (blocks_max 48 (pair_blocks_48 blocks)) = 48%nat)
    by (apply blocks_max_length; exact Hwf48).
  unfold word_masks_avx512.
  cbn [snd].
  rewrite avx512_fold48_to_24_testbit by lia.
  replace (Z.ltb (Z.of_nat position) 24) with true
    by (symmetry; apply Z.ltb_lt; lia).
  rewrite split3_pack_eq by lia.
  rewrite andb_true_iff.
  rewrite pack_pred_mask_testbit.
  replace (Z.of_nat position + 24) with (Z.of_nat (position + 24)) by lia.
  rewrite pack_pred_mask_testbit.
  rewrite nth_indep with (n := position) (d' := avx512_zero_lane 0)
    by (rewrite length_map; lia).
  rewrite nth_indep with (n := (position + 24)%nat) (d' := avx512_zero_lane 0)
    by (rewrite length_map; lia).
  rewrite !map_nth.
  unfold avx512_zero_lane.
  rewrite !Z.eqb_eq.
  rewrite (blocks_max_eq_zero_iff 48 (pair_blocks_48 blocks) position)
    by (try lia; assumption).
  rewrite (blocks_max_eq_zero_iff 48 (pair_blocks_48 blocks) (position + 24))
    by (try lia; assumption).
  apply (forall_pair_blocks_iff (fun word => word = 0)); assumption.
Qed.

(**
  [word_masks_neon] models [wordMasksNEON]: 24-lane [VUMAX] across 6 four-lane NEON
  registers, [VCMHS]/[VCMEQ], and weighted [VSHL $4] + [VORR] + [VADDV] captured
  directly by [SimdLanes.neon_weighted_vaddv].

  Takes [limit] ([Z]) which is the inclusive bound.
  Takes [blocks] ([list (list Z)]) which holds the 24-word blocks.
*)
Definition word_masks_neon (limit : Z) (blocks : list (list Z)) : Z * Z :=
  let maxima := blocks_max 24 blocks in
  let within_pred := fun group lane => Z.leb (nth (4 * group + lane) maxima 0) limit in
  let zero_pred := fun group lane => Z.eqb (nth (4 * group + lane) maxima 0) 0 in
  (neon_weighted_vaddv within_pred, neon_weighted_vaddv zero_pred).

(**
  [wordMasksNEON_within_equiv] proves bit [position] of [wordMasksNEON]'s [within] mask
  holds iff word [position] is at most [limit] in every block.

  Takes [limit] ([Z]) which is the non-negative bound.
  Takes [blocks] ([list (list Z)]) which holds the 24-word blocks.
  Takes [position] ([nat]) which selects a word position in [0..23].
*)
Theorem wordMasksNEON_within_equiv : forall limit blocks position,
  0 <= limit ->
  (position < 24)%nat ->
  word_block_wf 24 blocks ->
  (Z.testbit (fst (word_masks_neon limit blocks)) (Z.of_nat position) = true <->
   scalar_within_spec limit blocks position).
Proof.
  intros limit blocks position Hlim Hpos Hwell_formed.
  unfold word_masks_neon.
  cbn [fst].
  set (group := (position / 4)%nat).
  set (lane := (position mod 4)%nat).
  pose proof (Nat.div_mod position 4 ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound position 4 ltac:(lia)) as Hmod.
  assert (Hsplit : position = (4 * group + lane)%nat) by (unfold group, lane; lia).
  assert (Hgroup : (group < 6)%nat) by (unfold group; lia).
  assert (Hlane : (lane < 4)%nat) by (unfold lane; lia).
  rewrite Hsplit.
  rewrite neon_weighted_vaddv_testbit by assumption.
  rewrite Z.leb_le.
  apply blocks_max_le_iff; [exact Hlim | lia | exact Hwell_formed].
Qed.

(**
  [wordMasksNEON_zero_equiv] proves bit [position] of [wordMasksNEON]'s [zero] mask
  holds iff word [position] is zero in every 24-word block.

  Takes [limit] ([Z]) which is the inclusive bound.
  Takes [blocks] ([list (list Z)]) which holds the 24-word blocks.
  Takes [position] ([nat]) which selects a word position in [0..23].
*)
Theorem wordMasksNEON_zero_equiv : forall limit blocks position,
  (position < 24)%nat ->
  word_block_wf 24 blocks ->
  (Z.testbit (snd (word_masks_neon limit blocks)) (Z.of_nat position) = true <->
   scalar_zero_spec blocks position).
Proof.
  intros limit blocks position Hpos Hwell_formed.
  unfold word_masks_neon.
  cbn [snd].
  set (group := (position / 4)%nat).
  set (lane := (position mod 4)%nat).
  pose proof (Nat.div_mod position 4 ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound position 4 ltac:(lia)) as Hmod.
  assert (Hsplit : position = (4 * group + lane)%nat) by (unfold group, lane; lia).
  assert (Hgroup : (group < 6)%nat) by (unfold group; lia).
  assert (Hlane : (lane < 4)%nat) by (unfold lane; lia).
  rewrite Hsplit.
  rewrite neon_weighted_vaddv_testbit by assumption.
  rewrite Z.eqb_eq.
  apply blocks_max_eq_zero_iff; [lia | exact Hwell_formed].
Qed.

(**
  [record_word_mask] is the 24-bit mask [0xffffff] selecting one record block.
*)
Definition record_word_mask : Z := 2 ^ 24 - 1.

(**
  [verified_bytes_ok] models the bitmask acceptance test in [wire.verifiedBytes].

  Takes [bounded] ([Z]) which selects bounded word positions.
  Takes [padding] ([Z]) which selects zero-padding word positions.
  Takes [within] ([Z]) which holds the SIMD [within] mask.
  Takes [zero] ([Z]) which holds the SIMD [zero] mask.
*)
Definition verified_bytes_ok (bounded padding within zero : Z) : Prop :=
  Z.land (Z.lor (Z.ldiff bounded within) (Z.ldiff padding zero))
         record_word_mask = 0.

(**
  [verified_bytes_ok_iff] proves [verified_bytes_ok] holds iff every selected [bounded]
  position (< 24) has its [within] bit set and every selected [padding] position (< 24)
  has its [zero] bit set.

  Takes [bounded] ([Z]) which selects bounded word positions.
  Takes [padding] ([Z]) which selects zero-padding word positions.
  Takes [within] ([Z]) which holds the SIMD [within] mask.
  Takes [zero] ([Z]) which holds the SIMD [zero] mask.
*)
Theorem verified_bytes_ok_iff : forall bounded padding within zero,
  verified_bytes_ok bounded padding within zero <->
  (forall position,
     (position < 24)%nat ->
     (Z.testbit bounded (Z.of_nat position) = true ->
      Z.testbit within (Z.of_nat position) = true) /\
     (Z.testbit padding (Z.of_nat position) = true ->
      Z.testbit zero (Z.of_nat position) = true)).
Proof.
  intros bounded padding within zero.
  unfold verified_bytes_ok, record_word_mask.
  replace (2 ^ 24 - 1) with (Z.ones 24) by reflexivity.
  split.
  - intros Hzero position Hpos.
    assert (Hbit : Z.testbit
                     (Z.land (Z.lor (Z.ldiff bounded within)
                                    (Z.ldiff padding zero))
                             (Z.ones 24))
                     (Z.of_nat position) = false).
    { rewrite Hzero.
      apply Z.bits_0. }
    rewrite Z.land_spec, Z.lor_spec, !Z.ldiff_spec in Hbit.
    rewrite Z.ones_spec_low in Hbit by lia.
    rewrite andb_true_r in Hbit.
    apply orb_false_iff in Hbit as [Hbound Hpad].
    split.
    + intro Hbt.
      rewrite Hbt in Hbound.
      cbn in Hbound.
      apply negb_false_iff in Hbound.
      exact Hbound.
    + intro Hpt.
      rewrite Hpt in Hpad.
      cbn in Hpad.
      apply negb_false_iff in Hpad.
      exact Hpad.
  - intro Hall.
    apply Z.bits_inj'.
    intros bit Hbit.
    rewrite Z.bits_0, Z.land_spec.
    destruct (Z.ltb_spec bit 24).
    + rewrite Z.ones_spec_low by lia.
      rewrite andb_true_r, Z.lor_spec, !Z.ldiff_spec.
      destruct (Hall (Z.to_nat bit) ltac:(lia)) as [Hbound Hpad].
      rewrite Z2Nat.id in Hbound, Hpad by lia.
      apply orb_false_iff.
      split.
      * destruct (Z.testbit bounded bit) eqn:Ebound.
        -- rewrite (Hbound eq_refl).
           reflexivity.
        -- reflexivity.
      * destruct (Z.testbit padding bit) eqn:Epad.
        -- rewrite (Hpad eq_refl).
           reflexivity.
        -- reflexivity.
    + rewrite Z.ones_spec_high by lia.
      apply andb_false_r.
Qed.
