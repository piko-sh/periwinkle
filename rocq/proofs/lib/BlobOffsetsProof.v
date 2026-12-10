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
  [pair_valid] states that one adjacent offset pair is strictly increasing with entry
  length at most [max_entry].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [start_offset] ([Z]) which is the entry start offset.
  Takes [end_offset] ([Z]) which is the entry end offset.
*)
Definition pair_valid (max_entry start_offset end_offset : Z) : Prop :=
  start_offset < end_offset /\ end_offset - start_offset <= max_entry.

(**
  [pair_valid_b] decides [pair_valid] as a Boolean predicate.

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [start_offset] ([Z]) which is the entry start offset.
  Takes [end_offset] ([Z]) which is the entry end offset.
*)
Definition pair_valid_b (max_entry start_offset end_offset : Z) : bool :=
  Z.ltb start_offset end_offset &&
  Z.leb (end_offset - start_offset) max_entry.

(**
  [pair_valid_b_true_iff] relates [pair_valid_b] to [pair_valid].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [start_offset] ([Z]) which is the entry start offset.
  Takes [end_offset] ([Z]) which is the entry end offset.
*)
Lemma pair_valid_b_true_iff : forall max_entry start_offset end_offset,
  pair_valid_b max_entry start_offset end_offset = true <->
  pair_valid max_entry start_offset end_offset.
Proof.
  intros max_entry start_offset end_offset.
  unfold pair_valid_b, pair_valid.
  rewrite andb_true_iff.
  rewrite Z.ltb_lt.
  rewrite Z.leb_le.
  reflexivity.
Qed.

(**
  [pairs_of] builds the list of adjacent offset pairs from [offsets].

  Takes [offsets] ([list Z]) which holds the offset sequence.
*)
Fixpoint pairs_of (offsets : list Z) : list (Z * Z) :=
  match offsets with
  | [] => []
  | start_offset :: rest =>
      match rest with
      | [] => []
      | end_offset :: _ => (start_offset, end_offset) :: pairs_of rest
      end
  end.

(**
  [offsets_valid_scalar] specifies that every adjacent offset pair in [offsets]
  satisfies [pair_valid].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [offsets] ([list Z]) which holds the offset sequence.
*)
Definition offsets_valid_scalar (max_entry : Z) (offsets : list Z) : Prop :=
  Forall (fun pair => pair_valid max_entry (fst pair) (snd pair))
         (pairs_of offsets).

(**
  [scalar_tail_check] models the Go scalar tail loop checking every adjacent pair in
  [offsets].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [offsets] ([list Z]) which holds the tail offsets.
*)
Fixpoint scalar_tail_check (max_entry : Z) (offsets : list Z) : bool :=
  match offsets with
  | [] => true
  | start_offset :: rest =>
      match rest with
      | [] => true
      | end_offset :: _ =>
          pair_valid_b max_entry start_offset end_offset &&
          scalar_tail_check max_entry rest
      end
  end.

(**
  [scalar_tail_check_true_iff] proves [scalar_tail_check] decides
  [offsets_valid_scalar].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [offsets] ([list Z]) which holds the offset sequence.
*)
Theorem scalar_tail_check_true_iff : forall max_entry offsets,
  scalar_tail_check max_entry offsets = true <->
  offsets_valid_scalar max_entry offsets.
Proof.
  intros max_entry offsets.
  unfold offsets_valid_scalar.
  induction offsets as [|start_offset rest IH].
  - cbn.
    split; [intro; constructor | intro; reflexivity].
  - destruct rest as [|end_offset tail].
    + cbn.
      split; [intro; constructor | intro; reflexivity].
    + change (scalar_tail_check max_entry (start_offset :: end_offset :: tail))
        with (pair_valid_b max_entry start_offset end_offset &&
              scalar_tail_check max_entry (end_offset :: tail)).
      change (pairs_of (start_offset :: end_offset :: tail))
        with ((start_offset, end_offset) :: pairs_of (end_offset :: tail)).
      rewrite andb_true_iff.
      rewrite pair_valid_b_true_iff.
      rewrite IH.
      split.
      * intros [Hpair Hrest].
        constructor; assumption.
      * intro Hfa.
        inversion Hfa; subst.
        split; assumption.
Qed.

(**
  [u_sub_mod] models wrapping unsigned subtraction modulo [2^width].

  Takes [width] ([Z]) which is the lane bit width.
  Takes [start_offset] ([Z]) which is the subtrahend.
  Takes [end_offset] ([Z]) which is the minuend.
*)
Definition u_sub_mod (width start_offset end_offset : Z) : Z :=
  (end_offset - start_offset) mod lane_bound width.

(**
  [u_sub_mod_exact] shows wrapping subtraction equals exact subtraction when [0 <=
  start_offset < end_offset < 2^width].

  Takes [width] ([Z]) which is the lane bit width.
  Takes [start_offset] ([Z]) which is the start offset.
  Takes [end_offset] ([Z]) which is the end offset.
*)
Lemma u_sub_mod_exact : forall width start_offset end_offset,
  0 <= start_offset < lane_bound width ->
  0 <= end_offset < lane_bound width ->
  start_offset < end_offset ->
  u_sub_mod width start_offset end_offset = end_offset - start_offset.
Proof.
  intros width start_offset end_offset Hstart Hend Hlt.
  unfold u_sub_mod.
  apply Z.mod_small.
  lia.
Qed.

(**
  [avx2_lane_pass] models one lane of [blobOffsets16AVX2] ([width = 16]) or
  [blobOffsetsAVX2] ([width = 32]): [VPSUB], sign-flip [VPXOR], signed [VPCMPGT],
  unsigned [VPMAXU] + [VPCMPEQ] against [max_entry], and [VPAND].

  Takes [width] ([Z]) which is the lane width in bits.
  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [start_offset] ([Z]) which is the start offset.
  Takes [end_offset] ([Z]) which is the end offset.
*)
Definition avx2_lane_pass (width max_entry start_offset end_offset : Z) : bool :=
  let diff := u_sub_mod width start_offset end_offset in
  let order_ok :=
    Z.ltb (to_signed width (sign_flip width start_offset))
          (to_signed width (sign_flip width end_offset)) in
  let length_ok := Z.eqb (Z.max max_entry diff) max_entry in
  order_ok && length_ok.

(**
  [avx2_lane_pass_iff] proves one AVX2 lane succeeds iff [pair_valid] holds.

  Takes [width] ([Z]) which is the lane width in bits.
  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [start_offset] ([Z]) which is the start offset.
  Takes [end_offset] ([Z]) which is the end offset.
*)
Theorem avx2_lane_pass_iff : forall width max_entry start_offset end_offset,
  0 < width ->
  0 <= start_offset < lane_bound width ->
  0 <= end_offset < lane_bound width ->
  (avx2_lane_pass width max_entry start_offset end_offset = true <->
   pair_valid max_entry start_offset end_offset).
Proof.
  intros width max_entry start_offset end_offset Hwidth Hstart Hend.
  unfold avx2_lane_pass, pair_valid.
  rewrite andb_true_iff.
  rewrite Z.ltb_lt.
  rewrite Z.eqb_eq.
  rewrite sign_flip_lt_iff by assumption.
  rewrite umax_eq_left_iff.
  split.
  - intros [Hlt Hle].
    rewrite u_sub_mod_exact in Hle by assumption.
    split; assumption.
  - intros [Hlt Hle].
    rewrite u_sub_mod_exact by assumption.
    split; assumption.
Qed.

(**
  [expand_lane_bytes_16] turns each 16-bit lane mask (0xFFFF or 0x0000) into two byte
  values (255 or 0) as inspected by [VPMOVMSKB].

  Takes [flags] ([list bool]) which holds the lane comparison flags.
*)
Fixpoint expand_lane_bytes_16 (flags : list bool) : list Z :=
  match flags with
  | [] => []
  | flag :: rest =>
      let byte_val := if flag then 255 else 0 in
      byte_val :: byte_val :: expand_lane_bytes_16 rest
  end.

(**
  [expand_lane_bytes_16_length] gives the byte length of [expand_lane_bytes_16].

  Takes [flags] ([list bool]) which holds the lane comparison flags.
*)
Lemma expand_lane_bytes_16_length : forall flags,
  length (expand_lane_bytes_16 flags) = (2 * length flags)%nat.
Proof.
  induction flags as [|flag rest IH].
  - reflexivity.
  - cbn [expand_lane_bytes_16 length].
    lia.
Qed.

(**
  [blob_offsets_16_avx2_block] models one 16-lane iteration of [blobOffsets16AVX2]:
  [VPMOVMSKB] compared against [2^32 - 1] ([-1]).

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [starts] ([list Z]) which holds the 16 start offsets.
  Takes [ends] ([list Z]) which holds the 16 end offsets.
*)
Definition blob_offsets_16_avx2_block
  (max_entry : Z) (starts ends : list Z) : bool :=
  let lanes := map2 (avx2_lane_pass 16 max_entry) starts ends in
  Z.eqb (vpmovmskb (expand_lane_bytes_16 lanes)) (2 ^ 32 - 1).

(**
  [vpmovmskb_expand_16_all_iff] shows [VPMOVMSKB] on expanded 16-bit masks equals [2^(2
  * length flags) - 1] iff every lane predicate is [true].

  Takes [flags] ([list bool]) which holds the lane comparison flags.
*)
Lemma vpmovmskb_expand_16_all_iff : forall flags,
  vpmovmskb (expand_lane_bytes_16 flags) =
  2 ^ Z.of_nat (2 * length flags) - 1 <->
  Forall (fun flag => flag = true) flags.
Proof.
  intro flags.
  unfold vpmovmskb.
  assert (Hlength :
    length (map (fun byte_val => Z.testbit byte_val 7)
                (expand_lane_bytes_16 flags)) =
    (2 * length flags)%nat).
  { rewrite length_map.
    apply expand_lane_bytes_16_length. }
  rewrite <- Hlength.
  rewrite pack_pred_mask_all_true_iff.
  clear Hlength.
  induction flags as [|flag rest IH].
  - cbn.
    split; intro H; constructor.
  - cbn [expand_lane_bytes_16 map].
    split.
    + intro Hfa.
      inversion Hfa as [|? ? Hb1 Hrest1]; subst.
      inversion Hrest1 as [|? ? Hb2 Hrest2]; subst.
      destruct flag.
      * constructor; [reflexivity | apply IH; exact Hrest2].
      * cbn in Hb1.
        discriminate.
    + intro Hfa.
      inversion Hfa as [|? ? Hb Hrest]; subst.
      constructor; [reflexivity | constructor; [reflexivity | apply IH; exact Hrest]].
Qed.

(**
  [forall_map2_true_iff] converts [Forall (fun flag => flag = true)] over a zipped lane
  predicate into [Forall2].

  Takes [lane_pred] ([Z -> Z -> bool]) which is the lane predicate.
  Takes [starts] ([list Z]) which holds the left lane values.
  Takes [ends] ([list Z]) which holds the right lane values.
*)
Lemma forall_map2_true_iff :
  forall (lane_pred : Z -> Z -> bool) (starts ends : list Z),
  length starts = length ends ->
  (Forall (fun flag => flag = true) (map2 lane_pred starts ends) <->
   Forall2 (fun start_offset end_offset =>
              lane_pred start_offset end_offset = true) starts ends).
Proof.
  intros lane_pred starts.
  induction starts as [|start_offset starts_rest IH];
    intros [|end_offset ends_rest] Hlength; cbn in *; try lia.
  - split; intro H; constructor.
  - split.
    + intro Hfa.
      inversion Hfa; subst.
      constructor; [assumption | apply IH; [lia | assumption]].
    + intro Hfa.
      inversion Hfa; subst.
      constructor; [assumption | apply IH; [lia | assumption]].
Qed.

(**
  [blob_offsets_16_avx2_block_iff] proves one 16-lane block of [blobOffsets16AVX2]
  succeeds iff every lane pair satisfies [pair_valid].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [starts] ([list Z]) which holds 16 start offsets in [0, 2^16).
  Takes [ends] ([list Z]) which holds 16 end offsets in [0, 2^16).
*)
Theorem blob_offsets_16_avx2_block_iff : forall max_entry starts ends,
  length starts = 16%nat ->
  length ends = 16%nat ->
  Forall (fun offset => 0 <= offset < 65536) starts ->
  Forall (fun offset => 0 <= offset < 65536) ends ->
  (blob_offsets_16_avx2_block max_entry starts ends = true <->
   Forall2 (pair_valid max_entry) starts ends).
Proof.
  intros max_entry starts ends Hstarts Hends Hbound_starts Hbound_ends.
  unfold blob_offsets_16_avx2_block.
  rewrite Z.eqb_eq.
  set (lanes := map2 (avx2_lane_pass 16 max_entry) starts ends).
  assert (Hlanes_len : length lanes = 16%nat).
  { unfold lanes.
    rewrite map2_length.
    lia. }
  replace (2 ^ 32 - 1) with (2 ^ Z.of_nat (2 * length lanes) - 1)
    by (rewrite Hlanes_len; reflexivity).
  rewrite vpmovmskb_expand_16_all_iff.
  unfold lanes.
  rewrite forall_map2_true_iff by lia.
  assert (Hlength : length starts = length ends) by lia.
  clear Hlanes_len lanes Hstarts Hends.
  revert ends Hlength Hbound_starts Hbound_ends.
  induction starts as [|start_offset starts_rest IH];
    intros [|end_offset ends_rest] Hlength Hbound_starts Hbound_ends;
    cbn in *; try lia.
  - split; intro H; constructor.
  - inversion Hbound_starts as [|? ? Hstart Hstarts_rest]; subst.
    inversion Hbound_ends as [|? ? Hend Hends_rest]; subst.
    split.
    + intro Hfa.
      inversion Hfa; subst.
      constructor.
      * apply (avx2_lane_pass_iff 16 max_entry start_offset end_offset);
          unfold lane_bound; try lia; assumption.
      * apply IH; try lia; assumption.
    + intro Hfa.
      inversion Hfa; subst.
      constructor.
      * apply (avx2_lane_pass_iff 16 max_entry start_offset end_offset);
          unfold lane_bound; try lia; assumption.
      * apply IH; try lia; assumption.
Qed.

(**
  [blob_offsets_avx2_block] models one 8-lane iteration of [blobOffsetsAVX2]:
  [VMOVMSKPS] extracts one bit per 32-bit lane and compares against [255].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [starts] ([list Z]) which holds 8 start offsets.
  Takes [ends] ([list Z]) which holds 8 end offsets.
*)
Definition blob_offsets_avx2_block
  (max_entry : Z) (starts ends : list Z) : bool :=
  let lanes := map2 (avx2_lane_pass 32 max_entry) starts ends in
  Z.eqb (pack_pred_mask lanes) 255.

(**
  [blob_offsets_avx2_block_iff] proves one 8-lane block of [blobOffsetsAVX2] succeeds
  iff every lane pair satisfies [pair_valid].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [starts] ([list Z]) which holds 8 start offsets in [0, 2^32).
  Takes [ends] ([list Z]) which holds 8 end offsets in [0, 2^32).
*)
Theorem blob_offsets_avx2_block_iff : forall max_entry starts ends,
  length starts = 8%nat ->
  length ends = 8%nat ->
  Forall (fun offset => 0 <= offset < 4294967296) starts ->
  Forall (fun offset => 0 <= offset < 4294967296) ends ->
  (blob_offsets_avx2_block max_entry starts ends = true <->
   Forall2 (pair_valid max_entry) starts ends).
Proof.
  intros max_entry starts ends Hstarts Hends Hbound_starts Hbound_ends.
  unfold blob_offsets_avx2_block.
  rewrite Z.eqb_eq.
  set (lanes := map2 (avx2_lane_pass 32 max_entry) starts ends).
  assert (Hlanes_len : length lanes = 8%nat).
  { unfold lanes.
    rewrite map2_length.
    lia. }
  replace 255 with (2 ^ Z.of_nat (length lanes) - 1)
    by (rewrite Hlanes_len; reflexivity).
  rewrite pack_pred_mask_all_true_iff.
  unfold lanes.
  rewrite forall_map2_true_iff by lia.
  assert (Hlength : length starts = length ends) by lia.
  clear Hlanes_len lanes Hstarts Hends.
  revert ends Hlength Hbound_starts Hbound_ends.
  induction starts as [|start_offset starts_rest IH];
    intros [|end_offset ends_rest] Hlength Hbound_starts Hbound_ends;
    cbn in *; try lia.
  - split; intro H; constructor.
  - inversion Hbound_starts as [|? ? Hstart Hstarts_rest]; subst.
    inversion Hbound_ends as [|? ? Hend Hends_rest]; subst.
    split.
    + intro Hfa.
      inversion Hfa; subst.
      constructor.
      * apply (avx2_lane_pass_iff 32 max_entry start_offset end_offset);
          unfold lane_bound; try lia; assumption.
      * apply IH; try lia; assumption.
    + intro Hfa.
      inversion Hfa; subst.
      constructor.
      * apply (avx2_lane_pass_iff 32 max_entry start_offset end_offset);
          unfold lane_bound; try lia; assumption.
      * apply IH; try lia; assumption.
Qed.

(**
  [avx512_k1_fail] models [VPCMPUD $5, Z1, Z0, K1] (order violation).

  Takes [start_offset] ([Z]) which is the start offset.
  Takes [end_offset] ([Z]) which is the end offset.
*)
Definition avx512_k1_fail (start_offset end_offset : Z) : bool :=
  Z.leb end_offset start_offset.

(**
  [avx512_k2_fail] models [VPCMPUD $6, Z2, Z3, K2] (length violation).

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [start_offset] ([Z]) which is the start offset.
  Takes [end_offset] ([Z]) which is the end offset.
*)
Definition avx512_k2_fail (max_entry start_offset end_offset : Z) : bool :=
  Z.ltb max_entry (u_sub_mod 32 start_offset end_offset).

(**
  [blob_offsets_avx512_block] models one 16-lane iteration of [blobOffsetsAVX512]:
  [KORTESTW K1, K2] tests [Z.lor mask1 mask2 = 0].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [starts] ([list Z]) which holds 16 start offsets.
  Takes [ends] ([list Z]) which holds 16 end offsets.
*)
Definition blob_offsets_avx512_block
  (max_entry : Z) (starts ends : list Z) : bool :=
  let mask1 := pack_pred_mask (map2 avx512_k1_fail starts ends) in
  let mask2 := pack_pred_mask (map2 (avx512_k2_fail max_entry) starts ends) in
  Z.eqb (Z.lor mask1 mask2) 0.

(**
  [lor_nonneg_zero_iff] proves [Z.lor left right = 0] iff both masks are zero.

  Takes [left] ([Z]) which is the first non-negative mask.
  Takes [right] ([Z]) which is the second non-negative mask.
*)
Lemma lor_nonneg_zero_iff : forall left right,
  0 <= left ->
  0 <= right ->
  (Z.lor left right = 0 <-> left = 0 /\ right = 0).
Proof.
  intros left right Hleft Hright.
  split.
  - intro Hlor.
    split; apply Z.bits_inj'; intros bit Hbit; rewrite Z.bits_0.
    + assert (Hzero : Z.testbit (Z.lor left right) bit = false)
        by (rewrite Hlor; apply Z.bits_0).
      rewrite Z.lor_spec in Hzero.
      apply orb_false_iff in Hzero.
      exact (proj1 Hzero).
    + assert (Hzero : Z.testbit (Z.lor left right) bit = false)
        by (rewrite Hlor; apply Z.bits_0).
      rewrite Z.lor_spec in Hzero.
      apply orb_false_iff in Hzero.
      exact (proj2 Hzero).
  - intros [-> ->].
    reflexivity.
Qed.

(**
  [blob_offsets_avx512_block_iff] proves one 16-lane block of [blobOffsetsAVX512]
  succeeds iff every lane pair satisfies [pair_valid].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [starts] ([list Z]) which holds 16 start offsets in [0, 2^32).
  Takes [ends] ([list Z]) which holds 16 end offsets in [0, 2^32).
*)
Theorem blob_offsets_avx512_block_iff : forall max_entry starts ends,
  length starts = 16%nat ->
  length ends = 16%nat ->
  Forall (fun offset => 0 <= offset < 4294967296) starts ->
  Forall (fun offset => 0 <= offset < 4294967296) ends ->
  (blob_offsets_avx512_block max_entry starts ends = true <->
   Forall2 (pair_valid max_entry) starts ends).
Proof.
  intros max_entry starts ends Hstarts Hends Hbound_starts Hbound_ends.
  unfold blob_offsets_avx512_block.
  rewrite Z.eqb_eq.
  pose proof (pack_pred_mask_bounds (map2 avx512_k1_fail starts ends))
    as [Hmask1 _].
  pose proof (pack_pred_mask_bounds (map2 (avx512_k2_fail max_entry) starts ends))
    as [Hmask2 _].
  rewrite lor_nonneg_zero_iff by assumption.
  rewrite !pack_pred_mask_zero_iff.
  assert (Hlength : length starts = length ends) by lia.
  clear Hmask1 Hmask2 Hstarts Hends.
  revert ends Hlength Hbound_starts Hbound_ends.
  induction starts as [|start_offset starts_rest IH];
    intros [|end_offset ends_rest] Hlength Hbound_starts Hbound_ends;
    cbn in *; try lia.
  - split.
    + intros _.
      constructor.
    + intros _.
      split; constructor.
  - inversion Hbound_starts as [|? ? Hstart Hstarts_rest]; subst.
    inversion Hbound_ends as [|? ? Hend Hends_rest]; subst.
    split.
    + intros [Hf1 Hf2].
      inversion Hf1 as [|? ? Hk1 Hr1]; subst.
      inversion Hf2 as [|? ? Hk2 Hr2]; subst.
      unfold avx512_k1_fail in Hk1.
      unfold avx512_k2_fail in Hk2.
      apply Z.leb_gt in Hk1.
      apply Z.ltb_ge in Hk2.
      rewrite u_sub_mod_exact in Hk2 by (unfold lane_bound; lia).
      constructor.
      * unfold pair_valid.
        split; assumption.
      * apply IH; try lia; try assumption.
        split; assumption.
    + intro Hfa.
      inversion Hfa as [|? ? ? ? Hpair Hrest]; subst.
      destruct Hpair as [Hlt Hle].
      destruct (proj2 (IH ends_rest ltac:(lia) Hstarts_rest Hends_rest) Hrest)
        as [Hr1 Hr2].
      split; constructor; try assumption.
      * unfold avx512_k1_fail.
        apply Z.leb_gt.
        exact Hlt.
      * unfold avx512_k2_fail.
        rewrite u_sub_mod_exact by (unfold lane_bound; lia).
        apply Z.ltb_ge.
        exact Hle.
Qed.

(**
  [neon_lane_err] models one NEON lane of [blobOffsets16NEON] ([width = 16]) or
  [blobOffsetsNEON] ([width = 32]): [VCMHS] OR [VCMHI] producing all-ones [2^width - 1]
  on failure and [0] on success.

  Takes [width] ([Z]) which is the lane width in bits.
  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [start_offset] ([Z]) which is the start offset.
  Takes [end_offset] ([Z]) which is the end offset.
*)
Definition neon_lane_err (width max_entry start_offset end_offset : Z) : Z :=
  let all_ones := lane_bound width - 1 in
  let err_order := if Z.leb end_offset start_offset then all_ones else 0 in
  let err_len :=
    if Z.ltb max_entry (u_sub_mod width start_offset end_offset)
    then all_ones else 0 in
  Z.lor err_order err_len.

(**
  [neon_lane_err_zero_iff] proves one NEON error lane is zero iff [pair_valid] holds.

  Takes [width] ([Z]) which is the lane width in bits.
  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [start_offset] ([Z]) which is the start offset.
  Takes [end_offset] ([Z]) which is the end offset.
*)
Lemma neon_lane_err_zero_iff : forall width max_entry start_offset end_offset,
  0 < width ->
  0 <= start_offset < lane_bound width ->
  0 <= end_offset < lane_bound width ->
  (neon_lane_err width max_entry start_offset end_offset = 0 <->
   pair_valid max_entry start_offset end_offset).
Proof.
  intros width max_entry start_offset end_offset Hwidth Hstart Hend.
  assert (Hpos : 0 < lane_bound width - 1).
  { unfold lane_bound.
    assert (Hpow : 2 <= 2 ^ width).
    { replace 2 with (2 ^ 1) by reflexivity.
      apply Z.pow_le_mono_r; lia. }
    lia. }
  unfold neon_lane_err, pair_valid.
  destruct (Z.leb_spec end_offset start_offset) as [Hge | Hlt].
  - rewrite Z.lor_comm.
    destruct (Z.ltb_spec max_entry (u_sub_mod width start_offset end_offset)).
    + rewrite Z.lor_diag.
      split; lia.
    + rewrite Z.lor_0_l.
      split; lia.
  - rewrite Z.lor_0_l.
    rewrite u_sub_mod_exact by assumption.
    destruct (Z.ltb_spec max_entry (end_offset - start_offset)); split; lia.
Qed.

(**
  [list_umax] models [VUMAXV]: horizontal unsigned maximum over lanes.

  Takes [lanes] ([list Z]) which holds non-negative lane values.
*)
Fixpoint list_umax (lanes : list Z) : Z :=
  match lanes with
  | [] => 0
  | lane :: rest => Z.max lane (list_umax rest)
  end.

(**
  [list_umax_zero_iff] proves [VUMAXV] returns [0] iff every non-negative lane is [0].

  Takes [lanes] ([list Z]) which holds non-negative lane values.
*)
Lemma list_umax_zero_iff : forall lanes,
  Forall (fun lane => 0 <= lane) lanes ->
  (list_umax lanes = 0 <-> Forall (fun lane => lane = 0) lanes).
Proof.
  induction lanes as [|lane rest IH]; intro Hnonneg.
  - cbn.
    split; intro H; [constructor | reflexivity].
  - inversion Hnonneg as [|? ? Hlane Hrest]; subst.
    cbn [list_umax].
    assert (Hrest_nonneg : 0 <= list_umax rest).
    { clear -Hrest.
      induction rest as [|head tail IHr]; cbn; [lia |].
      inversion Hrest; subst.
      specialize (IHr ltac:(assumption)).
      lia. }
    split.
    + intro Hmax.
      constructor; [lia | apply IH; [exact Hrest | lia]].
    + intro Hfa.
      inversion Hfa as [|? ? Hzero Hrest0]; subst.
      apply IH in Hrest0; [lia | exact Hrest].
Qed.

(**
  [blob_offsets_neon_block] models one two-vector NEON iteration of [blobOffsetsNEON]
  ([width = 32], 8 lanes) or [blobOffsets16NEON] ([width = 16], 16 lanes): per-lane
  [VCMHS]/[VCMHI]/[VORR] followed by [VUMAXV = 0].

  Takes [width] ([Z]) which is the lane width (16 or 32).
  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [starts] ([list Z]) which holds the start offsets.
  Takes [ends] ([list Z]) which holds the end offsets.
*)
Definition blob_offsets_neon_block
  (width max_entry : Z) (starts ends : list Z) : bool :=
  Z.eqb (list_umax (map2 (neon_lane_err width max_entry) starts ends)) 0.

(**
  [neon_lane_err_nonneg] proves [neon_lane_err] is always non-negative.

  Takes [width] ([Z]) which is the lane width in bits.
  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [start_offset] ([Z]) which is the start offset.
  Takes [end_offset] ([Z]) which is the end offset.
*)
Lemma neon_lane_err_nonneg : forall width max_entry start_offset end_offset,
  0 < width ->
  0 <= neon_lane_err width max_entry start_offset end_offset.
Proof.
  intros width max_entry start_offset end_offset Hwidth.
  assert (Hpos : 0 <= lane_bound width - 1).
  { unfold lane_bound.
    pose proof (Z.pow_pos_nonneg 2 width ltac:(lia) ltac:(lia)).
    lia. }
  unfold neon_lane_err.
  apply Z.lor_nonneg.
  split.
  - destruct (Z.leb end_offset start_offset); lia.
  - destruct (Z.ltb max_entry (u_sub_mod width start_offset end_offset)); lia.
Qed.

(**
  [blob_offsets_neon_block_iff] proves one NEON block (for either 16-bit or 32-bit
  lanes) succeeds iff every lane pair satisfies [pair_valid].

  Takes [width] ([Z]) which is the lane width (16 or 32).
  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [starts] ([list Z]) which holds the start offsets.
  Takes [ends] ([list Z]) which holds the end offsets.
*)
Theorem blob_offsets_neon_block_iff : forall width max_entry starts ends,
  0 < width ->
  length starts = length ends ->
  Forall (fun offset => 0 <= offset < lane_bound width) starts ->
  Forall (fun offset => 0 <= offset < lane_bound width) ends ->
  (blob_offsets_neon_block width max_entry starts ends = true <->
   Forall2 (pair_valid max_entry) starts ends).
Proof.
  intros width max_entry starts ends Hwidth Hlength Hbound_starts Hbound_ends.
  unfold blob_offsets_neon_block.
  rewrite Z.eqb_eq.
  assert (Hnonneg :
    Forall (fun lane => 0 <= lane)
           (map2 (neon_lane_err width max_entry) starts ends)).
  { clear -Hwidth.
    revert ends.
    induction starts as [|start_offset starts_rest IH];
      intros [|end_offset ends_rest]; cbn; try constructor.
    - apply neon_lane_err_nonneg.
      exact Hwidth.
    - apply IH. }
  rewrite list_umax_zero_iff by exact Hnonneg.
  clear Hnonneg.
  revert ends Hlength Hbound_starts Hbound_ends.
  induction starts as [|start_offset starts_rest IH];
    intros [|end_offset ends_rest] Hlength Hbound_starts Hbound_ends;
    cbn in *; try lia.
  - split; intro H; constructor.
  - inversion Hbound_starts as [|? ? Hstart Hstarts_rest]; subst.
    inversion Hbound_ends as [|? ? Hend Hends_rest]; subst.
    split.
    + intro Hfa.
      inversion Hfa; subst.
      constructor.
      * apply (neon_lane_err_zero_iff width max_entry start_offset end_offset);
          assumption.
      * apply IH; [lia | exact Hstarts_rest | exact Hends_rest | assumption].
    + intro Hfa.
      inversion Hfa; subst.
      constructor.
      * apply (neon_lane_err_zero_iff width max_entry start_offset end_offset);
          assumption.
      * apply IH; [lia | exact Hstarts_rest | exact Hends_rest | assumption].
Qed.

(**
  [blob_offsets_16_neon_block_iff] specialises [blob_offsets_neon_block_iff] to
  [blobOffsets16NEON] (16 lanes of [uint16]).

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [starts] ([list Z]) which holds 16 start offsets in [0, 2^16).
  Takes [ends] ([list Z]) which holds 16 end offsets in [0, 2^16).
*)
Corollary blob_offsets_16_neon_block_iff : forall max_entry starts ends,
  length starts = 16%nat ->
  length ends = 16%nat ->
  Forall (fun offset => 0 <= offset < 65536) starts ->
  Forall (fun offset => 0 <= offset < 65536) ends ->
  (blob_offsets_neon_block 16 max_entry starts ends = true <->
   Forall2 (pair_valid max_entry) starts ends).
Proof.
  intros max_entry starts ends Hstarts Hends Hbound_starts Hbound_ends.
  apply (blob_offsets_neon_block_iff 16 max_entry starts ends);
    unfold lane_bound; try lia; assumption.
Qed.

(**
  [blob_offsets_32_neon_block_iff] specialises [blob_offsets_neon_block_iff] to
  [blobOffsetsNEON] (8 lanes of [uint32]).

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [starts] ([list Z]) which holds 8 start offsets in [0, 2^32).
  Takes [ends] ([list Z]) which holds 8 end offsets in [0, 2^32).
*)
Corollary blob_offsets_32_neon_block_iff : forall max_entry starts ends,
  length starts = 8%nat ->
  length ends = 8%nat ->
  Forall (fun offset => 0 <= offset < 4294967296) starts ->
  Forall (fun offset => 0 <= offset < 4294967296) ends ->
  (blob_offsets_neon_block 32 max_entry starts ends = true <->
   Forall2 (pair_valid max_entry) starts ends).
Proof.
  intros max_entry starts ends Hstarts Hends Hbound_starts Hbound_ends.
  apply (blob_offsets_neon_block_iff 32 max_entry starts ends);
    unfold lane_bound; try lia; assumption.
Qed.

(**
  [simd_loop_check] runs a [stride]-lane SIMD block checker [iterations] times over
  adjacent slices of [offsets], then checks the remaining tail with [scalar_tail_check].

  Takes [block_ok] ([list Z -> list Z -> bool]) which checks one SIMD block.
  Takes [stride] ([nat]) which is the number of lanes per block.
  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [iterations] ([nat]) which counts full SIMD iterations.
  Takes [offsets] ([list Z]) which holds the offset sequence.
*)
Fixpoint simd_loop_check
  (block_ok : list Z -> list Z -> bool) (stride : nat) (max_entry : Z)
  (iterations : nat) (offsets : list Z) : bool :=
  match iterations with
  | O => scalar_tail_check max_entry offsets
  | S remaining =>
      let starts := firstn stride offsets in
      let ends := firstn stride (skipn 1 offsets) in
      block_ok starts ends &&
      simd_loop_check block_ok stride max_entry remaining (skipn stride offsets)
  end.

(**
  [pairs_of_split] decomposes [pairs_of offsets] into the first [count] zipped pairs and
  [pairs_of (skipn count offsets)] when [count < length offsets].

  Takes [count] ([nat]) which is the split count.
  Takes [offsets] ([list Z]) which holds the offset sequence.
*)
Lemma pairs_of_split : forall count offsets,
  (count < length offsets)%nat ->
  pairs_of offsets =
  map2 pair (firstn count offsets) (firstn count (skipn 1 offsets)) ++
  pairs_of (skipn count offsets).
Proof.
  induction count as [|count IH]; intros offsets Hlt.
  - reflexivity.
  - destruct offsets as [|start_offset [|end_offset rest]].
    + cbn in Hlt.
      lia.
    + cbn in Hlt.
      lia.
    + change (pairs_of (start_offset :: end_offset :: rest))
        with ((start_offset, end_offset) :: pairs_of (end_offset :: rest)).
      change (firstn (S count) (start_offset :: end_offset :: rest))
        with (start_offset :: firstn count (end_offset :: rest)).
      change (skipn 1 (start_offset :: end_offset :: rest))
        with (end_offset :: rest).
      change (firstn (S count) (end_offset :: rest))
        with (end_offset :: firstn count rest).
      change (skipn (S count) (start_offset :: end_offset :: rest))
        with (skipn count (end_offset :: rest)).
      cbn [map2 app].
      f_equal.
      apply (IH (end_offset :: rest)).
      cbn [length] in *.
      lia.
Qed.

(**
  [forall_pair_map2_iff] relates [Forall] over [map2 pair starts ends] to [Forall2].

  Takes [pair_prop] ([Z -> Z -> Prop]) which is the pair predicate.
  Takes [starts] ([list Z]) which is the first list.
  Takes [ends] ([list Z]) which is the second list.
*)
Lemma forall_pair_map2_iff :
  forall (pair_prop : Z -> Z -> Prop) (starts ends : list Z),
  length starts = length ends ->
  (Forall (fun item => pair_prop (fst item) (snd item))
          (map2 pair starts ends) <->
   Forall2 pair_prop starts ends).
Proof.
  intros pair_prop starts.
  induction starts as [|start_offset starts_rest IH];
    intros [|end_offset ends_rest] Hlength; cbn in *; try lia.
  - split; intro H; constructor.
  - split.
    + intro Hfa.
      inversion Hfa; subst.
      constructor; [assumption | apply IH; [lia | assumption]].
    + intro Hfa.
      inversion Hfa; subst.
      constructor; [assumption | apply IH; [lia | assumption]].
Qed.

(**
  [forall_firstn] preserves a [Forall] invariant on a prefix.

  Takes [elem_prop] ([Z -> Prop]) which is the element predicate.
  Takes [count] ([nat]) which is the prefix length.
  Takes [values] ([list Z]) which is the list.
*)
Lemma forall_firstn : forall (elem_prop : Z -> Prop) count values,
  Forall elem_prop values -> Forall elem_prop (firstn count values).
Proof.
  intros elem_prop count values Hfa.
  rewrite <- (firstn_skipn count values) in Hfa.
  apply Forall_app in Hfa.
  exact (proj1 Hfa).
Qed.

(**
  [forall_skipn] preserves a [Forall] invariant on a suffix.

  Takes [elem_prop] ([Z -> Prop]) which is the element predicate.
  Takes [count] ([nat]) which is the dropped prefix length.
  Takes [values] ([list Z]) which is the list.
*)
Lemma forall_skipn : forall (elem_prop : Z -> Prop) count values,
  Forall elem_prop values -> Forall elem_prop (skipn count values).
Proof.
  intros elem_prop count values Hfa.
  rewrite <- (firstn_skipn count values) in Hfa.
  apply Forall_app in Hfa.
  exact (proj2 Hfa).
Qed.

(**
  [simd_loop_equiv_scalar] proves that any sound [stride]-lane block checker iterated
  [iterations] times and composed with [scalar_tail_check] is equivalent to
  [offsets_valid_scalar] on the entire offset list.

  Takes [width] ([Z]) which is the offset bit width.
  Takes [stride] ([nat]) which is the lane count per block.
  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [block_ok] ([list Z -> list Z -> bool]) which checks one block.
*)
Theorem simd_loop_equiv_scalar :
  forall (width : Z) (stride : nat) (max_entry : Z)
    (block_ok : list Z -> list Z -> bool),
  (forall starts ends,
     length starts = stride ->
     length ends = stride ->
     Forall (fun offset => 0 <= offset < lane_bound width) starts ->
     Forall (fun offset => 0 <= offset < lane_bound width) ends ->
     (block_ok starts ends = true <-> Forall2 (pair_valid max_entry) starts ends)) ->
  forall iterations offsets,
    (iterations * stride < length offsets)%nat ->
    Forall (fun offset => 0 <= offset < lane_bound width) offsets ->
    (simd_loop_check block_ok stride max_entry iterations offsets = true <->
     offsets_valid_scalar max_entry offsets).
Proof.
  intros width stride max_entry block_ok Hblock iterations.
  induction iterations as [|iterations IH]; intros offsets Hlength Hbound.
  - cbn [simd_loop_check].
    apply scalar_tail_check_true_iff.
  - cbn [simd_loop_check].
    rewrite andb_true_iff.
    unfold offsets_valid_scalar.
    rewrite (pairs_of_split stride offsets) by lia.
    rewrite Forall_app.
    assert (Hstarts : length (firstn stride offsets) = stride)
      by (rewrite length_firstn; lia).
    assert (Hends : length (firstn stride (skipn 1 offsets)) = stride)
      by (rewrite length_firstn, length_skipn; lia).
    rewrite Hblock.
    + rewrite <- forall_pair_map2_iff by lia.
      rewrite IH.
      * reflexivity.
      * rewrite length_skipn.
        lia.
      * apply forall_skipn.
        exact Hbound.
    + exact Hstarts.
    + exact Hends.
    + apply forall_firstn.
      exact Hbound.
    + apply forall_firstn.
      apply forall_skipn.
      exact Hbound.
Qed.

(**
  [blobOffsets16AVX2_equiv] certifies [blobOffsets16AVX2] composed with the scalar tail
  against [offsets_valid_scalar].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [iterations] ([nat]) which counts 16-lane AVX2 iterations.
  Takes [offsets] ([list Z]) which holds the 16-bit offsets.
*)
Theorem blobOffsets16AVX2_equiv : forall max_entry iterations offsets,
  (iterations * 16 < length offsets)%nat ->
  Forall (fun offset => 0 <= offset < 65536) offsets ->
  (simd_loop_check (blob_offsets_16_avx2_block max_entry)
     16 max_entry iterations offsets = true <->
   offsets_valid_scalar max_entry offsets).
Proof.
  intros max_entry iterations offsets Hlength Hbound.
  apply (simd_loop_equiv_scalar 16 16 max_entry
           (blob_offsets_16_avx2_block max_entry)).
  - intros starts ends Hstarts Hends Hbs Hbe.
    apply blob_offsets_16_avx2_block_iff; assumption.
  - exact Hlength.
  - exact Hbound.
Qed.

(**
  [blobOffsets16NEON_equiv] certifies [blobOffsets16NEON] composed with the scalar tail
  against [offsets_valid_scalar].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [iterations] ([nat]) which counts 16-lane NEON iterations.
  Takes [offsets] ([list Z]) which holds the 16-bit offsets.
*)
Theorem blobOffsets16NEON_equiv : forall max_entry iterations offsets,
  (iterations * 16 < length offsets)%nat ->
  Forall (fun offset => 0 <= offset < 65536) offsets ->
  (simd_loop_check (blob_offsets_neon_block 16 max_entry)
     16 max_entry iterations offsets = true <->
   offsets_valid_scalar max_entry offsets).
Proof.
  intros max_entry iterations offsets Hlength Hbound.
  apply (simd_loop_equiv_scalar 16 16 max_entry
           (blob_offsets_neon_block 16 max_entry)).
  - intros starts ends Hstarts Hends Hbs Hbe.
    apply blob_offsets_16_neon_block_iff; assumption.
  - exact Hlength.
  - exact Hbound.
Qed.

(**
  [blobOffsetsAVX2_equiv] certifies [blobOffsetsAVX2] composed with the scalar tail
  against [offsets_valid_scalar].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [iterations] ([nat]) which counts 8-lane AVX2 iterations.
  Takes [offsets] ([list Z]) which holds the 32-bit offsets.
*)
Theorem blobOffsetsAVX2_equiv : forall max_entry iterations offsets,
  (iterations * 8 < length offsets)%nat ->
  Forall (fun offset => 0 <= offset < 4294967296) offsets ->
  (simd_loop_check (blob_offsets_avx2_block max_entry)
     8 max_entry iterations offsets = true <->
   offsets_valid_scalar max_entry offsets).
Proof.
  intros max_entry iterations offsets Hlength Hbound.
  apply (simd_loop_equiv_scalar 32 8 max_entry
           (blob_offsets_avx2_block max_entry)).
  - intros starts ends Hstarts Hends Hbs Hbe.
    apply blob_offsets_avx2_block_iff; assumption.
  - exact Hlength.
  - exact Hbound.
Qed.

(**
  [blobOffsetsAVX512_equiv] certifies [blobOffsetsAVX512] composed with the scalar tail
  against [offsets_valid_scalar].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [iterations] ([nat]) which counts 16-lane AVX-512 iterations.
  Takes [offsets] ([list Z]) which holds the 32-bit offsets.
*)
Theorem blobOffsetsAVX512_equiv : forall max_entry iterations offsets,
  (iterations * 16 < length offsets)%nat ->
  Forall (fun offset => 0 <= offset < 4294967296) offsets ->
  (simd_loop_check (blob_offsets_avx512_block max_entry)
     16 max_entry iterations offsets = true <->
   offsets_valid_scalar max_entry offsets).
Proof.
  intros max_entry iterations offsets Hlength Hbound.
  apply (simd_loop_equiv_scalar 32 16 max_entry
           (blob_offsets_avx512_block max_entry)).
  - intros starts ends Hstarts Hends Hbs Hbe.
    apply blob_offsets_avx512_block_iff; assumption.
  - exact Hlength.
  - exact Hbound.
Qed.

(**
  [blobOffsetsNEON_equiv] certifies [blobOffsetsNEON] composed with the scalar tail
  against [offsets_valid_scalar].

  Takes [max_entry] ([Z]) which bounds each entry length.
  Takes [iterations] ([nat]) which counts 8-lane NEON iterations.
  Takes [offsets] ([list Z]) which holds the 32-bit offsets.
*)
Theorem blobOffsetsNEON_equiv : forall max_entry iterations offsets,
  (iterations * 8 < length offsets)%nat ->
  Forall (fun offset => 0 <= offset < 4294967296) offsets ->
  (simd_loop_check (blob_offsets_neon_block 32 max_entry)
     8 max_entry iterations offsets = true <->
   offsets_valid_scalar max_entry offsets).
Proof.
  intros max_entry iterations offsets Hlength Hbound.
  apply (simd_loop_equiv_scalar 32 8 max_entry
           (blob_offsets_neon_block 32 max_entry)).
  - intros starts ends Hstarts Hends Hbs Hbe.
    apply blob_offsets_32_neon_block_iff; assumption.
  - exact Hlength.
  - exact Hbound.
Qed.
