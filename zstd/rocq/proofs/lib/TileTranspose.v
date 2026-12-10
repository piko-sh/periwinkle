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

From Stdlib Require Import ZArith Bool Lia Btauto.

Open Scope Z_scope.

(**
  [u64_mod] is the modulus [2 ^ 64] for unsigned 64-bit integers.
*)
Definition u64_mod : Z := 18446744073709551616.

(**
  [u64_mask] is the all-ones bitmask [2 ^ 64 - 1] for unsigned 64-bit integers.
*)
Definition u64_mask : Z := 18446744073709551615.

(**
  [byte_mask] selects the even-indexed bytes of a 64-bit word during the byte swap stage
  of an 8x8 tile transpose.
*)
Definition byte_mask : Z := 71777214294589695.

(**
  [pair_mask] selects alternating 16-bit byte pairs of a 64-bit word during the pair
  swap stage of an 8x8 tile transpose.
*)
Definition pair_mask : Z := 281470681808895.

(**
  [word_mask] selects the low 32-bit half of a 64-bit word during the final word swap
  stage of an 8x8 tile transpose.
*)
Definition word_mask : Z := 4294967295.

(**
  [u64] truncates an integer to its low 64 bits.

  Takes [value] ([Z]) which is the integer to mask.
*)
Definition u64 (value : Z) : Z := Z.land value u64_mask.

(**
  [byte_at] extracts one byte from a 64-bit word at the given byte column.

  Takes [word] ([Z]) which is the 64-bit input word.
  Takes [column] ([Z]) which is the zero-based byte index.
*)
Definition byte_at (word column : Z) : Z :=
  Z.land (Z.shiftr word (8 * column)) 255.

(**
  [pack_col] gathers one column of bytes across eight 64-bit rows into a single 64-bit
  output word.

  Takes [row0], [row1], [row2], [row3], [row4], [row5], [row6], and [row7] ([Z]) which
  are the eight input rows.
  Takes [column] ([Z]) which is the byte column index to extract from each row.
*)
Definition pack_col (row0 row1 row2 row3 row4 row5 row6 row7 column : Z) : Z :=
  Z.lor
    (Z.lor
      (Z.lor
        (Z.lor
          (Z.lor
            (Z.lor
              (Z.lor (byte_at row0 column) (Z.shiftl (byte_at row1 column) 8))
              (Z.shiftl (byte_at row2 column) 16))
            (Z.shiftl (byte_at row3 column) 24))
          (Z.shiftl (byte_at row4 column) 32))
        (Z.shiftl (byte_at row5 column) 40))
      (Z.shiftl (byte_at row6 column) 48))
    (Z.shiftl (byte_at row7 column) 56).

(**
  [swap_groups] exchanges masked bit groups between two 64-bit words offset by
  [shift_amount] bits.

  Takes [left_word] and [right_word] ([Z]) which are the two 64-bit operands.
  Takes [shift_amount] ([Z]) which is the bit distance between swapped groups.
  Takes [mask_value] ([Z]) which selects the low-position bits in [right_word].
*)
Definition swap_groups (left_word right_word shift_amount mask_value : Z) : Z * Z :=
  let swap := Z.land (Z.lxor (Z.shiftr left_word shift_amount) right_word) mask_value in
  (Z.lxor left_word (u64 (Z.shiftl swap shift_amount)), Z.lxor right_word swap).

(**
  [transpose8x8] transposes an 8x8 matrix of bytes stored across eight 64-bit words
  using three stages of bit-group swaps.

  Takes [row0], [row1], [row2], [row3], [row4], [row5], [row6], and [row7] ([Z]) which
  are the eight input rows of the byte tile.
*)
Definition transpose8x8
    (row0 row1 row2 row3 row4 row5 row6 row7 : Z)
    : Z * Z * Z * Z * Z * Z * Z * Z :=
  let '(out0, out1) := swap_groups row0 row1 8 byte_mask in
  let '(out2, out3) := swap_groups row2 row3 8 byte_mask in
  let '(out4, out5) := swap_groups row4 row5 8 byte_mask in
  let '(out6, out7) := swap_groups row6 row7 8 byte_mask in
  let '(out0, out2) := swap_groups out0 out2 16 pair_mask in
  let '(out1, out3) := swap_groups out1 out3 16 pair_mask in
  let '(out4, out6) := swap_groups out4 out6 16 pair_mask in
  let '(out5, out7) := swap_groups out5 out7 16 pair_mask in
  let '(out0, out4) := swap_groups out0 out4 32 word_mask in
  let '(out1, out5) := swap_groups out1 out5 32 word_mask in
  let '(out2, out6) := swap_groups out2 out6 32 word_mask in
  let '(out3, out7) := swap_groups out3 out7 32 word_mask in
  (out0, out1, out2, out3, out4, out5, out6, out7).

(**
  [in8] converts the boolean range check [(0 <=? index) && (index <? 8)] into the
  propositional bound [0 <= index < 8].

  Takes [index] ([Z]) which is the byte index under test.
*)
Local Lemma in8 : forall index,
  (0 <=? index) && (index <? 8) = true -> 0 <= index < 8.
Proof.
  intros index Hrange.
  apply andb_prop in Hrange as [Hlow Hhigh].
  split.
  - apply Z.leb_le.
    assumption.
  - apply Z.ltb_lt.
    assumption.
Qed.

(**
  [testbit_high_zero] shows that every bit at index 64 or above is [false] for an
  unsigned 64-bit integer.

  Takes [value] ([Z]) which is the 64-bit integer.
  Takes [bit_index] ([Z]) which is the bit position at least 64.
*)
Local Lemma testbit_high_zero : forall value bit_index,
  0 <= value < u64_mod ->
  64 <= bit_index ->
  Z.testbit value bit_index = false.
Proof.
  intros value bit_index [Hlow Hhigh] Hbit.
  apply Z.bits_above_log2.
  - exact Hlow.
  - destruct (Z.eq_dec value 0) as [-> | Hnonzero].
    + simpl.
      lia.
    + pose proof (proj1 (Z.log2_lt_pow2 value 64 ltac:(lia)) Hhigh).
      lia.
Qed.

(**
  [testbit_u64] characterises each bit of [u64 value] as matching [value] below position
  64 and [false] at or above position 64.

  Takes [value] ([Z]) which is the integer truncated by [u64].
  Takes [bit_index] ([Z]) which is the non-negative bit position.
*)
Lemma testbit_u64 : forall value bit_index,
  0 <= bit_index ->
  Z.testbit (u64 value) bit_index =
    if bit_index <? 64 then Z.testbit value bit_index else false.
Proof.
  intros value bit_index Hbit.
  unfold u64.
  replace u64_mask with (Z.ones 64) by reflexivity.
  rewrite Z.land_spec by exact Hbit.
  destruct (Z.ltb_spec bit_index 64).
  - rewrite Z.ones_spec_low by lia.
    apply andb_true_r.
  - rewrite Z.ones_spec_high by lia.
    apply andb_false_r.
Qed.

(**
  [u64_eq_mod] shows that masking with [u64_mask] equals reduction modulo [u64_mod].

  Takes [value] ([Z]) which is the integer being reduced.
*)
Lemma u64_eq_mod : forall value, u64 value = value mod u64_mod.
Proof.
  intros value.
  unfold u64.
  replace u64_mask with (Z.ones 64) by reflexivity.
  rewrite Z.land_ones by lia.
  reflexivity.
Qed.

(**
  [u64_bound] proves that [u64 value] lies in the unsigned 64-bit range.

  Takes [value] ([Z]) which is the integer masked by [u64].
*)
Lemma u64_bound : forall value, 0 <= u64 value < u64_mod.
Proof.
  intros value.
  rewrite u64_eq_mod.
  apply Z.mod_pos_bound.
  unfold u64_mod.
  lia.
Qed.

(**
  [land_u64_bound] proves that bitwise AND of a non-negative integer with a 64-bit
  unsigned value stays in the unsigned 64-bit range.

  Takes [left_val] ([Z]) which is the non-negative left operand.
  Takes [right_val] ([Z]) which is the 64-bit right operand.
*)
Lemma land_u64_bound : forall left_val right_val,
  0 <= left_val ->
  0 <= right_val < u64_mod ->
  0 <= Z.land left_val right_val < u64_mod.
Proof.
  intros left_val right_val Hleft Hright.
  assert (Heq : Z.land left_val right_val = u64 (Z.land left_val right_val)).
  - apply Z.bits_inj'.
    intros bit_index Hbit.
    rewrite testbit_u64, Z.land_spec by exact Hbit.
    destruct (Z.ltb_spec bit_index 64).
    + reflexivity.
    + rewrite (testbit_high_zero right_val bit_index Hright) by lia.
      apply andb_false_r.
  - rewrite Heq.
    apply u64_bound.
Qed.

(**
  [lxor_u64_bound] proves that bitwise XOR of two unsigned 64-bit integers stays in the
  unsigned 64-bit range.

  Takes [left_val] and [right_val] ([Z]) which are the two 64-bit operands.
*)
Lemma lxor_u64_bound : forall left_val right_val,
  0 <= left_val < u64_mod ->
  0 <= right_val < u64_mod ->
  0 <= Z.lxor left_val right_val < u64_mod.
Proof.
  intros left_val right_val Hleft Hright.
  assert (Heq : Z.lxor left_val right_val = u64 (Z.lxor left_val right_val)).
  - apply Z.bits_inj'.
    intros bit_index Hbit.
    rewrite testbit_u64, Z.lxor_spec by exact Hbit.
    destruct (Z.ltb_spec bit_index 64).
    + reflexivity.
    + rewrite (testbit_high_zero left_val bit_index Hleft) by lia.
      rewrite (testbit_high_zero right_val bit_index Hright) by lia.
      reflexivity.
  - rewrite Heq.
    apply u64_bound.
Qed.

(**
  [swap_groups_bound] shows that both outputs of [swap_groups] remain within the
  unsigned 64-bit range.

  Takes [left_word] and [right_word] ([Z]) which are the 64-bit input words.
  Takes [shift_amount] ([Z]) which is the bit shift between 0 and 63.
  Takes [mask_value] ([Z]) which is the 64-bit group mask.
*)
Lemma swap_groups_bound : forall left_word right_word shift_amount mask_value,
  0 <= left_word < u64_mod ->
  0 <= right_word < u64_mod ->
  0 <= mask_value < u64_mod ->
  0 <= shift_amount < 64 ->
  let '(out_left, out_right) :=
    swap_groups left_word right_word shift_amount mask_value in
  0 <= out_left < u64_mod /\ 0 <= out_right < u64_mod.
Proof.
  intros left_word right_word shift_amount mask_value Hleft Hright Hmask Hshift.
  unfold swap_groups.
  assert (Hswap :
    0 <= Z.land (Z.lxor (Z.shiftr left_word shift_amount) right_word) mask_value <
      u64_mod).
  - apply land_u64_bound.
    + apply Z.lxor_nonneg.
      split.
      * intro Hnonneg.
        lia.
      * intro Hnonneg.
        apply Z.shiftr_nonneg.
        lia.
    + exact Hmask.
  - split.
    + apply lxor_u64_bound.
      * assumption.
      * apply u64_bound.
    + apply lxor_u64_bound.
      * assumption.
      * assumption.
Qed.

(**
  [testbit_swap_groups] gives the exact bit-level behaviour of both outputs of
  [swap_groups] at any bit position below 64.

  Takes [left_word] and [right_word] ([Z]) which are the 64-bit input words.
  Takes [shift_amount] ([Z]) which is the bit shift between 0 and 63.
  Takes [mask_value] ([Z]) which is the 64-bit group mask.
  Takes [bit_index] ([Z]) which is the queried bit position below 64.
*)
Lemma testbit_swap_groups : forall left_word right_word shift_amount mask_value bit_index,
  0 <= left_word < u64_mod ->
  0 <= right_word < u64_mod ->
  0 <= mask_value < u64_mod ->
  0 <= shift_amount < 64 ->
  0 <= bit_index < 64 ->
  Z.testbit (fst (swap_groups left_word right_word shift_amount mask_value)) bit_index =
    (if (shift_amount <=? bit_index) && Z.testbit mask_value (bit_index - shift_amount)
     then Z.testbit right_word (bit_index - shift_amount)
     else Z.testbit left_word bit_index) /\
  Z.testbit (snd (swap_groups left_word right_word shift_amount mask_value)) bit_index =
    (if Z.testbit mask_value bit_index
     then Z.testbit left_word (bit_index + shift_amount)
     else Z.testbit right_word bit_index).
Proof.
  intros left_word right_word shift_amount mask_value bit_index
    Hleft Hright Hmask Hshift Hbit.
  unfold swap_groups.
  simpl.
  rewrite !Z.lxor_spec, testbit_u64 by lia.
  replace (bit_index <? 64) with true by (symmetry; apply Z.ltb_lt; lia).
  rewrite Z.shiftl_spec by lia.
  split.
  - destruct (Z.leb_spec shift_amount bit_index) as [Hle | Hgt].
    + rewrite !Z.land_spec, !Z.lxor_spec, Z.shiftr_spec by lia.
      replace (bit_index - shift_amount + shift_amount) with bit_index by lia.
      simpl.
      destruct (Z.testbit mask_value (bit_index - shift_amount)).
      * btauto.
      * btauto.
    + rewrite (Z.testbit_neg_r _ (bit_index - shift_amount)) by lia.
      simpl.
      rewrite xorb_false_r.
      reflexivity.
  - rewrite !Z.land_spec, !Z.lxor_spec, Z.shiftr_spec by lia.
    destruct (Z.testbit mask_value bit_index).
    + btauto.
    + btauto.
Qed.

(**
  [swapGroups_involutive] proves that applying [swap_groups] twice with the same shift
  and non-overflowing shifted mask recovers the original pair of words.

  Takes [left_word] and [right_word] ([Z]) which are the 64-bit input words.
  Takes [shift_amount] ([Z]) which is the bit shift between 0 and 63.
  Takes [mask_value] ([Z]) which is the non-negative group mask whose shifted value fits
  in 64 bits.
*)
Theorem swapGroups_involutive : forall left_word right_word shift_amount mask_value,
  0 <= left_word < u64_mod ->
  0 <= right_word < u64_mod ->
  0 <= shift_amount < 64 ->
  0 <= mask_value ->
  Z.shiftl mask_value shift_amount < u64_mod ->
  let '(mid_left, mid_right) :=
    swap_groups left_word right_word shift_amount mask_value in
  swap_groups mid_left mid_right shift_amount mask_value = (left_word, right_word).
Proof.
  intros left_word right_word shift_amount mask_value Hleft Hright Hshift Hmask0 Hmaskhi.
  assert (Hmask : 0 <= mask_value < u64_mod).
  - split.
    + exact Hmask0.
    + rewrite Z.shiftl_mul_pow2 in Hmaskhi by lia.
      pose proof (Z.pow_pos_nonneg 2 shift_amount ltac:(lia) ltac:(lia)).
      nia.
  - assert (Hbit_hi :
      forall bit_index,
        0 <= bit_index < 64 ->
        Z.testbit mask_value bit_index = true ->
        bit_index + shift_amount < 64).
    {
      intros bit_index Hbit Hmk.
      destruct (Z.lt_ge_cases (bit_index + shift_amount) 64) as [Hlt | Hge].
      - assumption.
      - exfalso.
        assert (Hzero : Z.testbit (Z.shiftl mask_value shift_amount)
          (bit_index + shift_amount) = false).
        + apply testbit_high_zero.
          * split.
            -- apply Z.shiftl_nonneg.
               exact Hmask0.
            -- exact Hmaskhi.
          * exact Hge.
        + rewrite Z.shiftl_spec in Hzero by lia.
          replace (bit_index + shift_amount - shift_amount) with bit_index
            in Hzero by lia.
          congruence.
    }
    pose proof (swap_groups_bound left_word right_word shift_amount mask_value
      Hleft Hright Hmask Hshift) as Hbound1.
    destruct (swap_groups left_word right_word shift_amount mask_value)
      as [mid_left mid_right] eqn:Heq1.
    destruct Hbound1 as [Hmid_left Hmid_right].
    pose proof (swap_groups_bound mid_left mid_right shift_amount mask_value
      Hmid_left Hmid_right Hmask Hshift) as Hbound2.
    destruct (swap_groups mid_left mid_right shift_amount mask_value)
      as [out_left out_right] eqn:Heq2.
    destruct Hbound2 as [Hout_left Hout_right].
    assert (Hspec :
      forall res_l res_r arg_l arg_r idx,
        swap_groups arg_l arg_r shift_amount mask_value = (res_l, res_r) ->
        0 <= arg_l < u64_mod ->
        0 <= arg_r < u64_mod ->
        0 <= idx < 64 ->
        Z.testbit res_l idx =
          (if (shift_amount <=? idx) && Z.testbit mask_value (idx - shift_amount)
           then Z.testbit arg_r (idx - shift_amount)
           else Z.testbit arg_l idx) /\
        Z.testbit res_r idx =
          (if Z.testbit mask_value idx
           then Z.testbit arg_l (idx + shift_amount)
           else Z.testbit arg_r idx)).
    {
      intros res_l res_r arg_l arg_r idx Heq Harg_l Harg_r Hindex.
      pose proof (testbit_swap_groups arg_l arg_r shift_amount mask_value idx
        Harg_l Harg_r Hmask Hshift Hindex) as [H1 H2].
      rewrite Heq in H1, H2.
      exact (conj H1 H2).
    }
    f_equal.
    + apply Z.bits_inj'.
      intros bit_index Hbit.
      destruct (Z.lt_ge_cases bit_index 64) as [Hbit64 | Hbitge].
      * rewrite (proj1 (Hspec _ _ _ _ bit_index Heq2 Hmid_left Hmid_right ltac:(lia))).
        destruct (Z.leb_spec shift_amount bit_index) as [Hle | Hgt].
        -- simpl.
           destruct (Z.testbit mask_value (bit_index - shift_amount)) eqn:Hms.
           ++ rewrite (proj2 (Hspec _ _ _ _ (bit_index - shift_amount)
                Heq1 Hleft Hright ltac:(lia))).
              rewrite Hms.
              f_equal.
              lia.
           ++ rewrite (proj1 (Hspec _ _ _ _ bit_index Heq1 Hleft Hright ltac:(lia))).
              rewrite (proj2 (Z.leb_le shift_amount bit_index) Hle).
              rewrite Hms.
              reflexivity.
        -- simpl.
           rewrite (proj1 (Hspec _ _ _ _ bit_index Heq1 Hleft Hright ltac:(lia))).
           rewrite (proj2 (Z.leb_gt shift_amount bit_index) Hgt).
           reflexivity.
      * rewrite !testbit_high_zero by lia.
        reflexivity.
    + apply Z.bits_inj'.
      intros bit_index Hbit.
      destruct (Z.lt_ge_cases bit_index 64) as [Hbit64 | Hbitge].
      * rewrite (proj2 (Hspec _ _ _ _ bit_index Heq2 Hmid_left Hmid_right ltac:(lia))).
        destruct (Z.testbit mask_value bit_index) eqn:Hmk.
        -- pose proof (Hbit_hi bit_index ltac:(lia) Hmk).
           rewrite (proj1 (Hspec _ _ _ _ (bit_index + shift_amount)
             Heq1 Hleft Hright ltac:(lia))).
           replace (shift_amount <=? bit_index + shift_amount) with true
             by (symmetry; apply Z.leb_le; lia).
           replace (bit_index + shift_amount - shift_amount) with bit_index by lia.
           rewrite Hmk.
           reflexivity.
        -- rewrite (proj2 (Hspec _ _ _ _ bit_index Heq1 Hleft Hright ltac:(lia))).
           rewrite Hmk.
           reflexivity.
      * rewrite !testbit_high_zero by lia.
        reflexivity.
Qed.

(**
  [split8] performs eight-way case analysis on a byte index known to lie in [[0, 8)].

  Takes [index] which is the integer variable to split into cases 0 through 7.
*)
Local Ltac split8 index :=
  let Hcase := fresh "Hcase" in
  assert (Hcase :
    index = 0 \/ index = 1 \/ index = 2 \/ index = 3 \/
    index = 4 \/ index = 5 \/ index = 6 \/ index = 7) by lia;
  destruct Hcase as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]].

(**
  [swap_b] returns [true] for the odd byte positions swapped in the 8-bit stage.

  Takes [row_index] ([Z]) which is the byte position in [[0, 8)].
*)
Local Definition swap_b (row_index : Z) : bool :=
  (row_index =? 1) || (row_index =? 3) || (row_index =? 5) || (row_index =? 7).

(**
  [swap_p] returns [true] for the upper halves of 32-bit pairs swapped in the 16-bit
  stage.

  Takes [row_index] ([Z]) which is the byte position in [[0, 8)].
*)
Local Definition swap_p (row_index : Z) : bool :=
  (row_index =? 2) || (row_index =? 3) || (row_index =? 6) || (row_index =? 7).

(**
  [swap_w] returns [true] for the upper four bytes swapped in the 32-bit stage.

  Takes [row_index] ([Z]) which is the byte position in [[0, 8)].
*)
Local Definition swap_w (row_index : Z) : bool :=
  (row_index =? 4) || (row_index =? 5) || (row_index =? 6) || (row_index =? 7).

(**
  [testbit_byte_mask] evaluates every bit of [byte_mask] in terms of [swap_b].

  Takes [row_index] ([Z]) which is the byte index in [[0, 8)].
  Takes [bit_offset] ([Z]) which is the bit offset within the byte in [[0, 8)].
*)
Local Lemma testbit_byte_mask : forall row_index bit_offset,
  0 <= row_index < 8 ->
  0 <= bit_offset < 8 ->
  Z.testbit byte_mask (8 * row_index + bit_offset) = negb (swap_b row_index).
Proof.
  intros row_index bit_offset Hrow Hbit.
  split8 row_index;
  split8 bit_offset;
  vm_compute;
  reflexivity.
Qed.

(**
  [testbit_pair_mask] evaluates every bit of [pair_mask] in terms of [swap_p].

  Takes [row_index] ([Z]) which is the byte index in [[0, 8)].
  Takes [bit_offset] ([Z]) which is the bit offset within the byte in [[0, 8)].
*)
Local Lemma testbit_pair_mask : forall row_index bit_offset,
  0 <= row_index < 8 ->
  0 <= bit_offset < 8 ->
  Z.testbit pair_mask (8 * row_index + bit_offset) = negb (swap_p row_index).
Proof.
  intros row_index bit_offset Hrow Hbit.
  split8 row_index;
  split8 bit_offset;
  vm_compute;
  reflexivity.
Qed.

(**
  [testbit_word_mask] evaluates every bit of [word_mask] in terms of [swap_w].

  Takes [row_index] ([Z]) which is the byte index in [[0, 8)].
  Takes [bit_offset] ([Z]) which is the bit offset within the byte in [[0, 8)].
*)
Local Lemma testbit_word_mask : forall row_index bit_offset,
  0 <= row_index < 8 ->
  0 <= bit_offset < 8 ->
  Z.testbit word_mask (8 * row_index + bit_offset) = negb (swap_w row_index).
Proof.
  intros row_index bit_offset Hrow Hbit.
  split8 row_index;
  split8 bit_offset;
  vm_compute;
  reflexivity.
Qed.

(**
  [norm_byte] rewrites a bit-index expression into canonical [8 * row + bit_offset] form
  for one of the eight byte positions.

  Takes [bit_offset] which is the bit offset within the byte.
  Takes [expr] which is the bit-index term to normalise.
*)
Local Ltac norm_byte bit_offset expr :=
  first
    [ replace expr with (8 * 0 + bit_offset) by lia
    | replace expr with (8 * 1 + bit_offset) by lia
    | replace expr with (8 * 2 + bit_offset) by lia
    | replace expr with (8 * 3 + bit_offset) by lia
    | replace expr with (8 * 4 + bit_offset) by lia
    | replace expr with (8 * 5 + bit_offset) by lia
    | replace expr with (8 * 6 + bit_offset) by lia
    | replace expr with (8 * 7 + bit_offset) by lia ].

(**
  [eval_swap] reduces constant [swap_b], [swap_p], [swap_w], and [negb] applications and
  simplifies the resulting conditional branches.
*)
Local Ltac eval_swap :=
  repeat match goal with
  | |- context [swap_b ?row] =>
      let val := eval vm_compute in (swap_b row) in
      change (swap_b row) with val
  | |- context [swap_p ?row] =>
      let val := eval vm_compute in (swap_p row) in
      change (swap_p row) with val
  | |- context [swap_w ?row] =>
      let val := eval vm_compute in (swap_w row) in
      change (swap_w row) with val
  | |- context [negb true] =>
      change (negb true) with false
  | |- context [negb false] =>
      change (negb false) with true
  end;
  cbv iota.

(**
  [testbit_stage] gives the byte-aligned bit equations for all three swap stages used
  inside [transpose8x8].

  Takes [left_word] and [right_word] ([Z]) which are the 64-bit stage inputs.
  Takes [row_index] ([Z]) which is the byte position in [[0, 8)].
  Takes [bit_offset] ([Z]) which is the bit offset within the byte in [[0, 8)].
*)
Local Lemma testbit_stage : forall left_word right_word row_index bit_offset,
  0 <= left_word < u64_mod ->
  0 <= right_word < u64_mod ->
  0 <= row_index < 8 ->
  0 <= bit_offset < 8 ->
  (Z.testbit (fst (swap_groups left_word right_word 8 byte_mask))
     (8 * row_index + bit_offset) =
     if swap_b row_index
     then Z.testbit right_word (8 * (row_index - 1) + bit_offset)
     else Z.testbit left_word (8 * row_index + bit_offset)) /\
  (Z.testbit (snd (swap_groups left_word right_word 8 byte_mask))
     (8 * row_index + bit_offset) =
     if negb (swap_b row_index)
     then Z.testbit left_word (8 * (row_index + 1) + bit_offset)
     else Z.testbit right_word (8 * row_index + bit_offset)) /\
  (Z.testbit (fst (swap_groups left_word right_word 16 pair_mask))
     (8 * row_index + bit_offset) =
     if swap_p row_index
     then Z.testbit right_word (8 * (row_index - 2) + bit_offset)
     else Z.testbit left_word (8 * row_index + bit_offset)) /\
  (Z.testbit (snd (swap_groups left_word right_word 16 pair_mask))
     (8 * row_index + bit_offset) =
     if negb (swap_p row_index)
     then Z.testbit left_word (8 * (row_index + 2) + bit_offset)
     else Z.testbit right_word (8 * row_index + bit_offset)) /\
  (Z.testbit (fst (swap_groups left_word right_word 32 word_mask))
     (8 * row_index + bit_offset) =
     if swap_w row_index
     then Z.testbit right_word (8 * (row_index - 4) + bit_offset)
     else Z.testbit left_word (8 * row_index + bit_offset)) /\
  (Z.testbit (snd (swap_groups left_word right_word 32 word_mask))
     (8 * row_index + bit_offset) =
     if negb (swap_w row_index)
     then Z.testbit left_word (8 * (row_index + 4) + bit_offset)
     else Z.testbit right_word (8 * row_index + bit_offset)).
Proof.
  intros left_word right_word row_index bit_offset Hleft Hright Hrow Hbit.
  pose proof (testbit_swap_groups left_word right_word 8 byte_mask
    (8 * row_index + bit_offset) Hleft Hright
    ltac:(unfold byte_mask, u64_mod; lia) ltac:(lia) ltac:(lia)) as [Hb1 Hb2].
  pose proof (testbit_swap_groups left_word right_word 16 pair_mask
    (8 * row_index + bit_offset) Hleft Hright
    ltac:(unfold pair_mask, u64_mod; lia) ltac:(lia) ltac:(lia)) as [Hp1 Hp2].
  pose proof (testbit_swap_groups left_word right_word 32 word_mask
    (8 * row_index + bit_offset) Hleft Hright
    ltac:(unfold word_mask, u64_mod; lia) ltac:(lia) ltac:(lia)) as [Hw1 Hw2].
  split8 row_index;
  repeat split;
  first [rewrite Hb1 | rewrite Hb2 | rewrite Hp1 | rewrite Hp2 | rewrite Hw1 | rewrite Hw2];
  repeat match goal with
  | |- context [false && _] =>
      rewrite andb_false_l
  | |- context [true && _] =>
      rewrite andb_true_l
  | |- context [?lhs <=? ?rhs] =>
      first
        [ replace (lhs <=? rhs) with true by (symmetry; apply Z.leb_le; lia)
        | replace (lhs <=? rhs) with false by (symmetry; apply Z.leb_gt; lia) ]
  | |- context [Z.testbit byte_mask ?expr] =>
      norm_byte bit_offset expr;
      rewrite testbit_byte_mask by lia
  | |- context [Z.testbit pair_mask ?expr] =>
      norm_byte bit_offset expr;
      rewrite testbit_pair_mask by lia
  | |- context [Z.testbit word_mask ?expr] =>
      norm_byte bit_offset expr;
      rewrite testbit_word_mask by lia
  end;
  eval_swap;
  try reflexivity;
  f_equal;
  lia.
Qed.

(**
  [testbit_byte_at] expresses every bit of [byte_at word column] directly in terms of
  [word].

  Takes [word] ([Z]) which is the source 64-bit word.
  Takes [column] ([Z]) which is the byte column index.
  Takes [bit_index] ([Z]) which is the non-negative bit position.
*)
Local Lemma testbit_byte_at : forall word column bit_index,
  0 <= bit_index ->
  Z.testbit (byte_at word column) bit_index =
    if bit_index <? 8 then Z.testbit word (bit_index + 8 * column) else false.
Proof.
  intros word column bit_index Hbit.
  unfold byte_at.
  replace 255 with (Z.ones 8) by reflexivity.
  rewrite Z.land_spec, Z.shiftr_spec by exact Hbit.
  destruct (Z.ltb_spec bit_index 8).
  - rewrite Z.ones_spec_low by lia.
    apply andb_true_r.
  - rewrite Z.ones_spec_high by lia.
    apply andb_false_r.
Qed.

(**
  [pack_col_bound] proves that [pack_col] always produces a value within the unsigned
  64-bit range.

  Takes [row0], [row1], [row2], [row3], [row4], [row5], [row6], and [row7] ([Z]) which
  are the eight input rows.
  Takes [column] ([Z]) which is the byte column index in [[0, 8)].
*)
Lemma pack_col_bound : forall row0 row1 row2 row3 row4 row5 row6 row7 column,
  0 <= column < 8 ->
  0 <= pack_col row0 row1 row2 row3 row4 row5 row6 row7 column < u64_mod.
Proof.
  intros row0 row1 row2 row3 row4 row5 row6 row7 column Hcol.
  assert (Heq :
    pack_col row0 row1 row2 row3 row4 row5 row6 row7 column =
      u64 (pack_col row0 row1 row2 row3 row4 row5 row6 row7 column)).
  - apply Z.bits_inj'.
    intros bit_index Hbit.
    rewrite testbit_u64 by exact Hbit.
    destruct (Z.ltb_spec bit_index 64).
    + reflexivity.
    + unfold pack_col.
      rewrite !Z.lor_spec, !Z.shiftl_spec, !testbit_byte_at by lia.
      repeat match goal with
      | |- context [?expr <? 8] =>
          replace (expr <? 8) with false by (symmetry; apply Z.ltb_ge; lia)
      end.
      reflexivity.
  - rewrite Heq.
    apply u64_bound.
Qed.

(**
  [testbit_pack_col] identifies each bit of [pack_col] with the corresponding bit of the
  selected input row.

  Takes [row0], [row1], [row2], [row3], [row4], [row5], [row6], and [row7] ([Z]) which
  are the eight input rows.
  Takes [column] ([Z]) which is the byte column index.
  Takes [row_index] ([Z]) which is the output byte position in [[0, 8)].
  Takes [bit_offset] ([Z]) which is the bit offset within the byte in [[0, 8)].
*)
Local Lemma testbit_pack_col :
  forall row0 row1 row2 row3 row4 row5 row6 row7 column row_index bit_offset,
    0 <= row_index < 8 ->
    0 <= bit_offset < 8 ->
    Z.testbit (pack_col row0 row1 row2 row3 row4 row5 row6 row7 column)
      (8 * row_index + bit_offset) =
      match row_index with
      | 0 => Z.testbit row0 (8 * column + bit_offset)
      | 1 => Z.testbit row1 (8 * column + bit_offset)
      | 2 => Z.testbit row2 (8 * column + bit_offset)
      | 3 => Z.testbit row3 (8 * column + bit_offset)
      | 4 => Z.testbit row4 (8 * column + bit_offset)
      | 5 => Z.testbit row5 (8 * column + bit_offset)
      | 6 => Z.testbit row6 (8 * column + bit_offset)
      | _ => Z.testbit row7 (8 * column + bit_offset)
      end.
Proof.
  intros row0 row1 row2 row3 row4 row5 row6 row7 column row_index bit_offset Hrow Hbit.
  unfold pack_col.
  split8 row_index;
  rewrite !Z.lor_spec, !Z.shiftl_spec by lia;
  repeat match goal with
  | |- context [Z.testbit (byte_at _ _) ?expr] =>
      first
        [ rewrite (Z.testbit_neg_r _ expr) by lia
        | rewrite (testbit_byte_at _ _ expr) by lia ]
  | |- context [?expr <? 8] =>
      first
        [ replace (expr <? 8) with true by (symmetry; apply Z.ltb_lt; lia)
        | replace (expr <? 8) with false by (symmetry; apply Z.ltb_ge; lia) ]
  end;
  rewrite ?orb_false_r, ?orb_false_l;
  f_equal;
  lia.
Qed.

(**
  [tb_w_fst] projects the bit equation for the first output of a 32-bit word swap.

  Takes [left_word] and [right_word] ([Z]) which are the input words.
  Takes [out_left] and [out_right] ([Z]) which are the swap outputs.
  Takes [row_index] ([Z]) which is the byte position in [[0, 8)].
  Takes [bit_offset] ([Z]) which is the bit offset within the byte in [[0, 8)].
*)
Local Lemma tb_w_fst :
  forall left_word right_word out_left out_right row_index bit_offset,
    swap_groups left_word right_word 32 word_mask = (out_left, out_right) ->
    0 <= left_word < u64_mod ->
    0 <= right_word < u64_mod ->
    0 <= row_index < 8 ->
    0 <= bit_offset < 8 ->
    Z.testbit out_left (8 * row_index + bit_offset) =
      if swap_w row_index
      then Z.testbit right_word (8 * (row_index - 4) + bit_offset)
      else Z.testbit left_word (8 * row_index + bit_offset).
Proof.
  intros left_word right_word out_left out_right row_index bit_offset
    Heq Hleft Hright Hrow Hbit.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2
    (testbit_stage left_word right_word row_index bit_offset
      Hleft Hright Hrow Hbit)))))) as Hstage.
  rewrite Heq in Hstage.
  exact Hstage.
Qed.

(**
  [tb_w_snd] projects the bit equation for the second output of a 32-bit word swap.

  Takes [left_word] and [right_word] ([Z]) which are the input words.
  Takes [out_left] and [out_right] ([Z]) which are the swap outputs.
  Takes [row_index] ([Z]) which is the byte position in [[0, 8)].
  Takes [bit_offset] ([Z]) which is the bit offset within the byte in [[0, 8)].
*)
Local Lemma tb_w_snd :
  forall left_word right_word out_left out_right row_index bit_offset,
    swap_groups left_word right_word 32 word_mask = (out_left, out_right) ->
    0 <= left_word < u64_mod ->
    0 <= right_word < u64_mod ->
    0 <= row_index < 8 ->
    0 <= bit_offset < 8 ->
    Z.testbit out_right (8 * row_index + bit_offset) =
      if negb (swap_w row_index)
      then Z.testbit left_word (8 * (row_index + 4) + bit_offset)
      else Z.testbit right_word (8 * row_index + bit_offset).
Proof.
  intros left_word right_word out_left out_right row_index bit_offset
    Heq Hleft Hright Hrow Hbit.
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2
    (testbit_stage left_word right_word row_index bit_offset
      Hleft Hright Hrow Hbit)))))) as Hstage.
  rewrite Heq in Hstage.
  exact Hstage.
Qed.

(**
  [tb_p_fst] projects the bit equation for the first output of a 16-bit pair swap.

  Takes [left_word] and [right_word] ([Z]) which are the input words.
  Takes [out_left] and [out_right] ([Z]) which are the swap outputs.
  Takes [row_index] ([Z]) which is the byte position in [[0, 8)].
  Takes [bit_offset] ([Z]) which is the bit offset within the byte in [[0, 8)].
*)
Local Lemma tb_p_fst :
  forall left_word right_word out_left out_right row_index bit_offset,
    swap_groups left_word right_word 16 pair_mask = (out_left, out_right) ->
    0 <= left_word < u64_mod ->
    0 <= right_word < u64_mod ->
    0 <= row_index < 8 ->
    0 <= bit_offset < 8 ->
    Z.testbit out_left (8 * row_index + bit_offset) =
      if swap_p row_index
      then Z.testbit right_word (8 * (row_index - 2) + bit_offset)
      else Z.testbit left_word (8 * row_index + bit_offset).
Proof.
  intros left_word right_word out_left out_right row_index bit_offset
    Heq Hleft Hright Hrow Hbit.
  pose proof (proj1 (proj2 (proj2
    (testbit_stage left_word right_word row_index bit_offset
      Hleft Hright Hrow Hbit)))) as Hstage.
  rewrite Heq in Hstage.
  exact Hstage.
Qed.

(**
  [tb_p_snd] projects the bit equation for the second output of a 16-bit pair swap.

  Takes [left_word] and [right_word] ([Z]) which are the input words.
  Takes [out_left] and [out_right] ([Z]) which are the swap outputs.
  Takes [row_index] ([Z]) which is the byte position in [[0, 8)].
  Takes [bit_offset] ([Z]) which is the bit offset within the byte in [[0, 8)].
*)
Local Lemma tb_p_snd :
  forall left_word right_word out_left out_right row_index bit_offset,
    swap_groups left_word right_word 16 pair_mask = (out_left, out_right) ->
    0 <= left_word < u64_mod ->
    0 <= right_word < u64_mod ->
    0 <= row_index < 8 ->
    0 <= bit_offset < 8 ->
    Z.testbit out_right (8 * row_index + bit_offset) =
      if negb (swap_p row_index)
      then Z.testbit left_word (8 * (row_index + 2) + bit_offset)
      else Z.testbit right_word (8 * row_index + bit_offset).
Proof.
  intros left_word right_word out_left out_right row_index bit_offset
    Heq Hleft Hright Hrow Hbit.
  pose proof (proj1 (proj2 (proj2 (proj2
    (testbit_stage left_word right_word row_index bit_offset
      Hleft Hright Hrow Hbit))))) as Hstage.
  rewrite Heq in Hstage.
  exact Hstage.
Qed.

(**
  [tb_b_fst] projects the bit equation for the first output of an 8-bit byte swap.

  Takes [left_word] and [right_word] ([Z]) which are the input words.
  Takes [out_left] and [out_right] ([Z]) which are the swap outputs.
  Takes [row_index] ([Z]) which is the byte position in [[0, 8)].
  Takes [bit_offset] ([Z]) which is the bit offset within the byte in [[0, 8)].
*)
Local Lemma tb_b_fst :
  forall left_word right_word out_left out_right row_index bit_offset,
    swap_groups left_word right_word 8 byte_mask = (out_left, out_right) ->
    0 <= left_word < u64_mod ->
    0 <= right_word < u64_mod ->
    0 <= row_index < 8 ->
    0 <= bit_offset < 8 ->
    Z.testbit out_left (8 * row_index + bit_offset) =
      if swap_b row_index
      then Z.testbit right_word (8 * (row_index - 1) + bit_offset)
      else Z.testbit left_word (8 * row_index + bit_offset).
Proof.
  intros left_word right_word out_left out_right row_index bit_offset
    Heq Hleft Hright Hrow Hbit.
  pose proof (proj1
    (testbit_stage left_word right_word row_index bit_offset
      Hleft Hright Hrow Hbit)) as Hstage.
  rewrite Heq in Hstage.
  exact Hstage.
Qed.

(**
  [tb_b_snd] projects the bit equation for the second output of an 8-bit byte swap.

  Takes [left_word] and [right_word] ([Z]) which are the input words.
  Takes [out_left] and [out_right] ([Z]) which are the swap outputs.
  Takes [row_index] ([Z]) which is the byte position in [[0, 8)].
  Takes [bit_offset] ([Z]) which is the bit offset within the byte in [[0, 8)].
*)
Local Lemma tb_b_snd :
  forall left_word right_word out_left out_right row_index bit_offset,
    swap_groups left_word right_word 8 byte_mask = (out_left, out_right) ->
    0 <= left_word < u64_mod ->
    0 <= right_word < u64_mod ->
    0 <= row_index < 8 ->
    0 <= bit_offset < 8 ->
    Z.testbit out_right (8 * row_index + bit_offset) =
      if negb (swap_b row_index)
      then Z.testbit left_word (8 * (row_index + 1) + bit_offset)
      else Z.testbit right_word (8 * row_index + bit_offset).
Proof.
  intros left_word right_word out_left out_right row_index bit_offset
    Heq Hleft Hright Hrow Hbit.
  pose proof (proj1 (proj2
    (testbit_stage left_word right_word row_index bit_offset
      Hleft Hright Hrow Hbit))) as Hstage.
  rewrite Heq in Hstage.
  exact Hstage.
Qed.

(**
  [norm_idx] evaluates constant addition and subtraction inside [8 * _ + _] bit position
  expressions.
*)
Local Ltac norm_idx :=
  repeat match goal with
  | |- context [8 * (?lhs - ?rhs) + _] =>
      let val := eval vm_compute in (lhs - rhs) in
      change (lhs - rhs) with val
  | |- context [8 * (?lhs + ?rhs) + _] =>
      let val := eval vm_compute in (lhs + rhs) in
      change (lhs + rhs) with val
  end.

(**
  [fast_side] closes routine side conditions on 64-bit bounds and byte indices.
*)
Local Ltac fast_side :=
  first [assumption | apply in8; reflexivity].

(**
  [bits64] reduces an equality between two unsigned 64-bit words to bit equality at
  position [8 * row_name + bit_name] for byte index [row_name] and bit offset
  [bit_name].

  Takes [row_name] which is the identifier bound to the byte quotient [k / 8].
  Takes [bit_name] which is the identifier bound to the bit remainder [k mod 8].
  Takes [Hbit_name] which is the hypothesis name for [0 <= bit_name < 8].
*)
Local Ltac bits64 row_name bit_name Hbit_name :=
  let bit_idx := fresh "bit_idx" in
  let Hindex := fresh "Hindex" in
  let Hidx64 := fresh "Hidx64" in
  let Hidxge := fresh "Hidxge" in
  let Heq_idx := fresh "Heq_idx" in
  let Hrow := fresh "Hrow" in
  apply Z.bits_inj';
  intros bit_idx Hindex;
  destruct (Z.lt_ge_cases bit_idx 64) as [Hidx64 | Hidxge];
  [ set (row_name := bit_idx / 8);
    set (bit_name := bit_idx mod 8);
    assert (Heq_idx : bit_idx = 8 * row_name + bit_name) by
      (unfold row_name, bit_name; pose proof (Z.div_mod bit_idx 8 ltac:(lia)); lia);
    assert (Hrow : 0 <= row_name < 8) by
      (unfold row_name;
       split;
       [apply Z.div_pos | apply Z.div_lt_upper_bound];
       lia);
    assert (Hbit_name : 0 <= bit_name < 8) by
      (unfold bit_name; apply Z.mod_pos_bound; lia);
    rewrite Heq_idx
  | rewrite !testbit_high_zero by
      (first [assumption | apply pack_col_bound; apply in8; reflexivity]);
    reflexivity ].

(**
  [transpose8x8_pack_eq] proves that [transpose8x8] computes the eight column-packed
  words produced by [pack_col].

  Takes [row0], [row1], [row2], [row3], [row4], [row5], [row6], and [row7] ([Z]) which
  are the eight unsigned 64-bit input rows.
*)
Theorem transpose8x8_pack_eq : forall row0 row1 row2 row3 row4 row5 row6 row7,
  0 <= row0 < u64_mod ->
  0 <= row1 < u64_mod ->
  0 <= row2 < u64_mod ->
  0 <= row3 < u64_mod ->
  0 <= row4 < u64_mod ->
  0 <= row5 < u64_mod ->
  0 <= row6 < u64_mod ->
  0 <= row7 < u64_mod ->
  transpose8x8 row0 row1 row2 row3 row4 row5 row6 row7 =
    (pack_col row0 row1 row2 row3 row4 row5 row6 row7 0,
     pack_col row0 row1 row2 row3 row4 row5 row6 row7 1,
     pack_col row0 row1 row2 row3 row4 row5 row6 row7 2,
     pack_col row0 row1 row2 row3 row4 row5 row6 row7 3,
     pack_col row0 row1 row2 row3 row4 row5 row6 row7 4,
     pack_col row0 row1 row2 row3 row4 row5 row6 row7 5,
     pack_col row0 row1 row2 row3 row4 row5 row6 row7 6,
     pack_col row0 row1 row2 row3 row4 row5 row6 row7 7).
Proof.
  intros row0 row1 row2 row3 row4 row5 row6 row7
    Hrow0 Hrow1 Hrow2 Hrow3 Hrow4 Hrow5 Hrow6 Hrow7.
  unfold transpose8x8.
  assert (Hbm : 0 <= byte_mask < u64_mod) by (unfold byte_mask, u64_mod; lia).
  assert (Hpm : 0 <= pair_mask < u64_mod) by (unfold pair_mask, u64_mod; lia).
  assert (Hwm : 0 <= word_mask < u64_mod) by (unfold word_mask, u64_mod; lia).
  assert (Hs8 : 0 <= 8 < 64) by lia.
  assert (Hs16 : 0 <= 16 < 64) by lia.
  assert (Hs32 : 0 <= 32 < 64) by lia.
  repeat match goal with
  | |- context [let '(_, _) := swap_groups ?left ?right ?shift ?mask in _] =>
      let Hbd := fresh "Hbd" in
      let Heq := fresh "Heq" in
      let out_l := fresh "out_l" in
      let out_r := fresh "out_r" in
      pose proof (swap_groups_bound left right shift mask
        ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hbd;
      destruct (swap_groups left right shift mask) as [out_l out_r] eqn:Heq;
      destruct Hbd
  end.
  repeat apply f_equal2;
  ( bits64 row_idx bit_off Hbit_off;
    rewrite testbit_pack_col by assumption;
    split8 row_idx;
    repeat match goal with
    | Heq : swap_groups ?left ?right 32 word_mask = (?out_l, ?out_r)
      |- context [Z.testbit ?out_l (8 * ?idx + _)] =>
        erewrite (tb_w_fst left right out_l out_r idx bit_off Heq) by fast_side;
        eval_swap;
        norm_idx
    | Heq : swap_groups ?left ?right 32 word_mask = (?out_l, ?out_r)
      |- context [Z.testbit ?out_r (8 * ?idx + _)] =>
        erewrite (tb_w_snd left right out_l out_r idx bit_off Heq) by fast_side;
        eval_swap;
        norm_idx
    | Heq : swap_groups ?left ?right 16 pair_mask = (?out_l, ?out_r)
      |- context [Z.testbit ?out_l (8 * ?idx + _)] =>
        erewrite (tb_p_fst left right out_l out_r idx bit_off Heq) by fast_side;
        eval_swap;
        norm_idx
    | Heq : swap_groups ?left ?right 16 pair_mask = (?out_l, ?out_r)
      |- context [Z.testbit ?out_r (8 * ?idx + _)] =>
        erewrite (tb_p_snd left right out_l out_r idx bit_off Heq) by fast_side;
        eval_swap;
        norm_idx
    | Heq : swap_groups ?left ?right 8 byte_mask = (?out_l, ?out_r)
      |- context [Z.testbit ?out_l (8 * ?idx + _)] =>
        erewrite (tb_b_fst left right out_l out_r idx bit_off Heq) by fast_side;
        eval_swap;
        norm_idx
    | Heq : swap_groups ?left ?right 8 byte_mask = (?out_l, ?out_r)
      |- context [Z.testbit ?out_r (8 * ?idx + _)] =>
        erewrite (tb_b_snd left right out_l out_r idx bit_off Heq) by fast_side;
        eval_swap;
        norm_idx
    end;
    reflexivity ).
Qed.

(**
  [transpose8x8_byte_spec] proves that output byte [(column, row_index)] of
  [transpose8x8] equals input byte [(row_index, column)].

  Takes [row0], [row1], [row2], [row3], [row4], [row5], [row6], and [row7] ([Z]) which
  are the eight unsigned 64-bit input rows.
  Takes [row_index] ([Z]) which is the input row index in [[0, 8)].
  Takes [column] ([Z]) which is the input byte column index in [[0, 8)].
*)
Theorem transpose8x8_byte_spec :
  forall row0 row1 row2 row3 row4 row5 row6 row7 row_index column,
    0 <= row0 < u64_mod ->
    0 <= row1 < u64_mod ->
    0 <= row2 < u64_mod ->
    0 <= row3 < u64_mod ->
    0 <= row4 < u64_mod ->
    0 <= row5 < u64_mod ->
    0 <= row6 < u64_mod ->
    0 <= row7 < u64_mod ->
    0 <= row_index < 8 ->
    0 <= column < 8 ->
    let '(out0, out1, out2, out3, out4, out5, out6, out7) :=
      transpose8x8 row0 row1 row2 row3 row4 row5 row6 row7 in
    byte_at
      (match column with
       | 0 => out0
       | 1 => out1
       | 2 => out2
       | 3 => out3
       | 4 => out4
       | 5 => out5
       | 6 => out6
       | _ => out7
       end)
      row_index =
    byte_at
      (match row_index with
       | 0 => row0
       | 1 => row1
       | 2 => row2
       | 3 => row3
       | 4 => row4
       | 5 => row5
       | 6 => row6
       | _ => row7
       end)
      column.
Proof.
  intros row0 row1 row2 row3 row4 row5 row6 row7 row_index column
    Hrow0 Hrow1 Hrow2 Hrow3 Hrow4 Hrow5 Hrow6 Hrow7 Hrow Hcol.
  rewrite (transpose8x8_pack_eq row0 row1 row2 row3 row4 row5 row6 row7
    Hrow0 Hrow1 Hrow2 Hrow3 Hrow4 Hrow5 Hrow6 Hrow7).
  split8 column;
  ( apply Z.bits_inj';
    intros bit_offset Hbit;
    rewrite !testbit_byte_at by exact Hbit;
    destruct (Z.ltb_spec bit_offset 8);
    [ replace (bit_offset + 8 * row_index) with (8 * row_index + bit_offset) by lia;
      rewrite testbit_pack_col by lia;
      split8 row_index;
      f_equal;
      lia
    | reflexivity ] ).
Qed.

(**
  [word64_eq_of_bytes] shows that two unsigned 64-bit words are equal when all eight of
  their bytes agree.

  Takes [left_word] and [right_word] ([Z]) which are the two unsigned 64-bit words.
*)
Local Lemma word64_eq_of_bytes : forall left_word right_word,
  0 <= left_word < u64_mod ->
  0 <= right_word < u64_mod ->
  (forall column, 0 <= column < 8 -> byte_at left_word column = byte_at right_word column) ->
  left_word = right_word.
Proof.
  intros left_word right_word Hleft Hright Hbytes.
  bits64 row_idx bit_off Hbit_off.
  pose proof (f_equal (fun word => Z.testbit word bit_off) (Hbytes row_idx Hrow)) as Htb.
  cbv beta in Htb.
  rewrite !testbit_byte_at in Htb by lia.
  replace (bit_off <? 8) with true in Htb by (symmetry; apply Z.ltb_lt; lia).
  replace (bit_off + 8 * row_idx) with (8 * row_idx + bit_off) in Htb by lia.
  exact Htb.
Qed.

(**
  [transpose8x8_involutive] proves that applying [transpose8x8] twice restores the
  original eight 64-bit rows.

  Takes [row0], [row1], [row2], [row3], [row4], [row5], [row6], and [row7] ([Z]) which
  are the eight unsigned 64-bit input rows.
*)
Theorem transpose8x8_involutive : forall row0 row1 row2 row3 row4 row5 row6 row7,
  0 <= row0 < u64_mod ->
  0 <= row1 < u64_mod ->
  0 <= row2 < u64_mod ->
  0 <= row3 < u64_mod ->
  0 <= row4 < u64_mod ->
  0 <= row5 < u64_mod ->
  0 <= row6 < u64_mod ->
  0 <= row7 < u64_mod ->
  let '(out0, out1, out2, out3, out4, out5, out6, out7) :=
    transpose8x8 row0 row1 row2 row3 row4 row5 row6 row7 in
  transpose8x8 out0 out1 out2 out3 out4 out5 out6 out7 =
    (row0, row1, row2, row3, row4, row5, row6, row7).
Proof.
  intros row0 row1 row2 row3 row4 row5 row6 row7
    Hrow0 Hrow1 Hrow2 Hrow3 Hrow4 Hrow5 Hrow6 Hrow7.
  pose proof (transpose8x8_pack_eq row0 row1 row2 row3 row4 row5 row6 row7
    Hrow0 Hrow1 Hrow2 Hrow3 Hrow4 Hrow5 Hrow6 Hrow7) as Hpack1.
  pose proof (transpose8x8_byte_spec row0 row1 row2 row3 row4 row5 row6 row7) as Hbs1.
  destruct (transpose8x8 row0 row1 row2 row3 row4 row5 row6 row7)
    as [[[[[[[out0 out1] out2] out3] out4] out5] out6] out7] eqn:Et1.
  assert (Hout :
    0 <= out0 < u64_mod /\ 0 <= out1 < u64_mod /\
    0 <= out2 < u64_mod /\ 0 <= out3 < u64_mod /\
    0 <= out4 < u64_mod /\ 0 <= out5 < u64_mod /\
    0 <= out6 < u64_mod /\ 0 <= out7 < u64_mod).
  - injection Hpack1 as -> -> -> -> -> -> -> ->.
    repeat split; apply pack_col_bound; apply in8; reflexivity.
  - destruct Hout as [Hout0 [Hout1 [Hout2 [Hout3 [Hout4 [Hout5 [Hout6 Hout7]]]]]]].
    pose proof (transpose8x8_pack_eq out0 out1 out2 out3 out4 out5 out6 out7
      Hout0 Hout1 Hout2 Hout3 Hout4 Hout5 Hout6 Hout7) as Hpack2.
    pose proof (transpose8x8_byte_spec out0 out1 out2 out3 out4 out5 out6 out7) as Hbs2.
    destruct (transpose8x8 out0 out1 out2 out3 out4 out5 out6 out7)
      as [[[[[[[res0 res1] res2] res3] res4] res5] res6] res7] eqn:Et2.
    assert (Hres :
      0 <= res0 < u64_mod /\ 0 <= res1 < u64_mod /\
      0 <= res2 < u64_mod /\ 0 <= res3 < u64_mod /\
      0 <= res4 < u64_mod /\ 0 <= res5 < u64_mod /\
      0 <= res6 < u64_mod /\ 0 <= res7 < u64_mod).
    + injection Hpack2 as -> -> -> -> -> -> -> ->.
      repeat split; apply pack_col_bound; apply in8; reflexivity.
    + destruct Hres as [Hres0 [Hres1 [Hres2 [Hres3 [Hres4 [Hres5 [Hres6 Hres7]]]]]]].
      let close_row row_idx :=
        transitivity
          (byte_at
            (match column with
             | 0 => out0
             | 1 => out1
             | 2 => out2
             | 3 => out3
             | 4 => out4
             | 5 => out5
             | 6 => out6
             | _ => out7
             end)
            row_idx);
        [ exact (Hbs2 column row_idx
            Hout0 Hout1 Hout2 Hout3 Hout4 Hout5 Hout6 Hout7
            Hcol (in8 row_idx eq_refl))
        | exact (Hbs1 row_idx column
            Hrow0 Hrow1 Hrow2 Hrow3 Hrow4 Hrow5 Hrow6 Hrow7
            (in8 row_idx eq_refl) Hcol) ]
      in
      repeat apply f_equal2;
      ( apply word64_eq_of_bytes;
        [ assumption
        | assumption
        | intros column Hcol;
          first
            [ close_row 0 | close_row 1 | close_row 2 | close_row 3
            | close_row 4 | close_row 5 | close_row 6 | close_row 7 ] ] ).
Qed.
